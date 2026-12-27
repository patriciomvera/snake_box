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
private def s529234 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304358953151) (lf 57349) (lf 57349)) (node (lf 53330676293657) (lf 7084261372214724771856) (lf 53330676293657) (lf 53330676293657)) (node (lf 97926681115943860034904130) (lf 8264979114614571089974) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 123709890961617)) (node (node (lf 81000834017453136398098442) (lf 3244301) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130304812884133) (lf 783713199668314136) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960662733) (lf 9150503904843137646664) (lf 130306960662733) (lf 130306960662733)) (lf 16712016101)) (node (node (lf 114908697059469) (lf 3342661) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802505322647) (lf 9372062967922403770396) (lf 135802505322647) (lf 135802505322647)) (lf 1008921229322190992) (lf 16577896691)) (node (node (lf 10671579275) (lf 3359103) (lf 10671579275) (lf 10671579275)) (node (lf 35738356146207) (lf 918828887621337132) (lf 35738356146207) (lf 35738356146207)) (lf 778333) (lf 113643749955257345633878072))) (node (node (node (lf 1335443) (lf 70927023841377) (lf 1335443) (lf 1335443)) (node (lf 1008911880453079196) (lf 9297942718657935556624) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13893181575) (lf 9150512902146787754038) (lf 13893181575) (lf 13893181575)) (lf 876645)) (node (node (lf 7527046280383705464964) (lf 3326229) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131404458746023) (lf 100061195714584) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027448523) (lf 8265105227498765598796) (lf 14027448523) (lf 14027448523)) (lf 8389501005)) (node (node (lf 7674638256168252833928) (lf 3490139) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711688377) (lf 7084387480700872769566) (lf 16711688377) (lf 16711688377)) (lf 12618104422856315822162) (lf 112434676543674628493180980)) (node (node (lf 121508719730829) (lf 117653516083224) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115691372719) (lf 7527109347266800336942) (lf 106115691372719) (lf 106115691372719)) (lf 2056347) (lf 9187586568371679461560))) (node (node (node (lf 10134610055) (lf 116061638510497148659564608) (lf 10134610055) (lf 10134610055)) (node (lf 89464347826477860477239304) (lf 864770298930003984) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 14564270277) (lf 8265006138411358617658) (lf 14564270277) (lf 14564270277)) (lf 1892515)) (node (node (lf 81605370723245044590043142) (lf 3244331) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11879686289) (lf 1144027563506122776) (lf 11879686289) (lf 11879686289)) (node (lf 44535523156041) (lf 1117015860944044116) (lf 44535523156041) (lf 44535523156041)) (lf 7449960527)) (node (node (lf 1243039680132513796) (lf 3162479) (lf 1243039680132513796) (lf 1243039680132513796)) (node (lf 33539064504365) (lf 9298086841542593069086) (lf 33539064504365) (lf 33539064504365)) (lf 1777753) (lf 69827109511223)) (node (node (lf 105014166282395) (lf 918829992434565166) (lf 105014166282395) (lf 105014166282395)) (node (lf 9371810785588751548590) (lf 8265042160611307880494) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 8523620447) (lf 70926889558077))) (node (node (node (lf 122891) (lf 1157563659344150720) (lf 122891) (lf 122891)) (node (lf 3959808045) (lf 8265069165716397735952) (lf 3959808045) (lf 3959808045)) (node (lf 1053955576194228362) (lf 8265069192104676802624) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 16443547813)) (node (node (lf 113811198828687) (lf 3211583) (lf 113811198828687) (lf 113811198828687)) (node (lf 134702859493557) (lf 7527046286976412385308) (lf 134702859493557) (lf 134702859493557)) (node (lf 5436416017) (lf 1949806) (lf 5436416017) (lf 5436416017)) (lf 9372022478413690945710)) (node (node (lf 118209782210711) (lf 3162487) (lf 118209782210711) (lf 118209782210711)) (node (lf 139101174472877) (lf 7084369473998944649260) (lf 139101174472877) (lf 139101174472877)) (lf 66526426767385) (lf 140204310421687)) (node (node (lf 8191210140627843104910) (lf 918813493921251344) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 141300197744829) (lf 9298276001523035996206) (lf 141300197744829) (lf 141300197744829)) (lf 53332690018385) (lf 139104127525053)))) (node (node (node (node (lf 548871) (lf 140204578889919) (lf 548871) (lf 548871)) (node (lf 88521357631633) (lf 6862963493724590800912) (lf 88521357631633) (lf 88521357631633)) (node (lf 97926681115943859833552900) (lf 7896071254737473241142) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 141302345474209)) (node (node (lf 95117487743115) (lf 3162383) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062946280693858444) (lf 1008893184392282136) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121509793800333) (lf 8265069196502723313736) (lf 121509793800333) (lf 121509793800333)) (lf 7449976939)) (node (node (lf 114910844559503) (lf 3178833) (lf 114910844559503) (lf 114910844559503)) (node (lf 1107989974287310998) (lf 9297933719155262193694) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 16309215443) (lf 16577880275)) (node (node (lf 1286173) (lf 3178881) (lf 1286173) (lf 1286173)) (node (lf 34638576148511) (lf 9371873825534146887724) (lf 34638576148511) (lf 34638576148511)) (lf 1810643) (lf 136905775554745))) (node (node (node (lf 106501) (lf 8658083905) (lf 106501) (lf 106501)) (node (lf 1351843) (lf 819734302656217104) (lf 1351843) (lf 1351843)) (node (lf 14430101639) (lf 8265105215404137693238) (lf 14430101639) (lf 14430101639)) (lf 942183)) (node (node (lf 1171471) (lf 3277079) (lf 1171471) (lf 1171471)) (node (lf 1071961176731410598) (lf 1008908577555300376) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14027448463) (lf 1008919572671791182) (lf 14027448463) (lf 14027448463)) (lf 139104127639757)) (node (node (lf 3557007385) (lf 3514795) (lf 3557007385) (lf 3557007385)) (node (lf 499771) (lf 864777995511398430) (lf 499771) (lf 499771)) (lf 119311441748119) (lf 139104664576181)) (node (node (lf 8117414157133615939724) (lf 85767544659996) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 140200686117039) (lf 8264979110216524578862) (lf 140200686117039) (lf 140200686117039)) (lf 6510321741) (lf 8523833403))) (node (node (node (lf 1368199) (lf 141304358969569) (lf 1368199) (lf 1368199)) (node (lf 1368201) (lf 9298023783451228373008) (lf 1368201) (lf 1368201)) (node (lf 15638077641) (lf 8265060181606887161914) (lf 15638077641) (lf 15638077641)) (lf 1089999768121016482)) (node (node (lf 113809185431691) (lf 3440941) (lf 113809185431691) (lf 113809185431691)) (node (lf 7718002741) (lf 138546787287064) (lf 7718002741) (lf 7718002741)) (node (lf 53331750412361) (lf 9298276029010826690656) (lf 53331750412361) (lf 53331750412361)) (lf 7449731119)) (node (node (lf 30238247673863) (lf 3285391) (lf 30238247673863) (lf 30238247673863)) (node (lf 95507501207548606221221916) (lf 9150593953745941037086) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 48934106603545) (lf 113039213253971786519593046)) (node (node (lf 105014166282383) (lf 963870386754863158) (lf 105014166282383) (lf 105014166282383)) (node (lf 9371806279240076607646) (lf 9371864819434403758126) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 15101321431) (lf 114852565098911132447113276))) (node (node (node (lf 10403045515) (lf 3219847) (lf 10403045515) (lf 10403045515)) (node (lf 1342130966965354506) (lf 9371909838938003128336) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 44535388872717) (lf 963875879145603136) (lf 44535388872717) (lf 44535388872717)) (lf 7986864231)) (node (node (lf 7600842271574581174410) (lf 3350935) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 134152768102564) (lf 8264925057125391384604) (lf 134152768102564) (lf 134152768102564)) (lf 123709085573325) (lf 8657952849)) (node (node (lf 963870385950048390) (lf 3277175) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7084401006900703232156) (lf 9297996777246626889772) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 103972048106303450790821912) (lf 9372063017957968232630)) (node (node (lf 18144022470681) (lf 1008885487810838544) (lf 18144022470681) (lf 18144022470681)) (node (lf 141300197744801) (lf 819754093865517108) (lf 141300197744801) (lf 141300197744801)) (lf 70925010214945) (lf 2089087)))) (node (node (node (node (lf 1138821) (lf 140204310257855) (lf 1138821) (lf 1138821)) (node (lf 123705863954577) (lf 9297933711458680799248) (lf 123705863954577) (lf 123705863954577)) (node (lf 125907571875973) (lf 918834385179476022) (lf 125907571875973) (lf 125907571875973)) (lf 141302345375905)) (node (node (lf 95118293082253) (lf 3293455) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243471) (lf 1008900880973791256) (lf 4228243471) (lf 4228243471)) (node (lf 8117504253868195217548) (lf 9298167929425630068808) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16846266603)) (node (node (lf 114909770817677) (lf 3490133) (lf 114909770817677) (lf 114909770817677)) (node (lf 3825655861) (lf 9150368773764572102686) (lf 3825655861) (lf 3825655861)) (lf 64327403610181) (lf 68727597867061)) (node (node (lf 33537319477261) (lf 819744752043212816) (lf 33537319477261) (lf 33537319477261)) (node (lf 69823216607263) (lf 9372062976718496792620) (lf 69823216607263) (lf 69823216607263)) (lf 1827027) (lf 141303956283609))) (node (node (node (lf 13221568645) (lf 70926889590849) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 7084387473004291375120) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126458200129670) (lf 9150593966940080570422) (lf 126458200129670) (lf 126458200129670)) (lf 942147)) (node (node (lf 43433863553039) (lf 3178785) (lf 43433863553039) (lf 43433863553039)) (node (lf 1071961176664227982) (lf 1008916274136809496) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040714443) (lf 9298122896727891165262) (lf 16040714443) (lf 16040714443)) (lf 1135037413930598604)) (node (node (lf 5704687641) (lf 3260771) (lf 5704687641) (lf 5704687641)) (node (lf 104466222637210) (lf 7527172388865490616350) (lf 104466222637210) (lf 104466222637210)) (lf 14564384919) (lf 9298276040563618513076)) (node (node (lf 18144022421519) (lf 819749701120606252) (lf 18144022421519) (lf 18144022421519)) (node (lf 105015911243935) (lf 7379562416274619760686) (lf 105015911243935) (lf 105015911243935)) (lf 16980386013) (lf 16980598971))) (node (node (node (lf 13490004103) (lf 141304224751809) (lf 13490004103) (lf 13490004103)) (node (lf 1908901) (lf 8265042144118633463824) (lf 1908901) (lf 1908901)) (node (lf 119311039013061) (lf 8265042170506912530496) (lf 119311039013061) (lf 119311039013061)) (lf 7315693637)) (node (node (lf 96217938927759) (lf 3277107) (lf 96217938927759) (lf 96217938927759)) (node (lf 168232929935412) (lf 1144031961552699416) (lf 168232929935412) (lf 168232929935412)) (node (lf 53331750412305) (lf 1228822) (lf 53331750412305) (lf 53331750412305)) (lf 140203773452495)) (node (node (lf 10256777031044749778950) (lf 3457393) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 95509714816837451367415836) (lf 7527055302971760164908) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 48934106505241) (lf 113039213253971785714155574)) (node (node (lf 105014032031887) (lf 1008919577168183374) (lf 105014032031887) (lf 105014032031887)) (node (lf 70922862583841) (lf 1116988373153251374) (lf 70922862583841) (lf 70922862583841)) (lf 14967038159) (lf 139105067245757))) (node (node (node (lf 15944059559941) (lf 3285391) (lf 15944059559941) (lf 15944059559941)) (node (lf 7315365933) (lf 9372062961325334003728) (lf 7315365933) (lf 7315365933)) (node (lf 130306155323595) (lf 9150593972437638709312) (lf 130306155323595) (lf 130306155323595)) (lf 16577847527)) (node (node (lf 18143082831885) (lf 3473729) (lf 18143082831885) (lf 18143082831885)) (node (lf 7986470967) (lf 819740899725983772) (lf 7986470967) (lf 7986470967)) (lf 123709085573265) (lf 13577380159482921549872)) (node (node (lf 5972893719) (lf 3424633) (lf 5972893719) (lf 5972893719)) (node (lf 9298010295745849426076) (lf 864785692092792876) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 136904298930391) (lf 2039929)) (node (node (lf 53328528793625) (lf 5829873768000938803216) (lf 53328528793625) (lf 53328528793625)) (node (lf 9445602264933595545776) (lf 8264979113515059462196) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 106390194929471083827036192) (lf 69826975227967)))) (node (node (node (node (lf 1204359) (lf 9445881521099197104318) (lf 1204359) (lf 1204359)) (node (lf 123708011454621) (lf 7600842263873569800208) (lf 123708011454621) (lf 123708011454621)) (node (lf 125357748953220) (lf 9298077847537477845046) (lf 125357748953220) (lf 125357748953220)) (lf 9445746397716005126304)) (node (node (lf 112710479093893) (lf 3195157) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015240155279) (lf 1144009971319816216) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695823) (lf 9150512914241415659596) (lf 1695823) (lf 1695823)) (lf 1941613)) (node (node (lf 7674566190327676371080) (lf 3227993) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12953526455) (lf 7600878300367170224158) (lf 12953526455) (lf 12953526455)) (lf 102762974726248130400632900) (lf 112434676557187077582389332)) (node (node (lf 103914386186381) (lf 98966985670680) (lf 103914386186381) (lf 103914386186381)) (node (lf 96114251527134608856825886) (lf 8264961095818015064110) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 2056403) (lf 141303956054201))) (node (node (node (lf 1105927) (lf 8658034785) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 8264979093723850162192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101532535098593321028) (lf 9372062982216054931510) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 1990885)) (node (node (lf 81604190059559036492267526) (lf 3326241) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11879702701) (lf 1117004865827602456) (lf 11879702701) (lf 11879702701)) (node (lf 16040714383) (lf 9372062995410194464846) (lf 16040714383) (lf 16040714383)) (lf 9298226494919463764140)) (node (node (lf 1243022086335823876) (lf 3244397) (lf 1243022086335823876) (lf 1243022086335823876)) (node (lf 137451705688218) (lf 8265060166213724373022) (lf 137451705688218) (lf 137451705688218)) (lf 16577716439) (lf 1135043461982748852)) (node (node (lf 86440483642843358226989070) (lf 819750800632234030) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 140200551833775) (lf 8265006131814288850990) (lf 140200551833775) (lf 140200551833775)) (lf 16980353181) (lf 16846250171))) (node (node (node (lf 900799099506311300) (lf 1157564759124410560) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1515657) (lf 8265060158517142978576) (lf 1515657) (lf 1515657)) (node (lf 15772262603) (lf 9150503900445091135552) (lf 15772262603) (lf 15772262603)) (lf 16443613413)) (node (node (lf 113810124955787) (lf 3195197) (lf 113810124955787) (lf 113810124955787)) (node (lf 499765) (lf 7084261378811794538524) (lf 499765) (lf 499765)) (node (lf 44535388905489) (lf 1605700) (lf 44535388905489) (lf 44535388905489)) (lf 1144045712696983726)) (node (node (lf 100615985488019) (lf 3228021) (lf 100615985488019) (lf 100615985488019)) (node (lf 139101174472891) (lf 9371729710346070769708) (lf 139101174472891) (lf 139101174472891)) (lf 66526426865737) (lf 140204444672215)) (node (node (lf 122608365592719) (lf 1135030262339436640) (lf 122608365592719) (lf 122608365592719)) (node (lf 96718788228421268288176160) (lf 9371909855430677545006) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 14966972575) (lf 141304224653501))) (node (node (node (lf 42334217805837) (lf 3350935) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511117) (lf 918820090991050776) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886871693) (lf 9372062987713613070400) (lf 130305886871693) (lf 130305886871693)) (lf 1892519)) (node (node (lf 44532435656717) (lf 3195205) (lf 44532435656717) (lf 44532435656717)) (node (lf 135802505339063) (lf 9371810766343270563868) (lf 135802505339063) (lf 135802505339063)) (lf 123709085524113) (lf 1990771)) (node (node (lf 10671595675) (lf 3219847) (lf 10671595675) (lf 10671595675)) (node (lf 35738356244527) (lf 9298023798844391161900) (lf 35738356244527) (lf 35738356244527)) (lf 136354476007638) (lf 70926621122649)) (node (node (lf 53328528777241) (lf 7526974222785304559632) (lf 53328528777241) (lf 53328528777241)) (node (lf 9445602263833815416992) (lf 1008905279020630068) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 123710025179297) (lf 141304358985975))))) (node (node (node (node (node (lf 90117) (lf 141304358887615) (lf 90117) (lf 90117)) (node (lf 53330676293649) (lf 7526983229984559317008) (lf 53330676293649) (lf 53330676293649)) (node (lf 97926090784102505085681668) (lf 9150422830154240180278) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 141302345474265)) (node (node (lf 81000834017453136196747268) (lf 3260685) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130303739076749) (lf 819741997224149016) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301325) (lf 9298077857433082495048) (lf 121510062301325) (lf 121510062301325)) (lf 15638241481)) (node (node (lf 88520417992841) (lf 3424585) (lf 88520417992841) (lf 88520417992841)) (node (lf 135801968320663) (lf 7084324430306089467934) (lf 135801968320663) (lf 135801968320663)) (lf 1008921229322158224) (lf 16846332147)) (node (node (lf 12550660251) (lf 3383707) (lf 12550660251) (lf 12550660251)) (node (lf 69823350956079) (lf 8265060173910305767468) (lf 69823350956079) (lf 69823350956079)) (lf 778267) (lf 141303956300021))) (node (node (node (lf 729663413244969092) (lf 70927023841345) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 8265006124671624773776) (lf 9371729694952907980816) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15503909065) (lf 963870381587464246) (lf 15503909065) (lf 15503909065)) (lf 942181)) (node (node (lf 7527046286980976582794) (lf 3162391) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 131403384938639) (lf 963870381587218456) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967755) (lf 9150593979034708475980) (lf 131405666967755) (lf 131405666967755)) (lf 8389500973)) (node (node (lf 10403111059) (lf 3318163) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 7379562407478526738462) (lf 1531963) (lf 1531963)) (lf 103367511432038939215151126) (lf 112434676557187076642734132)) (node (node (lf 846764701413228684) (lf 123156241842200) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 106115691372703) (lf 7600896323561772761134) (lf 106115691372703) (lf 106115691372703)) (lf 9224371956932425629850) (lf 9445854497302006923448))) (node (node (node (lf 11208351879) (lf 141304359002361) (lf 11208351879) (lf 11208351879)) (node (lf 1368229) (lf 7896071233846752313360) (lf 1368229) (lf 1368229)) (node (lf 15638012101) (lf 9298023806540972556346) (lf 15638012101) (lf 15638012101)) (lf 1990891)) (node (node (lf 81605370723245044522893318) (lf 3260715) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12953460881) (lf 117653516222488) (lf 12953460881) (lf 12953460881)) (node (lf 53331750412365) (lf 1144050653250650196) (lf 53331750412365) (lf 53331750412365)) (lf 7449927759)) (node (node (lf 1237015) (lf 3211631) (lf 1237015) (lf 1237015)) (node (lf 33539064504349) (lf 1116979577060229150) (lf 33539064504349) (lf 33539064504349)) (lf 53332287348821) (lf 66528440279127)) (node (node (lf 88521357582479) (lf 1008901984982138926) (lf 88521357582479) (lf 88521357582479)) (node (lf 9371810785588751548574) (lf 7896125293534955274286) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 6376054863) (lf 70926889492541))) (node (node (node (lf 9597722763) (lf 3162371) (lf 9597722763) (lf 9597722763)) (node (lf 1342104577880981514) (lf 9150512881256066826256) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1679437) (lf 9150512907644345892928) (lf 1679437) (lf 1679437)) (lf 15369543845)) (node (node (lf 6420178585566483398790) (lf 3244351) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702859460773) (lf 8264916049926136627228) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510223377) (lf 1998964) (lf 6510223377) (lf 6510223377)) (lf 8657952877)) (node (node (lf 819742003734659206) (lf 3211639) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 139101174472861) (lf 7084387488397454164012) (lf 139101174472861) (lf 139101174472861)) (lf 103972048137830297584173128) (lf 140204310192311)) (node (node (lf 8191210140627843072142) (lf 927820693310210064) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691389089) (lf 9372062977818008420398) (lf 106115691389089) (lf 106115691389089)) (lf 70925010280529) (lf 9445872513900345131228)))) (node (node (node (node (lf 548875) (lf 140204578824383) (lf 548875) (lf 548875)) (node (lf 106113677910173) (lf 7084324422609508073488) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926681115943860034904068) (lf 8265006136212335362102) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 141302345441489)) (node (node (lf 112709673787531) (lf 3211535) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062952877763625100) (lf 837764092583575576) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886822541) (lf 1117002666804412488) (lf 130305886822541) (lf 130305886822541)) (lf 893035)) (node (node (lf 88520417976457) (lf 3211601) (lf 88520417976457) (lf 88520417976457)) (node (lf 1107986675685179542) (lf 6862972508620426952734) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 14430134419) (lf 1126035163149394130)) (node (node (lf 1946378253) (lf 10939293720) (lf 1946378253) (lf 1946378253)) (node (lf 34638576082975) (lf 9150593961442522431532) (lf 34638576082975) (lf 34638576082975)) (lf 1810635) (lf 141303956299993))) (node (node (node (lf 4630618117) (lf 70927023611969) (lf 4630618117) (lf 4630618117)) (node (lf 1368227) (lf 7896026197850478526480) (lf 1368227) (lf 1368227)) (node (lf 126458200178888) (lf 9150548930943806783542) (lf 126458200178888) (lf 126458200178888)) (lf 843843)) (node (node (lf 43431850270727) (lf 3293463) (lf 43431850270727) (lf 43431850270727)) (node (lf 1071953480082833550) (lf 105558753935384) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131406606508239) (lf 1117005965339295822) (lf 131406606508239) (lf 131406606508239)) (lf 139104127639725)) (node (node (lf 5704491033) (lf 3162467) (lf 5704491033) (lf 5704491033)) (node (lf 516155) (lf 8265006123018195828766) (lf 516155) (lf 516155)) (lf 14967054551) (lf 139104933028069)) (node (node (lf 990895282651873420) (lf 819744752982736926) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 140200686117023) (lf 9150422825756193669166) (lf 140200686117023) (lf 140200686117023)) (lf 8389402717) (lf 17114833147))) (node (node (node (lf 1677860873) (lf 141304358969537) (lf 1677860873) (lf 1677860873)) (node (lf 1908903) (lf 9371810759746200797200) (lf 1908903) (lf 1908903)) (node (lf 14027399305) (lf 8265069188806141919290) (lf 14027399305) (lf 14027399305)) (lf 1876069)) (node (node (lf 87420906365063) (lf 3162419) (lf 87420906365063) (lf 87420906365063)) (node (lf 168229171806260) (lf 139646433132568) (lf 168229171806260) (lf 168229171806260)) (node (lf 5436465225) (lf 9372081019704308629600) (lf 5436465225) (lf 5436465225)) (lf 110621361574202983892762670)) (node (node (lf 30238650327047) (lf 3309935) (lf 30238650327047) (lf 30238650327047)) (node (lf 95509714830349899919687724) (lf 9372062969021915398174) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 66526963769431) (lf 113039213253971786519593014)) (node (node (lf 122608365609119) (lf 1008906383028650038) (lf 122608365609119) (lf 122608365609119)) (node (lf 1581121) (lf 8265069182209072152622) (lf 1581121) (lf 1581121)) (lf 15101321423) (lf 141304224768245))) (node (node (node (lf 13624270987) (lf 3227907) (lf 13624270987) (lf 13624270987)) (node (lf 1342130966965370890) (lf 9150593946049359642640) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 59928820162573) (lf 1116998268757901376) (lf 59928820162573) (lf 59928820162573)) (lf 7449927719)) (node (node (lf 7600842271574581174406) (lf 3375425) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1098981675520925860) (lf 9297942725255005323292) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 114912858316945) (lf 8657952817)) (node (node (lf 963870386419851398) (lf 3309943) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9298023808194401697964) (lf 7379562415175108132908) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 103972048137830297584074776) (lf 9150697582724241866934)) (node (node (lf 18144022470673) (lf 1116971880478343184) (lf 18144022470673) (lf 18144022470673)) (node (lf 106115557171361) (lf 7896026217641687826484) (lf 106115557171361) (lf 106115557171361)) (lf 106390194929471084095537232) (lf 70927023792239)))) (node (node (node (node (lf 1204357) (lf 140203773386943) (lf 1204357) (lf 1204357)) (node (lf 123708011454623) (lf 6862972500923845558288) (lf 123708011454623) (lf 123708011454623)) (node (lf 125358017413317) (lf 7896125297933001785398) (lf 125358017413317) (lf 125358017413317)) (lf 9445746397716005191888)) (node (node (lf 112710479126669) (lf 3326223) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449600047) (lf 927837185984806936) (lf 7449600047) (lf 7449600047)) (node (lf 8707800064226900869260) (lf 9371954905720602493000) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15906726091)) (node (node (lf 114910844559501) (lf 3359063) (lf 114910844559501) (lf 114910844559501)) (node (lf 4362543129) (lf 9297942726354516951070) (lf 4362543129) (lf 4362543129)) (lf 5973385285) (lf 66528306045013)) (node (node (lf 4093878285) (lf 927820693310562320) (lf 4093878285) (lf 4093878285)) (node (lf 96111964126363120197550110) (lf 810743596075876398) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1827019) (lf 141303956283577))) (node (node (node (lf 11074117765) (lf 8658067553) (lf 11074117765) (lf 11074117765)) (node (lf 12282355879) (lf 7379535378184181071888) (lf 12282355879) (lf 12282355879)) (node (lf 126458200178822) (lf 9298167919530025418806) (lf 126458200178822) (lf 126458200178822)) (lf 13060808272824844976194)) (node (node (lf 43432789794827) (lf 3244321) (lf 43432789794827) (lf 43432789794827)) (node (lf 4362477585) (lf 927853678659469336) (lf 4362477585) (lf 4362477585)) (node (lf 13893197967) (lf 9371909873022863589454) (lf 13893197967) (lf 13893197967)) (lf 1135037413930598572)) (node (node (lf 3557007365) (lf 3309923) (lf 3557007365) (lf 3557007365)) (node (lf 137451705696443) (lf 8265042151815214858270) (lf 137451705696443) (lf 137451705696443)) (lf 135804250415255) (lf 1135043461982863540)) (node (node (lf 34636831121431) (lf 837764099630121004) (lf 34636831121431) (lf 34636831121431)) (node (lf 140200551866543) (lf 7527136368864564609070) (lf 140200551866543) (lf 140200551866543)) (lf 15101304989) (lf 17114816755))) (node (node (node (lf 9731907717) (lf 141304224555201) (lf 9731907717) (lf 9731907717)) (node (lf 1515697) (lf 9371846788543219826704) (lf 1515697) (lf 1515697)) (node (lf 8560262142083443753096) (lf 9371846814931498893376) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7852564549)) (node (node (lf 113810124972175) (lf 3309875) (lf 113810124972175) (lf 113810124972175)) (node (lf 168232929935414) (lf 1117015860944044056) (lf 168232929935414) (lf 168232929935414)) (node (lf 5436465169) (lf 1310752) (lf 5436465169) (lf 5436465169)) (lf 140203773452463)) (node (node (lf 10256777044239291973655) (lf 3482023) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 106115557187765) (lf 7600842279266732589100) (lf 106115557187765) (lf 106115557187765)) (lf 66526426882073) (lf 113039213249465437307715638)) (node (node (lf 105014031999119) (lf 1117005968225271886) (lf 105014031999119) (lf 105014031999119)) (node (lf 70922862567457) (lf 1135002771931168814) (lf 70922862567457) (lf 70922862567457)) (lf 17114587351) (lf 139105067180221))) (node (node (node (lf 24740957921293) (lf 3293443) (lf 24740957921293) (lf 24740957921293)) (node (lf 7315234829) (lf 774704900767711256) (lf 7315234829) (lf 7315234829)) (node (lf 114912724082829) (lf 9298167925027583557696) (lf 114912724082829) (lf 114912724082829)) (lf 1958119)) (node (node (lf 44531361898509) (lf 3522881) (lf 44531361898509) (lf 44531361898509)) (node (lf 7986405399) (lf 7084387479601361141788) (lf 7986405399) (lf 7986405399)) (lf 123709085556937) (lf 13577380159482921353264)) (node (node (lf 31338296188951) (lf 3449251) (lf 31338296188951) (lf 31338296188951)) (node (lf 9298023808193998979228) (lf 7896071249239915102252) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 136903762043081) (lf 70926621139061)) (node (node (lf 35736342749201) (lf 6420169578360718196752) (lf 35736342749201) (lf 35736342749201)) (node (lf 9445602264933595545760) (lf 9150503893848021368884) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 106390194929469984315408416) (lf 115457138711704186634747966)))) (node (node (node (node (lf 1335431) (lf 9408965512754617893054) (lf 1335431) (lf 1335431)) (node (lf 123708011454609) (lf 783705505637187600) (lf 123708011454609) (lf 123708011454609)) (node (lf 125358017388676) (lf 927841584434233398) (lf 125358017388676) (lf 125358017388676)) (lf 9445746397715736690848)) (node (node (lf 112711552966797) (lf 3227925) (lf 112711552966797) (lf 112711552966797)) (node (lf 131404458762415) (lf 837768490630152216) (lf 131404458762415) (lf 131404458762415)) (node (lf 61028331806735) (lf 9298086866831360507980) (lf 61028331806735) (lf 61028331806735)) (lf 8389501035)) (node (node (lf 7674638247921714299016) (lf 3277145) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16711622839) (lf 819741999237611550) (lf 16711622839) (lf 16711622839)) (lf 1761367) (lf 112434676557187077582389300)) (node (node (lf 103914654638221) (lf 100066497314840) (lf 103914654638221) (lf 103914654638221)) (node (lf 96114251527134608588390430) (lf 9297978763947629002798) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1728667) (lf 9445854497302812360920))) (node (node (node (lf 1543626759) (lf 8658034753) (lf 1543626759) (lf 1543626759)) (node (lf 466993) (lf 7379562399781945344016) (lf 466993) (lf 466993)) (node (lf 12101460473106039078920) (lf 9372080996614564446262) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1876131)) (node (node (lf 81605370651179753903570950) (lf 3424553) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12953460911) (lf 113255335444504) (lf 12953460911) (lf 12953460911)) (node (lf 131406606491791) (lf 9372081009808703979598) (lf 131406606491791) (lf 131406606491791)) (lf 1135037413527748780)) (node (node (lf 1243039678521868292) (lf 3260781) (lf 1243039678521868292) (lf 1243039678521868292)) (node (lf 1548349) (lf 9150503881753393463326) (lf 1548349) (lf 1548349)) (lf 14967038103) (lf 2023543)) (node (node (lf 86441664369572614550765582) (lf 837765199141748782) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 140200551833759) (lf 9150449847353957941294) (lf 140200551833759) (lf 140200551833759)) (lf 1135030266232406172) (lf 9372081034555501134010))) (node (node (node (lf 1138699) (lf 9482770506747171569856) (lf 1138699) (lf 1138699)) (node (lf 1908921) (lf 9150503874056812068880) (lf 1908921) (lf 1908921)) (node (lf 13758980235) (lf 9371864829330008408128) (lf 13758980235) (lf 13758980235)) (lf 15906676933)) (node (node (lf 113811198697611) (lf 3244349) (lf 113811198697611) (lf 113811198697611)) (node (lf 7852236853) (lf 9371657643955939688476) (lf 7852236853) (lf 7852236853)) (node (lf 6510223437) (lf 1704016) (lf 6510223437) (lf 6510223437)) (lf 1076488969238724782)) (node (node (lf 118208171532435) (lf 3277173) (lf 118208171532435) (lf 118208171532435)) (node (lf 139100906021037) (lf 6715425585324827770924) (lf 139100906021037) (lf 139100906021037)) (lf 48933972287513) (lf 140204444672183)) (node (node (lf 7010483411371519295630) (lf 702640708586242064) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 96718788228421268019740704) (lf 9150593962542034059310) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 17114587295) (lf 139104664527069))) (node (node (node (lf 80999653353768227677749252) (lf 3424519) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304812916909) (lf 927827290380009496) (lf 130304812916909) (lf 130304812916909)) (node (lf 121510062301381) (lf 9372081002112122585152) (lf 121510062301381) (lf 121510062301381)) (lf 991337)) (node (node (lf 82209907429036952849055752) (lf 3227973) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 135802102669463) (lf 9371873816738053865500) (lf 135802102669463) (lf 135802102669463)) (lf 1008921229322191048) (lf 7986913395)) (node (node (lf 10537361555) (lf 3391869) (lf 10537361555) (lf 10537361555)) (node (lf 35738356244511) (lf 9371810775139363586092) (lf 35738356244511) (lf 35738356244511)) (lf 136354006221000) (lf 70926621122617)) (node (node (lf 53328528777233) (lf 7600761199080276983824) (lf 53328528777233) (lf 53328528777233)) (node (lf 565315) (lf 9150593965840568942644) (lf 565315) (lf 565315)) (lf 141302345490641) (lf 141304358985967))))) (node (node (node (node (node (lf 548869) (lf 141304358756543) (lf 548869) (lf 548869)) (node (lf 87046200935750735069642768) (lf 9150296708473952649232) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 97926681079912863791333380) (lf 9371783759039157452854) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 123709890961569)) (node (node (lf 81000834017453136398098436) (lf 3293453) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130304812884109) (lf 864777994168942616) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323533) (lf 9371864833728054919240) (lf 130306155323533) (lf 130306155323533)) (lf 16712016073)) (node (node (lf 97317584773263) (lf 3359055) (lf 97317584773263) (lf 97317584773263)) (node (lf 855785096552431766) (lf 7527046288075924013086) (lf 855785096552431766) (lf 855785096552431766)) (lf 1008921229187940496) (lf 16443662547)) (node (node (lf 12550627475) (lf 3506559) (lf 12550627475) (lf 12550627475)) (node (lf 69823350956063) (lf 8265069181109560524844) (lf 69823350956063) (lf 69823350956063)) (lf 104576584825608356753915930) (lf 136905775554793))) (node (node (node (lf 1089541) (lf 8658083961) (lf 1089541) (lf 1089541)) (node (lf 1008911880453079184) (lf 7600869285471334072336) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14430052487) (lf 1008906378532257846) (lf 14430052487) (lf 14430052487)) (lf 827459)) (node (node (lf 7527046286980775231620) (lf 3211543) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131404458745999) (lf 1008906378532012056) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966989007) (lf 9372062994310682837068) (lf 14966989007) (lf 14966989007)) (lf 7315497005)) (node (node (lf 14161207443) (lf 3440993) (lf 14161207443) (lf 14161207443)) (node (lf 4228358203) (lf 7527136360068471586846) (lf 4228358203) (lf 4228358203)) (lf 14564384979) (lf 139104933028083)) (node (node (lf 990879889489084556) (lf 123151745310744) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 140200686117047) (lf 837765193840148526) (lf 140200686117047) (lf 140200686117047)) (lf 1810525) (lf 9445854496202495295672))) (node (node (node (lf 1171591) (lf 141304359002337) (lf 1171591) (lf 1171591)) (node (lf 1450151) (lf 8265006115321614434320) (lf 1450151) (lf 1450151)) (node (lf 13490495625) (lf 9371810782835944980538) (lf 13490495625) (lf 13490495625)) (lf 1925283)) (node (node (lf 87420906365067) (lf 3309867) (lf 87420906365067) (lf 87420906365067)) (node (lf 864788446912544912) (lf 123151745450008) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436465229) (lf 9371954913417183887446) (lf 5436465229) (lf 5436465229)) (lf 8523735119)) (node (node (lf 30238650343447) (lf 3244399) (lf 30238650343447) (lf 30238650343447)) (node (lf 68723839311901) (lf 8265105202209998159902) (lf 68723839311901) (lf 68723839311901)) (lf 48934106603593) (lf 66528440148023)) (node (node (lf 105014166282391) (lf 837768497676632116) (lf 105014166282391) (lf 105014166282391)) (node (lf 9371810785588751483038) (lf 8265060175009817395246) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 8523604055) (lf 68727329366077))) (node (node (node (lf 10403029131) (lf 3187075) (lf 10403029131) (lf 10403029131)) (node (lf 1342130966965370924) (lf 1143993478645710864) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 44535388921869) (lf 9298086860234290741312) (lf 44535388921869) (lf 44535388921869)) (lf 9003074085041038983332)) (node (node (lf 7600770206283894702214) (lf 3277119) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103366442524836) (lf 6862972507520915324956) (lf 103366442524836) (lf 103366442524836)) (node (lf 101553310987325458780586000) (lf 2015350) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7449976913)) (node (node (lf 963857191810515078) (lf 3228023) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 139100905971869) (lf 8264979109117012951084) (lf 139100905971869) (lf 139100905971869)) (lf 103971162662587912732344344) (lf 9372063017957968363734)) (node (node (lf 8191210140077751713934) (lf 79170474541072) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691323553) (lf 9372080992216517935150) (lf 106115691323553) (lf 106115691323553)) (lf 53332287299617) (lf 9445872513900345000124)))) (node (node (node (node (lf 1161964988416442372) (lf 140204310388959) (lf 1161964988416442372) (lf 1161964988416442372)) (node (lf 123705863954589) (lf 7527046280379342618640) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907840344261) (lf 9150449851752004452406) (lf 125907840344261) (lf 125907840344261)) (lf 123709622460577)) (node (node (lf 112710479093899) (lf 3244303) (lf 112710479093899) (lf 112710479093899)) (node (lf 1433647) (lf 864785690750451736) (lf 1433647) (lf 1433647)) (node (lf 130306960629901) (lf 1135017065582329928) (lf 130306960629901) (lf 130306960629901)) (lf 909419)) (node (node (lf 114908697043081) (lf 3244369) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653869361651826838) (lf 7084333437505344225310) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 133055269986450) (lf 2007157)) (node (node (lf 2214830093) (lf 774708755769425936) (lf 2214830093) (lf 2214830093)) (node (lf 69823216705567) (lf 9298167914032467279916) (lf 69823216705567) (lf 69823216705567)) (lf 2056413) (lf 141303956299961))) (node (node (node (lf 565253) (lf 8658067577) (lf 565253) (lf 565253)) (node (lf 3020201989) (lf 8264961079325340647440) (lf 3020201989) (lf 3020201989)) (node (lf 117661570236550) (lf 9298122883533751631926) (lf 117661570236550) (lf 117661570236550)) (lf 942187)) (node (node (lf 25840603766799) (lf 3326231) (lf 25840603766799) (lf 25840603766799)) (node (lf 1071961176731410574) (lf 1008911876090232856) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 122609573945487) (lf 1144027563506171982) (lf 122609573945487) (lf 122609573945487)) (lf 139104127590605)) (node (node (lf 3556974597) (lf 3195235) (lf 3556974597) (lf 3556974597)) (node (lf 105016045559963) (lf 9150449838557864919070) (lf 105016045559963) (lf 105016045559963)) (lf 135804653084887) (lf 139104933028021)) (node (node (lf 990895282853224588) (lf 1008895937332641822) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 105015911309487) (lf 9297996778346138517550) (lf 105015911309487) (lf 105015911309487)) (lf 8389369941) (lf 16980599027))) (node (node (node (lf 4899151881) (lf 141304358772929) (lf 4899151881) (lf 4899151881)) (node (lf 1450149) (lf 7527172381168909221904) (lf 1450149) (lf 1450149)) (node (lf 15638143177) (lf 9150593969139103825978) (lf 15638143177) (lf 15638143177)) (lf 7047258181)) (node (node (lf 96216999387271) (lf 3195187) (lf 96216999387271) (lf 96216999387271)) (node (lf 1378164162030911540) (lf 1008923970718318616) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 44535523123217) (lf 1146892) (lf 44535523123217) (lf 44535523123217)) (lf 140203773485263)) (node (node (lf 47832447049751) (lf 3342703) (lf 47832447049751) (lf 47832447049751)) (node (lf 95509714830349899919687708) (lf 6862972516317008347180) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 53332287348761) (lf 113039213253971786519461942)) (node (node (lf 87421577519247) (lf 1008908582051905594) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738356260897) (lf 9150512897748741242926) (lf 35738356260897) (lf 35738356260897)) (lf 17114603743) (lf 141304224768189))) (node (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 9298167898639304491024) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 1144019866924777536) (lf 59928551661581) (lf 59928551661581)) (lf 16577798375)) (node (node (lf 7600842271574514024582) (lf 3408193) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1499191) (lf 9371729701549977747484) (lf 1499191) (lf 1499191)) (lf 123709085573321) (lf 8657936465)) (node (node (lf 7896026205551422750854) (lf 3342711) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9298023808194401697948) (lf 7527136367765052981292) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 103972048137830297449857048) (lf 9372063017957162926262)) (node (node (lf 35736342749213) (lf 1134986279256260624) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557105825) (lf 8264961099116549947444) (lf 106115557105825) (lf 106115557105825)) (lf 106389051217826615441096736) (lf 70927023792191)))) (node (node (node (node (lf 1335429) (lf 9445881521099734106334) (lf 1335429) (lf 1335429)) (node (lf 106113677893777) (lf 7084333429808762830864) (lf 106113677893777) (lf 106113677893777)) (node (lf 112163609419908) (lf 8265060179407863906358) (lf 112163609419908) (lf 112163609419908)) (lf 8302034753247350751392)) (node (node (lf 112711552868493) (lf 3457297) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468943) (lf 1008901980485435416) (lf 7449468943) (lf 7449468943)) (node (lf 8707854109071898132620) (lf 7896134317226884448332) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16846282987)) (node (node (lf 114909770817673) (lf 3178841) (lf 114909770817673) (lf 114909770817673)) (node (lf 8120639513) (lf 9371729702649489375262) (lf 8120639513) (lf 8120639513)) (lf 7852466261) (lf 66528305913909)) (node (node (lf 88521223397517) (lf 1008895936393117712) (lf 88521223397517) (lf 88521223397517)) (node (lf 96114251527134608856891438) (lf 819750795330633774) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 2056415) (lf 136905641107641))) (node (node (node (lf 13221601413) (lf 8658067521) (lf 13221601413) (lf 13221601413)) (node (lf 15503581351) (lf 7600896307069098344464) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 9371954895824997842998) (lf 1646665) (lf 1646665)) (lf 1892581)) (node (node (lf 25840603750407) (lf 3277089) (lf 25840603750407) (lf 25840603750407)) (node (lf 532529) (lf 112155823800344) (lf 532529) (lf 532529)) (node (lf 16040845519) (lf 9150593980134220103758) (lf 16040845519) (lf 16040845519)) (lf 1067481769849749676)) (node (node (lf 5704687645) (lf 3342691) (lf 5704687645) (lf 5704687645)) (node (lf 1126004373065261210) (lf 9298059819944828796958) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 16577650899) (lf 1117027414004498612)) (node (node (lf 34636831121423) (lf 864785697394393132) (lf 34636831121423) (lf 34636831121423)) (node (lf 140200551866527) (lf 7600923345159537033262) (lf 140200551866527) (lf 140200551866527)) (lf 16980353229) (lf 17114816747))) (node (node (node (lf 13490004101) (lf 141303956119745) (lf 13490004101) (lf 13490004101)) (node (lf 1450121) (lf 7600977371862391160848) (lf 1450121) (lf 1450121)) (node (lf 5302231115) (lf 7600977398250670227520) (lf 5302231115) (lf 5302231115)) (lf 15906709733)) (node (node (lf 113811198713999) (lf 3326259) (lf 113811198713999) (lf 113811198713999)) (node (lf 1482805) (lf 1144037459110920216) (lf 1482805) (lf 1482805)) (node (lf 53331750395977) (lf 1540156) (lf 53331750395977) (lf 53331750395977)) (lf 140203773255855)) (node (node (lf 10256777044238889312262) (lf 3178869) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 106115557187757) (lf 8264925065921484406828) (lf 106115557187757) (lf 106115557187757)) (lf 53332287332425) (lf 140204444672243)) (node (node (lf 122606218043535) (lf 1008923970718318659) (lf 122606218043535) (lf 122606218043535)) (node (lf 96718788228421268288241712) (lf 1144009971320127534) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 14967038111) (lf 141304224719085))) (node (node (node (lf 42333143965709) (lf 3318163) (lf 42333143965709) (lf 42333143965709)) (node (lf 59927477723149) (lf 810733698323546136) (lf 59927477723149) (lf 59927477723149)) (node (lf 130305886871749) (lf 9371954901322555981888) (lf 130305886871749) (lf 130305886871749)) (lf 16040911015)) (node (node (lf 44532435656719) (lf 3547567) (lf 44532435656719) (lf 44532435656719)) (node (lf 65425170161687) (lf 8265006121918684200988) (lf 65425170161687) (lf 65425170161687)) (lf 114912724066449) (lf 13577380159482652917808)) (node (node (lf 48930482233367) (lf 3506553) (lf 48930482233367) (lf 48930482233367)) (node (lf 1564735) (lf 8265006130714777223212) (lf 1564735) (lf 1564735)) (lf 136904298930377) (lf 66528440393817)) (node (node (lf 53328528793617) (lf 6862891436130552741904) (lf 53328528793617) (lf 53328528793617)) (node (lf 9445602264933595480224) (lf 927840484922605620) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 123710025179345) (lf 115457138711704186097745982)))) (node (node (node (node (lf 1204363) (lf 2105473) (lf 1204363) (lf 1204363)) (node (lf 864779649745649808) (lf 8264925050528321617936) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14430101705) (lf 7896134305132256542774) (lf 14430101705) (lf 14430101705)) (lf 9445746396616225063072)) (node (node (lf 6346382602072256233604) (lf 3277077) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403519221903) (lf 98961684070424) (lf 131403519221903) (lf 131403519221903)) (node (lf 12322920488879407095882) (lf 1008918473160163404) (lf 12322920488879407095882) (lf 12322920488879407095882)) (lf 8389501029)) (node (node (lf 7674638256168252850316) (lf 3293529) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12953526453) (lf 7896026205547059920926) (lf 12953526453) (lf 12953526453)) (lf 52232775720983) (lf 112434676557187077582258228)) (node (node (lf 121506840682637) (lf 102265520603160) (lf 121506840682637) (lf 121506840682637)) (node (lf 96114251522628260181950494) (lf 7084387489496965791790) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 2056395) (lf 9445854497302812360888))) (node (node (node (lf 9666265043505212620807) (lf 70926620958785) (lf 9666265043505212620807) (lf 9666265043505212620807)) (node (lf 860209) (lf 7527136352371890192400) (lf 860209) (lf 860209)) (node (lf 12101532535098593320968) (lf 7379562422871689527354) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 1925351)) (node (node (lf 81605370723237347941498886) (lf 3162411) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879702673) (lf 963883575726948376) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092566125297806) (lf 1008923970718318676) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1957999)) (node (node (lf 1243039680132513816) (lf 3309933) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 35738222026805) (lf 927828390294700062) (lf 35738222026805) (lf 35738222026805)) (lf 16577650839) (lf 66528440377431)) (node (node (lf 88521357615255) (lf 864786796906020910) (lf 88521357615255) (lf 88521357615255)) (node (lf 140200551768223) (lf 9298023799943902789678) (lf 140200551768223) (lf 140200551768223)) (lf 6510338135) (lf 2072701))) (node (node (node (lf 1006739467) (lf 1157564759124213952) (lf 1006739467) (lf 1006739467)) (node (lf 1908873) (lf 9371864802941729341456) (lf 1908873) (lf 1908873)) (node (lf 15772278987) (lf 927847081992372288) (lf 15772278987) (lf 15772278987)) (lf 15906676901)) (node (node (lf 96217938911367) (lf 3277117) (lf 96217938911367) (lf 96217938911367)) (node (lf 958517) (lf 6420241642551826022428) (lf 958517) (lf 958517)) (node (lf 5436448785) (lf 1769560) (lf 5436448785) (lf 5436448785)) (lf 1144045712696787118)) (node (node (lf 118209782145171) (lf 3309941) (lf 118209782145171) (lf 118209782145171)) (node (lf 139100906021021) (lf 7084360466799689891884) (lf 139100906021021) (lf 139100906021021)) (lf 66526426865689) (lf 136905775308983)) (node (node (lf 8191075032088930599054) (lf 711647907975200784) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691421873) (lf 9298167915131978907694) (lf 106115691421873) (lf 106115691421873)) (lf 9371954918370892693662) (lf 139104664527037))) (node (node (node (lf 81000833945388945089052676) (lf 3178765) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 963856087935844376) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 918844280784126024) (lf 130306155323589) (lf 130306155323589)) (lf 860233)) (node (node (lf 88520417992845) (lf 3260741) (lf 88520417992845) (lf 88520417992845)) (node (lf 105015642742935) (lf 8265105201110486532124) (lf 105015642742935) (lf 105015642742935)) (lf 8265082710607389065360) (lf 958579)) (node (node (lf 12550643867) (lf 3416479) (lf 12550643867) (lf 12550643867)) (node (lf 69823350956091) (lf 8265042159511796252716) (lf 69823350956091) (lf 69823350956091)) (lf 1117015867454570696) (lf 113643491687329514818043960)) (node (node (lf 35736342700049) (lf 8264843985735028801552) (lf 35736342700049) (lf 35736342700049)) (node (lf 1613893) (lf 9372062981116543303732) (lf 1613893) (lf 1613893)) (lf 123710025113761) (lf 141304358985919))))) (node (node (node (node (node (lf 90119) (lf 140204578889967) (lf 90119) (lf 90119)) (node (lf 87046201075363972785569808) (lf 6420241635954756255760) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 97926681115941660810297348) (lf 864791189650931766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 123709890896033)) (node (node (lf 86321394720907) (lf 3326221) (lf 86321394720907) (lf 86321394720907)) (node (lf 846773498580074636) (lf 86867055984664) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 130306960629957) (lf 927851480038883400) (lf 130306960629957) (lf 130306960629957)) (lf 1925227)) (node (node (lf 114909770817679) (lf 3490127) (lf 114909770817679) (lf 114909770817679)) (node (lf 1107989974287311014) (lf 9150359766565317345310) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 5839167571) (lf 16846348531)) (node (node (lf 6862900449933387776138) (lf 3539327) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576148527) (lf 9298086849239174463532) (lf 34638576148527) (lf 34638576148527)) (lf 1827037) (lf 136905775554777))) (node (node (node (lf 73733) (lf 8658083937) (lf 73733) (lf 73733)) (node (lf 1008911880453062800) (lf 9371756716550672252944) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15503909071) (lf 1116992771199762486) (lf 15503909071) (lf 15503909071)) (lf 876647)) (node (node (lf 7527046286980976582788) (lf 3227927) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 855780697969049742) (lf 102260219002904) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16040730831) (lf 963883575726997582) (lf 16040730831) (lf 16040730831)) (lf 110016824868412175078228012)) (node (node (lf 115459056910483) (lf 3473761) (lf 115459056910483) (lf 115459056910483)) (node (lf 4228358203) (lf 7600923336363444011038) (lf 4228358203) (lf 4228358203)) (lf 135804250415315) (lf 136905641320629)) (node (node (lf 990895282853224602) (lf 136347495456792) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 106115691307167) (lf 7896044228741662457902) (lf 106115691307167) (lf 106115691307167)) (lf 6510321749) (lf 8523849851))) (node (node (node (lf 1237127) (lf 141304359002305) (lf 1237127) (lf 1237127)) (node (lf 1515687) (lf 9150449830861283524624) (lf 1515687) (lf 1515687)) (node (lf 14564335817) (lf 8265042167208377647162) (lf 14564335817) (lf 14564335817)) (lf 1990819)) (node (node (lf 96216999387275) (lf 3326251) (lf 96216999387275) (lf 96216999387275)) (node (lf 3959873589) (lf 136347495596056) (lf 3959873589) (lf 3959873589)) (node (lf 44535523155985) (lf 9372081014206750490710) (lf 44535523155985) (lf 44535523155985)) (lf 8523735087)) (node (node (lf 47830836387863) (lf 3260783) (lf 47830836387863) (lf 47830836387863)) (node (lf 68723570745373) (lf 9371909846634584522782) (lf 68723570745373) (lf 68723570745373)) (lf 66526426882133) (lf 69826975031351)) (node (node (lf 122606352326807) (lf 100066497560630) (lf 122606352326807) (lf 122606352326807)) (node (lf 9371810785588483047582) (lf 9150503890549486485550) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 8523604047) (lf 114852675792889672658419804))) (node (node (node (lf 13624254603) (lf 3195139) (lf 13624254603) (lf 13624254603)) (node (lf 1342130966160048138) (lf 8265105194513416765456) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 59928820162629) (lf 9371873836529263165504) (lf 59928820162629) (lf 59928820162629)) (lf 1892455)) (node (node (lf 7600842263877932630150) (lf 3326271) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134153036562613) (lf 7084333436405832597532) (lf 134153036562613) (lf 134153036562613)) (node (lf 114912858317001) (lf 2097280) (lf 114912858317001) (lf 114912858317001)) (lf 8657952873)) (node (node (lf 963870386419851410) (lf 3252619) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 139100905906333) (lf 9150422824656682041388) (lf 139100905906333) (lf 139100905906333)) (lf 103972048137830297584173080) (lf 9372063017957968363702)) (node (node (lf 1318945) (lf 963849490866044944) (lf 1318945) (lf 1318945)) (node (lf 141300197744817) (lf 7600878312461798129716) (lf 141300197744817) (lf 141300197744817)) (lf 70925010280481) (lf 9445872513899808129212)))) (node (node (node (node (lf 1106053) (lf 140204310388927) (lf 1106053) (lf 1106053)) (node (lf 106113677910161) (lf 8264916043329066860560) (lf 106113677910161) (lf 106113677910161)) (node (lf 112713432342661) (lf 9371810780636921724982) (lf 112713432342661) (lf 112713432342661)) (lf 141302345441441)) (node (node (lf 112709673787525) (lf 3260687) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449468967) (lf 918828887084204056) (lf 7449468967) (lf 7449468967)) (node (lf 8707854109071898132676) (lf 9150593976835685220424) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040960235)) (node (node (lf 97317584773261) (lf 3260753) (lf 97317584773261) (lf 97317584773261)) (node (lf 1107989974220062870) (lf 8264925058224903012382) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 5973385299) (lf 68727597867093)) (node (node (lf 4093911069) (lf 783715955024183312) (lf 4093911069) (lf 4093911069)) (node (lf 69823216672799) (lf 9371954890327439704108) (lf 69823216672799) (lf 69823216672799)) (lf 1810587) (lf 136905775325369))) (node (node (node (lf 9463472261) (lf 70926889590881) (lf 9463472261) (lf 9463472261)) (node (lf 12148121765) (lf 9371765723749927010320) (lf 12148121765) (lf 12148121765)) (node (lf 126457663258758) (lf 9371909859828724056118) (lf 126457663258758) (lf 126457663258758)) (lf 876611)) (node (node (lf 43432789811215) (lf 3440927) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781505959783715618958) (lf 1144019866924613656) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405666967695) (lf 8265105228598277226574) (lf 131405666967695) (lf 131405666967695)) (lf 139104127393965)) (node (node (lf 5704458245) (lf 3228003) (lf 5704458245) (lf 5704458245)) (node (lf 138001528627387) (lf 9371810767442782191646) (lf 138001528627387) (lf 138001528627387)) (lf 16577667287) (lf 1135043461982863588)) (node (node (lf 1302559) (lf 810742501865848876) (lf 1302559) (lf 1302559)) (node (lf 105015911309471) (lf 9371783754641110941742) (lf 105015911309471) (lf 105015911309471)) (lf 15101305037) (lf 16980599019))) (node (node (node (lf 9731907719) (lf 141304224751841) (lf 9731907719) (lf 9731907719)) (node (lf 1351817) (lf 7600959357463881646096) (lf 1351817) (lf 1351817)) (node (lf 14564270217) (lf 7527172407557188288576) (lf 14564270217) (lf 14564270217)) (lf 7852630117)) (node (node (lf 113809185431687) (lf 3227955) (lf 113809185431687) (lf 113809185431687)) (node (lf 168232929902644) (lf 1135024762163740696) (lf 168232929902644) (lf 168232929902644)) (node (lf 6510223439) (lf 1163278) (lf 6510223439) (lf 6510223439)) (lf 140203773485231)) (node (node (lf 10256632915856673923078) (lf 3375473) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 95509714830349899919622172) (lf 7084333445201925619756) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 66526426882121) (lf 113038991888536552793096246)) (node (node (lf 105014032031895) (lf 1008911880586788928) (lf 105014032031895) (lf 105014032031895)) (node (lf 70922862583869) (lf 1008901980485746734) (lf 70922862583869) (lf 70922862583869)) (lf 15101321375) (lf 139105067245805))) (node (node (node (lf 42333143932939) (lf 3260675) (lf 42333143932939) (lf 42333143932939)) (node (lf 4094009357) (lf 9371954874934276915216) (lf 4094009357) (lf 4094009357)) (node (lf 114912724082885) (lf 9371909865326282195008) (lf 114912724082885) (lf 114912724082885)) (lf 1908967)) (node (node (lf 1187857) (lf 3440961) (lf 1187857) (lf 1187857)) (node (lf 4228309015) (lf 7527082315773431414812) (lf 4228309015) (lf 4228309015)) (lf 114912858284177) (lf 13577380159482921549904)) (node (node (lf 2214797335) (lf 3375481) (lf 2214797335) (lf 2214797335)) (node (lf 9298023808194401632412) (lf 7600923344060025405484) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 123709622509769) (lf 9372058511608756486326)) (node (node (lf 18144022437905) (lf 1143993478645219344) (lf 18144022437905) (lf 18144022437905)) (node (lf 141300197728417) (lf 837768492375031860) (lf 141300197728417) (lf 141300197728417)) (lf 106390194929471084095471648) (lf 70927023726655)))) (node (node (node (node (lf 1138823) (lf 9445881521099733975230) (lf 1138823) (lf 1138823)) (node (lf 123705863938193) (lf 7527055287578597376016) (lf 123705863938193) (lf 123705863938193)) (node (lf 1026932878649892996) (lf 9150503894947532996662) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 9445746397716005191840)) (node (node (lf 95118293049477) (lf 3178773) (lf 95118293049477) (lf 95118293049477)) (node (lf 61027123585039) (lf 1135002771930857496) (lf 61027123585039) (lf 61027123585039)) (node (lf 8707854107422429315212) (lf 8265069198701746569292) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040943819)) (node (node (lf 114910844690577) (lf 3211609) (lf 114910844690577) (lf 114910844690577)) (node (lf 12416639157) (lf 7084369466302363254814) (lf 12416639157) (lf 12416639157)) (lf 7852433477) (lf 68727329169461)) (node (node (lf 103914654638235) (lf 94568939094040) (lf 103914654638235) (lf 103914654638235)) (node (lf 96114251527134608856891422) (lf 7896026214343152943150) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 1826971) (lf 141303956185305))) (node (node (node (lf 13221798021) (lf 70926889394241) (lf 13221798021) (lf 13221798021)) (node (lf 12282290311) (lf 837748701165731856) (lf 12282290311) (lf 12282290311)) (node (lf 48933703852101) (lf 9298276005921082507318) (lf 48933703852101) (lf 48933703852101)) (lf 1925349)) (node (node (lf 43433863667727) (lf 3293473) (lf 43433863667727) (lf 43433863667727)) (node (lf 401425) (lf 1008918473160097816) (lf 401425) (lf 401425)) (node (lf 14966972559) (lf 9371954909019137376334) (lf 14966972559) (lf 14966972559)) (lf 1135037413930401964)) (node (node (lf 5704687621) (lf 3178861) (lf 5704687621) (lf 5704687621)) (node (lf 137451571470490) (lf 9371846796239801221150) (lf 137451571470490) (lf 137451571470490)) (lf 14430134423) (lf 1135041812513980596)) (node (node (lf 34636696838159) (lf 864785690951942188) (lf 34636696838159) (lf 34636696838159)) (node (lf 105015642808479) (lf 864786791604420654) (lf 105015642808479) (lf 105015642808479)) (lf 14832738461) (lf 17114816699))) (node (node (node (lf 13490069641) (lf 1157564759124410592) (lf 13490069641) (lf 13490069641)) (node (lf 1908913) (lf 918813494458548240) (lf 1908913) (lf 1908913)) (node (lf 13893214411) (lf 8265060184905422045248) (lf 13893214411) (lf 13893214411)) (lf 15638241477)) (node (node (lf 96217938911371) (lf 3178813) (lf 96217938911371) (lf 96217938911371)) (node (lf 466997) (lf 6420178592157042720796) (lf 466997) (lf 466997)) (node (lf 5436448841) (lf 1556542) (lf 5436448841) (lf 5436448841)) (lf 1144045712696983758)) (node (node (lf 10256777044239291965446) (lf 3195253) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115557187741) (lf 9297942734051098345516) (lf 106115557187741) (lf 106115557187741)) (lf 53332287332377) (lf 136905775538391)) (node (node (lf 122608365592727) (lf 1117015863829921888) (lf 122608365592727) (lf 122608365592727)) (node (lf 96718788228421268288241696) (lf 8265105211006091182126) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 17114587343) (lf 141304224719037))) (node (node (node (lf 42334217707533) (lf 3326211) (lf 42334217707533) (lf 42334217707533)) (node (lf 90673421238059478307602444) (lf 864776894657298456) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 112713566560397) (lf 9298276011418640646208) (lf 112713566560397) (lf 112713566560397)) (lf 2023655)) (node (node (lf 44531361882121) (lf 3178821) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015777091735) (lf 9150449837458353291292) (lf 105015777091735) (lf 105015777091735)) (lf 123709085556881) (lf 13577380158383141290032)) (node (node (lf 5972959257) (lf 3187075) (lf 5972959257) (lf 5972959257)) (node (lf 35738356244535) (lf 9150449846254446313516) (lf 35738356244535) (lf 35738356244535)) (lf 123159866687688) (lf 70926621139033)) (node (node (lf 18143888220177) (lf 7379400270195359711248) (lf 18143888220177) (lf 18143888220177)) (node (lf 9445602264933327044768) (lf 7896134304032744914996) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 141302345490649) (lf 115457138711701987074490430)))) (node (node (node (node (lf 1335435) (lf 8658083965) (lf 1335435) (lf 1335435)) (node (lf 1008894837821505680) (lf 9150368766067990708240) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15503843529) (lf 8265069186607118663734) (lf 15503843529) (lf 15503843529)) (lf 843877)) (node (node (lf 7526974222789667537028) (lf 3293461) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015105872015) (lf 918834384642424856) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465358) (lf 1117004865827668044) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7315693613)) (node (node (lf 7674638256168252850312) (lf 3342681) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622837) (lf 8264961087021922041886) (lf 16711622837) (lf 16711622837)) (lf 65426915254295) (lf 112434528969722038816768052)) (node (node (lf 121508719763613) (lf 10939432984) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115691405471) (lf 7379535394676855488558) (lf 106115691405471) (lf 106115691405471)) (lf 1663131) (lf 9445854497302812229816))) (node (node (node (lf 1122439) (lf 8657838145) (lf 1122439) (lf 1122439)) (node (lf 860217) (lf 7600923328666862616592) (lf 860217) (lf 860217)) (node (lf 14027399365) (lf 7527136375461634375738) (lf 14027399365) (lf 14027399365)) (lf 1990887)) (node (node (lf 81605370723245044590043146) (lf 3195179) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 12953460909) (lf 1008919572671741976) (lf 12953460909) (lf 12953460909)) (node (lf 1712209) (lf 1144031961552699476) (lf 1712209) (lf 1712209)) (lf 8523735147)) (node (node (lf 1243039680132481028) (lf 3342701) (lf 1243039680132481028) (lf 1243039680132481028)) (node (lf 35738222026797) (lf 8265069173412979130398) (lf 35738222026797) (lf 35738222026797)) (lf 9076798002144061571222) (lf 69827109511255)) (node (node (lf 88521357615247) (lf 864786790463569966) (lf 88521357615247) (lf 88521357615247)) (node (lf 7084410014100092207262) (lf 9371810776238875213870) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 6510338127) (lf 70926889558125))) (node (node (node (lf 106507) (lf 1157564758855778496) (lf 106507) (lf 106507)) (node (lf 8560118009300832780424) (lf 7896134284241535614992) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 13893197963) (lf 7896134310629814681664) (lf 13893197963) (lf 13893197963)) (lf 16443547845)) (node (node (lf 113810124955783) (lf 3162431) (lf 113810124955783) (lf 113810124955783)) (node (lf 7852236853) (lf 7084324429206577840156) (lf 7852236853) (lf 7852236853)) (node (lf 6510223433) (lf 1933420) (lf 6510223433) (lf 6510223433)) (lf 1144045712428351662)) (node (node (lf 118208171532423) (lf 3342709) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115557138605) (lf 7527082324569524437036) (lf 106115557138605) (lf 106115557138605)) (lf 66526963769369) (lf 140204310421719)) (node (node (lf 8191210140627843104918) (lf 819734300642705424) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691421857) (lf 9371954891426951331886) (lf 106115691421857) (lf 106115691421857)) (lf 1843297) (lf 139104664395965))) (node (node (node (lf 81000834017446539126980612) (lf 3195149) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 1008892084880637976) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 8265060189303468556360) (lf 114912724033677) (lf 114912724033677)) (lf 8121032777)) (node (node (lf 97316511015053) (lf 3293509) (lf 97316511015053) (lf 97316511015053)) (node (lf 135802505322663) (lf 9371909845535072895004) (lf 135802505322663) (lf 135802505322663)) (lf 941365585509941392) (lf 974963)) (node (node (lf 10671579283) (lf 3506557) (lf 10671579283) (lf 10671579283)) (node (lf 35738356211743) (lf 7600977387255553949740) (lf 35738356211743) (lf 35738356211743)) (lf 136354476007624) (lf 113643749955258445145505848)) (node (node (lf 53328528744465) (lf 6420178585559972954128) (lf 53328528744465) (lf 53328528744465)) (node (lf 46734412161093) (lf 7896044233139708969014) (lf 46734412161093) (lf 46734412161093)) (lf 141302345490593) (lf 141304358953199))))))
set_option maxRecDepth 524288 in
private def p529234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3372716c13b02aa38ae6da88969c5300ec0b78e27836205426dccdb919c90dce1b98cd49b5b1a2c6d64e2585de053a711c2fd05ee097a710c6fd05ba1c846c982d09c3f25dc43147678ece33923b2c76519c91dae3b58ce49c3b129c2294e1b8d16099270cc6691a1d385e0bb856490db1bfc31943b18762335a0b4c16919a10dc61b88cd4901333944048cd690cb00ec00646bb925624bc432886d11ee230407584068d6f1a0c35a465b806a196c20b4413806a196c20d428599aa0a1466641ad8826336208ec11d04aa04620d1c1ad0b1e068a1ebc6bb0c6e1ada11dc013003a027206ec3d704760f6206bc0dd01ae008a020c04100c6008a3b6c63d0c861d923b4c7690c7e1db256dc4a9085d2b6628d851f086619de33b8ce495af115c2eb85a2872316342c388190ce2205a1c1c39107062bb41c08ada87070e0c1c28ad687232be4573839115b1026e01a809b0835384e2ba8e1282cf059c6684e15907620fc6514e1389da184a708c1af02ce33440a381451845059e0b3801902d502960528ccc9c1f0d2c706c8cb12ee235a705c0390cee14bc25484329b6f00ec6db4e098c42017c1344da18c46187c3b887911b421d2a294c5290e0a1432703c2bf07f10e7e1cf8cd69a5f34bc6674e058faa1e446b0cd610d611cbe3978737063e1e8a701c3291b15380643c88d49bff158c6fec8f91bf725e448b43e187c2335a401c80319c137e66ee88f681fb03f4667495992ce25626fbc8791125372e46882731b9537d66f1871e90e321c4447447788ee3332453c8a7040a21b44594df3800205d40d9814e8daf1b5c6704d939b26232a6f8c879118d37be2e68dae9bdb1d543b08c309bd722fc6f4c9791285379e2da872e9b33126467b4d398dfa0cac69c8dc71b3119ce3398ce08f3f1c1439b479b8f36096c3cf4dc5865e1f4c6e240e581ca333a6f2c7191bc723f44a4895a9bc3092411b84530861377e1678ddd90ca232a6edc8d50e3621e44af41c18382334a6ecc6730d1e1b626ebc97711ed37564b388ce9ba7223c4a488e49ba3000c345827104d124ee438893a9b9f371c1344dcd9b0e258a6e5c2691b9321c44614dc7919e259c4604dc58e0e1a443dd4dc19b82333a6e1c5e50409370602286770a7212dc2194d99852636626dfc32904d136f64a488d09b770db41b5818904da02026dcc7010f061d9a6dbc1b1029d03f603180fd008a12e40724db592ee228a6d9c045097210ca6d8c0fd199d36be2d786129b5b1f0c6d5c2710d4d36a62888653080135ae37d87750e91221637d8d6a81d7000c346826681d303a400b80ea90bb248c44247d98fb20fbc42e491d9b2e02ea43ac8751239198e33b852f0cc5369e42e8ce690bf217c6734d799af2335a487c949121d3696453896711c51e1e3c38cdc9b1f363c31a8d9c9b4725dc4444da18fda339a401c80319ad366e32d8cde888311042988430808f011c6cd4d9f88ee019c2304d9d8932126c66d8d9b887e10ba6b9c3291ae53666001868d04d5365e4468d9592ce229a456c87911591dbe3b78ce48cc7110421846578cae198c12f4d9392ee25526c8c8d3115605526b9c6fd1ae5363e24d8cdb08fe10fc20b4d8d800609b414282690d16337a434c869125a18ca6c5c6ff05a536264528d8792f223326c2c51b0a3e3374220842a915721d44554d8399ca19c4407876f0c861b826c0c87d1aff25dc45e4d7b9af623126a1c3291a8535f64698d7b817a224643a88909af320043748ce69aef0b646bac171027d35ce16d82d09ae30b0408d4d6f917e35b64bc888a9ad71dd43a74d698c42359e13682669acb011c6684d4d9a9a33426b1c5e30eee158a6b0c6430e5d357e4bc88be9abb0b741684d5b8c460dcc1b782d506460b426acc32f0fa60dba6abc0fd039208926aac6231aa70ca41684d5182de04f21f4c3e919a51e2e3c58ce49a9f1a3c3594d4d8082333a6a5c18d040d352643c88769a8f218c4bb89089a8b351465a883b18c1351641c883f18c5350e13782689a83350467043c7878e335a6a0c68f0db934fe3978ce28c1f183c6694d3d857a34f2527ca4f09c2138c6444d3d809e033408d4a4f94c2137c5274d3b90ba15d442c4d3985de0b4a69bc0f30179122e2458ccc9a6b1884136828504d2017c6664d33879e1f041a54d31801e114423e84169a5f10d424c851b008a10b2696c02b1a0611b4695c9010106221e43c88869a5319c425786da9a4f19643ea86b29a4b00ac0ba8513031a04ea691c43f19b20fec21a86770056340c66f8d2119c6194c6794d218e0219643244d1f82e200b4289813a9a3b00b428984069a37001c0ab4d198a36147c216844719b9345e16c81389a2b0b641674d13873a238c688c86d114e054a687c68d0c65343601a818d19991d363a686290ea1342e3de85150e321c7432782df1a13337c3ec8cd49a0f011425c8673085d3416333866919c212e4022842e9a0700ac1fd846d0ca21012680c44119b933fe311862d0d4d33f637d82dd05e20b3a67dc3fb0ca61444234840099f31a34149832704de0992080c1010a0133de34682930d9533d637e863299e710d421f844719b23374288840699e3011425480e699df010408381c301c933b6149832704c9021613a8193010302040018084818306d405fc0bf000e0302675c46308da1404674c1011999) (ReplayFast.packedGroup 6 0x339c67087ff19c9183e673860f19b90fbe6738cd307de33523c1cce719ca1e0c67147d599ce337c3ea8ce28f23339c66e879119c51e5e673879719b9200666b8ce7100233923c5cce70f1633721f4cce707d2335a1f0cce707c23352684cd0919cd182e6738cdd0c16336a1dfc3bf19ad03b60768cce8bff339c2ff8cd28a5b33942968cdc8a7314e4672480d99c22034672453b8a7633420ebccd703ae33420e3ccd3038e33420eaccd103aa333a409cce11026335a408ccd7102233920ecccd703b2333a402ccd7100a339a2feccd30bfa336a2fcccdd0bf2334a295c52b19b912ae67084ab19b517ee67385fb19b517de67385f719b917d666e85f519b5124e1fe806d097e1a6424947e7903a1a6419d87e6892f0ff40368699092d12461fe806d097e124210ac21519a5085e10b8cd281a3034466740cb8196333a066c0cd199d083e1078cd2823f079c25f80a9023d048603684bf03ce048208ec1e700da12fc054811c823302a425f806d03ce046208dc0a9097e01b408d44f189e2336a69ec06d097e34f2085ccd302163332081ccd30206333a08accdb022a334a277c4ef19b5025604a8ccc818b0314667408981123332088ccd319b604446664ce9999e33a466d410d999a043466d408b81163332064c0c9199d34ee6738d3b19b90f0e1e18cd687930f2466b41a980da0cec0f381a886730dd419c433186ea0cec19841ab80da0cec0d541a78676079c0d3470b8e761c34385433586ea0cec19a46d18da2338225dcce10976333a258c4b119c11b5636a8ce081c3038466744b5896a338225ec0a90d7a12fc25e40df81be333a069c0d3199d033e0678cce81b3036466740d581aa333a253cce1094e336a25ccce10972333a250c4a119b512a666d84a9199d12962528cda896f12dc66744ad99b612b466740e781ce333a1e2c3c519ad35066a08cde8db31b6467046dd8dba3382370c6e119c11b7e36f8ce081d303a466747698ed233923b1c76319c91d6e3ad8ce48ec31d8467242fb99ca0bec66843098e76050c1ba830887770eec66b43078e760dd4183430b8e76050c185430f82860dd439d830e85f3339417c8cd685ef335c17b8cd0875f0ebc66b42ff99ca0bfc66b43b7876e335a1d6c3ad19ad0ee61dc8cd682bb057466843a18742335a42cc85919cd342e6858ce69a0f33846838cce9aaf334c6678cd71aae33320e4ccd719a6072466744b38966333a152ccd719c20a9466744af99c2333c2578cda8087010c6674045808a333a186c3750e76050c186430582860dd418242e586760b92174c70d05d10b9e19d870d05cd0a1e036833b050d0f9e67383e719ad0f9666983e519ad0fb666a83ed19a50a76670829d199d04166698105199d0f7666a83dd19ad0a6e66b829b19c1043e669810f1999045e669811719b5042666d8109199d03fe66680ff199d044e666811319b50a6666b8299199d216e42d8ce68e631cc467147378e6e338a39cc73919c51cce3998ce29a9f33846a78cde86df0dbc66a436d86da33521b5c36b19a91ace3598cde8d731ae466f4d5b9ab63352355c6ab19bd1abe3578cde9ae302a425f806d1ae102460488ccc84f3335413c8ccc850333541408cde84f7337c13d8cd484fb337c13e8ccc84ff335413f8ccc850733341418cde850b0a1466f47298e52338a1b2c36519a90bae19d870d05d50d7e1af8cd48397335c0e58cd28383070466b43eb99a60fac66a43e399a60f8c66b4db199a636c466642098412334a0cdccd5199a066c669460799b6181c669461199ce334c3088cda8c1b334c66d860d19b9041e6698ccf020e336a677ccd319a2333c6778cda8af315e466e416382c633420b2c16519a105ae0b58cd08f431504386873b0f411996386869907fa1992229c54107fa12fc22945778aee3372281c50319b515fe2bf8cdc8af715ec66e4417882e336220ac41519b1106620c8cd88cdb19b4672467199c219c467246758cea3382380cce30e023392407cce519ae203c670453399a233942998cdc8a7b334429e8ce48603334466b830119c91e1e671878719c914be2978cdc8db71b6c67046b18d62337a1ebc3d719bd1ad635a8cde8a03140466d4101999e33340808cda99d7333c6758cda89ff13fc66d46a98d52337a274c4e919b513ae2758cda89cf139c66d44f789ee336a244ccd909123332243ccd9090e337a23dccd908f6336a23bc47719b111d666c847519bd11be66d846f19b111f666c8cdb08fa337a246cccd091a337a240ccdf0902336a238ccdb08e2337a356c6ad19bd13d627a8cda892b01b434c84bf0929023e0478ccc88f3337c23c8ccc88e733342398cda891f1a641fe84bf091d121666f8ccd090a336a245ccd90916337a206c40d19b111fe66c8cdb08fe3332279c4f319b50a2e34c806d06760a2a6cdcd9b19b100c60188cd8881f103c66c4d0d9a1a336232fcce30cbe3362698ccd919ba336c6988cde9a53333c6728cdb1a523382722c6691baf1fc467b48a39bae228a721c1b302de053a720c16f1b6d38fe14680e381c6333a71ec2dd1c7238bc0a04e3b9b261c8271cc6fd05ba0b3a71bc3fb08121354203452f8a5e3392450c13f10f321e44504e3582de2a0a0b6c16d19a1215e42b8ce69c6701841354e3199ba1b8c282860b19cd38863e28e209c5f377444b457d8afa)) (q (ReplayFast.packedGroup 6 0x1acc31e816f088120766b2853102d11db67188cda8a531db4672409b999a026c66c439199c633742948cd086eb20741ba83908d6f338c6b08cde88271adc66f433b99b2337c2098ccc83cf20740f3833b1c0d196e66c8ccd0cb6337a66bccd71c463342667ccdb19ba333c7058ce495b7339c6718cdf1c0a337206bc0d7199d01066688ccf008233322a0ccdb15b6333a11dc23b19990ff6670854107fa38726d0ccdd1b42338a6d9c81d1c2533566dd8cd49b5f338c6dc8ce69b3f33846ec8cde99a733846d98cce81fb338466680fd19a51cee6e08ce48e5f1cec40e8ce30a821cba6ceccd719be33546e28ce4897f20742a084bf1bdd363e2a0881d097e36ba6c6cde719c51e7e3cf8ce29b0b37b46724d83897e15041fe8de08883334466e844119b135e666c8d9f1999356666b8d8319c1349e6bc8ce49a4333646c78ccc8fb3339c66a8cdf0fb2334a422cd9d19b1198e66e8ce50cc6336232bc65719b1205e6c28cd88c3b33346c68cd4808f334466d804719b1186e2a081e7103a12fc30e420d841a334a108c21119a507166698cd7038a33420e9ccd119ae074c667415982b233420e1ccd319a2070c6674619903a12fc0f386188c27150440e84bf0c25185e40e81e70a82185a30ac1e70a82207425f861a83bf207439d8375102d050e0f3814306ea077a0f2c54103ce12fc30a40a982860dd405481e483bb079c0a180a903b9078e0f3814306ea02a40f1460999ce1824669460599ba1814669460399ba180c673460199ba180466d421d843a334a40dc84519cd1af635e83750e76206a40cc81d0d7a0dd440c4815903a1af439d8814876b0ed466b41cd99a2073466741cf99ae073c66841d199ae074466741bd99a606f466841bf99a606fc66747fd99ce1ff466b47f999ca1fe467347fb99ce1fec670480799c2201c672480b99c2202c66b47a599be335c6ac8cd480cb0194666406b80d6333a034c069199d019e0338ccc865b335c1968cd4865f335c1978cd48da71b4c67043bd877a335a1d9c3b319ad036e06d8cce818f031c667416182c23342293ccdd0a4e33923afc75f19c91d663ac8ce48ae315c466e456f8ade337229bc53719a1057e0af8cd08a7f1cec2a081430a7d14962928cdc8a6b14d467243c18782335a386c5410e1a20743d2479d903a1cec386879c8f47207439d85410f4521264248ce6909f213c673475d8eba33923cdc5410e1a1cec40e879a8eaf1d5c67247558eaa33922bac57519b915ce2b98cdc8e071c0c67147058e0a338a396c72d19c51c9e3938ce28f33339c3cc8cdc8f1f33743c78ce48f1b33943c68ce685c333541708ce28f27338c3c98ce68f1333943c48ce28f2b338c3ca8cdc85c7338c1718cd4806700cc6664037806e3362154c3750d7a0aa2153c37501520a9a157c6bd01520dd415742ab8d7a02a415542ad8d7a0dd405482ac832b334c0ca8ccc832f33540cb8cd2833f33540cf8cd2833b334c0ce8ccc834333540d08ccc833333540cc8ccc811b02346664087810e3332421c84319cd1f3666a87cd19cd1f9640e870d06761f923e8ccd50fa2338a3e5cce70f96338a3e7cce30f9e337a3edccdf0fb6338a392c72519c50d761ae8cd48faf335467387d719c51f7e67187df19a91f8666a87e119bd0d9e1b38cd48fbb335466f87dd19c51f4e66a87d319bd0d6e1ad8cd4814f029c66640a38146333204ec09d199902860508ccc8e6b338c6738d2719bd056e0ad8cd0824b04946684123824633421b4c36919a9078639a8ce283b7079c054837503c106960f3814301520dd40ed406d80da079c0d241a380da0cec0f381a285fb335c17e8cd0860733941818cd0854733841518cce8543335c1508ce08f0b338c3c28ce4805f00bc66644498892336a221c44319b113b62768cda89f313e466d444d889a337268cccdf19c6348467247098e123392383c70719c91cae3958ce28cc31984671465999c6196466f46558caa337a32ec65d19bd10462088cd8813f027c666441b88363362049c0931999120e66d84831999026604c8ccc812f025c666403599b200d46664063999e018c66648039006339a251cce10946336a298ccd10a623372222c44519b1113e2278cdc8897112c66d4cf399e6336a680cd0119b110fe66c843f19b5111e66e844719b50ac61ba80a90d7a0ac219bc33b066d0cce19d8375066534166828cce853f335c14f8cce824f050c093445199ba336c2288cd899e3333c6788cda8d33346466d428980da1a6414447e3903a1a6438687e28d9f1b3c67046cd8d9a338234bc69719c11a4e3498cde8d231a4466f46958d2a3382347cce10d1e337a69accd51a6a337a691ccdb1a4633921fcc81d0676079c1fc43a38746335a1b0c36119a90d561aa8cd487ef20740f3837507ed215642a8ce686a70d4c66a43ab8756335a1f8c81d06ea0cec1f8420b8416334a109c21319a50e961d28cd6909b2134673484b9096339a1acc35919a90fce40e81e706ea0cec1f943f5903a0dd419d81e707e90d8e1b18cd48433086466943df99aa334c1ef8cd68437086c669435786ae33521d3c3a719ad211e4238ce690a7214c673485190a2339a1d4c3a919ad08861108cd2844b089466942238446334a113c22719a5087e10f8cd28a0b141466d44fb89f6336a27ec4fd19b521864308ce68fff) (ReplayFast.packedGroup 6 0x340421d8de68a332a3406f869c89ab37645b684d516de2a3406f85191bc3134c5054dd989aa371654680df16de130c5ba84c70aa31a7450544d599b215445b6846b1b3604bc5b68b73151a037c0288b6b082e136426a801314162dd41088b03028e05922a8ccd9151a037c6e2843b951a2dcc5b58551087615ea6e2ccd916e62dc42a48d00825f2db46e284db09ba2dd4505812f0d39371666c8b730dde2a326e0cd9b083133666e08cd909c2282a6e0c41d16d533763818d3e99b3336406f8a8c99b310745b5869d16ea13545b6815f151926de5b58dc1151925d60e180e3003a059239eca0b0a3314645b7869d099e2dd234ec2170b4f2b7c6e28a8c89932dbc5b584c91bc22dd228cca8d020e13d4028842f0ce619e434e873c82bf057c2718a0a89271c0c2d141e985aa05020afc4eb09be2dc42ef845701be07a42c385970bb2175c1108b7b0126209c24a815e83d3177c24c80ef08ae26dc0f484bd19ba124c04985188927118c2488493005601742da868f00fe1acc440864b0b4d21ce5b58b7509ea282c0ff838b0bd9169e4b388fb080910ee5b8887316ea169c0988b5d02562b7c5b5804d12ea33643c885f30a2e24944b98903087533665ba85b7104e20cc5bd8b790e5a0d943d587e490e72dc40958adf0c1a085c2ba887314150e2e1c586f396e61bbe2a48b7087172dc42ab855b0aba1454095813116ea2dac5bb8adf16ba085c3968a0b19ce13cc269841d16dd08f6377823d0de507a606f8db112ea2dac5ba8b6f08ae034c66c8b710aae34020afc1ab0fb1037e6ec8a0b01be015c5b5815f16ea07c426a84c916062db45b780d30bb207a20afcdd91416037c02b8b6b02be0e2c2658b6f0b9607a66ec8a0b023a037c02b805300a226d4049845701162b7c25e802303d219cc581843102fe07740ad4dd983fe2dd40bb812f10e713845b540df81be21cc5ba81f11606034c666c4cf16dd21ce06f838b82be16bc0bb812f16d6132c5b785cb01a6035430c8b03169e33340f4838b15be2d8c049817d00d9057e5b68ce7098a135c2d88b6f16d6172c43940df80a2047408f82bd169e037c5ba8def0b9e057c5b68ce709ae16c45b5887383ca04ba0afc5cf023a26d42d7808f01160794011812f02fe2dac0ee84cb02b62dbc22b84bd0ce610c206fc1f909b62b7c0498b6c80a3037c5ba815f1bb22dac028887303fe07c40fc8a0b16062b7c06581190126384e26d8b6c90e735946ec8b6b10e62c0c0a3842516e521ce6ec8b6b02be037c5ba842116de13444394dd982be037c4bac4df16e921ce50582091bb1057e439815f0bdb111c5b545bd90ce00320afc0df16ea057c2df85bd12e9057e439815f01be2dd470985ed1c3b169c5b84e13809a21cc705c92512e6240c33e843c9c0f1e44702c51716e137b64a9895090e7037c5ba86df8aae2dc20afc0df16ea07c458186df02ea15340af8b728dbf037c5ba81f1160607e456f817903fe282c43985b700da024a36ec6df0c7a1b72439c0df16ea07fc505800f10e62dbc2778de699cf2db45bc86a107ad21ce06f8499088e13ea27bc92310e6003206fc00f01be339c27c84f71bcd339e6f680df009e339c08e811f057a2d3c6f785cf1bb216cc04981e516da04bc26b8b6a9bdf2c0c0da81e9016e2b7c5b785b30b9618646664ded81be37b45b98d4d0196051c58140df99ce282c0fb81ef15be2c0c2d985cf1bde03d40f280df025e2dbc2668b6a9bdf339c50581f715be07bc58181791bda2dcc00b800f1bde028407880449bdf173c27984e916d62dbc69781dd1ac937b6673816f001e24442b78de71bb2339c6a6815f160607bc50584f7023a024a6f3cb6b16e22db41ff841499cf378467380449bc3085c6eccadf1b8b04ac5b84d618ade1062673ca0b1ac2339c58180af16de3594214814716e537062ad8b709ac324443064ce7802e003c1068211141603cc04e497596e610a45b749119aca05c4546474389d22dd239ec295169d1a7615e82aa8b8b0ffc5b84521808a10c228cc12b15bd04be2ba8b77151a10d4290856f025e1bb44128ce716f616c42e68618825f2ddc33d831516e62dc428389b70b8a1e044ba89291222358440d87ff16f2339c3a1873d0b5a1a6c350869d0a3218cc0978dbb926610146dcc92311fd35865bb8b7316f61cfc338877f8e021d922e2cb770cf62dcc283870f0e2a2de45ae881b16f6171439f87690ce214a43bf83170db225bc11989831226260429183050fed14865b58a8d0aea2ddc18a856f16e62dc4283867b0dd21b94673881b16f6171439f877f12de260c489852099cf2ddc5b88b790e1e19643598ce58c8634fa671c43508c60ffc670cd9b035933362e58a8d160607a456f85b303ca07bc666880316f6338c26b8b6b0ade15d45b98ce116ed338e4018adf14162db40498457092a047404084910d1e03544418d9b0d660f144a487bd1a120c8c46e834e999b172c5468b0303d22b7c2d981e503de282c3728ce316d6135c5b6809308ae047424880d51b362d3c3638b7b199a00c420c4ce3951a2c0c0f78a0b0b96015c2b78575199a2dcc5bb8b7b19c3051c39f8cdf8602059a66ec4df16d610746808cdb8a9a2dca66cc46916da12442d785b7044133462348d9a999b07a40f88adf16ea16cc40d84f10dca07941eb809308ae046424880cf1b36))) (q (q (ReplayFast.packedGroup 6 0x1c0422a849d0f1a08fc61485e10bca1fdc1f489811812260c47580dd05b60b9c5f5423f8e02203c617876910aa213c6048c2d0f4e0ad43f98981130623ac4a785070b5e07941ec83db0f8a08fc3784507985a18e4321855b182512762f1870d18520c843098c090b62208c61644558ee2340424f85750ca630a42f4882b104230241ef82db0e362554194897711960b321ffc41d07fe141a21cc295172d0ffe20e8455093a0ffc20f84391852178c40083e90abe12f42ec83c70dca136c2718c131456015c15e84530236122a2afc45709b6304a21cc4390b9612f42c5845d08ae184c6098801109e1dbc61686390ab71a84358449d8a0e179461485cb03ca162c25e44558842107425c84550a0e1274291c1d302d5115620e84b9083e1154283c6e9093f1e2c400876888ab072422a81670872072414686e90d1a20043c183e907861bf419182d3119a23444bc8949114a230c135800702e2055224ec175154511560e486e9100210f61f483c688731dac3b48c2b0e021de440043ff8d0a349c3b4438b8d1a0a4c195826a847b0c6c342870c80a31a3c3488818809b013411e8b7500a220e45bb4051871608f45ba805116e215cc2ab8a8c871708f45ba805116e2037c5b98543088d0c5628b8786847b01445b881f100962dbc06f85cd09e613e46738a0b0f5608f42b784510c1a15d45b98a8d16ee170c28381ef062a19ec581838b0a46244c4c1896f0a2e1df21c5c04d03e2077c3a283bb16c108f602880df09e6339c2d881f10b9a013430b838b15190146546805107fe2dac5b8855b0a6101360f8804d1036210c5ba8b77047a157c546423d83e201344218b770cf62a3418a823d124a25cc4b8878116e2037c40d804b087213ec28b8450887307c40268843151a206c06f8873086a15fa11ec04b16de07c4026881b16ea16fc06f8e1d0bd5013654680df0872182c5ba804b16de16fc5bc85ab0bd624944b98903047a2ddc22a867f009a10f222ac0df0bd910e611e8b7701be2a342b0855f16d62dd42798ce6847b07c406f884919ce08f45bc8b7103e2012c5b7867d10922dd42d585bf01be15543c885eb124a25cc4818517087107c60258b6f16f607c45468051085e1b1433943ff809610b215bc977125618ca0f8c04b16de2dec36282b716ea2dec4138435056e037c0f8823d90e62a320fcc17d066907c606f804b056e14040f8811116da2dd45b78b7b0b8e16a42f7892712a6254411e846d0b8a11420f8c2b716ea07e456f83ff02f207c20fcc2b716ea07e454643ff856e2dd41ff81f1960607c454643ff8096037c15b85010dba2db442f8b6f16f6171c06883ff1252261422a81db0baa127448886730865127606f8e0708a111560258b6f0b8e0ec43fa87a916c50ffe22a890709390ade0258b6f16f6171c06f83ff0c2217ec2f984f309f22db46738a0b0b82115442786c5056e2ddc36e867b0dea253c4c189051302127c0578b0302f2076c1db85910fed17ce06f83ff136e182a2f8c6770855170650585c116d90ffe5bd804b16de037c362882516ee0ffc27985f1136e15c22f8c04b0b4f19cc21543ff96f6207c5bc882516ee0ffc3968b7116ba04c454643ff80962dbc5bd86c506ca207c5bc85b1104a2ddc2f985750f3619c436b87af0fc61a3a1b2c6350c6e1b5a025c0df00962dc41b28b7b104e2dd427484f109da2db45058b6b0be6379c1ff8ce30cbe00d43718515095e03c430643658b4e012c06f85d70f560d942f88b7510721b7c5bb831b0eb620540ef879d095e1b541dd86850d022d3c58185f3015a13ac50545a78096037c5bc8ce710661d0a1b2c3650b4d17c62d885f086cb1eac5b0804b0b7217c45ba86df0fca0d741b28b63058e2d7236fc04b10722ddc3d585d716e226d439587250da220543ac87870a862dca368c6d10d9a19222f9cb6d16e22dac1ff81ac8be32dc402580df09d213b45b68b6b07fe338c0d687e30cbd170656f80750147028c00880a68b03070c0b640fb926a18ca025ca8d0b822ddc2f880df0c1615fc06f8a8d0b822ddc2f8860b16ea19ec27384ef08a22db450582b703fe012c2c0892712a622544a880fb08da1bda2f8c0df0abe15845ba84ed16d5170606f85c10b8a2dd4274884f19cd171636f8a8c8b83037c3c885c116d6381422845c181be182c5ba8a8d009a17042758a0b03fe382c2c0c5f30b0217c22e0c67d01be182c5ba8b6d19ce16a44218b7b0b82171234ec51b0aed17162f5892512e6240c21e45918e822d822a8c233060912462c88597024d033e22b84908193033c0648022899b18f435944c9824a168a21dc7050925010601a804082bf003c00b809c825f18fc69f40df936a2a3402880df0876057c5ba812f0b5e13242668cd90b96115c5b98491091e1bcc2ba8b710256145c56f8659041a065404c808d1606008c0a381250a33168c3e78cdc899b057c5ba85191bc22dba264ca8d01be2dac2a88b6f09921334505455182be2dd454680df08762dac21b860f00a2336421886e90ce513560e480e2825f10ec5b6812f0b8a2daa097cb6d025e37120afce13151a057c666443b951a10ec26a8b750d3a336a26aca8d01be10ec2a886ef16e633642698b6e8877135401a8a8d01be10ec5b98cd916de1a745ba856f16d6379c266873c8d3b3364666443b8a36135401a8a8d01be) (ReplayFast.packedGroup 6 0x230c44f813f105605dc06980e112e920ae030829104d517ee4aa895d12ee248c465889f05a204fc0bb8167065607122d4c3fb0a2e00b43298df5080d141e3c08123024a008420f841d086a059c2fd86fd05ba16a42238d0107f6145c0168653080e23f44a4895b0e3e1c843b887bd0ed6190c31c87070af220ac28385af15ad20ae2eb88010c1e180c0ed84b30b4516a63c080210bf60b7437e841d02ce08fc21a85150b520fec01686530fe6101c0bb88f711fa07144bb89491196256c168871f064a0ddc2a9877907de31a22d4c781004204942fd8515083a059c2eb8123083e10fc2d4876b0c721c1c415858b120e12f43ff86ed1209241e21f8421083a034c070897502ee179420d85af158916a621f87810042049420e8123083e1d5444a85a90ffe1b94482cd9b105623ae243841a912b1ba436886ed1b3517ee20e81670bae107c38085e10ed61e243c385fb087e111432f83fd0c9211743da84bd1032074a2fdc41f083a1c043b587870f1217840b3823f0bf605dc0e2889511d5240e4b388fa912b175c20f88190f6a1b8c68c45fb8d0a175c210841d11d6225425480d301c2074c4ba84530bc60f442fd825507ee2ab244ac02d0a26175c3f48499086a21cc44a813f038a0ed416385fb0bce2aa2475c4a70da21bb432c4895805a144c3f48873103204fc3db82c7154d21ce1fd8897113a25dc4a4894111fa101c30f8621052a1b2a423cd27101d20c62db841a90572b5c20d48218c9e38823fcc51505ba0ca419b8bee8feb23a44a647f387f6145c0168653027e101c3d4c55f11390e061c0880e8f03108420e81688703139c1c0477d800204fa1fec6850ffe1b441fe870d0cbd1d0e3db833881b3176406c818103b516ae272874311f1117e2ec845f0b551d0e4bc890a8e7b35bc0614381888e1c0437c86390c8620043bc86e307011bd619186f38d1a0a5413546f1801a1bbe70f88f68dbf35fc47b467f891a027a33ec7710f0e1bf416d87c10ca6376c168454987f611a42a4467b8dd2203a2fdc61509d917ce3b4876f0d0a1c3438045ed8bce163c0c1861718810ffe31c876e862b0fa41e1423f883e107418a85e107fe1e2c3c6823f05b614541738be8847f107420f83ff062a08fc424876f0df218e4321884f0bbe1e2c3b885e1084210d428a8e390bda23344bc89170ada05dc0b885ef838a05aa2f6c2dd1c72145446888d5129223a4461895f0e3e193c359832b1a6908fe20e841f062a17841ff878b047e145455085150a9a30922f5c43506790ffe20e841f062a178411f8435067a340428a83ff0aa62a822f0c7010f061daa2e2c2dd1c7200a42e1c8d3027e1706491889e8b7f21bc00645ab897a03622d4c7f90e0e1dba2c8c2d30ac336f4437454b9baa0b3a24ecd090d6110e622f84b700d2168a18ac4350872340418a83d98e020cf632983fb0a2e00b471c8df9080d0c5621c8d0107b20cf420f841d0ed61e1c24e83148a9300ac202449d8ca6145c0168e3711ee25dc4658e38862b0c54612443987b20cf411f85e3184a152455243d9883e10741ec87690ede1a142ba87010e1a0c7c28a840185ba2fa21ecc33d086a0f6432186390e0e1c043aa84391a020fec329849d0a96118c28b8e391bf210022afc94911f9152e28387e30fca1ad414284690a95156e0cd80a28a97145c60845078dda1ac224ec5b10b5e1274283871110621efc3e0870f17d21ae41af8c068a0f306423386b0893b305c61b846908ce1f0422ac2850d7110e63bc83ff8a2a309a1ecc5cb07b20cf420f841d0ed61a142ba8db30c2a363c2c685b30ed60ffc3868515063e2bc4550812917d10ffe1ff85130cbe1ba436843ff98222a841ff8e1102e2071458d43d9867a107c20e863b0c8e00543b7876b0bae0f6421c89cb0aea363c4e38513083510e62f18d010f0e145c4e343d9845618ec32287ff100221244218293139626e437284e305521acc1608990867b08fc20f841d09da139c25484a7094a111c19e843f088e14446128447087e14442a582dd0dfa194c38f8ddf12a90e0621f8653088e144435886b50f7a1c644aa895b12ee252446588fd1a4635cc142433d8e021dbc3b58783067a20643d587b50dc60cfe32c86b0867b1e0c3718783067a34644e5829507010cf63c1829507022e641d483b31816300441a8c330fba1cb4355833f067a2d6a1c0c543172a20fc1d48c06847f10741c0823f09da12a425384a51852209c41f8833185e302461687ab10320ea421c423f870210744e4841f047e0f642f18c290b96363c3098c130b1a308c28a83ff8e021dbc40c86cd0da23464233865e87b3107c20e83d90f0e1c043b543d99a02107428b8c228703107c20e83d90ed61da4615870110021ffc1ff849d0bae0e04604884708a91276614881b08ab30b43878c2287ff0ffc22343d9883a1e2c3c184550bae200442487ff109630a460483d90703136c2718c131456115c25e80d501a62e5c1c08b1c88ab1e343c1878b083e10743b78c2f0c8618e4383870907fe08fc22a85cb10aa213c604850706fa0e1422b85af17fe2c740c185a288ab30bc61485e508aa30b46d383ef05b61f145f586b3045e0baa22ac85118120df41c284db17fe2c7460985d90306115c2da85a287ff10741ecc43f0a22308a11fc41f083a0ffc25a880f0ed21dbc61786850df2)) (q (ReplayFast.packedGroup 6 0xc8c1ef828106d126e61c089b789160cea4dac05f1a85267e114825e932325e444580bc8aa301bc053838701c20bb421088f30a2a38e416e88cd11a625e449188a5113e04fc09e8001005206242a8814e930b23044b7cdd505a523ce0378171070d20261228253060915460d781b700c636c410e80e3063215423fcc8091b3917ee4f480d315110d4e01d805d123a36da17dcd97017d029e1c3806f01c210d405341ed8932139407a86e50971056603180a0814f05d42f282ed0a2a38e416e88cd11a625e449188a5122e227c2b68d51027e1de40c780011be60f840a781ed155501be1c0838701c20bb418088f31b3601bc0ac80a70bf508f66848d4e82b300d4053c515031a244a037c38101c20e1c17d8301060623cc6cd8443088a0bb4210841d093210d405384b90386059400980210656145471c88cd11a225e44a4890b11c2230c0ac802908be38f414081890ff203bc082825f046208f411085df09ca01bc1c5423d84360fbc1a987790bc608f462647f9838625d410e828d07960fbc3f7839482b3366c2fd40a7870203841c382fb06020c0c4798d9b0886111417680a70026007419585151c7223444a488c302b20b9c4c2825f08be122c087827d0141117e01487f882b3038405382dd070e14541c082fb06020c0c4798021065605640098d9b08861114176828108be25bc0148e3d0312264412683ed05d2087415e82911725264612f8231023608741a98a3692df0074009819b0916029222fc0ef01e6066c11d428184f60a0412f40a781c20e1c1c082fb060223cc176841f0842107424c816505ba06bc0de896f1c7223344bc888b08be264414880bf01de03cc24580a6932300d40798987852202fa22fc51505da0b9c4c3845f004a00d43fcc1931c79117e1738d9b0046117c34786490e0e1fe24c3c325066227124c2c2290462260e136898180c225c6148826292df38e40c48499119a25e444585151c7a000400189278522030a479c2ed083e108420e8499086a23cc4938165038638e446889539292230c4a8c32b129f1a2c41549358c9e1bf419287c51c760b32493c64f0dfa0bb40ac85151c720b7446688d512f223a4485895f0f021c843bc87c507de241c0c489258336244e0148e3c920f088410e85df01de1a8427248f385da05dc47940d98bca05942ec80d903b6008c2c7818303ca0cac4e648f58b5e0792479c5151c720b7446888d31292248c461889f027e000c195868b071620ac669489580be0e2a439c2250bca05d40f9ca89155a07cc4f440a7850a029a3fbc2ed067919f63c583290cf91bbe1fd802d10c91aae0c187428be706dc01d832b00c20a4416980c31ada23322c0c3fb0056152437783fc8a3b09f4141825e89df0f8442f4411839208921fec05d10c90e1e680838181c208fe17685ea8303342443040e1883e10740c0876b01c200543b4823f08420e1c177884707010e1e00981688303038402a8015047e107c20e81810e0217843c487870ede0ff41c385130dd210fa1c3c013004a108420e8387058e05a41778171083a14741da8aa6870f1fa43b88421083a05a424c843502e204fc44c8979122e15b42f184a910e610fa0c0c41d083e06043b785d701c2004c00a82dd0ee2009411f8421086a1bf42d4843f1a02104428a89110c921b4444a845d100212f41778580830303840098421083a05a421a877101c20b7437c85a91a02145401b875502e217cc3c682e91539038611f841d086a03840c083fb005a13bc28b8653080e23f44a4895b0d56111c1c387710f031bf4384c2dd0e3d0e1e24f83870ed1127e177849e8d57060421a84ef01c205c433dc2dd0fe513be0c0802d01c2107c20e8499086a1c042f0876f0ed61fa43b886850f0e05c4289867b09da139c27784a9094e21cc09d8189156a27944cf8ac500ea1b8c41980a71a321aac564467b8a2600b41fd843508a6178c02b856d122a246c48b8977129225e445e88fd11321bb42018407027e04ec23184690c420624053809f04da0a1402d8343868609a20c0c0e10302107c20e87010ede10fc2f0823f070f0bbc33d41819a02038411f841d03021dc43bc876905de20020c0c2dd0dfa038411f82ef070e340428a80e102e210fc11f841f0842107442387690ede191c01185f30302117c28ecac3029a2a1a0c0c78d0a2a05c466984b515962a7456182e70a3a05341f087f7150e2aac4c3818103ba037447a88f28be7107420f87690a2a17cc18f8a9c8a0f0a141eb43879a02038421f823f083e107401083870ede141c44a88008a0f0384177823e870f14540b884350c721c24177812702fe061420d8387091600a448888470ed20f0c19085f307d10e1e327871f12ae25e448b86ed0ada20042f2831481c308fc20f8421083a126421a87810a0e1da43b787710c721be4383870105ba16a421f8d010a2a0384000800300520e1c48385ef02ee179407a81670ada06bc48d88710175241e210841d0a450e1e3b88421083a05ac21a82dd0b52340428a8123024a12640d785d9070e12cc48385a2870f244c38f895512ee232c44482d1070e030a489c64f0bf7122c20d40e1883a107c283876f0e0210d43b487710df20b742d48d010a2a10fc21085fb0e3e188448885ef01c2059a488c1770bca04fc2b689059bf62262070c32b05a2234446989491246) (ReplayFast.packedGroup 6 0x1924169870311a2168c4a487db091a230c4c186b893770bb434786590dfe336c324822b05220cac070830713760c6c18b8183066233763ee873099b71c0c3828cdb037a30ca66dc1af093203d419582d3119a25e44458986999b117c20f8ccc99b319643248d3f03c208a417287dc98d31a3c6344ccd8d1e196425884b5103a008409181250c9231a63818bff0b4530ce2d187db091a067430285ba985b10ec3244c2b8496096c1838a2a984b1f743594c1980ba1bfc01d82f307fa219c431886f12f225dc4a4888b10fa234405e8c1780fe09841694c119822114c6c1825906153046125825b06152ffe3ed848d067d227e16a83688fef1c0c3dd445f883a01bc21087f71a0211142218bff0a2a1dd46cd86fb0d1e10d416e89b70052244460882ed1c72117c46988d5124623a444f895f027e1c740b887bd05fa0bdc14086b2982317bc179851f181705c45514c0984a6046a5ffc06f0fee34043ba841d083e334c28a8bfe980f062403e4c0185e200ec0db851f0176365c0ab4bff85e20cac71c88d111aa252447488c312be20ac310878097d701843774b9787d2183c4304b9590060f125c9c68506361e825bdc233054e2dce129830c96e3066c1b94b6b831a01f2515c3bb076e1b623fbca2b083a01bc21a87f70df610d42f582f316d61dd45b6c2dd0b512dae32983fb0df610d4016851705ba101c2d488fd0ee625240b38803113a071451b8b61831e05025aec6850f4209642294a3787c2342469d4a2b80de10d4366c2f10679038611982a701b3094c183406f883e107424c80e100de036427384a9094e112c224843f0d9a0bb451585c5146d2d6e3eb8b1b87de218251bc06116351b36371829500c20bb436680610d1a0fec18082ff05f200ec51b802b001a21ac4b388c1136a0a0411f4a3780c2147411f83290de623044b3886b0ddd1b3634685c506560e2c45f88c112f2259c4a188cf0d9a1b2a166c68f1a310366037841f083a0b3425c80d9146d2c7616a873681b30b3425c80d900de0384176841f083a12642e2805f16370cac1c588bf118225e44b38943119e33dc366c62905a5171638087e90fde1712166c0d900de038420f841d0932017407982cd06020bfc17c8a2b00761ba43664af192ee222456fc29501791b365158701086a203c3b286850f0e178c36684450dda203c3478d190452097c4e0c29b0db11b361fd8469005600346a384e4859b01bc07082ed083e107424c82cd00de1b3406c80f3083e107448386ed13812a3619582689383340420e841f00de241c2f184b50cbe1a3c68c82910456005455389c3132a0af415346cd81b203cc03780e105da107c20e8499086a11a436686850f061e1c6c184530bc6095402b84e5121a259c47d86e91a061a3c68c8291054e263a366c499059a1b324a0c97712811b363808765120e1b3436a86ed08d21c0432c8d19052227046c680ce81b3036425c86e515192a9e6c7841a954300b42024a9d8dd212e2546c06f0e02196406c84b90dd21e0c4e24a879bd223324e2c7d51a7d0366037841f083a03644e28a378dd228ae380878310021d924e2c06f083e107448386ed1389271e32f841a938b01bc20e8701083e036440787650f0e1a1448384b501c20be417f83010cb21a3c68c89c508a6147424586b4938b178c02b89c51b1e05c44d149c5803e0054050809f050a0ca44e389cd075a27124e3c5b31b6527164e18995139a02b41d789ac81b301bc07082ed083e107424c80d9059b1b9416645518b96363a1c3c06106561bca166c7010cb20184195838b117e23044bc89671286233c37487830faa1d9439887e905aa33dc31482cc81b30e1c03780e1083e107425a890701b2363c2a886ed0915154648386ed120e178c3478551052234642298d831386095415340d980de0364493c65f124b00d420d40d9883a107c03789070dda0362483c7010f061ffc3b245c58f061d9206cc38700de1c04070841f0842107432c868f0c920cac148822b0042005400f855108a6095412c8057054e0c14050816501b226ec14281bd0661154634787010cb2192411582570d0a0a9c3b288070aa10e1e0378701083e107468087870eca175c2e284bd0b3a167c22e845710321b9414b86590faa346419583390d7208ac1c389ba8b8b1c043c3876509621ffc36686d5100e17142a8848f0b5e15e22a8c6591a32154419582910d6626ec19987dc8b8b1bb432c86b50aa33464142832b05220ccc4dd423f8fba0f5a037c0e100de08fa1c3c2b9055d08fe11f843e87031de438c4283836a03c405f423b807606dc0a740a780c2249a037c0a707020e1c07082ed0dfa154417f82f900de12e411d82830b8a0b6c16788d11292230c479c68d136917160c4851512490a0e03784b90dca0a0a173c5df04450a0e0708381014e154417f82f900de08ec4798443088a0e1c17689c511a6248c44f851505ba00a409f423b839212e42218445084200d40318db101c60a6432b825f0452008c141823b04620b9c0cd42838dca0a0a037c8f30aa201bc053838701c2126421a803b120e17122a5c54b110126e619182d30d16372a483c64f0dfa0bb428a8e3905ba233446988d512f2248c47488a51216227c4af814f027a1c840d781890f8a0f7c48345c591e60e1c07082ed137214542e249c58dfa0b3c16982d505b6)))) (q (q (q (ReplayFast.packedGroup 6 0x1f5a65fc123024a124c634c6950b4530ce01a865f0912106a615c11901c2107420f8cd300de10d41fd851308ce1944016840711ee23e44bb8979117a242c0f686ed08be30260e2880307d226ec1e1828d06461a2c7194a738232038420e806f084210d432785150eea1e044aa895712ee25e446589171c720bb417982f1144e17ba532c3bf0daa0f0a513c5e502ee15b24e4c5e502ea079456641ed8bca07b24ddc803087926ae07985e5023a29ac47a8a5a91fb35fc4aa44ef8b62184a08cc0e1083a107c6698499086a34041fd84670ca20464016840511f223ec4bc89671216220427780f300ba01f404284e5031a1bb42ef879116b513be68080e1086a107420f806f0232334c47e82ed08ce19441fd802d080a23e44bc890b11ee25dc46586ff05a60b3c19182d505b2119c22f84ef131f0f7c0cd836d123b1bb43eb48fd9a02038423384350ca20fec20e841f005a101447b897710c6334c5f58435083a107c03780e11a02046466984670ca20fec016840511f225e448588f712ee22f4233868b00c2117c47584ef04e236fa475c1c502cd13be0f685df0bd21e4440184ee88bf0bc422f481d8c721ce2377c0f503622472060c0f50181117e195894f1182259c4678d8a88170bcc19e416b81ea051e0d880ba823310d420e806f01c234043288467005a145c20588f711fa25dc4a488cb12b633f419e87810ee61d143a08803197d038620e841f19a601bc08c81470052038401d82f30a3e05c40aa88a9129221bc4d083fc81c3107420f8cd3028e03cc08c806f08be1bfc2108499086a03840b582ed0dde092412c8445060e23aa377c41d0842107c25a84b10d1e117c08c814719a603cc070816b05da01bc37f8499086a1bbc40e88eb80520fec2898469080623dc47c88fb12ee25e44b388cb1216220416782d309ca0b5416c83230bca1f741ef8cd48ddf1074210841f096a12c4347845f023203840b5806f0dde114c40ec1650cb226aa377c24b04b60c1a2b0c65911d503860a3811908be107c20e8cd300de126421a86ef131e0384124856081c3107c037868f08be196421a8499083a334c08c81470dde263c61584b1096a03842298649103a1c0c38281bd0b461f6c243833e8ddf06bc014805d01e61a3c0e286ef0bca05dc0c68463040a22cc45a89671292226c441813900f60b644d8c26d047d263e20e841f19a6051c079811900de0bc44c78057088a144c514498f80de117c347841f0cb20bc420e8cd3028e046425884b50842263c0b489ab802623ac249498f81e6144c2298257023628a20a3c11908be107c32c806f0dfe1074669814700760bcc28f817102aa22944bc88cd059e0b643ee82851a9d051e0a3845f0d1e107c25884b5084210744c1c65917fe336a461c7dd067d051e4618147083e26ea461c14705da117c347841f00de1bfc25884b5083a334c21088c302ca107c20e868f00de051c08c8c2b136e114c6c1856184b20c1a0a3c45f083e12c425a841d08421a3c0a3430f80ae27920a3c65917fe124c0b4411988be1a3c20f865900de1bfc25884b5083a334c2108499086a3404227844d07f600b40a3846901e6017460c856105da046417b82fd0dde0c3c0b284930fb6222416782d305b20c8c1ef8281033e227a444c8d11292220c03f887784da1aca187c18d00fa21f443f897712f2232c48582cf05a6139416a82d9064617a43ee83e105020daa08cc2ed093219641fd8469005a03cc60c86ff01c221dc08c816509260cac187411981e611a40da8119031a280c4f885b7019d0386079822b052203841838c09131d21de07986590c921c0c382881d037a168c302857906361e4439383070fda077c122811b144e299409889ee903b03cc08c818d03b6060c0bc832b13e91586669868f1a020fec234802d01e6306421a856102d61bbe02e80f3035e07140c6807d10fa21fc4bb89791112242c05f84e5051a17a42c8c8030db115860b3865905e21bfc40e812309260cac0ed830f85a6181446688d10af225e44a4896311fa36842a441479a02117c347841f0cb201bc37f84b1096a10746698421086a260c17981471356158418786488ac31a3c37f82f30b2228ac32c84990c8e1c0c38285a300ca164401d802d07f61584009817b014a0274231806117d603bc433887710de25e447489491116240446880bd08060b4c1678131026a0984539456180ca16443478561004603d40d8816f13ba023c35a459180c20a1437783290b2126ae32c830905e61bfc6198647061f08ac5f5830b10de0c6c18b89490e62234468a87dc86130c24123830e828f117c20f806f13060bcc68086ff096212d420e8cd3199a12644d8868f0cb2339c0a3864918d206542b0818517d621bc4a488d105a60b3c19482d5050a0f7c1b44147933626ac0a389c88ac301940ca818706460b4c2b08bea99cf06c471a4c698e0a31a24d8c03b035e30cc0308beb10ce21bc4bc89491116234406182d304c20ca414289b09867196434786491866070472088a917d625244374c338e0a1c0c0ee8c32999b0bcc37f84990be5260e226844f08be1a3c20f865900de12c425a841d19a61084666898305ee0bf428e89bb1456336e0b284938042048c09284930c9128ae32c87db091a1ae24ddc68f1455260e176868f0dfe26ec0b288c38cb2008409181250656) (ReplayFast.packedGroup 6 0x36604484bd0b3a01bc35e845f08ae117408c81690cbe1114044806f03da03cc06c8d710d69036614b82f10fe228bc06c8a22849f0a5c3f8816701b22f7c54c854d17b107b622b833b02d3046403786ff011219a420f8421083a126421a83fb005a26bc0b484b3096e074c17b81ed0a26093c12d8469080623dc4bb88bd119624ac128845300ae059c4ba82ed07420eb414682cf00be23cc68782d50fba35a41b542518cb2022434282510dd21f5430480cf0d6d096e24c841d0842107c0378119135e05a425984b7086a022401682f703da093c0e980631b62038c20f8421083a05940b38123024a0e844c1821d0d2206742d142518dd20fa43ea8860849f144c01683fb086a1794127846901f216ac201424f82ee17940e98063049e015402b80e302ce0e840f981e50b6619fa127c65908a6094412d868502ca048c09289830c861a442d187db091a1cc453983d683db10d401682f70cb2074c127861902ca048c09281ed0aea181428c47298d22168a30cc0f9066f017c43f424f849e23ac6d8897507420c3e6ab86e90c1d0bde1fd86690d12119c3288dbb10d9093e0e9865903da15d40b28123049e1f54301843b1a7d093e32c86190fb6123435b41ed8dd2073e3c8857882d326bc01683fb0232022421a81690a26073c0f6846901e6017420186e511ee23ec4bb8967117a220403e807f0dd206240c9826d07d21f5437a836e83db26bc044811902d2073c0e2806f0dfe108420e843505ee114c127825900ae05940b3812305da07b418784bd0b96089437483e8861f144c2ce8b95050a0b64194833705ca2fba17bc089039e1a1417b85cb0bae1ba41f4885e85ef0224037841f097a167422e84570dca1a1412d8cd908260cfc14287d50e520b643bb87eb102a2ff20e7c51302ee03d418780f502ee17942298257023e21bc2e589e882d326bc016811900de1bfc044841f083a126421a844f089a05a40108123155211a4079805d039e1b9443f88eb05da0bdc17e8aef097a161c2e585d7019e0a546348bc317921cfc3f58791178d2bbe32c858b08ba115c3248ce70fba1ca416c81ab03262bba673c8890d720b3c16c828090ff11a4016818d00fa21fc4bc890b0dd213943c885df0af12aa6226844f135e0464044841d155223ac17b82fd0dca339a68ac3e90449339e28e8b95097a172c2eb86e90f221f5468a4c6987420aac604c2bd04492e5632c845d08ae1ad2554c0890232113c0b481230dca196455484bd0bae172c374879105cd2aa62ce858b08ba115c35a89f581ea0a1413e818f034e0ca419b811f13e905a64d78089084210740b4846902ca073e07985d9039e071425e818d023a162c22b806d13f105a6210841d02d20592173c7d510ad05a6226844f135e0fec03786ff011219a4210841d093206bc2ec81c5097a03d422e845702d20bdc17e82e70c96194428e86b494e70b9414249af80de263404449a1928a24be4b3892e931b1264496c2f10dfe39144a28967119e244619582d291ab0e7416988cd9baa238a06cc23301b20aba437c4bd08ba115c37286e910cb1f5419f45238bb212f42cf81da823301bc37f80890cd210d408c8d010eea145416e83fd0a460bb45c98e39119a23544bc88e912c6245c4af874b144e1c743f487eb0f7a0fa442c45ef88c6106a291c06f01120464680877507fa108420e852300de022408c8d010eea0ff4210841d093210d42f782dd0a2a289c07a8911122a00040018af087fb1bfc33487f105e21d2c1f2cdcd1c710b9e14a8d0f017e35b4496411980de022421a865307f61bfc28b802d080e23dc070c97712563862044c089023205c4037851f083a107c669803b14e6038425a84350dfe0bcc0f68155115222944a4897910de233416782d913420b9c01483fc85cf05c44d08c33139201840cd8865026629f2046c65f006a30cc17340898232038420e841f19a601bc21a86ff18120bb4693808901e601740148ce7038a11ac345827300fe21f44bb88bd136a099c37689b907be0a345ca4089884212d42588a73086a107420f8cd301c2046403786ff18120bb40f680351866197c65f8a911a4e022417b850d05ce08a4046819b013609c416c82e5135d023621a841d0842107c03780e1023229cc6048cd30dfe0bb40f684451a4e12d401a8c330962197c65f8089088608a466b83e50536191424c808d01de089c5538590811b00d4619865f197e2a4421a808c85cf008c324806518d102360e2803505ee197c176841b08c634ec173819b011a026c138898d00450b9e55488cd12f2242c37684e507d20b9a69dc10f0116335c114802295531bfc16982cf06460ca416a83df06da07843d187d69523191c21d8065004502262f280f502ee07940b289a313d20edc1d7802301122a5455482611521349e22f8cd299ab0b5413683708a9700a40c4819f00fa0b642a541ed87f6144c2338651005a101c47b88f911f625dc4bc89671196242c44082d3059e07b4376832305aa0b643eb83ef06da06240cd80f31857017403e4c0994e6046407084b1096a107420f8cd300de108421a8c2b19aa11ac079805d08be339c693887d12ee22f43768c089a4f00a4139807e9a471dc43bb88031a2b0fa442d4ce7805211ac0c681ed00fa336e4858aa392f221fa2a1c5430aae2a8a66ac65f186632fc0b44ccd85b2)) (q (ReplayFast.packedGroup 6 0x1bce03086f2920f19c448344419aca11025b7c03b199d012e0258b6e846308a41184c239b3634c260cc67319a5304e3eb873290af1bfc6d3885707c21dc4178874e981709c46054c118fba1152605c0610d1636fa432c68f10c9300614d825e97fb31cc41c8c7697d70f3c1ca4bc98ce20bb45e1876b8a661daa5e3c0610d160ca413882691b8e0b2a5e1c67105da0bbc407876691871a3c4614b958d0a1e8a550c65108ce2a82577c0f100f52b7e3808d3e95b7197c38087871a7d2aa640782a50db129f638086590fba34fa539c5b50fcd28de18b83048fb71fb43a547cf8f9e1f6c2d14a2f8d16017c1958dcf05a51eee19787ba93fb335c0b149c980be0ca4137807b13920b424fac05f065209bc168808313932344441c949110526c607c8080847308ac33a8238935f179470b49a18d12018414a82f704ce09c40cd49918a661da23a8c7770fd61d4245ec80111790bde04f80a300b609b417b498d86521bca4c2c26d06521a3413449838312027a4bac6590fba1cda4b0cd49001924be4978632925719643ea86b10c860f5c35b87370f260b92492c1bf044523fe0cc809e85cb08bc17248fb8386088a341c6830b46049428648df8a2600b46bb48cf864a0bbc16548cb831e345a463c51b0af122fe32c8ada917b0c043b446839a9a073409181648cdb1a0c33686488d770bb43a745eb8ee21d2a273c2d9032605021d6c5eb0e9501be142823e806701bc01984e70952129c1d6843f0ca6111c288877507f619a435d868919ea24ac4bb888f92aa1e0235dc43f088e14443ba84350ca61bec1fd82951c3224ac35d897704da25541eb87bd0e310eb6019843f00de129c22384a909ce13b424c843507f619a41d6868910db19444368933124623fc68e43ad849e144c01686690d1a018414a888f117e23044bc89671286226c36587e90fd60eb43ea8da702ee0f8416c813e849f19a4030824f0715224e346826711e626c2447c26b1113099c19489b090ff06bc1e1486f857a046a433c7f10cd238644d08cf68d7b1ff43dd44d58a2a05c42b4441d92ee2582044c85d010500ce04486e500650c3e16a873884b736c426a40d987be0872019c06f01b20bcc0448669083a1264019830f007603cc02e858b1a02111428f825b110a25a44a4888f15bd096e24c82f301e60d4c02e8c010a3e1af43ee8867097a172c2eb825a90cf1964079845d08ae1ae40b88d7113cd1af637f833686a706c40ba83528b1703cc1fd8469005630621f1c00d10ce0a544c8430f80de036417983e3061e340428f80890cd20f961f28884883f17940ba856a87c701bc0448499125a0c3c06c806f05e6340428f8d9b00661bfc0448669066e1f741f184870cfe190c19f43e381b20c3c6808033096612dc20e806f05e6147c1f1841f01121bfc19b858b0cd2072402f86bc8b17366c25b84b3003a004400f80690ac2162a3fac3df032e0cb41b645c38b860b3a35ec02907be1f7428f8d9b05e61bfc33f86430876065c196836d030e0b5400982cf0836087423180ef111119fe37f8d3f0e6e1dc416a874f0bd73734167454385b2064c09c43e38bca05d44e48acd0ac216cc6868a7c861f00cc03780d905e6107c20e8469061e147c6088c13019e16bc611854318510c3e0378089093224b4019806f011203642f5830f0dfe0bcc19b83e288431e4469f43e38fba02243748791172d0cde479832913090c3e01980f90112107424c8435066d06564bb88de806726dc03780d905e6107c20e86bd0cfe018c25b84b300de022406c898d05e6108421a844f089a1fd46d881c901c60a3414f8299067a1a346d880630dfe21bc0ca803304be0f8c18741958cb2028404e848d032a10ec3748791138921be136828505b20ca41678dc704c91fd633f84b7096601bc04480d9131a0bcc37f841f086a0cf432c802d02de1cfc3ee82850fea004c00a86e90f22217c4378a2b185921be32c8ce490bf018c0e88199065a061a3fac06f0dfe03641798435084202244c6867f096612dc016816f0e7e0a1419e87dd0cb21fd43c883e110be123469f843b152206140cc836e90bf0a143ee865919ca1ae23fac6e901111cfe16c818f059e1ca671781388cff01bc06c82f3083e107433f86bd8a3e3044605467f811201bc06c898d093219fc2f586ff05e61ca424c8b950d791ca6142806106520b4c6e386f28d7b12f434682950b96175c1d6894512ce21ac5f545eb85e617aa33fc03b05e619a407a868d00c20a5405e888d1126259c47488cf129a1b2c3748e030fd228da06cc0890dca036230cc1c3002615340b6451987be0f120b4c2d91aa504661f08da681b3036425b84b3023205a4044806f083e108420e81ed0a31162e21d850d0c921a4421c454d8386004401b8cd7020a0a640714519931a074c0b241ed8cbe004c092856103d9093e46387f51bad07b60918729092503660b4811900de022420e80d90b9617642eb81ed0dca3404127825b8dd2096a1d6c6690d961fac12dc7d504a30fa46d341ed81121b940b480d90b9634042f285970b0e07b4044816901b21ba408c87d50b2e16542c38445091627d41eb40d9811205a468081190cbe12f422b825101b2108420e825a86771a3417bc29504cd096e0e2865f02ca004c20d4251897a115c2c5859f0bca079449281ed81ea063408e806d13f9) (ReplayFast.packedGroup 6 0x342420c80311d5a3b14760829902413b1631e863508fa1ac2761c65f08313b06007801101d93afe13f8ebd85c608c271ec02d0a2e38f275dc28d054a1a24139805f09ee3ae646282669d6f04ec75ac89b11013ace325865108313ac60bb813a9d5f017c431887d00f53ab6007801101c93aae28985649d5305dc753c53302cd3a9637f82f31ca53346668846308d2105a751ccef0022372a750c463047d0c3e18781389d3f196469f4e99963a04e2749c47d03590efe68386e3077d3a360088418877f01146838e651cc610b431e8e990a3619bc31f86350fd619a437f8e930dfe07241ef851b0cd21ddc6eb8e8d12d2258c6e48d8711f20efa74ec0631b620392733c1891ccd0efe16e85151c721c74168878105da1ef419183bf051a3a6e67586b29d3319bc31f86351d293a5e00984189d2b146c3f586690dfe3a3c749cd5105e61d4c4b18d871c723a463ee867e9d1f19a42f3877702ee375c4b588750ace1454746c7dd0e5d37463288dd11b5934c60e48d309d1712140514e89807638da743c5c903c937463288937127235fc4818dd10809389e7138156997716c43f343f387e6094c1fa485390a632ea742c7f105e2341437f82d3008a361c21689630a361d4a72ac03b1ca93a0e34786d69d03359473fc673085d39f61f482209cf707240744dcd9b9a1d4a73cc5cd0c2d39de3d1831b02c539d637f803b1cb12bbe02e819115dd0cde37f82f3066d375e3bb8dd69ce700ec4b04e718d16017c1398d0311ee24044818d7f110e24e413482671ce20cac1468e329ce31944345805f04e611b4015838b04d2020c35386e3064606243de8e6a9cdf359429e842c9cdb11a42014e6b87c20db2710c28d1c4139a600d82cc9ccf0c8c1b6497d807639744be83de9ccb19dc731c045085d387e02e80f11c3d39861f083c29a77121469d4e55836e395272fc51b126139760db82ef02ad374e0618beb9ba60e62296c7ef17d5149e293852d0b45396e0e980ec9cb333b427b88d29caf218c43e4e5582ae36241694dfb9bf622a23e6c7cd0d79394e16982cf0646227a728c63708311c56179868d0dfa0fec329802b08d2248c31982b712c6234447b874f19da1c542044e4f8382061a726c47f082d392e6e382d08d7b0cbc35e4d4991ee1022613c96112021022442c3fb005600321dcc65307f61bf469387750a2235241dc868d0cd2248c31982b701f6258c4ad88f71be2221438c871f08121ef4163846307ae09b413443b98a221dd4339868f1a8610bc36b86db0f3635941dc82f3184d35261788e4b1aca10bc33386731a921d3a725ce1d11a237242df838b0076341a724c2a501d9351e31a8d469c8f33a40318d4d03a60392718c3e11c610e0632783809c6f03bc08881b1017138d66bf82669c67203c36e4e318f16216a1c0c7bf0701389e28d857a9c4735340734e2181de03a270fc1b5017117ce17785f28d77146c35d4de981de03c46f447db8ee61f6a70ec2ef122136ee6dd84089c3314ec2d14e1780fe384e6c082669c23221c4b64e0b9b4621f24a4c7731291381e470839c9c0b06c407880b89c0709cc1344dfb90e202e26fcc6d70db61fa4146839c9be735244984def8ef21c8a6f4c60d0a05379e338880f0d1e0a9437045958b2a165c19a4de180be1a2c0418d8104d1377e3f487489bb3194c2048de30e41375e3f587489b9f182c2814dcb9b3611f420b4dc59bfa15a26dfc9630e9136f640186dc9b7736e449e48bd8a6622f20f1c1110c1a13f20d2c1e30b2e06926d9c06708c136ae23184089b531a2c15b4d53852a09b4030868d1aa536863458daa9b3b1a3c36d4d978abe256c48189390f8a33fc3904c87893610dc6434d8d8c22140a6c5c6770a5e10aa6c1c48509fd35be34786710ffe1b5a6b6cdc90de535a66da81529aa724bc46082669aa33594298842c9a93248c4b14d478c6e1b826a1c68f10061b5a6a0c06301c934ee30584fa9a630a940744d29854a200c6a04d278a36147c6b2842c9a43122c32d4aa98ce22aa25b5c0f916d534760e18166828f017407881469a2f0c8c1354d0f81e2076c0da8a0299f71ffc36c4cf59a061a246dc886a99db0bcc167497d82ea389a4bdc3291c4125e637e82db12ef1f14390497380c225824b3c189033625960b7813a92af029c6b7826292931f0438d4947817a35bc13349338c662342498c7f105ea1d4a491c68d10d123a603d807d04da118c35a48e791d2239a45cc8e9117122de49188b68c67252431945bf929216fa494c949128d00364b3800c9233259c48c489b92ce226a490c96712c916f64bc85bc91f325e44ab48d992f223e245dc97911b122664bc889890c725dc431458592521612120c973048100f64b9803c90f725f44bd4633926218ca435c9330c6516164908584848322ec120403d90f600f2006c86b0019218e431800c99d709b4142805f0c42099a673cd6519b1339633b8cd9886200cc219454d801e153230cc00f0c3128be1398a2e8bdb165c2f6435381e20d4a5fecbfd10c11d463348750930b2614142449f85da127a0f9c1f304491db6372876c8d6f196435b4cd788ce33aa608c659182123fe03288fe8b8b1fc42e242cd8ce20b32669c68f1a51333e3468cec98e70fec6d44c69806a3482203c3fb080d100e1fd8402880b0fec202440987f61022614c43719f5))) (q (q (ReplayFast.packedGroup 6 0x24f46d04a778dca3cca36fc275032600a4042808301de001c0058ebb01d113f6685809705be1b7c0838ed50f8229dc01686530a2e34ac782848509fa18343bc8f3982e21c8c751c13f1cbf21e44af4d2b9a161b7c53b80971a0e064c28b802d020e0b7c7868193039209bc074828d0d1a017c1338f3b118129de76a8107012e3484751847d1b96064c27e8ead0c1a084c10681c902e20f3c53b46df9a0e3ce469585170ca600b4685809705be1b7c7828f3d02820d1c66788c11242397a1a3c1891a1636c428b802d012e0b7c13683470146118c6ec86fb1cc93cf679e88968dbf11a436f8cf89e733ce46834f2f82723cbc44b4f3d883a397a79dc89b0281397e7328045085a341437d8e5e9e733cdc04b8d21032600a46cd8d2b19f2017c462885d1dfa020a79bc09704de348279ac22101a2089a797cddd119d34ae68581c903a23cbc28b8653005a025c234819304de102402f8d2a9e5f342c0e48d9b1d8a0a9476084189d8b025c690826f032600a46cd868d1d8a1062780c097032600a402f868d01063b146684821864e20826c1cce91b053b26138832700be3c02762c05f1d91342e7978d4d012e063c16f8d071cca398c2168d511a0a1bec28d85150eea05dc09e88971132170420e891712ba375c2b3871f1a16179432786531d893cce3768dbc9e630d4470682d09e5f025c16f8e65008a10b437d851b1e553cb634682b69e5705bc67682f311a61cfc455800102a91b7e36f84089e530a147454f278e3e3c963b8857c9e47017c76d44558c7a18d4231846908a9025e04b8e6484ff09fc12f48a39146101a6d2cda507253c8628d85c49e3f06bc0d98d4d01c923ee30888fa8ed70bb4177876a9e3b00541664f1b85c21cc278cc5cd10313c5e00f82cc963b2c741684edb805a3b6a04bc09705e21bfc6828d07008a10b43f8851b1e2b1d4c789c9631b0e3c461958efa9e1f37741684f0d85ba1bf428b802d0282225c6ee8f0b86560b42784c7ed0eee1d326f7c64f0f7e37ba783c41d12293c166a681c31d393c0e3eb87389e031a2c1344eff831a00a40bb851502753bf623181ac9df71bfc17882d293630634139846b13611aee0b286bb02c53be648b88990275390e1778e431def362471c4ef584a60482717c1411c5e0b42779c6e31b193bc637d82f11b9a38e2777c65f0359160e09d86ff05e2160a776cd8101053bae2d981e49dd31e2c2be4ee18fae3b3638087831a7d24960cb8924813300d404c4ecb85ba04e2726c0351c993b1e00784189c43366c7494e1988c611ac01a84169b7709b470b4d1180c601040ad80e48b071d4c1dfc41d112d061e1398e16812f061c04b83b1839207460228e9c813311fc20a40978132061c03183bf07c2341c7328e63008a10b468286350c82160c07280e703a607441d8816f03760fec01686510dca34447638dbb1c32025c1b686ff05e60b542e14e198046142c0934dbb86de259c77088969a2319441fd87d70df636a428189550c161c563ba8d0a8d7b18fc31e87cc8b07341c0c380990dca33a20ddc035083102660c38285077e342403183e11cc6011421686350c7a18fc32086b90d7a123423c81bb01ca039c0ec81d10762168c1b7850b0132035a0ddc08f0126008c1b7850b065a3b3470c41879a22061c23686511d96072401483bf1a0e398c344805f04e636ec763840911ee24046bf888704ce388403f41b98372160c0dd41879a220efc7658ed508d234a4346805f1a1207241fd802907c239947318045085a341431e863f1d8e1af438a8d510a7614dc0c384370dfe100c47b89011afe377415b88871dce03bc07480e5051a01ac67585a3033e356a773c07f00fa09b40c48d5a8e2b344473183bf1a1218fc022842d0a3618d47328d051a521c54772c2f30cfd3b8e70980829b7719443de87d70d4e145c6dd4ecb9a223b2c2368651031a0fec0148e651a0a017c139808310fa3b8637f8da89dbf1bfc15b4ecb80be0efc684818d1a2200a47318ec71d96220444d89651d623542765c18d00523b2a76dc46916d53b2e31e86350d621acc231826d01053b1e31f86350843144c28b84209a233b1c3458edb1a223b1c34581d31d96398a769c3e10ffa0cbc1e24ec79a22074c731866f1d8e370475681038026074c6a681030a9a058a0c3c1d3024601a41968197030d3b1e6888e6303a63b1a688cd071a223b4c3448eda9dbb017c139886310fa01fa76dc1c90052398c31a827308323b04756828d01de041c76cc46b1c2d3b5e231827301de041c70b8495051a116c0764ed58c22041c2814ed3877e342468881c907c2399473186790cde370401880371d823ab4146829901de097c76981710c1e1e642bf4ed38d1a017c6cd80291da606240d684631c2e09b41b7832304d6371c7524ed380be366c01481ad08c6385c03e826d10fa22046bf889b04d604e419182d506d53b4644e826d1d9f220c03d4e1780be385a766c32d024d3ade0148eb700f934460b7818d0052399473180450c6a10b428d805f0d1a3b2c0d78ecd04e610640088d1101ce03bc03d887d1b6a0bcc0a94d11835e0a3413388c105e63442766c63d0c6a0efc68484191d8a004401880f91d9a039c090827b0d653b360b780d1076e0bcc4ef4ecb80be18d40c680291d8e09cc20c8ec99d5a3b04077828d1c2601ea763c635077e) (ReplayFast.packedGroup 6 0x7046b2842f0c6a286474949fd838a045c4fe4d81831a3ac250ccd21005207046b2842f0cf2021424d80f31d9209ec6c0829505562862764c1c11aca10bc31e86351d753b160088dc09d771ba4752cd090d65227e079818d023a17944fd8eeb14c121160888ef28dbf144c016889711ee347c204818908c6028a0e0c1c100c202120e0c085113e0a544228ea50ca21a2401683fb038200ec431800d09ee23dc4468e370dbe362c33486ff10d51b7e328802d0a261b7c2044ea5913e21140e0808500c23a926bbc085007605c42f88d7711bd3a962428085052a00b41fd803b001a223471b84fe913f021442283fb005a227c02e8ea51b163ad616c8e749d5f017434c8e2a9d4b021444f819300ba211401683fb0076347c731c863112d37a643188b095b309bc75741479d6a051a44fc89f1cc6070444f8ea50c1a0f7c0428d8b00ba211401d82950d1a221444088c10dea099c1368de915b200b403e818906de0da43de87dd05aa145c37d8dd89bd337a40424ea5810a0174422803b1d4a381475ac88511193a9614a8084913f0214422805d005a0fec01d889f10c60f7c44b8d24913f144c0b8805d005a0fec01d82950d1a221443188c1112e1bd41338d1f027e09b40c4889e9c170174014803b031a03c470581469d0b05442f8c51b1a4e17c272bc2dd027d393e0cb8e4e9c17382c03e48459cae07044228099010a0a540308689007609cc13388c51122381472d80bc908b395c0e088450132398e042829500c21a240e0803b04e6099c46288911c0a398c3068ad988c613ea422c1c1013205c4042829500c2395c34481c1007600a413982671182231444d88911c0a398c2318845001e386c20b813f05ba197a422c0850076018414a8e570d1209cc13388c11b2a05c44228ad90cee39ee17981549cc7021401481871cb703bc7794e5783823882715c05d052a1a341378266926719a437f8933149d386e28a8ec29c2700d420a4e078a4a168a6bbce2b02a1264e16c8d77112e3774431863105a1070637281c091bb189443141878d120a540c3469989ee23120e0c08500c2021434c81c1005a0fec01d800d1182263404247a580760f8e0308aa28397395c03e41c18d3200b41fd8085093600ec4c988dd050a0f8c07a83df03361e940518479091a057c042842d043a072c0e085a30a4a35d62898c8691bb021407988dc93271a6401683fb010a126c01d80ef07c701841f148dd8d32021402e802d07f6126c01d83e28d331a6469081930052021401d8d2101e6017424d88dd1a4203cc02e826f00f51a660428d2101e60174014849b00761a644c983e28d330214690811d07be1a640c480291b020214079805d093600ec14a8d75017a1f74445836f1abe1bd26c0cd2101e609b46b882950d1a00c46688e169aeb0214079805d0052126c01d8295017a22346ea889b05ba2bc47528d8a95e314546ba4699810a00ec34c4aa3817a00344464699810a348401480f311421a6246ecaf110f9228602e826d00f60a543468e128d33021469080f300ba00a46cd849b052a02f44458aa300fa118c668800f085e18f435a4085810a341a1d8c2d51141021604b80850326063c7828db100c6381c04b80850326063c1d845839a9a0a9472d4085810a341a1a3c28d1c35021634c88dd1b0202146c1802d1cc63c142c18e651aa21fc469383469cc7237434c81d10dca391a34cc8dd00c61a646c08ce91c0d386616c8f2e9c0f074404b8e65008a1fc417a80e504e20c9c6678293035e357c7034df388ce197c70c469991ba36046748063012e3994022869901ca07246cbc2d90dfe3caa6c1c65f1c99360637281d09a57197c0dd4d0b8a26102267cc2d9064a0d22467c2d9119d23760e8808511ba118c2368eee91bb025c46e81d099db0b6419282d0949f1bfc676493d81de03e473d48dd84ea00a41948de083a3341c0e8809711ba064c6c148dd83a223746c1493b864a3bea46ec02903a2025c346826f00be26d4462885d00f6020c07786de8a5b0b6417788cf119a14b2410c04305511b7e23184fe83a3074468345838cce398a27eccf900be09bc77641d189fa07421a3c1770a26160a0e8c1d1068e00b404b88211e0a1b7c44b88cb02ee354236fc09706521b7a410c1d103a6025c4798d8111b907461a3802d012e0ca4410887d112e236c0e481d111bb025c1378f0091b705bc4654821812e1b7e16c8ddd05a21bfc7324347868e13f604b832509f90d1e79b80971a42064c014805f068e3b140e981c901f205bc03d8eb5027113f67428e64868f0b6404b40859a0e342c04b82df09fa1b7c0168517068e3c1404283fb0c9e39940228d050df61a6474e8df303910d1e327846d04ea365c20440858dbe145c01684fd0c9e025c16f8467010a10244808d9710f20d1c0a046df9a161b7c08388db012e342c36f8107104234c419384fd04e20b7c6c68d3311ae35fc76448db88fe13fa410c4fd0dbe342c0838ef28dbf13f404b87c51a160b7c0428db1076209c419386df06a234cc1a581890796208428a88da9043342c042809709fa20841d848db8c1e089a36fc09709fa021401a864f0f8a237449d841508c63682042c4fd0c9e025c3e28d0b05be00a40c9846b04ea1b7c193835111b6237444d88830282021428a80ef0dda134c3078a4e8dbf11ac0e486df10ba)) (q (ReplayFast.packedGroup 6 0x98a30ec035024e008c31d841a833b08a4320861d033a36bc16e82e9133106760ce88008c3b191c320878d14321d9c0cec32b0d5626720bdc6fd1221049e00c8035083618d470980330866142c680865f0dfa067467e82ef136e007416e8e3913fa05c409388d1126a170c0bd8dc9065618740524cfd806a106c32f86350c96384c0ce86fd05ba110401982b113fa33f43ba8d8d9bba255438f4d7d80660ac21dfc7f10cd20efa6bccc33156e00643398cbf1aef14ec47543899c721bf416e838905a135d628d851f19c935ae01d8e5c9a77226c4464d3785222bee0308266956f1a5c6bc4813901e204c29f4491803a0064724419d806a2adc57d803508361054019801911d606742858d37092214fa69bc80f06c925ee327897a95f72bec4db4d2785e61bfc3a74c8799d203925e8c43f02192bee372843f1c252ade680841494330be4400878d0ecd067601a89c71c260674680474190060f846848858833b067400c874111d719cc66c4741833a28643ba86ff006a19a43a0817711d61dd44fe82ed1c7237744aa8c870f011d0601a89fd136e0b74344864f0f0225544ae82b70b82001409f419d9c2600d428d815b02ba2f4429e86ff0cd234044fe819d122a10746ee8dd70e820b746b582d10fd20c8c1948e608e832f447098d010a7a19a437f851b006a27f40ce8915083a375c6bf853b006610fc0ae815b18661d040bb85e503ca2afc2628ab68e83048c09280191d3a0fa469d8740833b14ec70980331a0210fc5e8853d02ba056c28d84350246049400c89af1d3a31a40ce47419a4e0f0a0cecd63135e0fa437f819d0bbe18242b185651a760f0c1918d271182375416882d305b204a43a0819b15f506761f486ff044208940c4819d033603bc16c8d3b078634dc1918e2e9a771ff437285a30d2635e269bc00300020f0c1e38323051a35f41684d2786461bca5e8cbd1136d321e325841a97a3384c2118e1317a200d431b841a97a310fc01986d715df1bb44014a19803233924fec515138d24ee24484770b45248e33b88e9808a33620e8c10d055a0742158c6770a7a359421942ad8562091415648cb80ba34da2f8c5f1021a39bc0f1824f010921164528d87119d17c6042810d1196021408681b70076078c14b85f11b160bd44228061018521163f8887111ca0cac1ce45f1810a00ec0b88e848bd722a443880a68a5b021401d802d02e217c40a888a907f601742df41e3821a23a40f1852d1cde35443f882f10dfe24ec2f88dcc8a5b043447481e3064a2114042849b052e06dc2f5852d1aee34ea474c10d010a199c3148669085639bc28d82ef065639520f1c10d03c639bc6b28d510fe20bc421785f11de218d431f8e9083c7021424d810d05de17ac24288cb047639040b881e2919722a444fcdc9070d17ae08682ef010a06dc01d8845005a0fec24d829700ba221473985bd111a25b44528e1f017208ec0ab80ef02e2146c6e78d8b0c1a15f43f786ff0bd52116042849b1c4115766d188b104090efe19582f10dfe373477d41e983d20daa1dcc9590e3d070601485bc822b0f7c0e2819b043904360e08e6f1aa2043413f811507f600b428983b90ca2157444b88f7081211b44228177077d157634486691dbd10b63448061052a09c413343bf831e04ea1dcc1c11aa2045413f810d1aca10bc33c863d0c6a39bc1df848509fe121404282950a26349c07781110226063c0bb83b90d6213ec15587d5109e1dd45e843bf8382354408a8513005a09fc0868d65085e18f431a8e6f1a4e19a40428193085a03bc0788d8d05b21bfc0a083bf1bad10b60c9805d05b2050444e888311d10ee63bb85e707a6159c10388b9123d045613f810d038235942178635010a3934014805d03263a4c13a811500f62bbc72d411584fe07046b2842f0c6a3934014810d1aa2220408a889b038a05dc465427f838235440428d750dca021424d810d038235942178635085a14ec6a88d2100520174079889f0326071476a8115821a064c01481c11aca39bc3348d5110fa220420e889b05b21bfc09c81411c36157400986ba821b07046b2842f0cde19e431f86351aa239bc69386690dfe04541fd802d0a2627f41dc86890ca203ec435863310f236e44b484091bae118c23683e109fe0444086811302ee04ec09f818905aa0b743eb873106e61e4c13f43b9838239bc6a88d65085e04544fe802d0dfe19bc4918a191b1a0ee4242855b850a156a1dcc08500ba07047378d511aca10bc37f81150c7a18d469386691bae25a41dc8962943318fc31a8d27010a3a3c50c84ff01e21212491c1c11cde35446b2842f085a18fc08a89fd005a1bfc337863d0c6a349c334808501de286474a8dd7022225a44b1805d0773372401683fb0dfe19a404282950772248c3ee8e9a943318f431a8d09052a1a3435886b308c636ec24249fd8a26321c042411594323b2408a89fd1de53bb60c4821c93fb02140e08d65085e18d47648e4d00ba39bc31f86ff1aa2349c334818d01e205dc776841d1bae3bf479741158382359421786351d9219bc79b8419022a004c01b89fc9e6f03bc04281c11aca10bc31a8ec91c9a017450c8eed1afe3caa797c02900fa3adc440851511361f5c74c4f2b80ba1a2414a8f0184e6099a776c18d005221f476acefd00f93b263728a18830f03cc01481869433) (q (ReplayFast.packedGroup 6 0x1c0c20d84631276116421d84750a960f9c072840b1092061c36b454b8052118c0e286ed0a96046c0c382bd1375152e0e284910d123b5a22cc8310b5e0882010c3df02460084009865f038a19242a5854d08b2168c397857288b31a1c00e84590d2e1a4c67e827308d600a40c380e501da03bc1468e168a9b0cbc3da83c28a97197c3ef87af083611642d1445b840203ac3428425038a197c222853b08461bfc01981631cee0bb418d82fd07d2116c0128011081e00d401b854d04be01742a586c90faa1cb43eb884f08d609d416c83451ae22d7a364c6ff0cfe19a46a18803053626e41e2454b81e6017432187270e4a1184360843b0c1216ec1a2854b1ae211ac35946c18fea191e16c86c088b7080434281c501d6109473b83e902c60bf418d82ed0cbe111429d8033045e1f5c2b986471092106c36487270fea116a364c67f0e6e19a41718c010db9191e0e2865f04021a1407584251cee0fa42b9822f0fae058c176853b0ee208840cb86c905aa106c22dc65f0e6e191c21d845b00451b2637f82cf1c0225b43a686bf8fd2369a2b9c8310c120882117c2010d0a03ac212803307b6108c29d85730d7e0b6437f81c50ee2058c17682cf1c0225b43a6874f0fd2189c11746bf81de0b6437f86bf00521b060c989c88d7f197c67e8d790b5b1b94245457385b207143b883e708160fa44248609043a15cc17681630786048c0d58cfd0246197c23b893b0f72124a2b9c6ff059e23447008dc912da1d3c3348d43181634c2205c65f154d0f9e0e28345044a0c843d143db8a6e03aa1a2c1c51a290c4e2b18dfd08050ace5178e82845f0ca416888d11b9226d46d886f318163a0a0fec5111bfe31ca075c03307ce177c10086850ee210d40fe805708a603ac4758c190ce63594117884f10923a0c36e86d7051a1a1c03081710ad62b3c48a86a31c6908be376801b1b361a3c32486d70db61d542e68d3d0f362ffc30940eb8d0a08040fe805708a60f9c21a80eb0dd2080434280570936011466c86790c7a18d41f3884f10aa21243628c6f15a2331c37286c90d662f640688177168e085c68b8aff185e0d1418d828081d7177c55e86e9109e212465986bf0d8e1b941178d9b01de336431e86b10d66118c245826d09ca24246bf80eb1c2d07f61f382010d0a0acc2298259007e23ac6728b5d0f46213c42a88490ae6297c0fe8abc85670acc189840b11d6359410084d307b5102e1f382010936248c2058b95109215ce26986c514d1102e374879286270acc1f385df04021dc421a83130936248c20585150ac5102e37d8669122a107436287488627080447583131ac90f6e0b889e6862705c428a8ac28567080452f8abd0566102c1f382010d0a1ba44278cb109ba1b9464a848b194e03cc38b892317ee0c7c3d042b3957a0f9c100840b0dd2213c42a88490f0607f66588c5f19661fc43d3831303fa0acc37283db11da21ec65385ad0f8d102e11788ea87cf102c019820107ce2af42ab8ca68987015c229440b899e0f9e56682010d0a1dc40198caf09a613145338ca100ae114c20683e711d6336467286e909361b9436286c90c7a26dc6628bd71096210c15e80d10d6628645a2822104da345c0c480811c221d321f3cacd045f05c46b242018ae615d41008d01006632bc4ea8771045e306449186690d8a1ba436087910ca61bec4348dbe845f32bc2628ca109a6299c566849b11d619cc1178d3d17ae1b6c1488f330d1d08be65e809302562bf2100c22f006615cc21a8d011af6130c1f384cf04010f9e1f38c1d05e634721f3cc690f220f9c475840b1ac9130e6bd8d01045e00cc2ba85730ee210d418d8c690f22367432986fb05da19a43a789690abe15246dd8201098600b42024201957a080462f4dbb9b760f9e24d83e69b7701147828d5719b219e41864d9d91d601241858d649af708bc01985730f1631a6267883f18bd08be01985730d0a1dc421a8d01089e08bc3c38b6d8dfa2db21f3c517194d08be11786e9064223ac33980491aca17a41f38c6905ea0c3460ec4cf183931a61ef83a90db61a3c23383291ba10f9e36b86ed0d1d08be19087911096214411783e711d61b7402482bb054e0fa408f8c6887cf126c65984e30fe2297c1f3811f07d108be0228c1919b218d431e8679099e329c6598cb10dca1fc438b86b307ce2fdc117825e9a2f0bb40d7814502cd31a663484d103fe2af2634c4cf14bd290e2dc87e293831a3c338880f1381286609080f913ce299c1008a42938f1dc439c81e10fae1ddc380499d85aa04fa4ccc51b11d524d6031861c856314f4672424f8c3a018c09382b10a3635d412781c502c9093e28d8ce511d631a412749119afe2542158c6ab006a27f420a841b086a192c32f803305620b7437d87750e3e15a43c6c87512b91aae01a8415006a187402d806301de1aac088878d051a0a54488867300661bb46ce4911900600cc6a3841a8f1b00d44fe861d00c60444043805b01de1aac21a8911111a00ec05c81af126a05546da89150f1a159249ac1110c3a018c077803b00b600d44fe80870d56244444680bd18d219cc24c80b9035e230417689190bc6159448b88f9138e00d44fe82dd1bde26da48cc3e91a86200c3458d170785244601d8d95123205442b281af0f1b177c2f18e7c8d5700ec0db82911bf6054231dc0611af6) (ReplayFast.packedGroup 6 0x1a1410080eb00661094010815b00ae114c211805b018e245c44c89151afe36c4014810502e2034422d85e3071e04ec28a8489134a2a2453f8215083e0c6c552814b0923017c4314489820a36c402b8488871f03440828db100ae05c40c4838f0b92086c30984890b6214543cd8aab15921d644118aca871f3cd4190838e89131a1422985c90816184c01b85890a7e1e2412f82a3112a0a7a22dc917113224546ee802902e21dc40ea865f0f061e4c22d845985aa293a063c1710ee21354063856a883f08040758033004205c40ad838f031200a434284530ee210d42f18b950e1a15ac5448aad0eba197c48a8917154a35fc44c837f02720b5422c438f9e6a107c2f18b95151229fc3ae875903262a9456a838f07bd107e1278a7f099e29ea063c0ef1b62107c2f1810502e21dc432f87830f260f6c06380ed0baa07240b0853f05ea22a445687051b9225b4324874d0d0e1fa43f88e8304e6118602f8a8c818f04143c987830cbe177c6d8802901de1dc4068824f02720b5422d887d018d116e1468db51afe107422c82f502a605543a6838d000e1fa43f88e8304e6098a22cc28d054a0a7c02f868d04be099c01b826d0461107e2f185df005205c43b88897113a21e46da8883123e13543c18161049e031a0b0c1af03920bd40a940c780be136c03e405b82b636c401480eb04021a1402b842308a603bc01080330ee210d402d8011018a031c0b085df0bc6107c32f8783049e116444e88830bde01f222ccdb1049e00a40b884590271093e0c48193049d11666d880ef05aa0b6432f802902e20fbc3eb82210f3e062429f8e990ba6106c32186e108c619a403e8e111a4d107e3b884d5122e22640ea424f87de08820b0c01100b600a4010820102e21dc421a856b122e22640b081d585ba2bc20b0c2010d0a015c229865f08361a14100805708a6197c0108171086a1dc42b5891b1106243c48a841d005203bc231807f09ca09b4139826f0fba1acc34786e90d86349c3c1415b804208040b8868501d610940198771086a179420f89151236245c48f8db51106226445c8e2902b603bc02b845302c200a40c681211dfe081415e865f035e3b04076841b00b6118c5b541618d0a015c22985e502e2109407f8063006a1874244848b0dda1b940b085151d0e2b120b0c7930f060f6c011850b0a7e17542e48a89036612420adc02104021dc421a841f122a36d471485e502e21a14075842500660f9c6a08063035e17540a8800102b6187424481e50339056e48b88991236157c21a84530a26100c68f805508c6260a010c20101d610940198771086a00842f281770ad6246c2af888302b6093c1f381d5084605820eacd4103aa179430a819c87cf05dc2f2818d01f227a44ed85c91dd505860bb85e502c217940ce85c903ca21242d783e7156613744f143e789a61b144f7416182c23a0c424819d93d2134c55f4161936235040b081d3070a34444cd82f103390e161fd8aa0849f056c100802102ee179401980eb01ea278c4f484230a76126c0f286151092213c74185af13da1a844f0415b840200840bb85e5006603ac342805708a6108c6be853b02b6047408f8253057a1e845ca8c3303ca2afc54a849b05223ccc6a1415b81d6080434280570a6e14ec211845300421094019824f003a048c0ad80ed057a048467e848b12761bb437287fb0d2a1b5a127c2010d0a015c6be8453004205dc0758425049e094c18d812102c601040e982f11335093e100868500ae35f4075842308a603bc0108177086a1dc42f2856b123e22e448d8883122a10742128033172a093c1f3818d040e08141bf83850e990f9e02080ff07b5093e0e986ff0d7619a46a185831362018a045c11b07b600d4127808b00450f6e115899e845f35fc546418784e608ba0aec69308c1026e14683c3064601843798918804303ac29e82010d0a026c229825900ae09240168513004200cc3b8843505e20c1c5148c1b098e1344189409b82ba197c01080330ee2026c16a87270e5a061a159c029032603cc03e422f88d637820c3c6ff05e20b3c33f88d11c02199c31386691b9225b4195882b0e9a3c143f482b281370574010820101d600cc3b88435045e2e541ed863f0c861be4178809b0bbe212436b86690e9e25ac4b188751b0e061c2b1409b840200840ae822f172a03ac01983db0c7e190c37c870307ce0fbc17887250136089411080570336067c0cb853b08760ce41b58d7100d61184517847481370804010815d045e2e54075803307b618fc32186f90e060f9c1f782f10e4a197c0e18161037a0ce41b5836d013608240798a2d13be155c51443e785e21dc46768e0112da1d343f487f10dad0f6e32f87370fae213c42887cb07b6058411082d9064a07e454d8bef0aae2fc21edc2f105b22f9c2678bec845f08043b884350f26178c37f82f11e1225ac4b188751b0e358c0c3c56b02620b3a0aec02104021a143d0831f1726145416e82f117d100863428201006610d40e286ff00420b7428a879b0f422e4c1f4831f02ba2fd42678bf882bb1dc42ef88490ac60f0c48a83231e1d00863428201038a1dc421a802108a6144c016825900ae2e541f383e90bbe0874189846308d2119c495819a80431a1410080eb084a0714019865f07b6108c29d844508b6004c00e812302ba08bc1ef80210c86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2384195837d072a1fc40bd437d82de0bb41788ea882c30b7437e832b0726233416840c182c201b4305860f036a0df414b80c110e223941958392884b0b6c7078d7286fb0df4307441f90e222d2207c03b079b19cc063439387260e6417682ef05e21fa43c5899086fb19cc20780c682c301b4097860b0c1e126404280f5093606d433980d7085e3a0401f816f13ba2a14161811e80db04bc305860f00da126404280f5093606d433980d71b1610bc740803f009205bc17a89dd15062dcc08f406d8c1e0f34097860b02c23424327806d06fa107c2338517005a102447b8da30dca341c211c0f5036a261a20fc12f1c250df6036860f079a0584684812f0bee182c301841f006a0df220fc48f0a2e167c22b8085036a076c59e437d80da183c1e681611a12206c097860b08ee0df4372838386ca10621bec5f70c160e0c1be8411897a19cc22043838c1e0e0c207c03b1c850e0e305837d8dca04bc683406d8c1e0f340b08d09103604bc2fb860b0c06103c23580f9079a0f2c014806d0822107c1be80d301aa0e0c1b382731bc20dec582437d88d627e452e835d06ce0df41398a08883f03e40da811d1406343c0bc89f8882303e4042811d14a901b607c84950b3e115c0368085023a27ea207c18d0c1d102e37e8d5c830b06143a142158dfa3c2a0c5c2dd06461bf4168416182c202dc33980c70076183c0da860b01ea0f341e585df052203046d188b103160b540d5836d06e60c8c136863a835706240b782048317182c3078161016e0a44060888d1baa19cc063818b0356293c3ff41ab879621620c5ca4f0f15019e00b806700ca381c4754161825e182c0b0818b0dca05ec37d8d2107f6194c433418b82f61bec372818b128a250c4908d5f042a148414981aa842b19a428d89310a6106ae31a863d0d661a3402f8d66831739140bdc52f12450586307860b02c21b9408e8297036a03d42f88523055a27fa0b0c60b0dca17dc30585f102c2115c25e41618c1e0f34283412f8c16183c2ef843502c2062c07a849b052e03046d1890909ca3404372846308d204bc1e68d090a0d04be0c581610c16126c019857502f6213440d812e82f7183c305818b02c2126c14b80c1111a00cc6ea85750ade06ac3f88d7d093e05ea0c5c56f0316248a108c4750403366c35841ab997232b4633870f10a5062e21a86cd1a0105862b7860f0ce623ac67380391c85056e08f82bd0db904be62e8c630e1e3192075c635025d035e33980b7034a031e2988ce6816f341c2b78c1881170b0407f846b07ad016e32184931521015631f8ce68043022c02d8201004205c40198771086a015423184450167144c0168dc5080501560b880550a2602da02ac05502e227f405b408b80b6056c010820102e200cc075868508a6022c05980c701ae197c3c1841b004a00d40b08873044e17540c481790a7e162428481ab0fae1e7c74c82d5112e37745274161804a0fbc1f481931c31035e06382010066008402d81710a2a02da063c20101d600cc010815b00b61a14229808b0166108c0b88425081e10340c580c70a2a27942688aba818f05c43b88783018e084443984110baa058417a853f115a142c4b6874d0fd21fc436e86d70c8a035a108c78307de0fa442281611d3a039410f8069106206aa063c1710076031c1f783e9036e21140a840c780761e0c0b88873044e06bc2ea817902a202a445280c71b0e0ef46d38ccd149d062e0b8819c816705c42f1819c81371cdc354864881170804010868508a6016c0ad817101d610940198771086a177c2e4856b122a245c6da8899011600a404d80b31b1e184c2d285890b6214fc3ab875d0eb202dc28a850f13fa197c74c80110326062c10889e300ea2aca108c21113c227bc4f6846b08ca171c3d387c90b0a25fa108c0f3098e03940e482ef153d02de4f28abb098e2ad2059c17110aa08740d78151007605843c1851513ca134c55d409b8b9205c40c485b3027604e4309851505aa213c32f87830f3e14fa045c201004205c421a87710bbe15ac48a8db501d61724342842308a6016c0ad8425006600d404d8935007605440d780b3043a16cc3098849011502ce42a83210e1a102a04dc201004205c421a87710bbe15ac48a8db501d61724211815b084a00cc6c7884910aa022c10a8e9c811735fc6da803b02aa054417681af036e026c1e3405b82b6008410081710d0a03ac21280330ee210d4077805708a6108c02d803b01160a3415e811b0d56024c231848b016e177c2e482111b1e15ac48a891b1b6a35fc487815502a235ac27282ed093602cc48c40b7807605c437680b702a20e3e45488710437018405c40b7835e06dc73e408b807605c43b8808b0bc615ac48a8db502aa054417681af036e086c54a80b7157d086e2e4821b0c260f1c2c685890eb22054409408b82e2022c1c788490dba126c54986c715810e3e0b8838f036e0a44540438f82e21dc41f482210312107c01480c70a2a3be426a40c7818e0e3a20fc17101261aaa1c7cda70dba052e37287d4818f05c4401849b052a2a4a045c03b01de05c43b881af0baa05444548db510e2245426a87830f2614fc2cd850b0152022c087805d0176126c6de405b8402008402b80eb0d0a108c229815b02e21094019843500b6031c48a8db5029603b410ac1af03920bbc0a9414b886a) (ReplayFast.packedGroup 6 0x257a1ecc52f0ec90e4e4078671086a15bc2ba87690eca0bb41ec41a3834612642978ce51b163404734843505f50e46030886285f70bbc19e41a3881e01b2075c02d001901b60db832b0be6029c316888b1abe20aa003c5df0c1e182c036800703461a3c075878b1ade22f45548741093205bc01d81b101ea01840c7855d02d503ae0d1806d000e200c305860f01d603d433983cd1b3e350c0b781b105e60a3424c82fb1b6d068e00381a3016d0d2609283908347182c0d184671a02182c0d182eb88ce0baa0d1c0070346183c1a48db5079a0e4c72043498c1623dc1a48435070a34021a4c8f70c16183c036800710060d241f08423082a1e443eb8858884723dc307860b01ea21f41c785df000e068c036806106920f842118411126e22c42fb8603006a06ec07a88030c6e18e41cb87cd05361a2c353826d079a23ac03381b1007e06ac08f809c8847182c00381a3056e103c30780f500da200c3de86a30d3621643c8841503760e5c1468946882b00b428b80d6872f18d41cb43499006235c0c782710691104632786511a550e5e31b86d886930b64194835106921ef43e283cb0f222162187c6ef1c510ade24c85a6834701b400388030bee182c307851b0ade0adc17580eb01ea068c43e830f071f06340148c2a861f103c07a8035082a106423b830f093235446a38e2903620a341c7430f8c6e18d407a83650db210441468e2903620bea0d1cdb503450bae231846b1c250ade003860b0c1e177c05b851b056e22cc07a802d079a14bc0b78e29036222a445282050abe361c06b8135149d0ade6ca81a39c520f320b0c885110103ae00380b68013366c20d400781d6001c03685f70c16183c680810d00120adc0b084bd0a4218d4187816f0832063c16f8031006a00dc07c81a314ea276c77a82ea861f01b40758d01021a182c2fb8161097a074c15b85210c6a011474b8164856f14bc28d80090c1e365c29840098c1617dc036800701d6340408686fd0c1e0adc31e868708ba031c25e816f0012148215bc6030c1617dc036800701d63404086860f056e0c3c1cb8635084e058425e81ad0d0618d40dd816f08c60634014805f16d622041dfc89b1d95058603680eb1a0204341cb863502c10e5e30585f700da03ac680810d072e148466c84bd001e115c20a43978c1e001c063816f018e1bf434680098a5e19a428d82dd05e6052c4698e01115625b40aa8d27000200242e1871312650c3e15b800701d6340437e860f0c7e031c16e814b11a622ac1878e291c82146c1c9c2f3093d0c3e31f817b0a42149438542b78c1617dc036800701d63404086860f0b3a1af43e684bd018e18e4383852102de0bcc16e8d611c72009468687288297293c167852f093d03ae003860b0c1e145c01680eb0d12035c47b890110f2052c32983fb018e359415886670df60ada075c02d000e145c32983fb00da182c307812f01ea126c187889711ee102414a80eb1a1211541c4c7a5018d0c3e097849b01ea368c14a80bf01c206c43c588bc825f0c3c0978896861f00b428b865301d6342409788f708121154063814b82de395a097c17b01c3194c1fd86fb01c103ae16f8b6081af19442338408800f001c3c8806d0c16183c30180d70cbe340420c81ad021a0634014800f08ae198c24a87d501d61ce406382d5149e05bc46985c1061d035e30580070f2201b430186e50cb21f5469f80eb0e02031c097858b008a33642b7810d019e22fa003c7910c16001c0a580c6800f086c3c8860f01ae001c01d817b071219643ea8d3f0e72190c16a8a4f11a237244c286b2871300041fd86510d120e2213fc7d501d5035e13f80d687130e240b786ff05e624cc39f82d518250e260b786390df21c0417989330e7e0b54781427f8dca182a097c06d0c16126424d827f008a15bc66c40d78f22182c30785df0cb21f5407587391a7e0b5438082f3149e2344469890f1156035c1c48435006615bc0978433093601121c4c60f1c4e06c4290851b02de0552097c4e508c622fa06bc0f5008a336428d815703de0552060c659138901b6307806d0f22030432f80d70fae2b6c075873905e21bfc16a82cf11a61704097821b9a0234aa097c18d00520c3c0b780c681af04bc060806d0c16183c68080b701ae34ac07a81b5031e068c08e89f0825f01b4060812f0c1d058622b81ac825f197c6808d2b035a063c014846309f9030603687910c16030424c812f09360214022856f19b2052e0a580ea825f01b4305860f02c202dc1e680f5036a103c17a8e41115221c4148821a818301b409780c102c314bc48340c18c1e030421a860b025e341c1e682f51c8222a44388422825f182c372860b018210d403687910c1e19643ea816101d634fc09787010a42146c1df437d9b0e23841cb41618f22341c1e681b5081e0184177816b111a365471340c18c16183c2ef80c101ea058423385ab0709058630780c100da1e4432c87d5025f03ac69f87390df21c0416a82f1059e234c4558e41018d03060368791018219643ea80b7025e34fc39c86f905aa0bc416788d112523912097c06d01821f5432c879115bd030630586e5016d01b609780c11a0e04bc060806d0c16183c2ef82dd02c2085446986e506f9085616e821486fb22dc2e0837d1a42145c016813e86fb03e46a54161852605840d783891b0e)) (q (ReplayFast.packedGroup 6 0x123c300860d000e0c8c3798d7f11ae06441aa823e832319640c8833f07ae190c0f3831d0f2a1cc20c8c32307961ef426a8191069e09bc051817d034d06460c48191014513561e5826d031e0d3a0f7c1b1018d06a600d848f052a006c157854d091e1804306800709aa06c40d481ef0a7a03c437183d7136e0a1428b87c117a507be2d087e506c60d8405180f1031a27ca0d4c00700361b8c247860d000e006c30082af09aa06c42a681a907ae14f407881ef050a1f0454b453d855e001c510882d103e287c5118571074a059a0d4c01b055e153424786010c1a001c2a583610a7a06a4078819113e5153627984e90219152e247860d000e006c30082af09aa06c42a58a07142e15343f2836313e601e4051454d8f561ec451183c90fd60c022a5c48f0c1a180407880a3034e0d8a26ac9ff01e21b8c24284d50a7a028c1b187e50f620ca4585453d850a1f940f387ab0f620c641e444d596260f5c3e08284855f123c2fa860d0036001c14b81b509aa20643db85a103b614f4157832b161514f60ed81b507a20a5c1568b0c89ab123c2fa860d000e006c26a81db02f21fbc1e8853d091e17d43068007003613540ed81790fde0a5c1578bd515da04ac54c453d955e31b40958af889ab06d43f783d1052e2cbc58a82af89aa0aec12382ae83c31c040f0452988a23bba291c16f1c72063416e80290e51146627984e90109127e5918b29093e2c92287c7b7103114263d58818894714cc2bd449f8eda338a247c447091312a404240b78cb2168c3e786910d61006e00d80b68383017c0e044738e021e1c399445b8392146206cc19b01b1100632b81ba87b30b6c699437d85e21fb41be8efa8037006c1e643bf88e6128c34b8db28637114404c41a388a2360a067c02d077d006e0d1840f0bbe006c37c831b00ba00a41ec83fb019e123c30680f308d20bcc2de8e59114a085e0e58154819f0f641fd831b0052017420785df019e37a424f40cf87b20fec18d802900ba068c73a83d90636183423480f30346146c1fd802900ba006c37c86430c7e103c0e580cf08021d1444285bd1d6a04b444088a511a601f403f823b031209b41ef8e52819f183423486050aea10ac0678ab513c204d410b8a788803183430288eb08d203cc4f58ab91a7a033c36d41cb87f600a409481ca87b3103c0d1801b06363404014805d0df218e431f80070bbe06b420c85af001e004c00888eb085e146c2e48499094e12c424780f307b210ec014806d0c8e108a1ecc2f30ee60b7471c8e751c0218ac4b68d2686370c6c00d86391a0206ea18dc01b0346103c1fd802d07b20c6c37c8400883f23dc6d5440191a222a478882f302d2293c1698e391c820f7c0cd82d506461f741b643d98346103c00382f307b23904376860c87b300b41fd88a9063701842df42b3830602a206bc68f0c921a0432c879d0a2e0c7c18d84008037001c06b857505660f642b888eb0036107c01683fb0ce61dc4207845b0d1e1924030864b0cb2218c28b888e88b7116c1ec441f8dda34821ecc0d70ae215d41c942b381ae15c42ba82b3072719cc253842a8567017406b85710aea103c2ef82b7056605ac20f849e856712242fc860501ae15d42b882b701e6017420780071102223405d81b70ce623ac215800f002e0064258850d0dda1a3c1ec8cd107260acc40584230b45035e2ef80d700ba00a428488811166143c24f860d01e601fc235846907b1127e0d8816f01e2127a290c46b19a1143e06b802900ba068c207826f04e60f641fd812d11a61bfc1798e591c720b5432c8cdc8a170fec75a45098912035a27bc8851b35122602e81a3081e001c2ef88850ce60f64376860d094e205c24743d98ce61a3c6cd8649003600546b088ea877f194c28b8406825b0fec01684f681af068c20780d70af604b446983d91a0104b621a82f30dfe103c5278e3902d20b540f089750cbe01841fd802d12c224041c2844681af068c17986ff081e146c2b783bf114a38a40aa860d09122344527816901ae04c40968129033623dc4d483908913146c0d186ff05e615bc1df88a51c5218342078155000e157c06b88d31bba25541ec89b71a56193c3df877305ba1c6a1ecc3fb005a018427b40d785e61bfc5278e3902d20b54098812d1a561ccc06b87dc877f103c6c38e391a560fec01680610b79068e33883bf0f0e1c040d1880f07b1068e0d1860d000e0f441df87010f0e0a440d886710ed60cac6d28e40877f068c30683bf101e103c72143bf8346001c1df848909fb1ef43df87c109db121428343bf834618342ef80f1036200a40b7818d040a0efc459449f831a0812247c0f1036205bc0c688a71c5112260d1860d0362103c244851b0ade15c437e848f179218e4726865305ba38a428b88a511f21c82247cef702ad12260d1860d09121dc42ba849f0c6e123c726449f8ce21b5c0d184890aea1834274849f1c25135615d83f6893f1dc4247c6fd005a145c16e816f1d461c72244c6710a5215ec27686d688ef119c493446587f600b4378838488b71bb400341a3800e1bb40d144418f0e1dfa219c77105da376c167442784da01841428291064e255a1c9c3fb00ba03cc0158aa3051a1b620d1c1a3072634041c98d9b1d8e198a211c32d1c9d0e4e1c9802d07f6103c29788eb1cd2194c28b82dd0dfa15ec3b8871f12e6) (ReplayFast.packedGroup 6 0x175c5dd81df106a1eac5f0460f8ce61b6a306c4a70db5182e08b83ed058918162fc86da8aa3154400346038cb23092300cc7905762f8a2fcc0330a0917de593883f167d17d60db81668bb306dc15843d38bb20af415d83d3149517665ef8a23058620fc5df45d584ae094c386877914e20af45f145c787ae0d7405145af89d213cc2f845a7800e156c6c784848b4b1edc78c459b8bb6176436e437183be0ac217ec3cf05fa0fcc5dc82c5052203fa17ec2fd021e0c0e24282ff8a0a00cc28042fd821e1bb4032c6e9064e0a241218065030605f40af80e30522287426984e1179600cc5e042899472134c2708c4b0066311a121c68f066a1ec43db83970d6502063728081009208e2104c017001e028410480a481030204181845f05f906ae30980068103166c17682370dca23ac2d282ff0b4e22a44418dc9181622946c38a4f05aa1bfc16983230356090c124824508d603cc08d827305120204506818906e212520d5c5a505fe0bb411b86e511d6169c4528d87149e22a46e48c0b1b6a22c4030803b0b5e171c0cd80f505ba07ac0d585e50435171e17682370dca23ac2d282ff0b4e22a44528d871b92302c43880610076171c0b584991e65171e37f82d30646293c16a83df06da1bb471c87d68b5f1bfc16983230dca06bc0d883df0b572bbc1e245a78a3600ec372815702aa06bc0d885a71b92220c60583df0b56066c1108171000d16ae124824508d603cc08d82731dda02022d3c6ff04920914468896905a60c8c19483df078a1fa4401874d0eee001c11082250236066a2d2c2370dca23ac2cfc51b1ad6254c454459b8dca19d434b84b10db5049e2358467024d166629a8922849f0634127458b8a2a3bba2c4cd6d11a10ac66b282b08b0b12640534577836e05422bac437070915ce016851705ba1bf43df8dd88ae3001c2bf456f800e15da2b5c17b0c7a190c47480c70a363b922aecd0502f5155e01a81588a97066c1134543800e1e4429ec3e110c10dc62da8370824f00d4093802289f31d8c49144f191ea001a26ac0290a85127e40e8732891f2fac05c44318ba6077c3ac43f987f229144198a4887f320fc41a8a6c87a720fc53741e583ca001a1dacd4d1a810eae26f84cf149a00cc52a43a984a6095c3d043a78ce6339a1d2c03f03210e8e3388cfa87430a343458afa873f10d42318dd108fd0e262578d308667118c280433186621684199433b945e3a72157c7d706d90aae28f82f51e11092e4018d9e846b018c15284b901cd07ae1fd802d0b7d079e6808d2083c701146a041918a5e33920a3c49903c502de030833a80f30114073406f8b9612f200dc6b507ae1f9432c400780de006c374800680df111c00d82af00f2153424786010bea1834086806f032202dc0a381e703d60a141eb80a30d6a1f4c0cc86931c0d051e05b83fb032201bc00d82af00f21534247860d0c6a196411a8147050a028c0308189005a145c0638e6312c9051e2478635046a02dc00d82af021a126430680c700ba051a11ac039007614c421841eb821a079c14286b50c7a10c400780170141079e1fd80f10056079c35a818d1141079e24c863d052a0e2205bc19100360abc2a68ce080df006c00386e30c1a123c0f380f1000e0f4c00d82af00f201bc2a685f5136e02dc0f582350496127c0d88ea684970f4c12581dd0a6619f43b4424b82f2060c194818f15e508d614a830103620ca424f83af076e2e720f7c73d0de507ae05b801b0c1a001c1e982af00f201bc2a687eb18b6314c6718c6c816f183424781e701e226dc1fd801b055e153430085f5000e07ac33488150b3216742d087ab016e0f5c32986fb1aa507ae0f5801b091e183400383d3055e01e4037854d03de06c424f41ef83d60abc2998cde83d7006c247860d052a001c1e982af00f201bc1de83b506522e720f3c60d000e0f4c00d82af00f201bc2a68a3d14761b8c6718a4080f313e4278810c80df001c00d860d091e0abc2a6806f074e0eac0c88079073e180414a81e70c8607bc0f5870083cf006c2478191052a001c30682af0a9a01bc1d383ab00f20e7c2fa81e703d71fac1948bae83cf0e9c1cf83a3075607ac0ee85330ed21dbc3c786350c7a079c35a41eb82f20ca40c78ae480f307ac1b18361014603c414a80a313e6281c03c8a1683d70f5c142829501e2288440f8a2280df006c00386e300de0aec00d848f03d60aaa0f7c6390d621ad43d687e506c107ae1d2806f05760abc1d083a90036153430680070496091c11a83f903de07ac31c86b106c21ad20f5c00700de0aec306824707f208d412583a5055e0e841d4801b0a9a123c26a87670fd61dcc5388b4b01e207ac1428b0106c60f5a0f7c48f0c1a006c003864309aa1d9c3f5877303de2d2a26ac0070ae21e743b743a580de0aec157801b0a9a123c306800703221964155824707f21f7411f833f06be06a632187368323006c371800680df006c00386e30036123c14a81a9055e15343068007032213541d2806f0fd61e1c18081b1104a2c42037ca23175e03c4194806e89ab123c030801b052a1a34157854d0c1a0f243f484d51112123c30688c51122152c0d8853c8a97123c030801b052a0abc223853d021a00ec24c80c28a7b14c40b344d5852a1a343798b0b142637c40d880af129a1b2c0d3c667018d064600d82af0a9a))) (q (q (ReplayFast.packedGroup 6 0x3bc17f4261890a171a0fac01b0fde07d441f832b188907d612a827b003609842ed81f507a213dc30541f5803609842ed829306562e7459082bd146207d427b4019803a006415e82ad01c9098640c87ab107e20cc1958c4284ab006c3f783cf064e037c15e82b9055a09546228b63106609bc621848502021eac256881884ab0f3c3f785950a1e07c4419826f18f6091624287b103f2028a06fc327079e0a4c3f78bbf173a01962ca850e8037095c12a8253048a1a3c00d829d00ca04242578cd30dba1b6c07486350b36077c3db87ab0d661ac414082bf0a320f3c1938c411066310a032c01b053a1a3c12b825504a6019413d860301be0b0c1f685e90486098417e870d14d603e426e84e11946323c229848a85fb006c14e806504f6037c16183ed04c2090c2f4868f0c06095c12982fd06ca29aa17ec01b053a019413d80df05860fb413082430bd21a3c301825704a61384269817b0f3a323c0198cb484c3090c2f4868f0c061dcc33886db04c209f641684e104fa00cc648427d86b20cac1444261941e2874416826114da0d6451c40df8d1e019413d860300360a7413e82c5020a17a41e880df04862ee41308c4105fa12ec638882d17fa0d740c68af48977095c12983658f3a05ea17ec25704a61de43868c708487001c30d85870c29019600d829d079e0d94032827d04de037c16086af0486001c1cb84bf09761b72121c3f909c6152a032c365064e006c14e83f3057e0b0c27782fd00ca09bc5048243030605f410f4065864e019428e84df099e28cc0198a3485fb138c17e451d80c6090c0c1817d02be038a17ec01b053a0d941f982c309de0afc27084d305f913be1098397097603a217ec01b053a0bf41378b7d00662e121b2c3cf00360a743478365057e1ad431a84b90db50d9614e827d04de037c1608365147a131425c8a3e86cb138426e84d30507313c0198c5484fb09f407f82c480371a3c14183cf064e006c1b282bd05760ae406f826f0a3a16e427784dd187d16e619383cf04ae095424584e30a96001c1cb8453086e165461e454b89c2134c628803318c1147619383cf0d1e1a1451886a90b2a13bc1cbcd8f000d0d9600d8283079e0a4412b825504a609141b2851d05820afc0798a1486cb006c141829106ca0e5c13780f3140d0e5e19382910662284c27184dd09a601945d0855117450d9600d8283064e0f3c14882c3169e2e7413785950486163c2fc401b85060f3c148801b0586044c15e82c104de2d3a00dc283064e0f3c1488061072e0aec15c801b090a09bc02681f104c606dc3f48d5f11c20e6200dc68f064e0f3c1eb86b509de2d8c13780a30b72006c3d584a706c913be1eb87b1066a163c00d439785060c9c1e78291072e0cc45ce439785060c9c14883f3057e0e5c1378b4d048605f40c98adc872f1a3c24286b5014618d410c8604850709ec141854b072e1214089863b07ad0e5e2a582830d1e09ec148860f09de0f5c35a87e1072e175c2fc863b858a0d8c05145f9821e0b0c2f483d10d3513be347829104f6180c2a5860f09de0a0c24685f901de043c161863b0bd20f445df880d0d3707945dc45f9858a0fb40da85e901ea27fc50e859b09e1152e27782830d1e09ec301829104ae094c15e82bb0a96001c3bc870d0bf21a6c07a855b091612fc2888cc28bf3180c3bc84850a2a156c1e88c6a8a970af418182bb057a1a3c13d86030a961a6a277c2830d1e1fa43f686710db21b5c15e82bb09de1aa42fc854b81ea152a2fcc4850bf113be00385cb0b4e185425342838d1e09ec301829105060af415d84ef01e61a6c3f487ed0ce21b5c35480070b96184c6c787e107ad1aa6413882914891a6e15d82bd0d1e1a1434d83f907a61b54369825704a620ec41f899514d629843ce8755098a19243568a588d370af412b8253000e1de438685d50daa12fc53184c514b51a1652586d5147e133c2628a45147a1a0625f800689df129c34784ef0a5b19cc36b44ef8d1e09ec301867d0ca600ac1fd8283057a018412b825309de1c34003840f0a06140421a84630de21012277c2830d1e09ec30182bd09de1de400384470a0513be277880d0d1e09ec33e82830576180c34081af056202a40c1817906d20dbc16a87bd0a5a1a0e2238d8a8a5b194c01583fb0a2a14b43918de319e51a0615e82bb056206dc5028b2d160e1a0403b8007167613cc296467d88fa366c35a44f785763022277c28305760af4347827b0c06095c129879d0df61dcc27784f70cfa077c2ed85cd04491a0641f8b488cfb180c3db87ab0d660f5c1b58d9b08c60b540158517106a376227bc4ef148e2ddc6318073015e2bdc596820d0bb631c40ef88330f5631da277c0f107a2291a141c68f04f6180c14884ef0c1606d427b82830dba1b6c31a86710d661dcc3d58b110bb6077a141c3d101e206d4148868f093218ec141867110e21b6447287e90cc70cac1cc44f787a206d4148806104ae094c3ce870d0ce2103c36c86db0fd212641958dd289df1a3c13d86030522018412b825301e6183c24c863b0ce21b642eb866309de1d543868007081e232c446867d138613dc324467d8bd20fb441f84df00662ec2331c779000e195c16183ed0bd2287232bc83b10722ee2277ca1f05862eec41f883517b62f8427780068c77095c12987ed0f3a1dcc50f8be30586) (ReplayFast.packedGroup 6 0x1d4038804b015e01e40fc860b0f8609d41228b5683f31bb400c407983f21bb408b85010c1601e43e1827516ad07e608780a2815f012c038806500321a2c0de80af08c616dc0e887c303eb2d5c0edc7ab0fcd07460c4819b00be00a477141bd84e207e2057c04b00e201d40328b5316a202bc5a782c30432281c2638500815f00641e7801b08d6182a025c01904aa0a744a8804b00e200644608903015e09cc00d801900ea0af415d8065014605f4340822682fb118c23f8651005a101420484350a26001c28140af918a21740258255053a018436986cf05760af40388075015e05f42e682230312006c014807b010603cc199417d80ca0744462885d00c2077c0de821d02fa0ce20dec019037a08740c4801b148600a4380808308da0cac32f89b30c9107463db87ab037b20d45b4837b161102be02583cf057601c403285db015e077c3db87ab06de083441f8835171902be0d78d5f11c2012c12a825704a61b4c367807100ea0194403832b1bf20bbc0de8339136620fc41a883b16ca2da45b380070eaa1c3439586488097095414e806100321a2c15d82bd00ca1fa40e8804b1416099c0578d5f11c2198a0e8c2550da60aec15e807100ea019400c827104e6066c051815f0dda089c279842e80e3019412a801907a201c415e82bb053a074402682710dda06d41e88065045e09340ed8b2b140207fc54241db8bb606940ed85a106e101360da804d034a2c0a0e8c27301e2282a038c3d100ca00640e88b4f058a09cc03841d187a201d403287e904aa006416181d103ea0dd436d868704e6017c503826701e2357c07481f791c206bc33141f583a2006437682c300ea019412a824d0a02140c0fa8077092e11442f3827316a907d612685930bb6125c0fa85e708a1074600c86ed07e60b0c032822f049a07dc1f982c306ae07420fbc2c307e600643768065045e09840fb883303f5098603282c307e60064376822f049a09820fdca2103f62baa0fbc24d143a2ba40fb8a9484c30d640e8424d9cf2001a117c4830342028a03ac25500321bb425340718dda044a032c25500320b04038806500ea09e4148832704c208ba122c7ab14e508be3768501073e140a032c07100ca0ae415f82c104aa006412b8253049a2ee44de86570dda20cc5dd8bbd0f5608bc14585010b6a1f9c1ad8244851712ac36881df0ea908be39586650e1a1f8c22885b50a0901d612a80190522098416082b90522060c02f80190d1601c41368255010a1bb421a850100ee01d423d8d03045e23da03bc59d0d2e077c33886da80eb0a440428019058201c437680770a0101c603282b9057e095400c807100ea09e43e18079177a0a44130c6ed095d01e63d58cba80eb0ae415f82c104aa0064126828b09720a4450a86ed09d201d2038c0190d16019415c82bf058209b43f4807900c234dc14888c11abe26fc5da8a1511c202bc0558399161a0c9c13c80f1041a2b9c038800c80f30ae4160826100c601e2130c0190dda0064345851904c101d65d986a100ea2ef41b38ae684c3021421a806505720afc1368255003219cc60c843f0db619442368d030d2a240c218893918b220b4353406584da095400c83cf04f21a2c02f806505220de413488c1120612e404284351a061bb421f41838bb6175c0744065879e0f4415f82c103061eac1b3826100ca077a130c3cf03060d6c41d883f057209845ed8ba90eb60ddc5cc4261879e060c1b3835b10760064376827905720b0419580070f562eac5098ae5086201d45d28ba7174215142798b9e830720ec41a883f0572095412b825317ba2f8400387a3100e1d6c5cd837f06ee2c4c5d68183067109563718018848b0cac5ce41f984e6066a0fac0e9143a2c3c0578bca80ef125c21f40658bb61734111401b87a20f3c0cd401980361ba400d8019000e019413d80770b9a2064122858d07ae185c28c82ad0c1501de00c801b0b5e019413d8019000e006c14987ef04ae094c11f85d50e1a1de40778b91194a180403b83d10ab5019600c801b0fde0f3c1938065057a0aec15c82ad0a320f5c0fa826f0146091462287b103f109162e6850883eb07c42d28b6280cb0c9c00c801b05261fbc06f82bf05860fcc2fe82191d1609bc5a6850f16b1006600d82930fde006415d82bf058601941e98bdf16b220cc5f281f5064e09bc1228bae83eb0aec1f6836303f62bb2032c01905860afc15d801b052601941f681d10a1e09842ed85d701d203c40da89fe83a30cac5d48a13106607ec5d6836315c9019600c82c3057e0aec00d8293064e01945a6826f0605006600d87ef03ea00641e7832718ea0194620401983ea006c14987ef04f6095423e848500320f4c63a8b8f00e620d46658f0d0fb9006600d829303ea09ec17e82ad0952006c14981f504f60bf412a848500be11f4015846303a210d400c80510c06194c20288f71afe0e2a00cc01b052607d413d82fd055a0af42ed85d3003208941e88b2b1e3e06cc00b816485fb2ee41e8860a84ab09ec00d82930fde0f5c17e87d31032176c2eb850102120af408b81b5161d07d600d81f504aa1edc2878597067109560fa832304aa09ec00d82930fde1a341e980ef058a0ab4130805f04d623046f88903129a0bf4231847d00560d742028409086a1554281855d1b310d7632987dd107e20cc63d42fd87a6)) (q (ReplayFast.packedGroup 6 0x1b400c8291009e0a9c123867507e2014c30985cd0b963a0a029c327079e16342c785b1066a0cfc3e08c42809f0c9c37486ed0d1e001c02785cb0c2616342c785b1066a0cfc3e08bac809f1ba4376868f000e1b7436d85cd06ea184a00dc06d0032014c148801b079e00bc1f88247054e2f2c2628bc4805f31842628c5680370064036805301ae006c376828480370064036805301ae00bc00b801b0dda1ba405883d7047e1eac475804b0fc2174c0278ca280371bb4017801700da006402980d70036028c14886e9098a135c3478bcb19121ad415380570826366c1198453183e0f3417a8190809f1de4033402f80360064036805301ae05e4052800f006a00bc093823f0a2e1314654402f803201b402980d7006a0a445e286ed0dd202c43678c110a2e327200dc01900da014c06b819b01ea01dc08f8091010e006412c802f01420294027810b00ae006c1fb80a918c1035e07980770236013c02b80a9192e135c64440a9893639fa03bca61098a2962029c053064e02a2029c07700a61bb403682850ab60f5c05183d101ea0d8c52240a980ee014c376806d05120cc414285c680ef014c37680770066348203bc6e9006601dc26b80a919261b541488bc0815300644148825103e31446478c9106420fdc1f8820f06b22ccc1c68c4680ef00cc02986ed0dd21a3c24c801902f201b463f84370ce612d420783cd036e2ce421382b3034a083c35a8c490412315c31c83770322035c70a40538dd21bb4036801901e601dc52c811b0492096402b8c7f00a610dc1e683a505ea0c3460a40539b36014a03bc0f30dda006403684d708d2366c029803314a1014e08d805300ae105a036c0a90dd201dc2a880190dda01b43f6817d0daa0a9c1248233186a0bd40c1848b0066324c21b83cc830703cc08d8a6e82fb01b437486ed003201dc2a880a902f20a443f68bdf0bae077c3d987ab0da22f7432c8655106a20b45dc8bdb06421e720bcc22b05220a9c4e140bf84560a9a036c077093201b2054c6e900ee12642f181790bae00cc1e681b71066137c05481df052202fa054c1b70b421eac0548b3482f31ba403b803309be20fc27188270bc617a45298c53041e2cdc0db83cc817f20fc2718827017d045e182878f0af9041611982a680ef1ba403b40bf817e21c447281050735042638087871791041617782b080ef01dc376868f021219c408282910db6045c036c2b1007601b208bc80d0ce21bb434787e9099e0ac40db811706460acc4d68d1902bf0bbc37e88d4822f0ac400c807111d6012c0c8876302261de416682ef1395044e1958c4c82131bb4347810500ee118c00c81090226133c26984cb0ce60f346b28e8113321ddc0258d7713ae29ac0ef80570f66046c324848b03fa1962089c3cd1aca178c3bb804b196904260db82f50212044c2ed85d30bee2c6418c830d046e23aa089c1b703be16843d580a9168220cc59f410985ea06dc376868f099e19cc36d811303be1684054810882270bd40db85db02132dec58f41058dd202c637686731d0501de1cb868100eb172437480190dba23ac038c049054d012e33988eb085e146c010401980321bb40254065886a341a025c255094e012a026c1d10445012e12a804b00321b7415d82b9009a0f3c13881f0809b013412a804b0dba0ae415d807100ca006403b81f104e601d40be407780960954026807707a2006436e82bb00e2019405888c112a102c6279868b0dba0a34231890302fa09cc0e8822680ef095402580650dba018400c868b05720aec146804d00e2118c281807708fe09cc01481f11a6e385c4608d7f126e02c441a86a6816307c43128829171202ac006407985aa0b4203bc04d000e006412a846300960194328802d0a26102403ac91111ed01c615e84eb0db9013612a804b00ca006403882c30582044c08b83d104e60132038c07104aa129a038c2550096019400c86dd0a0213fc15d82b9000e01c4051801b0b6607c4138819b036a185c0bb85cf150901c612a804b00ca0064345843504e634dc46089031a0610fa032c29d095e1b72025c07500960a3403c85870b1a163c0ef80b100ca181c148810901d2050c158406580f202c42d9807700e2019400c846b04e62b845c0812b151d02c603b804b00ea006437685010522042203cc07700e2012c146807500ca0064148827300f204140748183016211ac5bf8a0d09a206ac5c140b18a02084c1624079803201c4139804b052201dc03a806507a2093403c85e90212140203ccb8316ea11ac161850080ef01c4025828d00ea095400c80b100f201dc24a4079803201c40588079048617a403285b704e6063457140b180f201c4025828d00ea095400c829104e6017c0428077086a02c423d80ff831a34b203bc59300ed02c600c8071092e012c03a8291015f10fc042407980e2012c1468065003202bc03c858d0b3a1edc3d584950c1609cc3e1832716d102be0258291020901e603c804b051a0194162807100960a3403a806500320fb43e18275170e284405880e9037e0c9c19a8b6880f3012c1468065003216d43f386ed0c1501c6025828d00ea019400c829100c603fc07480e70306003c6a6815f0142006c0bc85b70286066c0de820b0f86076c5bc404b80ea019400c8071009602bc03c81f90dda120c30587c304e207d20fcc01900ca) (q (ReplayFast.packedGroup 6 0x388a05fc6710e0e02fa065c68b04e234da062c0b10036129a05fc8070ecd02c63718018814b023c1588683036e05c4712409782e200b428988a302a1008e00c86e300460f3c17883d10032006c19586ff05a6117c7008063095e025c4b68cef0556111a048c5170a2a0c6a03ac773079a014e3f680748047008c02987ed00320bc43718f1300eb1d34155851b074d008e19580230dfe0df40038019003606bc0da8111043e06240cd83250f8633b416c8e0d0699014e00c801b0eee008c17886ff0dc6111c19583cd0726146c72a4051886a15f2011c32b00a2018c00d8ce9017e1fb417883948033006c24280190fda008c0298ce900c60cac03a826d02b2003c1788f111b0e0df447081af1c7e0e5203ac0910656014c031801b19d2008c00c87ed00ea0a4c6678df11abe25344708e45093202c203ac0910656014c031801b19d2008c00c87ed090a12bc08085df000e1ddc052809f031201d405880bf851a33c2058c39507320bd478f8cee80eb1a3c24288e1032a22ec4c4834f00ea1ef419f40a5810a10d4031800f006a3ab407389990a2606bc14685630732239c48f4091803612140298ce9050a028c0c4855700320bc471e823e80a70cac0294087890a04442ad405380320bc401180190fda0a441ca805191c6375477d402380360f4408880528033006c011829100a203bc08883d1036a023c00c82b1034a0bbc5868b170466021a00cc023011e006c0288111036a0f44077829100320fdc1238086811f00ec158408780320184153832b091e1fa43f786710d1e1b62028c023052217640284075800e177c27e87791081014600d80750d1e19c40298023090a006425382b10dae1b6c27f85010fd202fc22385df00a20b343bc819509fa2624420407580460a5c3f780530562014444f88e480a30bbc1cd4043890a10fc32d40238036121467480510fde0a4c02980230aae09b41428ccf00da357c0fb80428047006c254802280db006c2544053803612141e883cf0ab5010e031801b19d20064643882101d1008e00d8485020233a4021855b079e008a021c01b090a040400380510fde018c00c83d100a60fd406f83270552010c64382b10e7617b40a14053800e33a424282850a2608bc05183d7049a0d8c6364051803633a424286710d1e12bc74181010b9a001c4db80510b4e0a14117861680a3006c2428101000e00641e780230c2e0fd40294023800e018c6748cef02e2144c555821304323ab404f401b80a2006c0bd806d0046014400d8075018e070c2988679060e059a03ac6ed06120bd400d804500da1fb4028800700321ba43478673183212e4683852b00961134227807507b60fc404381df0f66192432e825f054608e2043cc3518721dcc41787dd187501b6376801b008a01b437484b9009501b603686e900eb0144003801b18320f3429582f506121fb403a8c35181e20f461c407583be1eac3d98e9f0ee630c46068837186d01b63f6802300a2006c1f5831d06321ba460c83cd064e14ac17a806d03be1eac3db849f0ee6300a036c32706623012017c6590e023372011c6e900a2001c2f4806d0032008c1fb8321005e09641fa86ed00361a3c03a808702420a14301877302f5021e0b7819c80eb014400385e900da006c03a81b301de05bc2fd407580da17a4028800700ea05bc4f4407580a2001c2f4806d0032008c1fb8321005e0fd413e402f82de2b4a011c06d036617a41e88051000e006c00c8b2b0dd2008c069854b1489008e0d98b2b139e02140178c6109a6291402b8121011e032c06880c50046166c0bf814280db014437483cc80a31bb400d805109320214374806d0042146c60c406d8dd21a3c02884990a5a1ba4347805100ea021c34085cd00da184c2d882010a22131464f408780ea1ba434780510932178c00d84d3098a29ac6518091010e174c60c40878bc6021c0ef4091810a015c4eb86710db6033406880911b0a1d7c3b0832b05de05b40c28c4c812319b432484530819021e3db811280eb1ba42f187790eee0b34406832b107620b403689cd139e2764198835880db184c1cb85b10d6d014637480510122021c00d80450972012c036405180ea006c02282b10e021cec0288d750c2616c43768e9f004201da048c07500361dc43bb87010e76014430985b10dda3a7a028c01b153a006c39d8677010e01d42f18cb713a21bb40288d18810f01d400d80450fde1fb425c804b104a274c37682cc80eb006c022877900ea1fbc25c804b0a2a32aa03ac7790036011403a82b11aea021c0198021197213e41778c20810f006c03bc6e91a0d01d63bc801b0f362a74036c5e3196a01b465c4071800e1a72036c5cd0c2616340ef40678656057a027c46b08ed006e027801b00da136c41984df099e019c64180331935019e036804f0036136c41f84df099e0a0c376806d009e006c26d8827107220fc26f84cf00ce1f4c37488c30d1e138c2f4836107d61ad432a83ab041e01d43ce8071190a2cc4218875b0be901c6036804f0036136c41c84df099e1bb403a86350dd21a3c00c80330db601c40254075990200cc64c4067850600641f88321063a2ae464f813117e5013e036800700ce184c2d8804f0dda1ba41eb868f067e080414286b1086e144407984690caa31f42618a5680cf17342e58074809f1ba4376868f000e) (ReplayFast.packedGroup 6 0x8e0bb8022839b146c67341c786460dba0e1cd09040106fe176874a837b0fbc5b841b58d1e08020d2c189031a0fbc08388fa8343144c059856908c624541eb8d7f1acd060e28985690166246c231855f019e230a0bec17702f905fe68484ec82fb0fbc08381c30c2208920bcc4a9010a10d421f802d019e144c20384030ca2118c675823e82cf0a341314161890a1ad20afc0f309360a545318bcd00ae21ba0acc66f19cd050e16f8517028104ae2e088c4822712a4732410181c2352206fc68f0161014632980508197017401d816101050316231846d0a51014628b8de5019d008e0c6813c8037193c01485170225006600c80df00a10066011805100360064236857280470404062801b00a2008c16e80cb12aa37740bc8e3881971efc32787210e3614543b8877309450316080805100361efc327802300320bbc01482dd1c72234c6ee85c112aa2bc438d80070ee215fa03ac51b02a901b628a838080370144011801b0d1e01b419584af010a032c066847d0cfa114410087790f7a04ac4688ddd1b92235c4aa8075018904ae195817f00a1032e195805100463574028801b00da12bc042843511a2157c06740758656014400c826f07b101b6195801b0d1e0144011806d1c02361c4b688e101960bc43ed80750cce06dc2538df88197006c0288671094e0ac47418291036e1fa40af40c59a6a1c62028c02300a20bbc06580c506560b4c4688d871b92238400d868f003219cc25380530dae0a343f48395079e017c131826d0c05034e257808481970144011816701a5031602882ef004628bc00c409b894e3a02023c673094e011a028c32b00a101e6328812a80a30314028406d828601b2029c6730c19014600c805100ba060c4688e011b9225b402980d30d1e180c136897080a71b8c15882f100a60f32036c68f02f9014601180190342056403686590196014419588950c7a190c32288c11baa01e404d40cb8342006c0ac806d0cb2118c00c802b00461a3c19584af010a10d406287dd0c0609b40d288f7080a100c70480cb11820bc44b741a580360684036868f018a180c136801900be0cac6bf8ddd04c60a3477d8cd280db0cac03641858ca20fec67a8669056105660d08023065603140368659030a1f7446188c100a237543218b1c80db006402f82730d1601b4134808502b223020d0c01b00da02ba0cec4eb09ea02120c2c019018a225446141839df60ac20bfc0231ab905f614880c50656006402e801b00a2008c16882dd1186180c23e826d110a2304131417985e20ac20b6c1c70bb90146011801902da0314028416d8cd20ac444a81679b8e3872028c01900a223dc6bf889482873bec047405180a2037e011801905ba0cac7258894819b366c23e851508a206b2028c0190cb21f7435880cd08c600ac06f80510806032c17887ef004600641958895052623046af892111c21d2c41d839481971c0406540df8fde006424c80de80a310d42f840238032188c37c86ff0dfa014432c80c50fba050c47b8023019a00ac065840908c60cfa011c023086a0144314862d00321a3c14987ef112a37c44a681470d95008e0a188f700a21bf406287dd0cb21bfc37c86290c46006400d8167019a1a3c21f87ef112a051c01141678056032c2034143818a014437e862d003235fc0a1868f0c0609b423041439afe034e44a80188197032c69f40cd803602c623e8200814b02c44714051818a1b8c02880190036029425780ae814b0cac37f863100520332028c1430dfe014415886e3003211b431686230036034c353882d106604ac47b88d91b6a245c052851302e215b2052c4a70dfe10d40528d06825711b40158d0a81a711b401589391206342a028c01908da050c37e86ff0f0e04ac49c890300a214cc37180d282571bfc37e8787000e18b431186a7105a20cc41a8c7117160d541af8c4d05922fea028c00700a1034e37f86fd0f0e1be45e4801908da00ac0a186310c46006c5b7816701a60b540b6805d1ce6218c2df890110fa22a42048083025608ea0b6c01900360cac25782cb010a234421a855f1a05034e236802b01a6102424888f682cf11b401586310f7a33fc248893682b310d44818d0280a30144681414384e60062098c43f0359014e3bb8052818b0f3c00c826f018a235c6bf8ddd136a18b467641278056044e236840881bf017c011838a81a31c043c48f1a8197144c3c340c5832633e205fc51312c2240420340b19baa233a011cdeb19ed006600c80b101a1006600d80cb01be33a409380c5017e008c0898018824f11fc01a88fe82270bbc6748651023e1a0a05fc1cd076902c601182b101be02c40118671100e031434a86e10546021421a801b19d2032c00c82ef0226194417d811f0fa21e1c05f8a37093d044e06280df010a040600d843e81a3031406f80850036032c058802300320404068843f05de021421a8ce9077e194417d811f000e1e1c2bc80070226149a08fc02d010a10d428981711246078c203851b035e35a447b40d181be006c05883bf0046120c068411383421f7c2dd410180460ac206fc32b0036008c00c808f00c2253c46088c51baa04b410a80d788fe249a069c51308e50346491873b0a6a168a066c08f00c21a644a740cb818a006400d83cf0f8609c419382d90696235c6bf8ddd01960d1c4678ce900c6))))) (q (q (q (ReplayFast.packedGroup 6 0x6408f828500c2203c14a808f0d1a1fa437486e70dd60f5c11f80870f7a04f4365861f0c5218ac33582b10362030c446888b1b2a25640068d5f004e02dc1168277119209040b9877b029e0c4438d413d80060064030880f052a023c4a58891018606c4158411f80060064371880e814f018c2548ce919e20ef40f140a5825a231204bc1af03663a72033c007118e055a001c7ff10021fa4158800302f606dc14b80670559000e158880102e2000c491802580820bbc71c8d890475000e15887ff1002000c01284350066025c0168513014a1b943448651080e0a4c47b8d7f014e017c78040a799d20bbc08f40a5886a0ac417d8256812f0ac40b880af0dca095c28a82b10dfa0bbc16e8d390b85009600182b102e219dc3ff8801010a029416082571b36145401282dd027e225c6ee82148007146c15881710ffe200404781b705ca22a44528dc910e2226404b80a70b0a023c14b82b102e219dc21785f1001e1b943448e1b057a04fc09e80030052062471b823705ed029e21f849b014d025e40082b102e20b9445288991152157c0db808f05820afc21a8097019e194412b42c1856219dc0168801093200cc164851302e20b0428d875905ce04fc1618513014a08ac12b82df191634243888c8c85cf0ac40b88677112e22746da855f05ca029411580cf04ad0b96047857685830ac40b88923011e06dc16042c390020afc24c82c30593001c2978ee885870ac40db808f02e20b0617785eb029d0afe158802d1b16144c0b8813f057b0b7402042bb8dca12f42f84215842a095a012c025005a00a411b841685730a942578ce901cd09a600387bd0f7e2004718424580c2251a119c7c505b61bf40038f250e3507be030829503dd041631a83fe814b011468386e50a8101363728d068083095c00c804105620bbc15680a50fae0414491851b009a08cc328822b05721b94254832b048a23dc681826885730ab408282330456095c328804d0082248c28d8019014a1f5c15882ef065612e412288f71a060e14134cce9023d09163458db51afe37740a98d1b059605d4701826905aa09b40de4233808200640528244809b0104158804d020a13e400c80a50fae1e0c0d983ef10b101360828045014a010415880190f061c0412b82330d121b9425480af05260ae40d781b3043e18441f7810708da09cc02642b9855a041400c80410e021e0c1198293065619dc6d787e91246146c15882ef02e2344a082c0410e0200643c182b9020a0a5c15881b705de19dc12b832b12a223046af8d9511c235ac790839c820b0ac400c87ff0466129c40481050db90ae602082b10032095c372859f120d029602082b100321c043c18257014a1b941198325055a09c4198817105b22a6c545831705c9029602080a50a360ab415888cf11a622ac2e08d6b0567237c05740a5864a010415882ef0cee006448389230b8a0a5c0db80a507390ab602082b10cee095c00c80070a5e064448385e100921b942238116855719841718730855300a402e800c8083095c22f8040854f101c130c435013507e6231846b026101060fc82f10dfe095c1958efb11a2234c2af88ab04c20a7468380331a0201144cc804102e2054c0d781b30675010612b81f906563bec468855f04c20a746838c191a0219cc019865f05e21bfc517853b18662adc78281e5197e05dc2f289a300810a761fd80651541098612b84af01a610d40578651005a10142038cd70a26001a0fcc2610cd2095c3728689053a02bc25483fb0ca200b404281f91dbe10d428982a391ee101a14ec45f04ad0a46003829084c319a43f882570dca0064130851b0a3e001c3c88291888e15f2130c2f10dfe09843a9428b87f6194431942898072064212cc3cb0441095e12b88d106560962141c459093d073e00381ce84af095c6e480190faa196419582830de61a34149826504da01140c886690ad61aca141c32b0032095c3c880071b921f5432c8d4f0d1e0b9c13688610fd21ffc4c083cb0dfe0bc41e686730972387436d8d87051a23841ca425780321f5432c82571a9e09b434780191b920cac1418981097235ba141c2f10dfe19cc1958efb1c0225b44c080450972266436b86db0fd20a343a9862704c909f645585c10efa055212bc0190faa196412b8ecd0cd21bfc28f893104c3258c6c38e1c84af095c17886ff0cd21fc478a82f10dfe19a43f880190faa19640e6863f04c20b5439887711e261d2a130c2f10dfe19a43f882cf1c0225b43a585470aa6170c0128029005a08dc20d42599df6095e00c80c084ab1b2c3f48858834b064c0d24253805203bc083818d00f5089e01480e91d8203bc083819d031a05dc4fe8227027502be25480ae849312bc1528e32848f0c8c13442458cbe3b8211cc61116b508de2d6847e81831e0c38080c0846719c43ff8766845710d421b8488844f3b3c44e404f88c6013a10fc063190d07f633486cb0fd607f210cc435086e3482109c1f10eea031a107c007063e15fa0f8c6530a2e07c438f809b041b03844aa420b89322f42104c02d056235941e684370a2626643bb85e3062507fe041807b08c603bc28241fd8c220bfa0fdc2df0df602444bb41618d1e05820fcc4471aa105b629d816c83ef01fc03e826d03120da20fac0f1071d07c621a85a9087d077e0bb85e50acd076e1ef81c514c9) (ReplayFast.packedGroup 6 0xa5415886ff0cd2069c3748d0907c207f4346863d0386118c43b8e1683fb1a341fd8469086e385c201826d11ee24046ee8f2d110e301c6ad41a983520c2208bc955022e1e02058c2950d1a0ac433486ff0fd61b2c4a2894312b2357c05b826d0c061dcc16e80cd0e3a07c43de80b083530ac433480290016043424c829303521a247958295118237c444d894d0dc61b2c1f087e903fa008c16e87d71b4e360430841fd87c2145411887d70a9a369a0e8c05d112e22744a08883010601ec23180ef01e207f20d4c2930016043402e8499052a074471080898d1a0ac4334802900160bc41f08d0904260b5416e81a908c615346d387e907661b2c1b6836b129606241368088835319640d4833e859f1afc365421385e2342400583e10a261a3433486ff0046225c4a08d7f083a377407086cb059e0c1c3f487470a9a215a011c029001605040118189038a080e308822083a30a4c005810d1c420a54158849905e234240e886370c86080c16a82dd0e6d080e0e8863d19ce14dc348849905620a541788d0900160f84289868d0dfe1294250805d063a084c05b86f5060e09b42a684eb09020dbc2d18bb7179e286c101819683a31264158829505e2342400583e10d1a00a419082dd0c060cfc13684630a9a13ac70b80f103a2071411143218a260a5434682b10dfe0c7405b826d0e6a1dd40f8431d8cd21bfc00588c11be2375444d894d059e008c36582ed0fd20c82178c3fb0d1a19a437f87eb0d9625144a18921125e357c161865319d6029431e860285270ac437f81a785b20ca47258e2a8017069c005804105620bc43ba82658a2a0c7471c420b85ba14546c6840a834f002c020861f0c420cac20588d11b9220ac6a682b105e21dd41f2820b1331002e15881a705e20104195840b1c0225b46ee895511a224a46e4833b0032031c1e6863d070e22541c582930d1a1fc4722800b04ca1d4c697863304da0cf434f833286bf147c2234139827200a401689b686bb0084052878286b7001c01084cd01490d66347859086af1b6440186ed00a50d56014803b00ba0d3e46e86a70c5e218a1a6c7bd0fba064c19482d904de3cc20ebc29f0532097a0b1c05f04ae1dc40eb802902c61bfc39386c108750d1607985e502ee079408e89e883af144c1a241638cb2029412b8419035a003c009801508ea192434786690cfe0bb40b181d303ae0aea1a2c4690052029421b8403062602cc48085df0bc617940b88887068a0714077824f00f90d1e02e8d01081e044a19dc6fd00810ce602e8881111a02f4000807e84a3177c2f2825084ff1e4413f80c6855300ec15443358dfe05a2199c6fb1b36122c0f387150d710cc632986fb0eea30a42888df4864b34042b74321838a10f209ec13d112d0c766c987808633234c491817b0a3605c428a827c862f09f4469431190f2257c38f430f88a2372a160c03b031a259469d82c0819b145c06641438326050a08bc7710af5012600c82b10f1606442978049022e009a186c6530e361c843b885110af50c26298856e817f0fec05f412f8dca04ba02dc63f00b50c1e02f8892819700ac0654117800e045a182c32908490c0e79589a083f7193c0fd42fd80760c3a17dc8a105090bde37f8e5885cb38dc67442c980621862129c25319d1050e016814282fb05c40be42c38cd2375a160c05d1c090afe7448ce882d700ec0b542bd80522daa0fcc46d03f10a76372829c856f0e8415242ad8fae150a14bc2fb00810a46079893c84ef119c22a424d9c860102120c2f3178508ee327897884170ff402040c58936082a027c04f018908c6289858a81531264054422f8d1e0e8a108c693042108b624d82b6842b000c22041cd8a2627f20d9c5131c350666775800682e71c14286412b800636ba08fc0030ecd04160018764814f000c08240a58a3e0732047cd651aed009e3b48003804e023c158819902e2000c460889b09a9000e013808f00060064479880e811f0ac40cc8171014e009c0018019101e05cc0d9808f00ba047c32c87dd01a204ac01787590f0a3394007803f00920a04118825f07ba08fc1b5847d014a1bd2095c29500ba00a416a81dd087e11f42c5813f0256224a0eec0290a26044c44b813e83ab11b43288c268367000c00c880f0dc6248c3ac80a714f906660018019101e1ba429780a70f0e0a42053c02700060064407811f0dfa029c003817b032214bc144805d05ba1ba42238c230ca6145c08989551e4d029e05388970562009c01481d4814f009c053805d011e14540018779056200a416e8af1027b218c43c862512be1e02089c3fb0056218a053c9230a36000c0bd87790562009c01482dd0a2a05c457880a710f210d448f81130bc6159a036c06d1cbe2bc2053c569120a04fa013c003027a000c00c880f004e1b8c24240278006006408f80a7011e018440780270de62314374812d0085009e194802682eb05c475540a7800600640538173800604f600c88468147018c07383bd1a81009e08f80030032009c053817b0432047c01380630006006415880a702f6248c02285e302e2146c3ac861d005a144c2b2891b122e157c44c80cf027e0b540174027823e0a1400180191022203c047829500c2009c24c849b0d060ac4043820b0bce05d40d880eb111a38dc051822f033209340ee8a8881d70fec07540278006)) (q (ReplayFast.packedGroup 6 0x37628a817281b7002c00281d3056219a437f802b0dca1a34037803d0112032409087751d8a037406d412180160f8435e87fd065e02941e182ed07c9037628a8177031a3bfc07c8879030a247c51340db810a12dc2598d9b05621bfc0378d4d0016074c0d68073090e168c092853702c9032601586e5007a0324044800500160a6415886ff0d1a01bc6a681d302fa036c019844508860374072812101ee002c0e98d4d01ca05f4039810302da04a6402815e81ef11d40ae40dd803a0044034806b025205b206dc00b00561b9415886ff0d1a01bc01e80c9011205f406e83e1000a074c04280db096612dc06a80f7031a03e42f2819d13ee0664528419d8bca03e40c68177030a08c427881f2830b017c26b8eb682fb34243fe832f0d221fda064c03d05621bfc01586e50d1a01bc0028d4d0016074c0448ed3019200cc0768ec1003a05e6034806b0252015400441739dfe24145134055890e168c29b80550a1905b606e85610b4504a66a6800b03a614ec0b240c9800a0ac4334802b0dca1a3401e800b0dfe01bc04483e11a12074c76981291b36017c6a681470192021425b84b31b36017c6a6800b03a63a3406e80e301ee03bc2f2808b08c6056615e8cdb09c904a66cd82b10dfe01bc02f8d4d0016074c21a81290193145476280e301de03240458177031a118c75b40c99d8a021425b84b31b360ac437f806f001601cc0d684870b46049429b8ce702b2190416480c8825310d404284b70966366c15886ff1a9a002c0e98e8d01c6037407b80ef031a05dc21a8d9b00be022c2318487057a3adc2d1887d0ab21514196841d1bbe0f12045c18d02ee08c420b8eb70062022c09040f79b3606b403984870b450376092853702e501ce0058123084500f615886ff00561b94346806f0052017c334800b0a2611a421b80b10806194c47b8901069a35fc6ee88dd110e21e479183df1dce00f4133826b19d601cc19181e8807b00ac07b800b07be00140e9828d051e0224148803d006623bc45780dd03722c8a044c6e9005501be16c89b50652392a015c005091210d422382b10dfe02bc00584a91c8e0614334802b00de017c34681d30a260d34058802301d20a3404481a902fa069409d8897113a35fc2af817881130b644da8dc71aa9008e0778107033a05dc0c683d71da204ea002c005018e18f431a808900461b9415886ff05e20a140948ea482bf17fc0b640058112008c37289b70112008c37282b10dfe0bc41428669052a1a3424d8005086a002c01685130162192c32987dd02520f840e789450d9609543f4835b1b4d04a637480228113022401180f30dca0a5434680051a02031c234802b0c6a18f470b826d04de3aea044c2b10cd21bfc0028033004603cc3728061052a126c00586e9034e0f846848089088a110c09482dd0eea057c1d487a102360c7c51241298886111424d86e90dca1bfc0d38d090cd20a543468659025237c44a686cb04aa1fa43c9835d1b4e19e4140835a82531b9432c80b704da1acc31e864306ba3a7a044c0290a2607f2037c5150ca602c2011c005088e00140118689086a0ac421f866907f621b2011c023000a10d4158843f08921bfc334802d0a260bc4058817f050a192c32986030fba01ba011c005086a0ac421f86ff030a111c14a868d005201740028435056200cc21f86ff0cd2144c0d380b10c96194c326834d0352022401188c11206226c4428403040602ac23182d5093a08fc31e864305f6029439881290ee20682011c00b05621bfc0d3800500ba0a540d483e1087e19a401484350a2602c4329834d0dea33ac183836b08c60b5420187a90045022600583e10562084c0448bb505ae0ad41ea86f71bda23c20d4c2b10dfe10fc3348029086a144c0588653069a192c0d488c11206248420182c308c6029431e86b083530ac437f843f0cd200a421a85130162194c1a6864b089233ac301806f8c861cba002c00b000a0ac433486ff0dca06a4178828500de031c31a863d1d4a1ba4002406f8dca0a14690802d052a043428982190dd20f8468480b1039e194c4a2806e839f375444d8d5b03123ac40cd406f8dca342434684990d961fa43018da70d2601ba058c3fb1e5a0a8a002c1a900160ac437f8669000a031c29886351c9a0fec05884110d121b8c145892f12b623040e780b70d460ab416e830c839f08cc0e740b185621bfc0d48061016205fc0b48dc7131902c63468295000a031c31e82b10cd21bfc005810d09321fac14980b0800b0ac433486ff03520aec37183091b060b7428a87750c9e1c7c4aa895d1b521704002820286130aec34486690dfe0fec3288513005a24bc43588c11b72102435280b68407002c09f814102ee06240e283e904050aee37f81a90016043424c8d21052a0aec0bf82f182d20ca42c442bb8d1a19a437f87eb05e20a4e3658a8702d106a6005810d03521b9415886ff034e0a4c00385310dd234241f0827f022e0c2415d84bc822f145c32980e1022d0a4e0d486e500160ac437f81a70cd20a54079802900ba1ba468483e1063a07f46cd8292863b002c0d486e5021a0ac437f81a70dd20f84684823108ae12f403782bb900a369a149c00b03521b9408682b10dfe069c37483e11a1219a414a80f3005201740fe829319ce174415d830988ae11740e142938016017401480f30dca) (ReplayFast.packedGroup 6 0x193c28a82650f02082c176895d064621d41e18d63100501a60328047006a06cc028803900a600146b2808f11d619cc29b842f133212c4034805b0eea193c035c7810f1a077a02dc1770bca019401a80050cbe30cc02d8cbf03ca268c04640698dfe014c002800b003e1dd4327826504160bb419181da803f019401a80050016197c619805b197e0234322801f00e6168c40587d10f75014637f805302d223446e48c0a808f00e437f8053000a002c289865108ce10dc2ba88f711b236e46b282091afe242c4018c0b07c2011c24c804b10b21ef43eb877500a1011e0058005100613942ef8251014a1f5a01cc005008e014c002800b07f6144c016806911ee240446c8d7f10f2245c605806110c600e44cc809b086a01ac0bb8565027e15a42f382dd0ee2200c3eb83e110b101ae032800b02220452034c02d00a619442898005054d019600283cd000a002c05a82a503a601e4029802900ca000c18083c9064601a4064818d030d01a600580b503a60014152806500060c041e483230052014c03c8193030d0196014800500f202d4032805304e6002c152846b00d2017c063807f01a21794035849914ed031e0028079016a002c15280c681a321f46bf80d2818f12e414840698dfe01a205ac2b1005201e4079805d00a611ac002800b0dfe01a4068807f10fa221c4418d7f127e22d406380d30bca06340bb8205040e06bc1e5868b1c2e091c05a83c5069e20d440140d380a6001400581c507be1a2c12385aa81a309cc029406980a601e4235806880f3034403c82b081a3014c002800b03a60a9425780d304e603a421a805f020e03fc1134079800a026c0238079086a1dd45b640c9801607141ef83c6818f014c002800b04e60ada03cc05d00a600140058d650136011c4cc84350a2611b403c8901110e21e40fa81c5018e0f7c06487710eee08e2064c51300520c4c2ef8225044203bc60340c78052139a029c053056102ae1a8834b03120962029c00500a60f32044c035061d015e03184b90b05014e02b8053043202243ba8b6d136d022602b80530dfe00143478659011205a41428c11047a118c104848a8113015c0298219000a2344469855f10ea35944cc89b70a2600b42018d6308c62192029c057000a002c02984af1c8d014e002808900c2015c24280050dfe1a3c32c88c302c205a4194826d11a23724131828d00a5015e0028057079901ae07c815880d300a416c819313e9015e02b80050d1e01a416e83311b3601ac002800b054a353425c88eb0ce6160c3708537003e202c385864880d71bfc02b80f3016201a416e83311b361dd428a8029000a1a3c005808f0ce601ac11e81c30496350c1368463051a126470b83390c420ee2035c7750f3601ac24387e1040101ae2f1851503563302034c6ff069a02ac063800500160a940e9868f0972023c33985830dc23b04034806b101605b2063c05701e600140058d6511d6032406381c5023a0f9a064c0050ce6023c37f80b1069a02ac02b800b036a200c6a183e10e8211d424380331b4e13c40b140c7800a19cc0478d650dfe015c07980b1069a02ac32c868f00161ddc2f186b30d62084413d8463090e0e5c0f680c71cee26ac66483df106a31c2063c0f304ba046c1a283df07f102c601486468157015c02f8029000a002c2898469086e100c47b890111b2044c443891700723c8c4cc8d6310060fa412888590ee2158a02bc00500ae0f32052c2dd0dfe002c469895d08161e0439083290ee21dcc3de853c80af001402b8089808e1dd416e86ff03e1015e002805f00521bfc347800b0cb20d3435980df0d6209b4289846300ae100c480888700fe020c0778089031a0e22044c02900be1bfc1a680050d1e1964359826d0d62118c06f851300ae100c48088870106064c03f88f708e212041fd800b072200e40fa809b094e023c3398449015607141ef84f31a8635142498e7680af001413040558bc605dc1218ab0807b1454060402380be00a43ee803301a2008c0748ead053e075c1408ebc80571e0c12a401d851a0952004c0290a2639b2002c02b0dca0ac437f80051a9a002c0e9800900c600f40f380c7005a18d431f866f00ae00cc2278f0501da022402a812f003a1f543c8897505560b840eb4057807a031c31f863d0c6a002401586e503ce00b415886ff000a002c04284b3096e1ba402a801d050a342413b86bd0d72123402b85a30692194c08040578016048c42f40558a2e1f54210403d800a0024031802b0dca353401e848b0c3900f601586e50012086415886690dfe002c00281d3005a144c0588653007a00cc78281e300ae114c33780a5135e245448d8ddd0abe05a420182851d4100f601586e505621bfc334802d0012086428980b10ca60014031868d1a9a002c0e98085028e12dc37487d5003a0a141f081cf121a251401e85e500aa03bc071828d0d961fa411f84f11b4d015675084e4807b0a140cd8db11ab6156c46884630abe100a00ec00b03a60b640b488d30b8205040c4818f1b620fa410e4009801214c419280090a6200a415886690dfe007408b86530a2e10d4058401d80561b9400486e904fd002615886ff00561b94346806f0cd200146a6800b03a600f404480c90eea048406d84350066110c06e801d01ca03dc03981030252002424384c900a9007600e801102f1))) (q (q (ReplayFast.packedGroup 6 0x129c28d831b000a00ec0f588a900d5013e00084468037001402e8051009e00ec00083930ce6129c28d842f001e0224139801b011a2484154862b011e200c1c1408f800a1dcc693408d91820adc7288356803700a41fd86f1003502260148007019a0c3c3298113083e13ea028c0050cd2013c37d803b00020144346806101060c6a028c0050002111c028810d093219a402786fb0076001c014805d052a1a340418e2104e61b8c795824507c2231407780f11122217406181af044606240ff4051800a19a402786fb00760004028868d011a01840418088811b10b447e81fa81070fec329812d10d50146003802900ba064c715826f118a21740ff404f800a000422380510726146c253804f034600b41fd803b000e01842de88a500d738a4088850280a3018400080510d1219a402781a30ca200b41fd80050dfe39cc07d4069800a00b42854051800a000402781a3005a0fec01d8061001a22342428007088e014425384fa80a300140308485052a0afc17f404f80020144027844700d219cc253842f001e3acc1398ec3000a0174014803b07f6032c0898e7511ee04d40934069800a00042238051009e017401d810d0932382c03486e30f2208e2034c6890002013c014819304ea020c43e888711ba24fc37186a70f221ef45cb4051800a01ac01d800100a201740f588d11152001c2238069094e0bcc527850309f605540778463039501a60028001088e00ec02e8051025a252c1fd802900d101ae002803b00ba0004028812d12960fec014851b06be0e4c034c1470cd21a3414a8eaf0d961fac156405188fa14a2000c0510001007e21a822b1a41002e0028171045611a405940018082002c03480010dca0a9425c8a76800301a4000800b0fba01ac00f806300f3122c039c0450c39007e00286ff05e6086400581710a2600b42e182d5093e001428f87710042341400f406b800a002c0b880010fba1964034851f05e601ac03c8021006611142218d3f0c7e190c03988e903b2174c2e4849f05060b5417082e311a638040eb85c112da1b8409c8751049d01e600282f3001600043ee86590a3e021468284b70cfe01ce002863f0e0a14fc474406b800a1bfc17980290016147c0b885130456002423485c311ee240405982d51bba21e43bb82d31a3e0f84733406980d201ac002800b05e602bc002800b19d2147c0b88513005a12a41158651080e23dc0f18db5035e054a035c069001602bc00286ff00160fec254822b0ca2340c47b8901110e21e4139805f1b52349412986691a6101a60028001001605c432c8069050a33a4242817f02c2155c3bb86690a2608ac00f4069800200140058171015e08ac28980290a3e0bcc37f85c305aa01a40c18669003d01a632c89c6803f001428f85691e0e349a000c01f000a002c28f817105e60b6452788d3115617040aa815311be135400081af136e236c37280fc80cb072474e401f800a002c16c8a4f11a61704159400b800a05c40128051000a002c03486e500ca018428f801f004210d401d817105e6055445488a51b6a07ac6c389150cbe293c16a806b026e271c4d385bc80d7001428f81710ad215946b189af0bbe1f5c6914069800a147c005801f004200ec0b880650fba0bcc0aa88a51b0e0a0a032c0050076001428f817105e61bfc6c8816880b703cc37f80b0803f007c028c0050a2a147c0b882f305ba0c5c71c401f800a007c005803b0a3e05c402881551152157c2ba8db5116222946c388831be61bfc52782d305aa0b64191806100b600d40d980650266263c0d880f51b85019600286ff0a3e05c40aa88a51b0e0b4c1918a4f05b20b54456896d113216f44b3862b0e9e1ddc3eb8e6a80b700a407981f507be07da02bc8030629007e002803b0a3e05c402881551152229445680471b0e07044b6862b0c621d3c3b887770faa0a0a005c005001600ec28f817100c2007c002803b03d610fa028c2f30009011e002803b00ae3482005c0510016193c002877505e60992005c00b1b06001401d851f02e2011a02bc06103d5014e002802d0a260fec01d81710d1601841c88271025a225c4628d1f068604fa028c005001600ec28f81711a42011e03081eb003f22a473d400b800a05c4012800500ba00a401d8171003e002c02386fb0eea193c28a82dd00a1011e02381b3001e016a023c04700a61bfc02b405b8ce6129c2174057800a00a428f817105e6170c0aa8e2d05aa22a44568189031a16fc4b683df0c56349c1b687770fad011e00280290a3e05c40c982f31c59002e334804700150146188813e808f001428f82f307c9002e002800b018a0434334801f00ba147c32f804700a601440d9823100260044231847b08de382c17984230dc612943eb843b0cfd014e00282f30dfe26e2028c00500160314014803b0a3e05c417986ff0b8638b41a986e305aa06241ef82ae808f001400580c5003e1a24014851f02e2064c13a84d5000a017401d8897113a07446da888302a202b403d401f9c42002e00283fb0076147c0b881c1114a39ea002c01f000a019400580568073029c0dd401f856200141e68065001600e400f80ef01ea071402880d8803f01a421a804700a200e40328053000a359404788eb0ce614dc0198999156e007c02d87750c9e1454035401f800a266437f8053001607141ef801f0eea) (ReplayFast.packedGroup 6 0xb44c94015801a0004194804d091619dc021801500c601ca00ac00105b20ca437988c11baa1ba400a82ca809b001416c802d11be144c44b889d1afe37742af86f31aaa08ac2034011800a145479c400d80220034002801d02e2135444b8d7f0d1626d201bc011000a00740b884d5112e35fc479401d800219dc2978214802b0bb4095400d801a004616e8001000a017c01483290dfa102c03788d111a618bc2df85c115e20a22006c001001a270400080051cd209bc0c882cd02e208a41438996801b0014346805f0052064c03788f306520b6431888c11baa226c00682cb029204e2001c003000300140008011086a01a2000c01d002200540008447006600c637282a514ed0076002801d04ae0bd400c8011086a00540008007008a111c6808033019e23dc480819501c2221c43c868f0ce6012c74186db0fd20a34018809700320e741cd832707960602018c05f02863b6c6848b1a803b001400e8011086a00540008007008a111c68080330a2e033c47b841d01c20a9434786731a52306402586e10ee6146c3f4874d19822b1c0a285e903922d0a00ec005002200cc00a8001000e0114223803100c601940b780370bd20074152868f0ce61b8407682f307762a9201bc015002200cc022803100ca000432c80070f221f5401b828507c234fc42d8643100a028c6088a2b08f2024c21d832d06dd00de00880011a0200b4002816f05e61bfc39f4031800a00040088d01088e00540228033086a00c4152868f0ce6306402586e105e61bfc1a6851b0fd20a0c4688e010abe25b42a4861f0ea500c6000808d003b000400886e9088d004600a80110037013424440118022005400d8d0680230054028804d0022014400a80011a42007401882d505be0a1468386e91a1204bc0de40318022348400e8517005a0054000800700621dcc038813f1a0e038444b40318a2e194c37d80150e3e0834683401d80a200540008d07009e0054683805100021ba43c887d5000a00040038015002201c4683868d008a348401680850932341417986ff066a1cfc468801307d224a400e401380c6096a008c051002a01340028077014a023c37d80150002001c17982dd0a4638e40e48e0112da02a428b8d9b000a00540e482f31a120f846828085000210640d68013002200dc0188487084602b43b887990f2e349c1d681d70a361fa447483c70cf20c2a056c0070af6216c29287fd15ad02a61278912814b001400a83371a0d023e00a8d07000201dc046c2ad066e001203bc051002a01da038c00502de0fa46ab4051891200560028051086a0054034c00100b30a5c6804051800a005417a800100823bdc00281b7007601c40ab401b828e24b200ac061000a00ec0008069002a10d40418d00802b001401d801b00a201a400a808d0dca0004339805900d606ec31b808f100615bc21486d680d7001447580a90a360bf202cc005002a00ec00d805100d2023401a806b01021b940008059011e026c20087990ae1026e1ef82790536043c162408f80a21bb400d40818dca0a840404059807e042c02c408d87f600b437884148113001416e8e3b029501ae00d805100d2193c3e282eb1b4224dc6bf8c0a80d300140288015003600ec0008069086a119410d406980a2006c00080690dda0ab2034c01500d234aa028c005002a00ec030805100d610d44db808387f600b437880ce80d7001403580510df6018400a801b0076011c690895b07f600b432985170722003447b888d0ce6033c20484d9098202f414683590ee61c22035c00500a21bec0308015007619a43468083136d01460028061002a00ec4db812d03d6234c45482f30dfe05a41698e41050a1f740cd83df038d005600d8001000e00a4079801500a201ac235807d8c9e0174345827300fe221c03e893f0d4e1ef43df8803023101f60028887127e21f43e2827506a901ae002801500ba006c01d800100b63404002803b0036017400a805b1b360144339806b00f73b1c217406b800a01ec01d805d003603cc00a80510ce601ac02d8d9b0df600a400084991c160f7c044887d12aa01fc03e826d031208f416e8773011a189438d87bd08320dcc01b820f05d10236002803b00ba005401482dd05ed022600284990076017400d80f3002a014437d8029083a37746d18391119602ec315828d035e0d643b9818b078a29943f481be80f7001401d805d0036005402d8d9b1df901ae37d802905be064c1378ad900f61894317887d110235fc4ac8267051a25241ac405b8052194c234851702263522028c005003603cc01d8001000e19a424d86e5052a1a3446582451bee1ba4137894d1a120f841674015800a006c079805d007601ac00a80510036000402d87dd000a10d4079805d005200ec1a38d0110fa11a409685811e46234c1ef8ee6802b001400d80f300ba00ec00a806b800a11ac01480010d1609cc76e807f0c4a21f44438ddd127e1a9c3de86ed0f220a0a00ac0050036016c32c805101e619cc17986ff002a10bc215800f0a36148420c800505e60174014803b07f607ac73a88a9042d005600286730d1e196424c84b5096201ac777841908c6121c0098011002a382c2118c2c80d70014079805d005200ec1fd8469110a04b4551888111a6305a028c01b0002016c027c6e90559006e028804f0036018400080070726)) (q (ReplayFast.packedGroup 6 0xb940d88302804f000408f805105da3bda00cc00500260b7401d83fb005a2bc41c88896802f003400080050006004c37e851505ba00440b88025007601740148af1006e170c03688970ee20bb41f08db51bba009c205851b064621fc0a84013800a05c401280110026010c01a803f039a11fc04081b30066197c00c80610076011c2228443115221c400b80f5036202e41468a76802f0004006804f033601543c4804b04be005c13c810f01390156000800d0e02247469f403f800a00040098043186605c4012801900c219c4380801101ae020402388a91b6a21c448a80670bca05ac01f8435135e015428d8104807f0004001849901ea01ac116803f0a72056c0f289e880cf000400680d70cbe00d402786710e0234ac21a84450886015408f82f90136097a02ac0010ee21e0c2f1856c809f003475f404780020014009804301ae00643388701002205c401d804e808700040068005002600640308671002200ec1fd802d0a2619440f58863017e227445488f7086a10dc4b384090726129c231851b085e38a400780170222027a009c01900c2004413980130086001400087010cbe00a43388171007607e402380f300fe21f46da804f80a21bb43c14047800219c421f84a70366003c217404380220064009868b005209cc021828d008e03cc76c4043800a0034008801900261a2c0148171004a09cc030803b008e03cc2358eb700fe063443e83df1b6a35fc1238042808f000432f8671087e129c03d401380520044289801280330044372801901ae0014000817100221c0401d86771e5623046ca80510dc61e0a021c003000a0f041e282ed035e053a00cc0110dca00b428986510026018400c402b8002078200cc005052a00b41fd803b025a03ac43188c5111a0b9436f826d016d004e00283fb007601740ea4011800a00340b880250076018400882dd0a2a1bf40098d9b00321a3c01580370052122c6908285086a08f40b086b90bc61ef42b6878d0e3900de002851505ba04f4578402b801a1dc43bc87408033001401d806100220b7400989b7000a00340b880250076018400882dd0026031434682950a2a00a41608af107be225c09e894107221dc43bc862b1a120952009c00502e207740264011801a004434780130032122c6084019801a0004002801100260b343ee80df1cd235d402786710e0205c4030803b00520064454898b0b7d0066002803b00a200846e04013800200140068003002239a46ba87dd0cb21c040b8802500c200ec0f5812d005a144c44e88a9118a04fc74c815502a225f416a818905da0b1c0d78373078e09b40b34011801a00143ee8171004a00440628013003208dc2834019800a0034000868d052a1f7401d802901e6232c1f18df70c561ba44a683e10055004e00687dd002211f432c813080230014006817100c200ec0f5812d005a144c44e88c5027604fc05b86f503123352006c001000a003400c80370f160a240038013064e004413888cf00820bbc16d824d11a637743e288ab11ae019c1a8834b035e06240c983cb1b62088a01bc011001a01a40204013800200140068019006e1e2c0db803b002500de002800d02e20092008c005000600040088671001a095c74184990dfa17cc25c4013919e0bbc00988d2802b0004223804880230004008817b0002003400c80110512005401b804700861b9432787c501220152021c005001a06dc02140558dfa0222023c001005a0fec0088289001a0c9c346882b00c21a62008c01505be00dc0088063008e08dc0394047800a05c411587f2802300dc00a8011008e1b9421f82371c25011e002800d036e00ec021c037064e010c24d81ee80230014000817105be003401686530fe62bc421a889d05ce011c2a787c500210056020800c802722ac033400d802600543e282dd001a0ca44bd8d730a2a377400388d700aa09c41828351079606240c78db10392088a02ac0151ae623446e48c0b0025014e00085350a72168a00ac001000a004c02980150e0209c4006803506520b640378071000e0a243c3805515b601d46ee87bd02de235c0e480aa80e30004380807080eb00040028671048201446c482ca80e3000415280630ce212e439d8045015e08d430e8065009603b42f2809509e2047c1d78b6480df000416c865f0ce2302c5e388c11afe0bb46ea8937025635542f78dac80a7004c029851712f5014e000801500260ca416c805300e20154468855f053a0922029c01300a6007200ac06f00261b9400a800d034602444bd406f80de0014009851705ba005437e823b12aa3774371814a80df007400ac0130dca01bc00a80af00e3001432888df0a2608ac016889d0abe101a037c01300d314544bd401580261b94006801501ad01460008005023e0414176807480270004009817b00a2004c006800100c20a2419482d900aa23440f589b680ab0004205810905950146000800d002605ec00083290512018437988c5025a26da026c00502e20b74016867b15e210d41158047113900560028061007605c40168513025a07ac462889d0de602dc1a0813e80270034009800505b60ca437e82d111a6170446f89b68027000400a804f1cd23c5c006804d054a379c00f82b9045e004c0198054809f000478e404d800a0ca401d8061009a122c01685131325013600281cd0c3a) (q (ReplayFast.packedGroup 5 0x417782dd063238e2004c04100070004003817b0006001c004801b0066002c37282a50db9002e00280070002002400d80330016011403284350cee018c0b88ce9087e087c073802d0ca2144c33d83b7080e1c0409588d9023e179c48b87710ad9002e0038009003600cc0058031015d002e0028007001a0004004801b006610d401481711a06144c4808879133a39c2004c007000205ec0008007001212e46f34009800e002403180790002003c00486e9009a0302004c00500020034003800f02e200a402f89230a3600246cd800b031a179407c83e70dd200f4684813b1d6e21e4231891f011610d42b2400b800a001c001800d000200a402f89230a361a34007817107be004401e8d090016021421a802110b6177c2b28917113204fc16a82dd005d002e003800d0002000c68481c907be248c3fc84b30016035422d83c7065a1d74029860910b5002e0008007001a000c00284b31a1207241ef89230a3601142cc87f9001618240298439065a065c3fa80e306de0f0c16a828d04da0bb413e8eb880231ba4007400b8002001c0068923124a088c0cf80528013001400080071246146c014800f02e208ac289867b0016002432c877112020ec4015400f800a001c006801300c6007c674828502fe021c24280110aae02842f38189001e347c6ba8879123e05d2009c007015e001c00280011246146c33b81710456144c33d8013035e0724692889710f236d448f81530aca0bb42f3812a80270014003800d0002004c24c808502e208ac33d86590a26112422580228027001400381710a2612a455d4011801a3ca2003c001000a00440038049086a0162003c005001a000400380110322003c00e86fd05ba14bc01d806100263404690864f04d210642bd8433014d004e00e8083086a004a003c0050002004400e803b00ba001c00a804900b63402003c005000200a402e80110322003c297801d000e00ec00b805b01e63404290822d1c16006403e8dc08033000c0068011000e1b9437487d8802f0044223801100270004297856e802300140008019002e004c28a80110c9e05c4012803b0cee00d40308037007210d401980270ee200843c082650a3605344aa895d05da35646d18875051a030c2b684d10171009e0008005000605c400880130a2a005c00c8035007600943278677006e00e401980270c861b5a01cc001000a1bf428a8171007e009c3b8820b0f020994191895512ba0bb46da88750072146c2b381df02a2178c0d78056807f18e40dd4037887e026201ac001000a19dc01a864f004a00ec37280c5046e0a5421f8e4d0c72018401387710f0225546bf8da30186) (ReplayFast.packedGroup 0 0xc0028009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529234 : (runProg 6 (evenMask 217) (s529234,get4 s529234 0) p529234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [27, 51] (by decide))
  have Z1006 := (m.lowC 19 0 [18, 17, 23, 27, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [18, 17] (by decide))
  have Z1008 := (m.upC 19 1 [18, 23] (by decide))
  have Z1009 := (m.upC 19 1 [18, 27] (by decide))
  have Z1010 := (m.upC 19 1 [18, 3] (by decide))
  have Z1011 := (m.upC 19 1 [18, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 23] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5873 := (m.poolC false [5] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [6] [] 0 0 (by decide))
  have Z5876 := (m.poolC false [10] [] 0 0 (by decide))
  have Z5877 := (m.poolC false [15] [] 0 0 (by decide))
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
  intro h10 h21 h25 h35 h56 h76 h106
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u120 := (R u56 Z2840 56)
  have u99 := (R Z5883 u35 35)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s529234 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3244,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z796,Z4773,Z796,Z796⟩,⟨Z1733,Z5593,Z1733,Z1733⟩,Z2472⟩,⟨⟨Z271,Z3375,Z271,Z271⟩,⟨Z1120,(R Z4922 u76 76),Z1120,Z1120⟩,⟨Z1964,Z5758,Z1964,Z1964⟩,(R u84 Z2669 84)⟩,⟨⟨Z383,Z3641,Z383,Z383⟩,⟨Z1386,Z5191,Z1386,Z1386⟩,(R Z2080 u120 120),(R u113 Z2921 113)⟩,⟨⟨(R u109 Z659 109),Z3880,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1561,(R Z5383 u106 106),Z1561,Z1561⟩,(R u45 Z2297 45),Z3078⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3267,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z826 u76 76),Z4811,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨(R u99 Z1798 99),Z5629,(R u99 Z1798 99),(R u99 Z1798 99)⟩,(R u49 Z2491 49)⟩,⟨⟨Z296,Z3420,Z296,Z296⟩,⟨Z1173,(R (R Z4984 u76 76) u106 106),Z1173,Z1173⟩,⟨(R u99 Z2004 99),Z5802,(R u99 Z2004 99),(R u99 Z2004 99)⟩,(R u56 Z2748 56)⟩,⟨⟨Z405,Z3739,Z405,Z405⟩,⟨(R u84 Z1438 84),Z5247,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R Z2210 u35 35),Z2971⟩,⟨⟨Z717,(R Z4099 u76 76),Z717,Z717⟩,⟨Z1584,Z5445,Z1584,Z1584⟩,(R u109 Z2327 109),Z3102⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3287,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1006 20),(R Z4852 u106 106),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u99 Z1846 99),Z5658,(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u113 Z2514 113)⟩,⟨⟨Z325,Z3521,Z325,Z325⟩,⟨(R u84 Z1220 84),(R Z5035 u76 76),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2031,(R Z5844 u106 106),Z2031,Z2031⟩,(R u56 Z2790 56)⟩,⟨⟨(R u10 (R Z484 u9 9) 10),Z3818,(R u10 (R Z484 u9 9) 10),(R u10 (R Z484 u9 9) 10)⟩,⟨Z1505,Z5290,Z1505,Z1505⟩,Z2242,Z3006⟩,⟨⟨Z753,Z4334,Z753,Z753⟩,⟨Z1601,Z5468,Z1601,Z1601⟩,(R u45 Z2385 45),Z3171⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R Z3316 u120 120),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u21 Z1025 21),Z4878,(R u21 Z1025 21),(R u21 Z1025 21)⟩,⟨(R Z1920 u97 97),Z5727,(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u113 Z2557 113)⟩,⟨⟨Z346,Z3608,Z346,Z346⟩,⟨Z1327,Z5079,Z1327,Z1327⟩,⟨(R u56 Z2049 56),Z5887,(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z2839⟩,⟨⟨Z557,Z3850,Z557,Z557⟩,⟨Z1541,Z5341,Z1541,Z1541⟩,Z2262,Z3038⟩,⟨⟨Z774,(R Z4742 u76 76),Z774,Z774⟩,⟨Z1636,Z5506,Z1636,Z1636⟩,Z2440,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3250,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z805,Z4787,Z805,Z805⟩,⟨Z1737,Z5602,Z1737,Z1737⟩,Z2477⟩,⟨⟨Z276,Z3382,Z276,Z276⟩,⟨(R Z1125 u85 85),(R Z4932 u76 76),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨Z1968,Z5763,Z1968,Z1968⟩,(R u49 Z2682 49)⟩,⟨⟨Z389,Z3689,Z389,Z389⟩,⟨(R Z1390 u89 89),Z5206,(R Z1390 u89 89),(R Z1390 u89 89)⟩,(R u109 Z2121 109),(R u113 Z2933 113)⟩,⟨⟨Z671,Z3887,Z671,Z671⟩,⟨Z1565,Z5396,Z1565,Z1565⟩,(R u109 Z2314 109),Z3082⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R u56 Z3273 56),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4831 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u99 Z1809 99),Z5638,(R u99 Z1809 99),(R u99 Z1809 99)⟩,(R u49 Z2496 49)⟩,⟨⟨Z300,Z3427,Z300,Z300⟩,⟨(R Z1177 u85 85),(R Z4997 u76 76),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u99 Z2010 99),(R Z5818 u106 106),(R u99 Z2010 99),(R u99 Z2010 99)⟩,Z2768⟩,⟨⟨(R u10 Z471 10),Z3763,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u25 (R u21 Z1452 21) 25),(R Z5261 u106 106),(R u25 (R u21 Z1452 21) 25),(R u25 (R u21 Z1452 21) 25)⟩,Z2219,Z2979⟩,⟨⟨Z721,(R Z4163 u106 106),Z721,Z721⟩,⟨Z1588,Z5449,Z1588,Z1588⟩,(R u45 Z2331 45),(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3296,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u84 Z1010 84),Z4857,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u99 Z1850 99),Z5675,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u113 (R Z2521 u97 97) 113)⟩,⟨⟨Z330,Z3530,Z330,Z330⟩,⟨(R u25 Z1242 25),(R (R Z5040 u76 76) u106 106),(R u25 Z1242 25),(R u25 Z1242 25)⟩,⟨Z2035,Z5866,Z2035,Z2035⟩,(R u56 Z2797 56)⟩,⟨⟨Z520,Z3823,Z520,Z520⟩,⟨Z1521,Z5304,Z1521,Z1521⟩,Z2246,Z3020⟩,⟨⟨Z758,Z4446,Z758,Z758⟩,⟨Z1605,Z5480,Z1605,Z1605⟩,(R u109 Z2409 109),Z3183⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3320,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u21 (R Z1048 u17 17) 21),Z4893,(R u21 (R Z1048 u17 17) 21),(R u21 (R Z1048 u17 17) 21)⟩,⟨Z1937,(R Z5732 u106 106),Z1937,Z1937⟩,(R u49 Z2586 49)⟩,⟨⟨Z350,Z3613,Z350,Z350⟩,⟨(R (R Z1338 u74 74) u89 89),Z5097,(R (R Z1338 u74 74) u89 89),(R (R Z1338 u74 74) u89 89)⟩,Z2058,(R u56 Z2848 56)⟩,⟨⟨(R Z562 u76 76),Z3855,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1547,Z5361,Z1547,Z1547⟩,Z2266,Z3048⟩,⟨⟨Z778,(R Z4746 u76 76),Z778,Z778⟩,⟨Z1642,(R Z5514 u106 106),Z1642,Z1642⟩,Z2455,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3256,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z812,Z4797,Z812,Z812⟩,⟨Z1754,(R Z5618 u106 106),Z1754,Z1754⟩,Z2481⟩,⟨⟨Z287,Z3388,Z287,Z287⟩,⟨(R u21 Z1143 21),(R Z4947 u76 76),(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨Z1972,Z5781,Z1972,Z1972⟩,(R u113 Z2712 113)⟩,⟨⟨Z394,Z3713,Z394,Z394⟩,⟨(R u20 Z1396 20),Z5219,(R u20 Z1396 20),(R u20 Z1396 20)⟩,Z2150,Z2959⟩,⟨⟨Z685,Z3998,Z685,Z685⟩,⟨Z1573,Z5416,Z1573,Z1573⟩,(R u109 Z2318 109),Z3090⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3277,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z934,Z4838,Z934,Z934⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5644,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,(R u49 Z2502 49)⟩,⟨⟨Z310,Z3469,Z310,Z310⟩,⟨(R Z1181 u85 85),(R Z5016 u76 76),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u99 Z2015 99),Z5826,(R u99 Z2015 99),(R u99 Z2015 99)⟩,(R Z2781 u120 120)⟩,⟨⟨(R u10 Z475 10),Z3771,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R (R Z1494 u85 85) u89 89),Z5268,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,(R u99 Z2224 99),Z2994⟩,⟨⟨Z729,Z4262,Z729,Z729⟩,⟨Z1593,Z5454,Z1593,Z1593⟩,(R u109 Z2358 109),(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3303,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1015 84),Z4863,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1855,Z5712,Z1855,Z1855⟩,(R u49 Z2528 49)⟩,⟨⟨Z334,Z3559,Z334,Z334⟩,⟨(R u25 (R (R Z1260 u9 9) u17 17) 25),(R Z5046 u76 76),(R u25 (R (R Z1260 u9 9) u17 17) 25),(R u25 (R (R Z1260 u9 9) u17 17) 25)⟩,⟨Z2039,Z5876,Z2039,Z2039⟩,Z2830⟩,⟨⟨(R Z534 u9 9),Z3829,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1525,Z5318,Z1525,Z1525⟩,Z2251,Z3024⟩,⟨⟨Z764,Z4630,Z764,Z764⟩,⟨Z1616,(R Z5491 u106 106),Z1616,Z1616⟩,(R u109 Z2419 109),Z3191⟩⟩,⟨⟨⟨Z258,Z3324,Z258,Z258⟩,⟨(R u21 Z1085 21),Z4902,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1953,Z5744,Z1953,Z1953⟩,(R u113 Z2612 113)⟩,⟨⟨Z355,Z3617,Z355,Z355⟩,⟨(R u25 Z1354 25),(R Z5120 u106 106),(R u25 Z1354 25),(R u25 Z1354 25)⟩,Z2065,(R u56 Z2862 56)⟩,⟨⟨(R u10 Z569 10),Z3860,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨Z1551,(R Z5366 u106 106),Z1551,Z1551⟩,Z2274,Z3052⟩,⟨⟨Z784,Z4751,Z784,Z784⟩,⟨Z1654,Z5527,Z1654,Z1654⟩,Z2460,Z3229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3261,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z819,Z4805,Z819,Z819⟩,⟨(R (R Z1762 u97 97) u106 106),Z5623,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,Z2485⟩,⟨⟨Z291,Z3413,Z291,Z291⟩,⟨Z1163,(R Z4965 u76 76),Z1163,Z1163⟩,⟨Z1977,Z5793,Z1977,Z1977⟩,Z2734⟩,⟨⟨Z401,Z3727,Z401,Z401⟩,⟨(R u84 Z1425 84),Z5239,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2157,Z2967⟩,⟨⟨Z705,(R Z4066 u76 76),Z705,Z705⟩,⟨Z1577,Z5438,Z1577,Z1577⟩,(R u109 Z2323 109),Z3097⟩⟩,⟨⟨⟨Z88,(R u56 Z3281 56),Z88,Z88⟩,⟨Z988,Z4844,Z988,Z988⟩,⟨(R Z1839 u35 35),Z5651,(R Z1839 u35 35),(R Z1839 u35 35)⟩,(R u113 Z2508 113)⟩,⟨⟨Z321,Z3475,Z321,Z321⟩,⟨(R u84 Z1209 84),(R Z5026 u76 76),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u99 Z2022 99),Z5836,(R u99 Z2022 99),(R u99 Z2022 99)⟩,Z2785⟩,⟨⟨(R u10 (R Z480 u9 9) 10),Z3813,(R u10 (R Z480 u9 9) 10),(R u10 (R Z480 u9 9) 10)⟩,⟨(R (R Z1499 u85 85) u89 89),Z5280,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R u99 Z2232 99),(R Z2998 u106 106)⟩,⟨⟨Z745,Z4318,Z745,Z745⟩,⟨Z1597,Z5459,Z1597,Z1597⟩,(R u109 Z2365 109),(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z3312 u120 120),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z1019 84),Z4871,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u109 Z1905 109),Z5722,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2553 113)⟩,⟨⟨Z341,Z3599,Z341,Z341⟩,⟨(R u25 (R u10 Z1294 10) 25),Z5062,(R u25 (R u10 Z1294 10) 25),(R u25 (R u10 Z1294 10) 25)⟩,⟨Z2043,Z5882,Z2043,Z2043⟩,(R Z2835 u120 120)⟩,⟨⟨Z550,Z3845,Z550,Z550⟩,⟨Z1530,Z5326,Z1530,Z1530⟩,Z2256,Z3031⟩,⟨⟨Z770,Z4702,Z770,Z770⟩,⟨Z1630,Z5498,Z1630,Z1630⟩,(R u109 Z2423 109),Z3199⟩⟩,⟨⟨⟨Z267,Z3328,Z267,Z267⟩,⟨Z1116,(R Z4912 u76 76),Z1116,Z1116⟩,⟨Z1960,Z5751,Z1960,Z1960⟩,(R u113 (R u99 Z2617 99) 113)⟩,⟨⟨Z368,Z3633,Z368,Z368⟩,⟨Z1374,Z5147,Z1374,Z1374⟩,Z2074,Z2893⟩,⟨⟨(R u109 Z648 109),Z3868,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1555,Z5371,Z1555,Z1555⟩,(R (R Z2291 u76 76) u106 106),Z3064⟩,⟨⟨Z790,Z4759,Z790,Z790⟩,⟨Z1658,(R Z5567 u106 106),Z1658,Z1658⟩,Z2468,Z3238⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3246,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z797,Z4775,Z797,Z797⟩,⟨Z1734,Z5595,Z1734,Z1734⟩,Z2473⟩,⟨⟨Z272,Z3376,Z272,Z272⟩,⟨Z1121,(R Z4924 u76 76),Z1121,Z1121⟩,⟨Z1965,Z5759,Z1965,Z1965⟩,(R u84 Z2670 84)⟩,⟨⟨Z384,Z3654,Z384,Z384⟩,⟨Z1387,Z5197,Z1387,Z1387⟩,(R Z2081 u120 120),(R u113 Z2924 113)⟩,⟨⟨(R u109 Z660 109),Z3881,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1562,Z5385,Z1562,Z1562⟩,(R u45 Z2305 45),Z3079⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3268,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z827,Z4812,Z827,Z827⟩,⟨(R u99 Z1799 99),(R Z5632 u106 106),(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u49 Z2492 49)⟩,⟨⟨Z297,Z3422,Z297,Z297⟩,⟨Z1174,(R Z4985 u76 76),Z1174,Z1174⟩,⟨Z2006,Z5808,Z2006,Z2006⟩,(R u56 Z2749 56)⟩,⟨⟨(R u65 Z443 65),Z3756,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1447,Z5258,Z1447,Z1447⟩,Z2212,Z2972⟩,⟨⟨(R Z718 u74 74),(R Z4102 u76 76),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1585,Z5446,Z1585,Z1585⟩,(R u109 Z2328 109),Z3103⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3291,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1007 84),Z4853,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u99 Z1847 99),Z5661,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u113 Z2515 113)⟩,⟨⟨Z326,Z3522,Z326,Z326⟩,⟨(R u84 Z1225 84),(R (R Z5036 u76 76) u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2032,(R Z5851 u106 106),Z2032,Z2032⟩,(R u56 Z2793 56)⟩,⟨⟨Z512,Z3820,Z512,Z512⟩,⟨Z1506,(R Z5295 u106 106),Z1506,Z1506⟩,Z2243,Z3007⟩,⟨⟨Z755,Z4350,Z755,Z755⟩,⟨Z1602,Z5475,Z1602,Z1602⟩,(R u45 Z2393 45),Z3173⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3317,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u21 (R Z1044 u17 17) 21),Z4880,(R u21 (R Z1044 u17 17) 21),(R u21 (R Z1044 u17 17) 21)⟩,⟨Z1924,Z5729,Z1924,Z1924⟩,(R u113 Z2558 113)⟩,⟨⟨Z347,Z3609,Z347,Z347⟩,⟨Z1332,Z5083,Z1332,Z1332⟩,⟨(R u56 Z2050 56),Z5888,(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u56 Z2842 56)⟩,⟨⟨(R Z559 u76 76),Z3852,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1542,Z5352,Z1542,Z1542⟩,Z2263,Z3044⟩,⟨⟨Z775,(R Z4743 u76 76),Z775,Z775⟩,⟨Z1638,Z5507,Z1638,Z1638⟩,Z2452,Z3205⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3252,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z806,Z4788,Z806,Z806⟩,⟨Z1738,Z5603,Z1738,Z1738⟩,Z2478⟩,⟨⟨Z277,Z3384,Z277,Z277⟩,⟨(R Z1127 u85 85),(R Z4940 u76 76),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨Z1969,(R Z5771 u106 106),Z1969,Z1969⟩,(R u49 (R u21 Z2688 21) 49)⟩,⟨⟨Z390,Z3690,Z390,Z390⟩,⟨(R Z1391 u89 89),Z5210,(R Z1391 u89 89),(R Z1391 u89 89)⟩,(R u109 Z2122 109),(R Z2942 u89 89)⟩,⟨⟨(R u10 Z676 10),(R Z3899 u76 76),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1567,Z5409,Z1567,Z1567⟩,(R u109 Z2315 109),Z3084⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3274,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4832,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z5640,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,(R u49 Z2497 49)⟩,⟨⟨Z307,Z3428,Z307,Z307⟩,⟨(R Z1178 u85 85),(R (R Z5005 u76 76) u106 106),(R Z1178 u85 85),(R Z1178 u85 85)⟩,⟨Z2011,(R Z5820 u106 106),Z2011,Z2011⟩,Z2769⟩,⟨⟨(R u10 Z472 10),Z3765,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u25 (R u21 Z1458 21) 25),Z5263,(R u25 (R u21 Z1458 21) 25),(R u25 (R u21 Z1458 21) 25)⟩,(R u99 Z2220 99),Z2983⟩,⟨⟨(R Z722 u74 74),Z4202,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1589,Z5451,Z1589,Z1589⟩,(R u45 Z2332 45),(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3297,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u84 Z1011 84),Z4858,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u99 Z1851 99),Z5682,(R u99 Z1851 99),(R u99 Z1851 99)⟩,Z2522⟩,⟨⟨Z331,Z3553,Z331,Z331⟩,⟨(R u25 (R (R Z1256 u9 9) u17 17) 25),(R (R Z5041 u76 76) u106 106),(R u25 (R (R Z1256 u9 9) u17 17) 25),(R u25 (R (R Z1256 u9 9) u17 17) 25)⟩,⟨(R u56 Z2036 56),Z5868,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z2813⟩,⟨⟨Z529,Z3824,Z529,Z529⟩,⟨Z1522,Z5311,Z1522,Z1522⟩,Z2248,Z3021⟩,⟨⟨Z760,Z4450,Z760,Z760⟩,⟨Z1606,Z5483,Z1606,Z1606⟩,(R u109 Z2410 109),Z3185⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3321,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u21 (R Z1049 u17 17) 21),Z4895,(R u21 (R Z1049 u17 17) 21),(R u21 (R Z1049 u17 17) 21)⟩,⟨Z1940,(R Z5735 u106 106),Z1940,Z1940⟩,(R u49 Z2588 49)⟩,⟨⟨Z351,Z3614,Z351,Z351⟩,⟨(R Z1340 u74 74),Z5100,(R Z1340 u74 74),(R Z1340 u74 74)⟩,Z2060,(R u56 Z2849 56)⟩,⟨⟨(R Z563 u76 76),Z3856,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1548,Z5363,Z1548,Z1548⟩,Z2267,Z3049⟩,⟨⟨Z779,(R Z4748 u76 76),Z779,Z779⟩,⟨Z1644,Z5515,Z1644,Z1644⟩,Z2456,Z3216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3257,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z813,Z4801,Z813,Z813⟩,⟨(R (R Z1759 u97 97) u106 106),Z5619,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,Z2482⟩,⟨⟨Z288,Z3390,Z288,Z288⟩,⟨(R u21 Z1144 21),(R Z4958 u76 76),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1973,Z5782,Z1973,Z1973⟩,(R u113 Z2713 113)⟩,⟨⟨Z395,Z3716,Z395,Z395⟩,⟨(R u20 Z1411 20),Z5220,(R u20 Z1411 20),(R u20 Z1411 20)⟩,(R u10 Z2151 10),Z2960⟩,⟨⟨(R u10 Z688 10),Z4019,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1574,(R Z5424 u106 106),Z1574,Z1574⟩,(R u109 Z2319 109),Z3091⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u56 Z3278 56),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z967 84),Z4839,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u99 (R Z1817 u97 97) 99),Z5645,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,(R u49 (R Z2505 u17 17) 49)⟩,⟨⟨Z315,Z3471,Z315,Z315⟩,⟨(R u20 Z1199 20),(R Z5021 u76 76),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u99 Z2016 99),Z5827,(R u99 Z2016 99),(R u99 Z2016 99)⟩,(R Z2782 u120 120)⟩,⟨⟨(R u10 Z476 10),Z3773,(R u10 Z476 10),(R u10 Z476 10)⟩,⟨(R (R Z1495 u85 85) u89 89),Z5272,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2225,(R Z2995 u106 106)⟩,⟨⟨Z730,Z4266,Z730,Z730⟩,⟨Z1594,Z5455,Z1594,Z1594⟩,(R u109 Z2359 109),(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3306,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1016 84),Z4867,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1870,Z5716,Z1870,Z1870⟩,(R u49 Z2530 49)⟩,⟨⟨Z335,Z3560,Z335,Z335⟩,⟨(R u25 (R (R Z1261 u9 9) u17 17) 25),(R Z5048 u76 76),(R u25 (R (R Z1261 u9 9) u17 17) 25),(R u25 (R (R Z1261 u9 9) u17 17) 25)⟩,⟨(R u56 Z2040 56),Z5877,(R u56 Z2040 56),(R u56 Z2040 56)⟩,Z2831⟩,⟨⟨(R Z535 u9 9),Z3830,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1527,Z5319,Z1527,Z1527⟩,Z2252,Z3025⟩,⟨⟨Z767,Z4638,Z767,Z767⟩,⟨Z1622,(R Z5492 u106 106),Z1622,Z1622⟩,(R u109 Z2420 109),Z3193⟩⟩,⟨⟨⟨Z261,Z3325,Z261,Z261⟩,⟨(R u21 Z1086 21),(R Z4905 u76 76),(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨Z1954,Z5745,Z1954,Z1954⟩,(R u113 (R u99 Z2613 99) 113)⟩,⟨⟨Z357,Z3619,Z357,Z357⟩,⟨(R u25 Z1357 25),Z5127,(R u25 Z1357 25),(R u25 Z1357 25)⟩,Z2067,(R u56 Z2864 56)⟩,⟨⟨Z571,Z3861,Z571,Z571⟩,⟨Z1552,Z5367,Z1552,Z1552⟩,Z2276,Z3053⟩,⟨⟨Z785,Z4753,Z785,Z785⟩,⟨Z1655,Z5556,Z1655,Z1655⟩,Z2461,Z3233⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3263,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z823,(R Z4806 u106 106),Z823,Z823⟩,⟨(R (R Z1763 u97 97) u106 106),(R Z5625 u106 106),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,Z2486⟩,⟨⟨Z293,Z3415,Z293,Z293⟩,⟨Z1164,(R Z4967 u76 76),Z1164,Z1164⟩,⟨Z1987,Z5794,Z1987,Z1987⟩,(R u56 Z2736 56)⟩,⟨⟨Z402,Z3729,Z402,Z402⟩,⟨(R u84 Z1429 84),(R Z5240 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2189,Z2968⟩,⟨⟨Z711,(R Z4070 u76 76),Z711,Z711⟩,⟨Z1578,Z5441,Z1578,Z1578⟩,(R u109 Z2324 109),Z3099⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u56 Z3282 56),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1000 20),Z4849,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1840 u35 35),Z5652,(R Z1840 u35 35),(R Z1840 u35 35)⟩,(R u113 Z2510 113)⟩,⟨⟨Z322,Z3510,Z322,Z322⟩,⟨(R u84 Z1213 84),(R (R Z5029 u76 76) u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2023,Z5837,Z2023,Z2023⟩,(R Z2786 u120 120)⟩,⟨⟨(R u10 (R Z481 u9 9) 10),Z3814,(R u10 (R Z481 u9 9) 10),(R u10 (R Z481 u9 9) 10)⟩,⟨Z1500,Z5282,Z1500,Z1500⟩,(R u99 Z2233 99),Z2999⟩,⟨⟨Z749,Z4322,Z749,Z749⟩,⟨Z1598,Z5461,Z1598,Z1598⟩,(R Z2381 u106 106),Z3153⟩⟩,⟨⟨⟨Z194,Z3313,Z194,Z194⟩,⟨(R u84 Z1020 84),Z4873,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u109 Z1906 109),Z5724,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2554 113)⟩,⟨⟨Z342,Z3601,Z342,Z342⟩,⟨(R u25 Z1295 25),Z5072,(R u25 Z1295 25),(R u25 Z1295 25)⟩,⟨(R u56 Z2044 56),Z5884,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R Z2836 u120 120)⟩,⟨⟨Z551,Z3847,Z551,Z551⟩,⟨Z1535,Z5327,Z1535,Z1535⟩,Z2257,Z3032⟩,⟨⟨Z771,(R Z4733 u76 76),Z771,Z771⟩,⟨Z1631,Z5500,Z1631,Z1631⟩,(R u109 Z2424 109),Z3201⟩⟩,⟨⟨⟨Z268,Z3343,Z268,Z268⟩,⟨Z1117,(R Z4913 u76 76),Z1117,Z1117⟩,⟨Z1961,Z5752,Z1961,Z1961⟩,(R u56 (R u20 Z2646 20) 56)⟩,⟨⟨Z379,Z3635,Z379,Z379⟩,⟨Z1377,Z5171,Z1377,Z1377⟩,(R Z2077 u120 120),(R u49 Z2895 49)⟩,⟨⟨(R u109 Z651 109),Z3874,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1556,Z5372,Z1556,Z1556⟩,(R (R Z2292 u76 76) u106 106),Z3065⟩,⟨⟨Z792,Z4760,Z792,Z792⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5578,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2469,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3247,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z799,Z4781,Z799,Z799⟩,⟨Z1735,Z5597,Z1735,Z1735⟩,Z2474⟩,⟨⟨Z273,Z3378,Z273,Z273⟩,⟨Z1122,(R Z4926 u76 76),Z1122,Z1122⟩,⟨Z1966,Z5760,Z1966,Z1966⟩,(R u84 Z2674 84)⟩,⟨⟨Z387,Z3680,Z387,Z387⟩,⟨(R Z1388 u89 89),Z5199,(R Z1388 u89 89),(R Z1388 u89 89)⟩,(R Z2082 u120 120),(R u113 Z2927 113)⟩,⟨⟨(R u109 Z663 109),Z3885,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1563,Z5392,Z1563,Z1563⟩,(R u45 Z2312 45),Z3080⟩⟩,⟨⟨⟨Z35,(R u56 Z3269 56),Z35,Z35⟩,⟨(R Z828 u76 76),Z4818,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨(R u99 Z1800 99),(R Z5633 u106 106),(R u99 Z1800 99),(R u99 Z1800 99)⟩,(R u49 Z2493 49)⟩,⟨⟨Z298,Z3424,Z298,Z298⟩,⟨Z1175,(R Z4986 u76 76),Z1175,Z1175⟩,⟨(R u99 Z2008 99),Z5815,(R u99 Z2008 99),(R u99 Z2008 99)⟩,(R u56 Z2750 56)⟩,⟨⟨(R u65 Z447 65),Z3760,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u25 Z1448 25),Z5259,(R u25 Z1448 25),(R u25 Z1448 25)⟩,(R u99 Z2217 99),Z2973⟩,⟨⟨(R Z719 u74 74),(R Z4103 u76 76),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1586,(R Z5447 u106 106),Z1586,Z1586⟩,Z2329,Z3104⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3293,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u84 Z1008 84),Z4854,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u99 Z1848 99),Z5662,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u113 Z2517 113)⟩,⟨⟨Z328,Z3524,Z328,Z328⟩,⟨(R Z1232 u120 120),(R (R Z5037 u76 76) u106 106),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u56 Z2033 56),Z5856,(R u56 Z2033 56),(R u56 Z2033 56)⟩,(R u56 Z2795 56)⟩,⟨⟨Z518,Z3821,Z518,Z518⟩,⟨Z1516,Z5298,Z1516,Z1516⟩,Z2244,Z3009⟩,⟨⟨Z756,Z4374,Z756,Z756⟩,⟨Z1603,Z5476,Z1603,Z1603⟩,(R u45 Z2394 45),Z3176⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3318,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u21 (R Z1045 u17 17) 21),(R Z4888 u106 106),(R u21 (R Z1045 u17 17) 21),(R u21 (R Z1045 u17 17) 21)⟩,⟨Z1928,Z5730,Z1928,Z1928⟩,Z2574⟩,⟨⟨Z348,Z3610,Z348,Z348⟩,⟨(R (R Z1335 u74 74) u89 89),Z5090,(R (R Z1335 u74 74) u89 89),(R (R Z1335 u74 74) u89 89)⟩,⟨Z2052,Z5889,Z2052,Z2052⟩,(R u56 Z2843 56)⟩,⟨⟨(R Z560 u76 76),Z3853,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1545,Z5358,Z1545,Z1545⟩,Z2264,Z3046⟩,⟨⟨Z776,(R (R Z4744 u76 76) u106 106),Z776,Z776⟩,⟨Z1640,Z5508,Z1640,Z1640⟩,Z2453,Z3207⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u9 9) u17 17),Z3254,(R (R (R u1 Z18 1) u9 9) u17 17),(R (R (R u1 Z18 1) u9 9) u17 17)⟩,⟨Z807,Z4790,Z807,Z807⟩,⟨Z1750,Z5605,Z1750,Z1750⟩,Z2479⟩,⟨⟨Z282,Z3385,Z282,Z282⟩,⟨Z1129,(R Z4941 u76 76),Z1129,Z1129⟩,⟨Z1970,(R Z5772 u106 106),Z1970,Z1970⟩,(R u49 (R u21 Z2694 21) 49)⟩,⟨⟨Z392,Z3691,Z392,Z392⟩,⟨Z1392,Z5211,Z1392,Z1392⟩,(R (R Z2133 u97 97) u106 106),Z2946⟩,⟨⟨(R u10 Z682 10),Z3986,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1569,Z5410,Z1569,Z1569⟩,(R u109 Z2316 109),Z3085⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R u56 Z3275 56),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u20 Z895 20),Z4833,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u99 (R Z1813 u97 97) 99),Z5641,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,(R u49 Z2499 49)⟩,⟨⟨Z308,Z3430,Z308,Z308⟩,⟨(R Z1179 u85 85),(R Z5007 u76 76),(R Z1179 u85 85),(R Z1179 u85 85)⟩,⟨Z2012,(R Z5822 u106 106),Z2012,Z2012⟩,Z2777⟩,⟨⟨(R u10 Z473 10),Z3767,(R u10 Z473 10),(R u10 Z473 10)⟩,⟨Z1476,Z5265,Z1476,Z1476⟩,Z2221,Z2985⟩,⟨⟨(R Z723 u74 74),Z4234,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1590,Z5452,Z1590,Z1590⟩,(R u45 Z2335 45),(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3300,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u84 Z1012 84),Z4859,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u99 Z1852 99),Z5699,(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R u49 Z2525 49)⟩,⟨⟨Z332,Z3555,Z332,Z332⟩,⟨(R u25 (R Z1257 u17 17) 25),(R Z5042 u76 76),(R u25 (R Z1257 u17 17) 25),(R u25 (R Z1257 u17 17) 25)⟩,⟨Z2037,Z5873,Z2037,Z2037⟩,Z2827⟩,⟨⟨Z531,Z3825,Z531,Z531⟩,⟨Z1523,Z5315,Z1523,Z1523⟩,Z2249,Z3022⟩,⟨⟨Z761,Z4494,Z761,Z761⟩,⟨Z1609,Z5485,Z1609,Z1609⟩,(R u109 Z2411 109),Z3188⟩⟩,⟨⟨⟨Z247,Z3322,Z247,Z247⟩,⟨Z1076,Z4896,Z1076,Z1076⟩,⟨Z1943,(R Z5737 u106 106),Z1943,Z1943⟩,(R u113 Z2603 113)⟩,⟨⟨Z352,Z3615,Z352,Z352⟩,⟨Z1341,Z5101,Z1341,Z1341⟩,Z2061,(R u56 Z2854 56)⟩,⟨⟨Z564,Z3857,Z564,Z564⟩,⟨Z1549,Z5364,Z1549,Z1549⟩,Z2268,Z3050⟩,⟨⟨Z780,(R Z4749 u76 76),Z780,Z780⟩,⟨Z1646,Z5516,Z1646,Z1646⟩,Z2457,Z3218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3258,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z817,Z4802,Z817,Z817⟩,⟨(R (R Z1760 u97 97) u106 106),Z5620,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,Z2483⟩,⟨⟨Z289,Z3395,Z289,Z289⟩,⟨(R u21 Z1145 21),(R Z4961 u76 76),(R u21 Z1145 21),(R u21 Z1145 21)⟩,⟨Z1974,Z5790,Z1974,Z1974⟩,(R u113 Z2718 113)⟩,⟨⟨Z397,Z3725,Z397,Z397⟩,⟨(R u20 Z1414 20),Z5221,(R u20 Z1414 20),(R u20 Z1414 20)⟩,(R u10 Z2152 10),Z2962⟩,⟨⟨Z699,Z4030,Z699,Z699⟩,⟨Z1575,(R Z5436 u106 106),Z1575,Z1575⟩,(R u109 Z2320 109),Z3094⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u56 Z3279 56),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z969 84),Z4841,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1818,Z5646,Z1818,Z1818⟩,(R u113 Z2506 113)⟩,⟨⟨Z317,Z3472,Z317,Z317⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5022 u76 76) u106 106),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u99 Z2020 99),Z5829,(R u99 Z2020 99),(R u99 Z2020 99)⟩,(R Z2783 u120 120)⟩,⟨⟨(R u10 Z478 10),Z3774,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R Z1496 u89 89),Z5275,(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R u99 Z2229 99),(R Z2996 u106 106)⟩,⟨⟨Z732,Z4270,Z732,Z732⟩,⟨Z1595,Z5456,Z1595,Z1595⟩,(R u109 Z2363 109),(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3309,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1017 84),Z4868,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u45 Z1873 45),Z5717,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u113 Z2549 113)⟩,⟨⟨Z336,Z3561,Z336,Z336⟩,⟨Z1288,(R Z5050 u76 76),Z1288,Z1288⟩,⟨Z2041,Z5880,Z2041,Z2041⟩,Z2833⟩,⟨⟨(R Z536 u9 9),Z3842,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1528,Z5322,Z1528,Z1528⟩,Z2253,Z3026⟩,⟨⟨Z768,Z4675,Z768,Z768⟩,⟨Z1628,(R Z5493 u106 106),Z1628,Z1628⟩,(R u109 Z2421 109),Z3195⟩⟩,⟨⟨⟨Z262,Z3326,Z262,Z262⟩,⟨Z1096,(R Z4907 u76 76),Z1096,Z1096⟩,⟨Z1956,Z5746,Z1956,Z1956⟩,(R u113 Z2614 113)⟩,⟨⟨Z362,Z3620,Z362,Z362⟩,⟨Z1360,Z5143,Z1360,Z1360⟩,Z2069,(R u56 Z2865 56)⟩,⟨⟨Z572,Z3863,Z572,Z572⟩,⟨Z1553,Z5368,Z1553,Z1553⟩,Z2285,Z3055⟩,⟨⟨Z786,Z4756,Z786,Z786⟩,⟨Z1656,(R Z5559 u106 106),Z1656,Z1656⟩,Z2466,Z3235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3264,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z824 u76 76),Z4808,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨(R u99 Z1796 99),Z5626,(R u99 Z1796 99),(R u99 Z1796 99)⟩,Z2487⟩,⟨⟨Z294,Z3417,Z294,Z294⟩,⟨Z1165,(R (R Z4972 u76 76) u106 106),Z1165,Z1165⟩,⟨(R Z1998 u35 35),(R Z5797 u106 106),(R Z1998 u35 35),(R Z1998 u35 35)⟩,(R u56 Z2745 56)⟩,⟨⟨Z403,Z3730,Z403,Z403⟩,⟨(R u84 Z1431 84),Z5241,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2196,Z2969⟩,⟨⟨Z712,(R Z4074 u76 76),Z712,Z712⟩,⟨Z1579,Z5443,Z1579,Z1579⟩,(R u109 Z2325 109),Z3100⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3283,(R Z113 u35 35),(R Z113 u35 35)⟩,⟨(R u20 Z1002 20),Z4850,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1843 u35 35),Z5653,(R Z1843 u35 35),(R Z1843 u35 35)⟩,(R u113 Z2511 113)⟩,⟨⟨Z323,Z3517,Z323,Z323⟩,⟨(R u84 Z1214 84),(R Z5030 u76 76),(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z2027,(R Z5838 u106 106),Z2027,Z2027⟩,Z2787⟩,⟨⟨(R u10 (R Z482 u9 9) 10),Z3816,(R u10 (R Z482 u9 9) 10),(R u10 (R Z482 u9 9) 10)⟩,⟨Z1501,(R Z5285 u106 106),Z1501,Z1501⟩,(R u99 Z2235 99),Z3002⟩,⟨⟨Z751,Z4326,Z751,Z751⟩,⟨Z1599,Z5462,Z1599,Z1599⟩,(R u45 Z2383 45),Z3158⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3314 u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1021 84),Z4875,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u109 Z1911 109),(R Z5725 u106 106),(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u113 Z2555 113)⟩,⟨⟨Z343,Z3602,Z343,Z343⟩,⟨(R u25 (R u10 Z1298 10) 25),Z5073,(R u25 (R u10 Z1298 10) 25),(R u25 (R u10 Z1298 10) 25)⟩,⟨(R u56 Z2046 56),Z5885,(R u56 Z2046 56),(R u56 Z2046 56)⟩,(R Z2837 u120 120)⟩,⟨⟨Z554,Z3848,Z554,Z554⟩,⟨Z1536,Z5329,Z1536,Z1536⟩,Z2258,Z3035⟩,⟨⟨Z772,(R Z4734 u76 76),Z772,Z772⟩,⟨Z1634,Z5501,Z1634,Z1634⟩,Z2433,Z3202⟩⟩,⟨⟨⟨Z269,Z3372,Z269,Z269⟩,⟨Z1118,(R Z4915 u76 76),Z1118,Z1118⟩,⟨Z1962,(R Z5754 u106 106),Z1962,Z1962⟩,(R u56 (R u20 Z2647 20) 56)⟩,⟨⟨Z381,Z3637,Z381,Z381⟩,⟨Z1384,Z5178,Z1384,Z1384⟩,Z2078,(R u49 (R u25 Z2902 25) 49)⟩,⟨⟨(R u109 Z654 109),Z3875,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1557,Z5377,Z1557,Z1557⟩,(R Z2293 u76 76),Z3076⟩,⟨⟨Z794,Z4763,Z794,Z794⟩,⟨Z1712,Z5585,Z1712,Z1712⟩,Z2470,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3248,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z803,Z4784,Z803,Z803⟩,⟨Z1736,(R Z5601 u106 106),Z1736,Z1736⟩,Z2476⟩,⟨⟨Z275,Z3380,Z275,Z275⟩,⟨(R Z1123 u85 85),(R (R Z4930 u76 76) u106 106),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨Z1967,(R Z5761 u106 106),Z1967,Z1967⟩,Z2681⟩,⟨⟨Z388,Z3686,Z388,Z388⟩,⟨(R Z1389 u89 89),Z5205,(R Z1389 u89 89),(R Z1389 u89 89)⟩,(R u45 Z2084 45),(R u113 Z2930 113)⟩,⟨⟨Z665,Z3886,Z665,Z665⟩,⟨Z1564,Z5395,Z1564,Z1564⟩,(R u109 Z2313 109),Z3081⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u56 Z3272 56),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R Z829 u76 76),Z4825,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨(R u99 Z1808 99),(R Z5635 u106 106),(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R u49 Z2495 49)⟩,⟨⟨Z299,Z3425,Z299,Z299⟩,⟨(R Z1176 u85 85),(R (R Z4995 u76 76) u106 106),(R Z1176 u85 85),(R Z1176 u85 85)⟩,⟨(R u99 Z2009 99),(R Z5817 u106 106),(R u99 Z2009 99),(R u99 Z2009 99)⟩,Z2759⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3761,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u21 Z1449 21),Z5260,(R u21 Z1449 21),(R u21 Z1449 21)⟩,Z2218,Z2976⟩,⟨⟨(R Z720 u74 74),(R Z4111 u76 76),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1587,Z5448,Z1587,Z1587⟩,(R u45 Z2330 45),(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3294,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u84 Z1009 84),Z4856,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u99 Z1849 99),Z5667,(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R u113 Z2519 113)⟩,⟨⟨Z329,Z3525,Z329,Z329⟩,⟨(R u25 Z1236 25),(R (R Z5039 u76 76) u106 106),(R u25 Z1236 25),(R u25 Z1236 25)⟩,⟨Z2034,Z5862,Z2034,Z2034⟩,(R u56 Z2796 56)⟩,⟨⟨Z519,Z3822,Z519,Z519⟩,⟨Z1520,Z5302,Z1520,Z1520⟩,Z2245,Z3018⟩,⟨⟨Z757,(R Z4442 u106 106),Z757,Z757⟩,⟨Z1604,Z5478,Z1604,Z1604⟩,(R u45 Z2396 45),Z3179⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3319,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u21 (R Z1046 u17 17) 21),Z4889,(R u21 (R Z1046 u17 17) 21),(R u21 (R Z1046 u17 17) 21)⟩,⟨Z1936,Z5731,Z1936,Z1936⟩,Z2575⟩,⟨⟨Z349,Z3612,Z349,Z349⟩,⟨(R (R Z1337 u74 74) u89 89),Z5091,(R (R Z1337 u74 74) u89 89),(R (R Z1337 u74 74) u89 89)⟩,⟨Z2057,Z5890,Z2057,Z2057⟩,(R u56 Z2845 56)⟩,⟨⟨(R Z561 u76 76),Z3854,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1546,Z5360,Z1546,Z1546⟩,Z2265,Z3047⟩,⟨⟨Z777,(R Z4745 u76 76),Z777,Z777⟩,⟨Z1641,Z5513,Z1641,Z1641⟩,Z2454,Z3208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3255,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,Z4794,Z811,Z811⟩,⟨Z1751,Z5607,Z1751,Z1751⟩,Z2480⟩,⟨⟨Z286,Z3386,Z286,Z286⟩,⟨(R u21 Z1142 21),(R Z4943 u76 76),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1971,Z5780,Z1971,Z1971⟩,(R u113 Z2708 113)⟩,⟨⟨Z393,Z3692,Z393,Z393⟩,⟨(R Z1393 u89 89),Z5217,(R Z1393 u89 89),(R Z1393 u89 89)⟩,(R u10 Z2140 10),Z2958⟩,⟨⟨(R u10 Z683 10),Z3990,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1572,Z5411,Z1572,Z1572⟩,(R u109 Z2317 109),Z3088⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3276,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z920 84),Z4837,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u99 (R Z1814 u97 97) 99),Z5642,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,(R u49 Z2500 49)⟩,⟨⟨Z309,Z3463,Z309,Z309⟩,⟨Z1180,(R Z5011 u76 76),Z1180,Z1180⟩,⟨Z2013,Z5823,Z2013,Z2013⟩,Z2780⟩,⟨⟨(R u10 Z474 10),Z3769,(R u10 Z474 10),(R u10 Z474 10)⟩,⟨Z1477,Z5267,Z1477,Z1477⟩,(R u99 Z2223 99),(R Z2993 u106 106)⟩,⟨⟨Z724,Z4258,Z724,Z724⟩,⟨Z1591,Z5453,Z1591,Z1591⟩,(R u109 Z2357 109),(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3302,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1014 84),Z4860,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u99 Z1853 99),Z5708,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u49 Z2527 49)⟩,⟨⟨Z333,Z3557,Z333,Z333⟩,⟨(R u25 (R (R Z1259 u9 9) u17 17) 25),(R Z5045 u76 76),(R u25 (R (R Z1259 u9 9) u17 17) 25),(R u25 (R (R Z1259 u9 9) u17 17) 25)⟩,⟨(R u56 Z2038 56),Z5874,(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z2828⟩,⟨⟨(R Z533 u9 9),Z3826,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1524,Z5316,Z1524,Z1524⟩,Z2250,Z3023⟩,⟨⟨Z762,Z4534,Z762,Z762⟩,⟨Z1610,(R Z5489 u106 106),Z1610,Z1610⟩,(R u109 Z2412 109),Z3189⟩⟩,⟨⟨⟨Z256,Z3323,Z256,Z256⟩,⟨(R u21 Z1084 21),Z4897,(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨Z1951,Z5742,Z1951,Z1951⟩,(R u113 (R u99 Z2604 99) 113)⟩,⟨⟨Z353,Z3616,Z353,Z353⟩,⟨(R u25 Z1353 25),Z5106,(R u25 Z1353 25),(R u25 Z1353 25)⟩,Z2063,(R u56 Z2861 56)⟩,⟨⟨(R u10 Z566 10),Z3858,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1550,Z5365,Z1550,Z1550⟩,Z2273,Z3051⟩,⟨⟨Z782,(R Z4750 u76 76),Z782,Z782⟩,⟨Z1648,(R Z5525 u106 106),Z1648,Z1648⟩,Z2459,Z3220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3260,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z818,Z4804,Z818,Z818⟩,⟨(R Z1761 u97 97),Z5622,(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2484⟩,⟨⟨Z290,Z3412,Z290,Z290⟩,⟨Z1149,(R Z4964 u76 76),Z1149,Z1149⟩,⟨Z1975,Z5791,Z1975,Z1975⟩,(R u113 Z2719 113)⟩,⟨⟨Z399,Z3726,Z399,Z399⟩,⟨(R u84 Z1422 84),Z5236,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u10 Z2156 10),Z2965⟩,⟨⟨Z700,(R Z4058 u76 76),Z700,Z700⟩,⟨Z1576,Z5437,Z1576,Z1576⟩,(R u109 Z2321 109),Z3095⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3280,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z970 84),(R Z4842 u106 106),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1829,Z5650,Z1829,Z1829⟩,(R u113 Z2507 113)⟩,⟨⟨Z320,Z3473,Z320,Z320⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z5024 u76 76),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u99 Z2021 99),Z5831,(R u99 Z2021 99),(R u99 Z2021 99)⟩,(R Z2784 u120 120)⟩,⟨⟨(R u10 Z479 10),Z3810,(R u10 Z479 10),(R u10 Z479 10)⟩,⟨(R (R Z1498 u85 85) u89 89),Z5276,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R u99 Z2230 99),(R Z2997 u106 106)⟩,⟨⟨Z741,Z4271,Z741,Z741⟩,⟨Z1596,(R Z5457 u106 106),Z1596,Z1596⟩,(R u109 Z2364 109),(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z3311 u120 120),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1018 84),(R Z4869 u106 106),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u109 Z1899 109),Z5720,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u113 Z2551 113)⟩,⟨⟨Z340,Z3598,Z340,Z340⟩,⟨(R u25 (R u10 Z1291 10) 25),Z5058,(R u25 (R u10 Z1291 10) 25),(R u25 (R u10 Z1291 10) 25)⟩,⟨(R u56 Z2042 56),Z5881,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R Z2834 u120 120)⟩,⟨⟨(R Z538 u9 9),Z3843,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1529,Z5325,Z1529,Z1529⟩,Z2255,Z3028⟩,⟨⟨Z769,Z4698,Z769,Z769⟩,⟨Z1629,Z5494,Z1629,Z1629⟩,(R u109 Z2422 109),Z3197⟩⟩,⟨⟨⟨Z263,Z3327,Z263,Z263⟩,⟨Z1102,(R Z4910 u76 76),Z1102,Z1102⟩,⟨Z1957,Z5750,Z1957,Z1957⟩,(R u113 (R u99 Z2615 99) 113)⟩,⟨⟨Z366,Z3632,Z366,Z366⟩,⟨Z1373,Z5145,Z1373,Z1373⟩,Z2071,(R u56 Z2866 56)⟩,⟨⟨(R u10 Z578 10),Z3866,(R u10 Z578 10),(R u10 Z578 10)⟩,⟨Z1554,Z5370,Z1554,Z1554⟩,(R (R Z2290 u76 76) u106 106),Z3058⟩,⟨⟨Z788,Z4758,Z788,Z788⟩,⟨Z1657,Z5560,Z1657,Z1657⟩,Z2467,Z3236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u56 Z3266 56),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z825 u76 76),Z4810,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨(R u99 Z1797 99),Z5627,(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R u49 Z2490 49)⟩,⟨⟨Z295,Z3418,Z295,Z295⟩,⟨Z1172,(R Z4982 u76 76),Z1172,Z1172⟩,⟨Z2001,(R Z5799 u106 106),Z2001,Z2001⟩,(R u56 Z2747 56)⟩,⟨⟨Z404,Z3732,Z404,Z404⟩,⟨(R u84 Z1435 84),Z5242,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2199,Z2970⟩,⟨⟨Z713,(R (R Z4094 u76 76) u106 106),Z713,Z713⟩,⟨Z1582,Z5444,Z1582,Z1582⟩,(R u109 Z2326 109),Z3101⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R u56 Z3284 56),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u20 Z1004 20),Z4851,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u99 Z1845 99),Z5654,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u113 Z2512 113)⟩,⟨⟨Z324,Z3519,Z324,Z324⟩,⟨(R u84 Z1219 84),(R Z5031 u76 76),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2030,(R Z5842 u106 106),Z2030,Z2030⟩,(R u56 Z2789 56)⟩,⟨⟨(R u10 (R Z483 u9 9) 10),Z3817,(R u10 (R Z483 u9 9) 10),(R u10 (R Z483 u9 9) 10)⟩,⟨Z1502,Z5287,Z1502,Z1502⟩,Z2238,Z3005⟩,⟨⟨Z752,Z4327,Z752,Z752⟩,⟨Z1600,Z5463,Z1600,Z1600⟩,(R u45 Z2384 45),Z3169⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R Z3315 u120 120),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u84 Z1022 84),Z4877,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u109 Z1912 109),Z5726,(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u113 Z2556 113)⟩,⟨⟨Z344,Z3606,Z344,Z344⟩,⟨(R u10 Z1307 10),Z5077,(R u10 Z1307 10),(R u10 Z1307 10)⟩,⟨(R u56 Z2047 56),Z5886,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R Z2838 u120 120)⟩,⟨⟨Z556,Z3849,Z556,Z556⟩,⟨Z1537,Z5331,Z1537,Z1537⟩,Z2261,Z3037⟩,⟨⟨Z773,(R Z4738 u76 76),Z773,Z773⟩,⟨Z1635,Z5502,Z1635,Z1635⟩,Z2435,Z3203⟩⟩,⟨⟨⟨Z270,Z3373,Z270,Z270⟩,⟨Z1119,(R Z4916 u76 76),Z1119,Z1119⟩,⟨Z1963,Z5756,Z1963,Z1963⟩,(R u20 Z2648 20)⟩,⟨⟨Z382,Z3639,Z382,Z382⟩,⟨Z1385,Z5182,Z1385,Z1385⟩,(R Z2079 u120 120),(R u49 (R u25 Z2908 25) 49)⟩,⟨⟨(R u109 Z657 109),Z3878,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1559,Z5382,Z1559,Z1559⟩,(R (R Z2294 u76 76) u106 106),Z3077⟩,⟨⟨Z795,Z4769,Z795,Z795⟩,⟨Z1723,Z5592,Z1723,Z1723⟩,Z2471,Z3242⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529234 ok529234)
