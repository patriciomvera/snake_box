import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s529675 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211609) (lf 57349) (lf 57349)) (node (lf 8633913990596238000266) (lf 6862999539014284247086) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1679563) (lf 140203773452463)) (node (node (lf 1171471) (lf 107214463991860) (lf 1171471) (lf 1171471)) (node (lf 134702859493557) (lf 8265006136212335362102) (lf 134702859493557) (lf 134702859493557)) (lf 8265082710607389065360) (lf 136905775440055)) (node (node (lf 10256777044239291965446) (lf 7600959357463881646096) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115557187741) (lf 9150666030031676768320) (lf 106115557187741) (lf 106115557187741)) (lf 16980353229) (lf 140204578889919)) (node (node (lf 35736342700049) (lf 9371810766343270563868) (lf 35736342700049) (lf 35736342700049)) (node (lf 70922862583869) (lf 1080981565829988436) (lf 70922862583869) (lf 70922862583869)) (lf 15638241477) (lf 3293455))) (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (node (lf 34637770743823) (lf 7600959373956556062766) (lf 34637770743823) (lf 34637770743823)) (lf 131405532717199) (lf 141303419363537)) (node (node (lf 113811198713999) (lf 109962102210632) (lf 113811198713999) (lf 113811198713999)) (node (lf 135802505322647) (lf 864793388674187322) (lf 135802505322647) (lf 135802505322647)) (lf 135804250415315) (lf 141303956300021)) (node (node (lf 10671579283) (lf 8855446040869469945872) (lf 10671579283) (lf 10671579283)) (node (lf 1564735) (lf 9371873840927309676616) (lf 1564735) (lf 1564735)) (lf 70925010280529) (lf 70927023808577)) (node (node (lf 123708011454621) (lf 8264925058224903012382) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933595480224) (lf 9372063005305799114848) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 16712016101) (lf 3178785))) (node (node (node (lf 10134610055) (lf 3342711) (lf 10134610055) (lf 10134610055)) (node (lf 131403384938639) (lf 9371954891426951331886) (lf 131403384938639) (lf 131403384938639)) (lf 53331750395977) (lf 68727597867093)) (node (node (lf 9731956873) (lf 1144037461594194016) (lf 9731956873) (lf 9731956873)) (node (lf 1531963) (lf 9150593969139103825978) (lf 1531963) (lf 1531963)) (lf 66526426767385) (lf 17114816755)) (node (node (lf 18144022421519) (lf 1008908577555300376) (lf 18144022421519) (lf 18144022421519)) (node (lf 69823216672799) (lf 8265069198701746569292) (lf 69823216672799) (lf 69823216672799)) (lf 9445746397716005191888) (lf 141304359002337)) (node (node (lf 15503581351) (lf 7527136360068471586846) (lf 15503581351) (lf 15503581351)) (lf 1026932878649893058) (lf 16175161517) (lf 3277107))) (node (node (node (lf 13624270987) (lf 900827138461597726) (lf 13624270987) (lf 13624270987)) (node (lf 12953460881) (lf 9150503893848021368884) (lf 12953460881) (lf 12953460881)) (lf 123709085573325) (lf 1135041812513980596)) (node (node (lf 115459056910483) (lf 9371729694952907980816) (lf 115459056910483) (lf 115459056910483)) (node (lf 1126003273486385306) (lf 927847081992372288) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 1810635) (lf 9445872513900345000124)) (node (node (lf 8191075032088930599054) (lf 1144046255204073496) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200686117023) (lf 1144027563506171982) (lf 140200686117023) (lf 140200686117023)) (lf 1876163) (lf 3162371)) (node (node (lf 1908873) (lf 8265069173412979130398) (lf 1908873) (lf 1908873)) (lf 128107668906181) (lf 110621361578709332567834702) (lf 3178821)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 1351112876580225060) (lf 7600896323561772761134) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 14832738501) (lf 9372026984762366017710)) (node (node (lf 43433863667727) (lf 900825489529700416) (lf 43433863667727) (lf 43433863667727)) (node (lf 134153036538020) (lf 8265069186607118663734) (lf 134153036538020) (lf 134153036538020)) (lf 8855446076609772716176) (lf 140204310323415)) (node (node (lf 963857191810515078) (lf 8855355968876922372112) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 139100906021045) (lf 9372062987713613070400) (lf 139100906021045) (lf 139100906021045)) (lf 15101321431) (lf 9445881521099734106334)) (node (node (lf 87046200935750735069642768) (lf 8855337961075482624028) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691421857) (lf 1144046255204073556) (lf 106115691421857) (lf 106115691421857)) (lf 16443547845) (lf 3227925))) (node (node (node (lf 565253) (lf 3178869) (lf 565253) (lf 565253)) (node (lf 105015240155307) (lf 8265060175009817395246) (lf 105015240155307) (lf 105015240155307)) (lf 1071971074416656526) (lf 16174948529)) (node (node (lf 113810124955783) (lf 963883583041880142) (lf 113810124955783) (lf 113810124955783)) (node (lf 1107989974287310998) (lf 9150449853951027707962) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 135804250415255) (lf 141303956299993)) (node (node (lf 6862900449933387776138) (lf 9150666003643397701648) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356211743) (lf 1144024264971288648) (lf 35738356211743) (lf 35738356211743)) (lf 106390194929471084095537184) (lf 70926889590897)) (node (node (lf 1008911880453079196) (lf 9371729702649489375262) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1663171) (lf 1228822) (lf 1663171) (lf 1663171)) (lf 16712016073) (lf 3424553))) (node (node (node (lf 13490004101) (lf 3359103) (lf 13490004101) (lf 13490004101)) (node (lf 8781442908838841073806) (lf 9298276001523035996206) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 53331750395921) (lf 68727329169461)) (node (node (lf 88520417992841) (lf 1008885487810838544) (lf 88520417992841) (lf 88520417992841)) (node (lf 4228341803) (lf 7527172407557188288576) (lf 4228341803) (lf 4228341803)) (lf 123709622509769) (lf 9372081034555501134010)) (node (node (lf 34636696838159) (lf 1144019866924613656) (lf 34636696838159) (lf 34636696838159)) (node (lf 96114251527134608856891422) (lf 1080976068271833164) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 9445746397715736690848) (lf 141304224751809)) (node (node (lf 1515687) (lf 8855301933377975222302) (lf 1515687) (lf 1515687)) (lf 1468229559387799624) (lf 16980517069) (lf 3195197))) (node (node (node (lf 13758505093) (lf 837765199141748782) (lf 13758505093) (lf 13758505093)) (node (lf 3959873589) (lf 9371873829932193398836) (lf 3959873589) (lf 3959873589)) (lf 114912858284177) (lf 66528440148023)) (node (node (lf 1243022086335823876) (lf 7379535378184181071888) (lf 1243022086335823876) (lf 1243022086335823876)) (node (lf 33539064504349) (lf 9150512907644345892928) (lf 33539064504349) (lf 33539064504349)) (lf 2056415) (lf 70927023726655)) (node (node (lf 8191210140077751713934) (lf 9371729701549977747484) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551866543) (lf 9371909873022863589454) (lf 140200551866543) (lf 140200551866543)) (lf 1892547) (lf 3227907)) (node (node (lf 25841543503883) (lf 8855446048566051340318) (lf 25841543503883) (lf 25841543503883)) (lf 972891882211803272) (lf 110621361578709332299202606) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3260771) (lf 1597573) (lf 1597573)) (node (lf 12684992683) (lf 9297996778346138517550) (lf 12684992683) (lf 12684992683)) (lf 7449747535) (lf 9372022478413690945710)) (node (node (lf 81605370723245044590043146) (lf 927848738507571264) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 7986470967) (lf 9150548930943806783542) (lf 7986470967) (lf 7986470967)) (lf 5973385285) (lf 9150697582724241866934)) (node (node (lf 7896026205551422750854) (lf 8265069165716397735952) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 139101174472885) (lf 9150503904843137646664) (lf 139101174472885) (lf 139101174472885)) (lf 14967038159) (lf 9445881518900173848766)) (node (node (lf 87046201075363972785569808) (lf 8265105201110486532124) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 141300197744801) (lf 9298167937122211463254) (lf 141300197744801) (lf 141300197744801)) (lf 909415) (lf 3162391))) (node (node (node (lf 13221798021) (lf 3309941) (lf 13221798021) (lf 13221798021)) (node (lf 131404458762415) (lf 8855364992568851546158) (lf 131404458762415) (lf 131404458762415)) (lf 1712209) (lf 958579)) (node (node (lf 7600770206283894702214) (lf 1117005968225271886) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4362543159) (lf 8265042167208377647162) (lf 4362543159) (lf 4362543159)) (lf 999917878962176150) (lf 136905641238745)) (node (node (lf 10805813403) (lf 900806791724777496) (lf 10805813403) (lf 10805813403)) (node (lf 69823350956063) (lf 8855446071655795523656) (lf 69823350956063) (lf 69823350956063)) (lf 123709890961617) (lf 70926889394241)) (node (node (lf 1351843) (lf 8264961087021922041886) (lf 1351843) (lf 1351843)) (node (lf 55531042086981) (lf 1556542) (lf 55531042086981) (lf 55531042086981)) (lf 1958123) (lf 3260715))) (node (node (node (lf 1812062219) (lf 1008895936393117712) (lf 1812062219) (lf 1812062219)) (node (lf 4362477613) (lf 8264979113515059462196) (lf 4362477613) (lf 4362477613)) (lf 62127843385361) (lf 112434676543674628493180980)) (node (node (lf 10805715081) (lf 7600770206279531741200) (lf 10805715081) (lf 10805715081)) (node (lf 103916399583387) (lf 8855337980866691924032) (lf 103916399583387) (lf 103916399583387)) (lf 123159866687688) (lf 16980599029)) (node (node (lf 105014166282391) (lf 963883575726948376) (lf 105014166282391) (lf 105014166282391)) (node (lf 106115691405495) (lf 9150593979034708475980) (lf 106115691405495) (lf 106115691405495)) (lf 942181) (lf 141303956250817)) (node (node (lf 1515685) (lf 7527172388865490616350) (lf 1515685) (lf 1515685)) (lf 1468229559387799558) (lf 1135039063198040268) (lf 3162431))) (node (node (node (lf 13758734469) (lf 900827139535339566) (lf 13758734469) (lf 13758734469)) (node (lf 168232929935412) (lf 9371909858729212428340) (lf 168232929935412) (lf 168232929935412)) (lf 123709085556937) (lf 113038991888536552793096246)) (node (node (lf 1237015) (lf 7527136352371890192400) (lf 1237015) (lf 1237015)) (node (lf 68723839311901) (lf 1116998268757901376) (lf 68723839311901) (lf 68723839311901)) (lf 2056395) (lf 141304358985919)) (node (node (lf 35736342749213) (lf 7084387479601361141788) (lf 35736342749213) (lf 35736342749213)) (node (lf 140200551768223) (lf 9371954909019137376334) (lf 140200551768223) (lf 140200551768223)) (lf 1990819) (lf 3318163)) (node (node (lf 10994736881380318609451) (lf 9150666011339979096094) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 8560262142083443753096) (lf 132507192058063) (lf 3260743)))) (node (node (node (node (lf 1597575) (lf 3211631) (lf 1597575) (lf 1597575)) (node (lf 12684992677) (lf 8855301942174068244526) (lf 12684992677) (lf 12684992677)) (lf 114912858300559) (lf 16175194345)) (node (node (lf 87420906365063) (lf 1116999922857476160) (lf 87420906365063) (lf 87420906365063)) (node (lf 135802505339063) (lf 9371954895824997842998) (lf 135802505339063) (lf 135802505339063)) (lf 7986683991) (lf 70926621139061)) (node (node (lf 5972959257) (lf 9371873810140984098832) (lf 5972959257) (lf 5972959257)) (node (lf 9298023808194401697948) (lf 8265069196502723313736) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 14966972575) (lf 70927023841393)) (node (node (lf 123705863954577) (lf 7379472335485979164702) (lf 123705863954577) (lf 123705863954577)) (node (lf 141300197695649) (lf 9150666047623862812768) (lf 141300197695649) (lf 141300197695649)) (lf 16577847527) (lf 3293463))) (node (node (node (lf 122887) (lf 3228023) (lf 122887) (lf 122887)) (node (lf 105015105904783) (lf 1144009971320127534) (lf 105015105904783) (lf 105015105904783)) (lf 53331750412361) (lf 16443662547)) (node (node (lf 7600842271574514024582) (lf 1008923977362178134) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12953526453) (lf 8265069188806141919290) (lf 12953526453) (lf 12953526453)) (lf 66526426882133) (lf 9445854496202495295672)) (node (node (lf 121508719763613) (lf 1135002771930857496) (lf 121508719763613) (lf 121508719763613)) (node (lf 69823216705583) (lf 9150666034429723279432) (lf 69823216705583) (lf 69823216705583)) (lf 141302345441489) (lf 70926084087873)) (node (node (lf 12148121765) (lf 8264979101420431556638) (lf 12148121765) (lf 12148121765)) (node (lf 11953940565910847266820) (lf 1949806) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 16846282987) (lf 3506477))) (node (node (node (lf 1400971) (lf 113260637044760) (lf 1400971) (lf 1400971)) (node (lf 11879702673) (lf 9150449850652492824628) (lf 11879702673) (lf 11879702673)) (lf 101553901283135817486237712) (lf 1135043461982863588)) (node (node (lf 114910844690577) (lf 8264925050528321617936) (lf 114910844690577) (lf 114910844690577)) (node (lf 855787295844155546) (lf 8265060184905422045248) (lf 855787295844155546) (lf 855787295844155546)) (lf 136354476007624) (lf 17249050813)) (node (node (lf 105014032031887) (lf 1008923970718318616) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115691372703) (lf 963883575726997582) (lf 106115691372703) (lf 106115691372703)) (lf 1594336947366314084) (lf 9482770506747171569856)) (node (node (lf 1450121) (lf 8855337962174994251806) (lf 1450121) (lf 1450121)) (lf 5973352521) (lf 1135035764260307116) (lf 3326271))) (node (node (node (lf 918828891648376964) (lf 1008913530592428078) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 7852236853) (lf 7084387493895012302902) (lf 7852236853) (lf 7852236853)) (lf 132506252353737) (lf 136905775538359)) (node (node (lf 47832447049751) (lf 8855301925681393827856) (lf 47832447049751) (lf 47832447049751)) (node (lf 95509714830349899919622172) (lf 8855446067257749012544) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 8389369885) (lf 141304358887647)) (node (node (lf 53328528793617) (lf 7379562406379015110684) (lf 53328528793617) (lf 53328528793617)) (node (lf 9371810785588483047582) (lf 9298276019115222040654) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 7852564549) (lf 3162383)) (node (node (lf 102816082665643) (lf 7600959372857044434988) (lf 102816082665643) (lf 102816082665643)) (lf 8634004080183119200394) (lf 132507191861423) (lf 3211601))))) (node (node (node (node (node (lf 90117) (lf 3342681) (lf 90117) (lf 90117)) (node (lf 8633913991695749628042) (lf 7084387489496965791790) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 14027432133) (lf 131407143362735)) (node (node (lf 17043571204107) (lf 1008906383028650038) (lf 17043571204107) (lf 17043571204107)) (node (lf 103366442524836) (lf 7600959378354602573878) (lf 103366442524836) (lf 103366442524836)) (lf 8855378520966094717072) (lf 140204310421719)) (node (node (lf 100615985488019) (lf 9371846788543219826704) (lf 100615985488019) (lf 100615985488019)) (node (lf 139101174472891) (lf 9298239982621621616704) (lf 139101174472891) (lf 139101174472891)) (lf 16980353181) (lf 140204310388959)) (node (node (lf 53328528744465) (lf 7600959364060951412764) (lf 53328528744465) (lf 53328528744465)) (node (lf 70922862583841) (lf 1080987063388209236) (lf 70922862583841) (lf 70922862583841)) (lf 2007269) (lf 3326223))) (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (node (lf 61027123585067) (lf 8265042160611307880494) (lf 61027123585067) (lf 61027123585067)) (lf 131406606491791) (lf 17248952553)) (node (node (lf 96217938911371) (lf 1008916278633300040) (lf 96217938911371) (lf 96217938911371)) (node (lf 135801968320663) (lf 7896071256936496496698) (lf 135801968320663) (lf 135801968320663)) (lf 119311441748119) (lf 136905775554793)) (node (node (lf 12550660251) (lf 9150593946049359642640) (lf 12550660251) (lf 12550660251)) (node (lf 35738356244535) (lf 963880277192114248) (lf 35738356244535) (lf 35738356244535)) (lf 53332287299617) (lf 70927023743073)) (node (node (lf 123708011454609) (lf 8855220868584682405918) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602264933327044768) (lf 9372081019704308629600) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 15638241481) (lf 3211553))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 131404458745999) (lf 9150666020136072118318) (lf 131404458745999) (lf 131404458745999)) (lf 62127843418185) (lf 68727597867061)) (node (node (lf 10805715087) (lf 900799095143333904) (lf 10805715087) (lf 10805715087)) (node (lf 4228358203) (lf 9371954898024021098554) (lf 4228358203) (lf 4228358203)) (lf 103972048137830297584173128) (lf 17114816747)) (node (node (lf 34636831121431) (lf 927847081589604376) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823216607263) (lf 8855365009061525962828) (lf 69823216607263) (lf 69823216607263)) (lf 8302034753247350751392) (lf 141304358969537)) (node (node (lf 8486322024707295297670) (lf 7600923336363444011038) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8412634141899923931268) (lf 16980517093) (lf 3309875))) (node (node (node (lf 11476885643) (lf 927831144039825438) (lf 11476885643) (lf 11476885643)) (node (lf 16174817457) (lf 7896134304032744914996) (lf 16174817457) (lf 16174817457)) (lf 132505178595533) (lf 1135043461982748852)) (node (node (lf 3557007385) (lf 6862999522521609830416) (lf 3557007385) (lf 3557007385)) (node (lf 1126004372998013082) (lf 7896134310629814681664) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 2056413) (lf 2089087)) (node (node (lf 8191210140627843104918) (lf 7084261378811794538524) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911309487) (lf 8265105228598277226574) (lf 105015911309487) (lf 105015911309487)) (lf 1876131) (lf 3187075)) (node (node (lf 8560118009300832780424) (lf 8855364983772758523934) (lf 8560118009300832780424) (lf 8560118009300832780424)) (lf 119310502109321) (lf 110621361578709332567834670) (lf 3195205)))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 1138821) (lf 1138821)) (node (lf 11879686315) (lf 8264979110216524578862) (lf 11879686315) (lf 11879686315)) (lf 1679557) (lf 8855513644349823500462)) (node (node (lf 81604190059559036492267526) (lf 900827140743299136) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1098981675520925860) (lf 8855364996966898057270) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 16309215443) (lf 9372063017957968363734)) (node (node (lf 963870386419851410) (lf 9150503874056812068880) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 139100906021021) (lf 9372081002112122585152) (lf 139100906021021) (lf 139100906021021)) (lf 15101321423) (lf 9445881521099734106302)) (node (node (lf 87046201075363972919820312) (lf 7896134290838605381660) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 141300197744829) (lf 1144050653250650196) (lf 141300197744829) (lf 141300197744829)) (lf 15369543845) (lf 3277077))) (node (node (node (lf 1122437) (lf 3195253) (lf 1122437) (lf 1122437)) (node (lf 97318524510351) (lf 9371864819434403758126) (lf 97318524510351) (lf 97318524510351)) (lf 8781650092566125297806) (lf 9445818464106941382832)) (node (node (lf 113811198697607) (lf 1008919577168183374) (lf 113811198697607) (lf 113811198697607)) (node (lf 1107986675685179542) (lf 9298023806540972556346) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 135804116164759) (lf 136905775456473)) (node (node (lf 1286173) (lf 9298239956233342550032) (lf 1286173) (lf 1286173)) (node (lf 69823350956087) (lf 8265105225299742343240) (lf 69823350956087) (lf 69823350956087)) (lf 123710025179345) (lf 70926889590881)) (node (node (lf 8265006124671624773776) (lf 7379508364282998194206) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1728707) (lf 1310752) (lf 1728707) (lf 1728707)) (lf 9150666052579048063176) (lf 3162411))) (node (node (node (lf 13490069641) (lf 3383707) (lf 13490069641) (lf 13490069641)) (node (lf 8781505959783715651726) (lf 9372062977818008420398) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 62127843418129) (lf 112434676557187077582389300)) (node (node (lf 97317584773263) (lf 7379400270195359711248) (lf 97317584773263) (lf 97317584773263)) (node (lf 105016045559979) (lf 7600959383852160712768) (lf 105016045559979) (lf 105016045559979)) (lf 136904298930391) (lf 2072701)) (node (node (lf 88521357615255) (lf 927851479636181016) (lf 88521357615255) (lf 88521357615255)) (node (lf 96114251527134608856825886) (lf 1117004865827668044) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 9445746396616225063072) (lf 141304224686305)) (node (node (lf 1368201) (lf 9150449838557864919070) (lf 1368201) (lf 1368201)) (lf 1468220762757857286) (lf 16980517037) (lf 3244349))) (node (node (node (lf 11611119761) (lf 878304193596047406) (lf 11611119761) (lf 11611119761)) (node (lf 168229171806260) (lf 1008905279020630068) (lf 168229171806260) (lf 168229171806260)) (lf 132506252353743) (lf 113039213253971786519593046)) (node (node (lf 1243039678521868292) (lf 7600896307069098344464) (lf 1243039678521868292) (lf 1243039678521868292)) (node (lf 68723570860077) (lf 9298086860234290741312) (lf 68723570860077) (lf 68723570860077)) (lf 1826971) (lf 69826975227967)) (node (node (lf 1318945) (lf 7084360458003596869660) (lf 1318945) (lf 1318945)) (node (lf 140200551866527) (lf 8855446074954330406990) (lf 140200551866527) (lf 140200551866527)) (lf 1892515) (lf 3260675)) (node (node (lf 32438613270539) (lf 9150593953745941037086) (lf 32438613270539) (lf 32438613270539)) (lf 1044949476249731208) (lf 110621361574202983892762670) (lf 3162439)))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 1138823) (lf 1138823)) (node (lf 1417387) (lf 9371783754641110941742) (lf 1417387) (lf 1417387)) (lf 5436465167) (lf 1974385)) (node (node (lf 81605370723245044590043142) (lf 1008911880586788928) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 7986405399) (lf 8855446061760190873654) (lf 7986405399) (lf 7986405399)) (lf 7852466261) (lf 9372063017957162926262)) (node (node (lf 2214797335) (lf 8855364976076177129488) (lf 2214797335) (lf 2214797335)) (node (lf 139101174472877) (lf 9298077857433082495048) (lf 139101174472877) (lf 139101174472877)) (lf 17114587351) (lf 9408965512754617893054)) (node (node (lf 106113677910173) (lf 8855446047466539712540) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557171361) (lf 9371954913417183887446) (lf 106115557171361) (lf 106115557171361)) (lf 974951) (lf 3211543))) (node (node (node (lf 1105927) (lf 3342709) (lf 1105927) (lf 1105927)) (node (lf 131403519221903) (lf 9150512897748741242926) (lf 131403519221903) (lf 131403519221903)) (lf 53331750412365) (lf 974963)) (node (node (lf 7600842263877932630150) (lf 1117005970372755534) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416639157) (lf 8855337977568157040698) (lf 12416639157) (lf 12416639157)) (lf 1108007568553951382) (lf 136905641107641)) (node (node (lf 12684861595) (lf 1008893184392282136) (lf 12684861595) (lf 12684861595)) (node (lf 34638576148511) (lf 9150593976835685220424) (lf 34638576148511) (lf 34638576148511)) (lf 141302345474265) (lf 70926621089889)) (node (node (lf 1368227) (lf 8855256897381701435422) (lf 1368227) (lf 1368227)) (node (lf 11953940565911115726917) (lf 1605700) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 2056427) (lf 3309867))) (node (node (node (lf 2885804043) (lf 1008913528579162128) (lf 2885804043) (lf 2885804043)) (node (lf 7583834161) (lf 8855274923874838855732) (lf 7583834161) (lf 7583834161)) (lf 62128917192721) (lf 112434676557187076642734132)) (node (node (lf 11879587985) (lf 8264916043329066860560) (lf 11879587985) (lf 11879587985)) (node (lf 138001394393259) (lf 9150485886046581620800) (lf 138001394393259) (lf 138001394393259)) (lf 136354476007638) (lf 16980598973)) (node (node (lf 105014166282383) (lf 1008919572671741976) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691405487) (lf 9372026965513663807564) (lf 106115691405487) (lf 106115691405487)) (lf 876647) (lf 141303419248833)) (node (node (lf 1351817) (lf 7600959365160463040542) (lf 1351817) (lf 1351817)) (lf 1646665) (lf 1135039063198040236) (lf 3211583))) (node (node (node (lf 13758734493) (lf 927837191689322542) (lf 13758734493) (lf 13758734493)) (node (lf 168232929935414) (lf 8855446060660679245876) (lf 168232929935414) (lf 168232929935414)) (lf 132505178579145) (lf 113039213253971785714155574)) (node (node (lf 30238650343447) (lf 7600923328666862616592) (lf 30238650343447) (lf 30238650343447)) (node (lf 95507501207548606221221916) (lf 1144019866924777536) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1663131) (lf 141304358953199)) (node (node (lf 18144022437905) (lf 7379535384781250838556) (lf 18144022437905) (lf 18144022437905)) (node (lf 7084410014100092207262) (lf 9150666037728258162766) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 8929278100447367282850) (lf 3326211)) (node (node (lf 10994736874783114616842) (lf 9298239963929923944478) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 13893214411) (lf 132507192058031) (lf 3293511)))) (node (node (node (node (lf 1204363) (lf 3244399) (lf 1204363) (lf 1204363)) (node (lf 1417381) (lf 9150449847353957941294) (lf 1417381) (lf 1417381)) (lf 131406606508239) (lf 17248952559)) (node (node (lf 96216999387271) (lf 1144021520621748288) (lf 96216999387271) (lf 96216999387271)) (node (lf 135802102669463) (lf 7379562422871689527354) (lf 135802102669463) (lf 135802102669463)) (lf 5973401623) (lf 66528440393817)) (node (node (lf 10671595675) (lf 963849490866536464) (lf 10671595675) (lf 10671595675)) (node (lf 9298023808194401632412) (lf 8855365006862502707272) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 17114587295) (lf 70927023841377)) (node (node (lf 123708011454623) (lf 6862972508620426952734) (lf 123708011454623) (lf 123708011454623)) (node (lf 7121298999747529801888) (lf 9298240000213807661152) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16040911015) (lf 3326231))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (node (lf 131404458746027) (lf 8855446057362144362542) (lf 131404458746027) (lf 131404458746027)) (lf 62128917192783) (lf 16846348531)) (node (node (lf 1187857) (lf 1080987066810892384) (lf 1187857) (lf 1187857)) (node (lf 16711622837) (lf 8855364999165921312826) (lf 16711622837) (lf 16711622837)) (lf 48934106603545) (lf 17114833147)) (node (node (lf 14832607389) (lf 1144009971319816216) (lf 14832607389) (lf 14832607389)) (node (lf 69823216705567) (lf 9372026963314640552008) (lf 69823216705567) (lf 69823216705567)) (lf 123709622460577) (lf 116061638510497148659695712)) (node (node (lf 12148056197) (lf 8855274911780210950174) (lf 12148056197) (lf 12148056197)) (node (lf 11953940565911115702276) (lf 1998964) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 16040943819) (lf 3162419))) (node (node (node (lf 1663115) (lf 113262784528408) (lf 1663115) (lf 1663115)) (node (lf 16174686383) (lf 7600959377255090946100) (lf 16174686383) (lf 16174686383)) (lf 101553901350691461298487312) (lf 9298276040563618513076)) (node (node (lf 7674638256168252850312) (lf 8855220860888101011472) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1126004373065261226) (lf 9150503900445091135552) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 1007709) (lf 16980549853)) (node (node (lf 105014031999119) (lf 1080981565829988376) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200686117047) (lf 1008919572671791182) (lf 140200686117047) (lf 140200686117047)) (lf 1892581) (lf 9482770506746634698944)) (node (node (lf 1908913) (lf 9371846796239801221150) (lf 1908913) (lf 1908913)) (lf 5436416009) (lf 1135039062795190444) (lf 3350935))) (node (node (node (lf 918828892453732490) (lf 1144009973803499566) (lf 918828892453732490) (lf 918828892453732490)) (node (lf 958517) (lf 7379535399074901999670) (lf 958517) (lf 958517)) (lf 123709085524113) (lf 140204444672231)) (node (node (lf 10256632915856673923078) (lf 9298023783451228373008) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 95509714816837451367415836) (lf 9150593972437638709312) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 15101305037) (lf 141304358887615)) (node (node (lf 18143888220177) (lf 7600923335263932383260) (lf 18143888220177) (lf 18143888220177)) (node (lf 9371806279240076607646) (lf 9372062995410194464846) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 6778560549) (lf 3211535)) (node (node (lf 6862972516324592599178) (lf 8265042159511796252716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1679437) (lf 140203773485263) (lf 3244369))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 90119) (lf 90119)) (node (lf 1417261) (lf 7379535394676855488558) (lf 1417261) (lf 1417261)) (lf 14832771277) (lf 140203773255855)) (node (node (lf 25840603766799) (lf 1008908582051905594) (lf 25840603766799) (lf 25840603766799)) (node (lf 134153036562613) (lf 8265042165009354391606) (lf 134153036562613) (lf 134153036562613)) (lf 8855446076609906966672) (lf 140204310421687)) (node (node (lf 118209782210711) (lf 7600977371862391160848) (lf 118209782210711) (lf 118209782210711)) (node (lf 103916399665325) (lf 9372026958916594040896) (lf 103916399665325) (lf 103916399665325)) (lf 1135030266232406172) (lf 140204310388927)) (node (node (lf 53330676293657) (lf 7896107269240841109532) (lf 53330676293657) (lf 53330676293657)) (node (lf 70922862567457) (lf 1117024657037197396) (lf 70922862567457) (lf 70922862567457)) (lf 1876165) (lf 3178773))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049810447) (lf 9298059828740921819182) (lf 61026049810447) (lf 61026049810447)) (lf 1071978771065200842) (lf 17248952529)) (node (node (lf 113810124955787) (lf 1008916280780783688) (lf 113810124955787) (lf 113810124955787)) (node (lf 855785096552431766) (lf 8265006138411358617658) (lf 855785096552431766) (lf 855785096552431766)) (lf 135804653084887) (lf 136905775554777)) (node (node (lf 12550627475) (lf 9298167898639304491024) (lf 12550627475) (lf 12550627475)) (node (lf 35738356244511) (lf 1117002666804412488) (lf 35738356244511) (lf 35738356244511)) (lf 70925010280481) (lf 70927023743041)) (node (node (lf 864779649745649808) (lf 9150368773764572102686) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 9445602263833815416992) (lf 9372063014101892137072) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16712081641) (lf 3244321))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 7010555477762724118670) (lf 9298239972726016966702) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 44535388905489) (lf 66528305913909)) (node (node (lf 11879456911) (lf 927820693310210064) (lf 11879456911) (lf 11879456911)) (node (lf 34638710399019) (lf 9372026955618059157562) (lf 34638710399019) (lf 34638710399019)) (lf 103971162662587912732344344) (lf 17114816699)) (node (node (lf 34636831121423) (lf 105558753935384) (lf 34636831121423) (lf 34636831121423)) (node (lf 96111964126363120197550110) (lf 9150512914241415659596) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 9445746397716005191840) (lf 141304358904033)) (node (node (lf 89464347826477860477239304) (lf 864777995511398430) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (lf 1026930679425286276) (lf 16175112397) (lf 3326259))) (node (node (node (lf 13624500363) (lf 927848736225869854) (lf 13624500363) (lf 13624500363)) (node (lf 16174686353) (lf 8265069185507607035956) (lf 16174686353) (lf 16174686353)) (lf 123709085573321) (lf 2023543)) (node (node (lf 5704491033) (lf 9371756716550672252944) (lf 5704491033) (lf 5704491033)) (node (lf 1548349) (lf 8265069192104676802624) (lf 1548349) (lf 1548349)) (lf 1810587) (lf 70927023792239)) (node (node (lf 8191210140627843104910) (lf 7379409283991684235292) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105015911309471) (lf 8855401038958056620110) (lf 105015911309471) (lf 105015911309471)) (lf 1925351) (lf 3195139)) (node (node (lf 1400875) (lf 9298086841542593069086) (lf 1400875) (lf 1400875)) (lf 128107668971721) (lf 110620845065368920025317422) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3195235) (lf 1204357) (lf 1204357)) (node (lf 11611234469) (lf 8855274920576303972398) (lf 11611234469) (lf 11611234469)) (lf 1810637) (lf 9372026984762365821102)) (node (node (lf 81605370651179753903570950) (lf 918839888039215168) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1499191) (lf 9371873831031705026614) (lf 1499191) (lf 1499191)) (lf 1089988771729391762) (lf 9372063017957968363702)) (node (node (lf 963870385950048390) (lf 927820693713305616) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115557138605) (lf 8265060189303468556360) (lf 106115557138605) (lf 106115557138605)) (lf 17114603743) (lf 9445881521099733975230)) (node (node (lf 87046201075363972919820304) (lf 8265069172313467502620) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691389089) (lf 8855446079352376918102) (lf 106115691389089) (lf 106115691389089)) (lf 1892455) (lf 3293461))) (node (node (node (lf 1351813) (lf 3228021) (lf 1351813) (lf 1351813)) (node (lf 131403519221931) (lf 7896134300734210031662) (lf 131403519221931) (lf 131403519221931)) (lf 1071978771065200782) (lf 1990771)) (node (node (lf 113811198828687) (lf 1008919579315667022) (lf 113811198828687) (lf 113811198828687)) (node (lf 9076653869361651826838) (lf 9371810782835944980538) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 135804653068439) (lf 136905775325369)) (node (node (lf 4093911069) (lf 9372026932528314974224) (lf 4093911069) (lf 4093911069)) (node (lf 35738356146207) (lf 9298122893429356281928) (lf 35738356146207) (lf 35738356146207)) (lf 141302345490649) (lf 70926889525345)) (node (node (lf 1008911880453079184) (lf 7600869293167915466782) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1613893) (lf 1392682) (lf 1613893) (lf 1613893)) (lf 1925227) (lf 3195179))) (node (node (node (lf 900799099506311300) (lf 3178881) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8781505959783715618958) (lf 9372080992216517935150) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 62128917192777) (lf 112434676557187077582258228)) (node (node (lf 114909770817679) (lf 7600761199080276983824) (lf 114909770817679) (lf 114909770817679)) (node (lf 105016045559963) (lf 900825484228100160) (lf 105016045559963) (lf 105016045559963)) (lf 136903762043081) (lf 70926889558077)) (node (node (lf 88521357615247) (lf 1008916274136809496) (lf 88521357615247) (lf 88521357615247)) (node (lf 96114251527134608588390430) (lf 8265105227498765598796) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 843877) (lf 141304224555201)) (node (node (lf 1908903) (lf 9298023791147809767454) (lf 1908903) (lf 1908903)) (lf 1468229558850879494) (lf 16174915757) (lf 3309885))) (node (node (node (lf 13758603409) (lf 878307492130979886) (lf 13758603409) (lf 13758603409)) (node (lf 1378164162030911540) (lf 8265105214304626065460) (lf 1378164162030911540) (lf 1378164162030911540)) (lf 123709085573265) (lf 113039213253971786519593014)) (node (node (lf 1243039680132481028) (lf 8264979093723850162192) (lf 1243039680132481028) (lf 1243039680132481028)) (node (lf 35738221977645) (lf 9371873836529263165504) (lf 35738221977645) (lf 35738221977645)) (lf 1728715) (lf 115457138711704186097745982)) (node (node (lf 18144022470681) (lf 7600869292068403839004) (lf 18144022470681) (lf 18144022470681)) (node (lf 105015642808479) (lf 9150593980134220103758) (lf 105015642808479) (lf 105015642808479)) (lf 1990891) (lf 3285391)) (node (node (lf 32438747488267) (lf 9298167906335885885470) (lf 32438747488267) (lf 32438747488267)) (lf 1044953874296242312) (lf 132507192090831) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 1204359) (lf 1204359)) (node (lf 12685025453) (lf 7600923345159537033262) (lf 12685025453) (lf 12685025453)) (lf 61028331806735) (lf 70926084202577)) (node (node (lf 81605370723245044522893318) (lf 1008913531800387648) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 65425170161687) (lf 9150593966940080570422) (lf 65425170161687) (lf 65425170161687)) (lf 7852433477) (lf 9372058511608756486326)) (node (node (lf 5972893719) (lf 9150512881256066826256) (lf 5972893719) (lf 5972893719)) (node (lf 139101174472861) (lf 9371864833728054919240) (lf 139101174472861) (lf 139101174472861)) (lf 14967038111) (lf 2105473)) (node (node (lf 123705863954589) (lf 9372026939125384740892) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557105825) (lf 9298239994716249522262) (lf 106115557105825) (lf 106115557105825)) (lf 16040927463) (lf 3227927))) (node (node (node (lf 73735) (lf 3162487) (lf 73735) (lf 73735)) (node (lf 96218744414351) (lf 9371873826633658515502) (lf 96218744414351) (lf 96218744414351)) (lf 62127843434573) (lf 16577896691)) (node (node (lf 7600842271574581174410) (lf 1144027568137027662) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12953526455) (lf 8265060181606887161914) (lf 12953526455) (lf 12953526455)) (lf 1777753) (lf 9445854497302812360888)) (node (node (lf 12684894365) (lf 837765192095219736) (lf 12684894365) (lf 12684894365)) (node (lf 69823216705591) (lf 9298167929425630068808) (lf 69823216705591) (lf 69823216705591)) (lf 123709890961569) (lf 70926621089857)) (node (node (lf 1400995) (lf 7084387480700872769566) (lf 1400995) (lf 1400995)) (node (lf 11953868503918762827780) (lf 1704016) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 1925323) (lf 3326251))) (node (node (node (lf 1171595) (lf 1080953530431176720) (lf 1171595) (lf 1171595)) (node (lf 11879702701) (lf 7600923348458071916596) (lf 11879702701) (lf 11879702701)) (lf 101553901350691461298487368) (lf 139104933028021)) (node (node (lf 14027071633) (lf 6862972500923845558288) (lf 14027071633) (lf 14027071633)) (node (lf 105015911211163) (lf 9371846814931498893376) (lf 105015911211163) (lf 105015911211163)) (lf 136354006221000) (lf 17249050869)) (node (node (lf 122606352326799) (lf 1080977167783411736) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115691405471) (lf 9298276018015710412876) (lf 106115691405471) (lf 106115691405471)) (lf 942183) (lf 9482770506747171700960)) (node (node (lf 1908901) (lf 900806792530427934) (lf 1908901) (lf 1908901)) (lf 5436416069) (lf 1080992568731861164) (lf 3244351))) (node (node (node (lf 774704907479498884) (lf 927848737299611694) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 1482805) (lf 9371954894725486215220) (lf 1482805) (lf 1482805)) (lf 132506252353741) (lf 113039213249465437307715638)) (node (node (lf 47830836387863) (lf 7896071233846752313360) (lf 47830836387863) (lf 47830836387863)) (node (lf 95509714830349899919687724) (lf 8265105220901695832128) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 2056347) (lf 141304358953183)) (node (node (lf 35736342749209) (lf 8264979100320919928860) (lf 35736342749209) (lf 35736342749209)) (node (lf 9371810785588751548574) (lf 9298239990318203011150) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1876069) (lf 3350935)) (node (node (lf 10994736881380184383498) (lf 9372026940224896368670) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 15772278987) (lf 140203907735759) (lf 3342663)))) (node (node (node (node (lf 1335435) (lf 3260783) (lf 1335435) (lf 1335435)) (node (lf 1548461) (lf 9298023799943902789678) (lf 1548461) (lf 1548461)) (lf 122609573945487) (lf 16175194321)) (node (node (lf 96217938927759) (lf 927851485340483656) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015642742935) (lf 7527136375461634375738) (lf 105015642742935) (lf 105015642742935)) (lf 65426915254295) (lf 70926621139033)) (node (node (lf 10537361547) (lf 8265105194513416765456) (lf 10537361547) (lf 10537361547)) (node (lf 9298010295745849426076) (lf 9150512912042392404040) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 9371954918370892693662) (lf 70927023808625)) (node (node (lf 106113677893777) (lf 7084333437505344225310) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602264933595545776) (lf 9372026976508780085344) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16577781927) (lf 3473693))) (node (node (node (lf 319495) (lf 3277175) (lf 319495) (lf 319495)) (node (lf 131403384971407) (lf 9150593962542034059310) (lf 131403384971407) (lf 131403384971407)) (lf 53331750412305) (lf 16577880275)) (node (node (lf 44532435656719) (lf 1117015863829921888) (lf 44532435656719) (lf 44532435656719)) (node (lf 16711688377) (lf 8265105217603160948794) (lf 16711688377) (lf 16711688377)) (lf 66526426882073) (lf 16980599027)) (node (node (lf 990895282853224602) (lf 927840484519739416) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 34638307647519) (lf 9372062992111659581512) (lf 34638307647519) (lf 34638307647519)) (lf 141302345441441) (lf 116061638510497148659564608)) (node (node (lf 8412526040113556504708) (lf 9150422816960100646942) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 2015350) (lf 125907840344261) (lf 125907840344261)) (lf 16040943787) (lf 3195187))) (node (node (node (lf 10403045515) (lf 878307491057238046) (lf 10403045515) (lf 10403045515)) (node (lf 12953460909) (lf 900818887158333492) (lf 12953460909) (lf 12953460909)) (lf 101553901350691461298454544) (lf 1135043461982863540)) (node (node (lf 10403111059) (lf 9150368766067990708240) (lf 10403111059) (lf 10403111059)) (node (lf 1126004373065261210) (lf 9298077853035035983936) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 1827037) (lf 16980549821)) (node (node (lf 122606218043535) (lf 1080987063388209176) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115691307167) (lf 1080977167783460942) (lf 106115691307167) (lf 106115691307167)) (lf 1925349) (lf 9482770504547611443392)) (node (node (lf 1515657) (lf 8855355976573503766558) (lf 1515657) (lf 1515657)) (lf 48933703852101) (lf 1957999) (lf 3375425))) (node (node (node (lf 918828892453683332) (lf 837768497676632116) (lf 918828892453683332) (lf 918828892453683332)) (node (lf 4094107701) (lf 8264979114614571089974) (lf 4094107701) (lf 4094107701)) (lf 132505178546321) (lf 140204444672215)) (node (node (lf 10256777031044749778950) (lf 9371810759746200797200) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 106115557187765) (lf 9298167925027583557696) (lf 106115557187765) (lf 106115557187765)) (lf 16980386013) (lf 141304358756543)) (node (node (lf 35736342732817) (lf 7896071240443822080028) (lf 35736342732817) (lf 35736342732817)) (node (lf 1581121) (lf 9372081009808703979598) (lf 1581121) (lf 1581121)) (lf 1908965) (lf 3244303)) (node (node (lf 8633913991695816810658) (lf 7896134299634698403884) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 14027432139) (lf 131407411798191) (lf 3293521))))) (node (node (node (node (node (lf 141837671120900) (lf 3490145) (lf 141837671120900) (lf 141837671120900)) (node (lf 1351112876781576234) (lf 7527109347266800336942) (lf 1351112876781576234) (lf 1351112876781576234)) (lf 1712333) (lf 9372026984762366017742)) (node (node (lf 43432789811215) (lf 1080966176089964602) (lf 43432789811215) (lf 43432789811215)) (node (lf 134152768102564) (lf 7896134305132256542774) (lf 134152768102564) (lf 134152768102564)) (lf 8855446076609906933904) (lf 135805995245751)) (node (node (lf 819742003734659206) (lf 8265060158517142978576) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 103916399665309) (lf 9298276011418640646208) (lf 103916399665309) (lf 103916399665309)) (lf 8523620447) (lf 140204310257855)) (node (node (lf 87045020344130017658339344) (lf 8265042150715703230492) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 96718788228421268019740704) (lf 1135039055815114836) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 1876133) (lf 3195157))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 61027123585039) (lf 9371846805035894243374) (lf 61027123585039) (lf 61027123585039)) (lf 999913480378728590) (lf 17248952497)) (node (node (lf 96217938911367) (lf 113262784577614) (lf 96217938911367) (lf 96217938911367)) (node (lf 1107989974287311014) (lf 8855301948771138011194) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 122610110881943) (lf 136905775554745)) (node (node (lf 12550627467) (lf 9371954874934276915216) (lf 12550627467) (lf 12550627467)) (node (lf 35738356211759) (lf 1135017065582329928) (lf 35738356211759) (lf 35738356211759)) (lf 70925010214945) (lf 70927023611969)) (node (node (lf 1008894837821505680) (lf 9297942726354516951070) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1614019) (lf 1163278) (lf 1614019) (lf 1614019)) (lf 16175145161) (lf 3326241))) (node (node (node (lf 13490004103) (lf 3219847) (lf 13490004103) (lf 13490004103)) (node (lf 8781505959783715651750) (lf 9372026949020989390894) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 62128917192781) (lf 68727329300565)) (node (node (lf 14026940559) (lf 963849490866044944) (lf 14026940559) (lf 14026940559)) (node (lf 4094124075) (lf 9372062984415078187066) (lf 4094124075) (lf 4094124075)) (lf 103972048137830297584074776) (lf 16846315707)) (node (node (lf 34636696870927) (lf 1008911876090232856) (lf 34636696870927) (lf 34636696870927)) (node (lf 96114251527134608856891438) (lf 9298086866831360507980) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 9445746397716005126304) (lf 141304358772929)) (node (node (lf 1450151) (lf 8265006123018195828766) (lf 1450151) (lf 1450151)) (lf 1026932878448541828) (lf 16175112365) (lf 3178813))) (node (node (node (lf 10537279627) (lf 1144021518340046878) (lf 10537279627) (lf 10537279627)) (node (lf 8855301943827497320592) (lf 8855364995867386429492) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 132505178595529) (lf 69827109511255)) (node (node (lf 5704687641) (lf 7084387473004291375120) (lf 5704687641) (lf 5704687641)) (node (lf 33539064504365) (lf 8855365002464456196160) (lf 33539064504365) (lf 33539064504365)) (lf 1827019) (lf 70927023792191)) (node (node (lf 8191210140627843072142) (lf 6862972507520915324956) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 105015911243935) (lf 9298122896727891165262) (lf 105015911243935) (lf 105015911243935)) (lf 1990887) (lf 3219847)) (node (node (lf 32438747504683) (lf 8265105202209998159902) (lf 32438747504683) (lf 32438747504683)) (lf 1044953874766045380) (lf 110621361578709332567638062) (lf 3260741)))) (node (node (node (node (lf 1335429) (lf 3228003) (lf 1335429) (lf 1335429)) (node (lf 12684992683) (lf 9150422825756193669166) (lf 12684992683) (lf 12684992683)) (lf 1695823) (lf 9372026984762097385646)) (node (node (lf 81605370723237347941498886) (lf 918841539252813888) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4228309015) (lf 8265105215404137693238) (lf 4228309015) (lf 4228309015)) (lf 64327403610181) (lf 9372063017957968232630)) (node (node (lf 963870386419851398) (lf 7896134284241535614992) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115557138589) (lf 8855355999663247949896) (lf 106115557138589) (lf 106115557138589)) (lf 15101321375) (lf 9445881521099197104318)) (node (node (lf 87046201075363972919787536) (lf 8855364982673246896156) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 141300197744825) (lf 9150593984532266614870) (lf 141300197744825) (lf 141300197744825)) (lf 7986864231) (lf 3326229))) (node (node (node (lf 1613957) (lf 3277173) (lf 1613957) (lf 1613957)) (node (lf 105015240155279) (lf 8265069182209072152622) (lf 105015240155279) (lf 105015240155279)) (lf 1071978770998050958) (lf 7986913395)) (node (node (lf 6420178585566483398790) (lf 1080977173353726030) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1107989974220062870) (lf 7600959380553625829434) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1108007568621101266) (lf 141303956283609)) (node (node (lf 10478164998020239958042) (lf 9372062961325334003728) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 69823350956079) (lf 9371909869724328706120) (lf 69823350956079) (lf 69823350956079)) (lf 123710025179297) (lf 70926889525313)) (node (node (lf 1008911880453062800) (lf 7600878300367170224158) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 46734412161093) (lf 1540156) (lf 46734412161093) (lf 46734412161093)) (lf 7449960491) (lf 3244331))) (node (node (node (lf 1138699) (lf 3244417) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 7600896326860307644468) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 53331750363153) (lf 112434528969722038816768052)) (node (node (lf 114910844559503) (lf 6420178585559972954128) (lf 114910844559503) (lf 114910844559503)) (node (lf 138001528627387) (lf 8265042170506912530496) (lf 138001528627387) (lf 138001528627387)) (lf 136904298930377) (lf 17249050875)) (node (node (lf 88521357582479) (lf 1117004865827602456) (lf 88521357582479) (lf 88521357582479)) (node (lf 96114251522628260181950494) (lf 8855446073854818779212) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 876645) (lf 141303956250849)) (node (node (lf 1450149) (lf 9371810767442782191646) (lf 1450149) (lf 1450149)) (lf 1468229559387750406) (lf 16980418765) (lf 3326269))) (node (node (node (lf 13758734481) (lf 900815593925050414) (lf 13758734481) (lf 13758734481)) (node (lf 168232929902644) (lf 8855401024664405458996) (lf 168232929902644) (lf 168232929902644)) (lf 132505178595473) (lf 113039213253971786519461942)) (node (node (lf 1243039680132513796) (lf 8855274904083629555728) (lf 1243039680132513796) (lf 1243039680132513796)) (node (lf 35738221912093) (lf 1008911876090396736) (lf 35738221912093) (lf 35738221912093)) (lf 2056403) (lf 141304358985967)) (node (node (lf 18144022470673) (lf 7084369465202851627036) (lf 18144022470673) (lf 18144022470673)) (node (lf 140200551833775) (lf 9298167932724164952142) (lf 140200551833775) (lf 140200551833775)) (lf 1990851) (lf 3293443)) (node (node (lf 10994520702001000833034) (lf 9371954882630858309662) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 1044953874766045320) (lf 140203907735783) (lf 3227975)))) (node (node (node (node (lf 1335431) (lf 3162479) (lf 1335431) (lf 1335431)) (node (lf 1450157) (lf 8265006131814288850990) (lf 1450157) (lf 1450157)) (lf 7449731087) (lf 13577380161132323209264)) (node (node (lf 87420906365067) (lf 1080971125838446656) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015777091735) (lf 9298167919530025418806) (lf 105015777091735) (lf 105015777091735)) (lf 1761367) (lf 2039929)) (node (node (lf 48930482233367) (lf 9298086833846011674640) (lf 48930482233367) (lf 48930482233367)) (node (lf 9298023808194401697964) (lf 927851480038883400) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 17114587343) (lf 70927023841401)) (node (node (lf 106113677910161) (lf 9372062967922403770396) (lf 106113677910161) (lf 106113677910161)) (node (lf 141300197728417) (lf 9372062999808240975958) (lf 141300197728417) (lf 141300197728417)) (lf 16577798375) (lf 3277079))) (node (node (node (lf 1543626759) (lf 3211639) (lf 1543626759) (lf 1543626759)) (node (lf 131403384971431) (lf 1135002771931168814) (lf 131403384971431) (lf 131403384971431)) (lf 44535523155985) (lf 16846332147)) (node (node (lf 7600842271574581174406) (lf 1008923975214694486) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16711622839) (lf 7896134307331279798330) (lf 16711622839) (lf 16711622839)) (lf 53332287348821) (lf 9445854497302006923448)) (node (node (lf 14832378013) (lf 927837185984806936) (lf 14832378013) (lf 14832378013)) (node (lf 34638576082975) (lf 9371954905720602493000) (lf 34638576082975) (lf 34638576082975)) (lf 123709890896033) (lf 70926620958785)) (node (node (lf 3557138469) (lf 7600896314765679738910) (lf 3557138469) (lf 3557138469)) (node (lf 11953940561512800755716) (lf 1769560) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1925291) (lf 3457325))) (node (node (node (lf 1269899) (lf 1080971122617221136) (lf 1269899) (lf 1269899)) (node (lf 12953460911) (lf 8265006135112823734324) (lf 12953460911) (lf 12953460911)) (lf 101553310987325458780586000) (lf 139104664461493)) (node (node (lf 14027202705) (lf 7600842263873569800208) (lf 14027202705) (lf 14027202705)) (node (lf 138001528610987) (lf 7600977398250670227520) (lf 138001528610987) (lf 138001528610987)) (lf 1117015867454570696) (lf 141304224719037)) (node (node (lf 87421577519247) (lf 131948912214040) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115691372719) (lf 9372062994310682837068) (lf 106115691372719) (lf 106115691372719)) (lf 942187) (lf 9482770506747171700928)) (node (node (lf 1515697) (lf 8265042151815214858270) (lf 1515697) (lf 1515697)) (lf 5973286981) (lf 1135039063197843628) (lf 3277119))) (node (node (node (lf 918820095555354756) (lf 1008901984982138926) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 499765) (lf 9372026952319524274228) (lf 499765) (lf 499765)) (lf 123709085556881) (lf 140204444672243)) (node (node (lf 47832447000599) (lf 8265006115321614434320) (lf 47832447000599) (lf 47832447000599)) (node (lf 95509714830349899919687708) (lf 8855401031261475225664) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 9224371956932425629850) (lf 141304358953151)) (node (node (lf 35736342749201) (lf 9371783744745506291740) (lf 35736342749201) (lf 35736342749201)) (node (lf 9371810785588751483038) (lf 9372026966613175435342) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 7047258181) (lf 3514795)) (node (node (lf 10994736881380318601226) (lf 9372062969021915398174) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 13893197963) (lf 140203907735727) (lf 3178833)))) (node (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 9371810776238875213870) (lf 1433647) (lf 1433647)) (lf 131405666967695) (lf 16175194289)) (node (node (lf 113810124972175) (lf 927851487487967304) (lf 113810124972175) (lf 113810124972175)) (node (lf 135802505322663) (lf 7600923351756606799930) (lf 135802505322663) (lf 135802505322663)) (lf 7986667543) (lf 70926621122649)) (node (node (lf 12550643867) (lf 8855401004873196158992) (lf 12550643867) (lf 12550643867)) (node (lf 9298023808193998979228) (lf 9298086864632337252424) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1843297) (lf 70927023808609)) (node (node (lf 123705863938193) (lf 7600842271570151194654) (lf 123705863938193) (lf 123705863938193)) (node (lf 9445602264933595545760) (lf 9298276029010826690656) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 15638257865) (lf 3490077))) (node (node (node (lf 9597689991) (lf 3309943) (lf 9597689991) (lf 9597689991)) (node (lf 105015105872015) (lf 9298167915131978907694) (lf 105015105872015) (lf 105015105872015)) (lf 62127843434513) (lf 2007157)) (node (node (lf 44533509529617) (lf 1135030262339436640) (lf 44533509529617) (lf 44533509529617)) (node (lf 1116998273120780468) (lf 8855446063959214129210) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 66526963769369) (lf 16980598971)) (node (node (lf 1302559) (lf 1144013269854748696) (lf 1302559) (lf 1302559)) (node (lf 69823216672815) (lf 7896134317226884448332) (lf 69823216672815) (lf 69823216672815)) (lf 141302345375905) (lf 116061638510497148122693696)) (node (node (lf 12282355879) (lf 7379562407478526738462) (lf 12282355879) (lf 12282355879)) (node (lf 112713432342661) (lf 2097280) (lf 112713432342661) (lf 112713432342661)) (lf 15772246187) (lf 3227955))) (node (node (node (lf 11476787339) (lf 900809546275553310) (lf 11476787339) (lf 11476787339)) (node (lf 16174686381) (lf 8265042163909842763828) (lf 16174686381) (lf 16174686381)) (lf 114912858317001) (lf 1117027414004498612)) (node (node (lf 14161207443) (lf 9297942718657935556624) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150619963546) (lf 9371864829330008408128) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1810643) (lf 16980353213)) (node (node (lf 7010483411371519295630) (lf 1117015860944044056) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 140200686117039) (lf 1117005965339295822) (lf 140200686117039) (lf 140200686117039)) (lf 1990885) (lf 9482761497348356702400)) (node (node (lf 1908921) (lf 7896134291938117009438) (lf 1908921) (lf 1908921)) (lf 119311039013061) (lf 62129856929871) (lf 3506497))) (node (node (node (lf 918828892453732484) (lf 98966985932852) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7852236853) (lf 9150422830154240180278) (lf 7852236853) (lf 7852236853)) (lf 8855446076609906966728) (lf 140204444672183)) (node (node (lf 10256777044238889312262) (lf 7527172381168909221904) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 106115557187757) (lf 9371954901322555981888) (lf 106115557187757) (lf 106115557187757)) (lf 15101304989) (lf 140204578889967)) (node (node (lf 53328528777233) (lf 9150449837458353291292) (lf 53328528777233) (lf 53328528777233)) (node (lf 35738356260897) (lf 1008923970718318676) (lf 35738356260897) (lf 35738356260897)) (lf 16443580645) (lf 3260687)) (node (node (lf 8633859947400709554314) (lf 8855446056262632734764) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 13758980293) (lf 140203773452495) (lf 3178841))))))
set_option maxRecDepth 524288 in
private def p529675 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x100e5d98403176911ce2398bb488e311c45da47118e2a177433283210e2110a604085dd086210a21f4c4b508620eb41f442cb975e0b2c5d84239976208e45d6420f841e2eb211dcbb1177208ec5d645bd975a16f45dc45b78b6e2eb202fcba700be2eb20dac1b5175916162c28bb2877f0efc5d9402f805e2eca2c4cbbb0b122eca1d3c3a717652f865d38bbd176a2f845dc4cdb807632fa66cc6eb178d335e15a81ac99ab122424283d3081e32fa669c143022603ea668c1bf048d31a60898c68999f163c37585e2999b002c00481f503e2014c665c21f015f02bc5d34cc984f61e3c65c80ee998f21143c2478f8c6209ec13747758eea1e3a346c51109661094382868c998b0ee465e8c9899870b04651411182222ea2660c3b9197a0f223aac755177d32fe1dc83cd197b316c3f04cbb8eea1fd265cc7630f09135e26b8bb6996f0b1c0f84cb598ce1e12659c037022632c60a080fc995f00ec24f8c638226318a635cc6b17790c7e18f8bae995b044c0a1828f01f50a7614e829703c53106318827b0ca231041384cab800e20a4654c8450ec1329e3468bbc994b10ec2198b0e8d171a2c5de46918d222ef2651c27704e132862c983cc979f16445e74c9f8072014c0034c9d8c6615621b3c367176104360868ba8979f105c5e7435386a62ec218ec31d175d1c065de87011761326e2d185a70ba9176e2c886130c4a326c2f443c3805e16141e1459f805e16141e342f185e2087610e8bae87830f045d942018b3e169c304406380c6047c10045d78bb615742eb40a7801a006c03a40a3814e028c01240418082015401246938aca15b4345468f8d1e159c3494c9b88222ed2276c42509da12ba64cc40f07920f2c2c880391772107c5d340158a36144c00a420389c6137438785990e19047608e811f0405042e267810a992f00545d44c9599262e943938b9899271cdc3908b9c992304fc05a8ba71922236c04489129923021c0428a30821711942a04015821600540874c8f975a06d41004c8d8f7621143e34c69806e31a211cc239174d322e1d584a30c721232644c25d07490d561aa8bb0990f09841d24c858daa1abc32cc6590ba131363ba87c490031f8c423880087170e2c5d846fb8df62ee2416c7630fc11e0e41d882c8eff1dd43c1476d989a193a169c76d0efd0b4616982d109ed181e3038bb8988331043dd47b58eea1ed2441c8bd0cfe220a641c50d18c9320633b868515291e7e3d6884710311dde3bb879e98ff185463ec6e5173931ee16786d318dd02c60588ba6989b1f9c40f882e8f2331343c847638ec61eea63cc7c50c961dd441947bf90761efa63bc77f18eb207c3eb4c73986220da638c76d0f6131be31d85b30d910b2e1658bac98db0b041638213975a06d402c85b7042608020ffcbad036a07fa635c6350d421a32634c14101f5083e1078bae98cf21143c840c381862e9a632c4fb0a81305e317869b0cd51b663178c16842316442088615180102de2db86d90422174a05ac0b5002602da631c14301f908f611e8bac98c3087c110860b0b7a2eb262fc43512a51e663cc8805107d1d6e3ad8bbe8ebb1d745df4c3f987e1fba406cbe7101931765ff83cc98b721143f54c5997fe115a3cac79510761f5262bcbf50f2d1a963528bb698ab0b041648bad047a30e2629c7f70ef321143bc4c51836a01640124c4f8fd6313642287fe8df71bec5d843ff8b220f3202dc3a707fe016c1fc4c4b8b4e119c1f74c498efa311e41d87ee988b201441046218c422ed234ac3a70c5a18c434a4c43800616bc0fb4c3b90761e523cdc7750f351a5661d8bba8b171a545de45818b02162c0f14c41908a20a261fc83b10352f7e02c820f17bd30f63e1877101fd30763188c1c987716242b94c2d8b3230b2237c46f176930e60da8c34986f0e9c1e34c3580b216f410147678ece20342ac4c338f2630c642387bc8ee31dc43cc47ab908a1eaa617c7b3011e1e063b88780985b1c143084c2b80a630a61098bac984f09dc612c11501d92f2608a8bc898470b0c1364c21822a126c07f4c1f852a040260ec27904e1306e3d68c19908e1dea60bc69b0ce130561ec8413079930166028ba8982708045d646598ada1962608c8470f59303e2a882c1181b09ec1384c0b8aa20c7c18d8275058209c2604c0c302a606b2354c551058e09c21c8c391175510b63548bbc885310a4273842c980f16c430d85d2980b01045d34c0381ee03b23b9c7750ee530061e6845517ff1fac42287f697fb2ff45ff8b6d0e6a2b925ffc7330e722ba25fecb7316d61cdc5734bfb84ca0984518873914292fc65f88bb897f319d45fbc83d17eb207c3f84bf383fe2eb21bcc37917612fc62d8861b0c192fbe32c8bba808b01145d4453d8a7a2eaa5f6c75b099e1d5a5f5c3cd17d31eb45f3c8470fd92f961c086cd05e92f8e1018bac97c3166420f861d0c152f7e16581fa97bb1ba41c0834c97b7101c312848497b318d42c1857297af0454014849101d52f5624883b88ce709dc074466f8cde15543394bd38db22eba5e8c59308262f3e01c83cc979b0f4c1ef8bb70b2600e424c83ce979718bc13d829104dd2f2624d80fc87b706d410f822703fe017c5d34035806a0f6c1e64bc78b5e088c2f54bc5808203340a780b09787088c16281f081270514048c091000a024a5e0c0c70909) (q (ReplayFast.packedGroup 6 0x2ef41518ba884832ee41208ba68d572edc3558bbc8d632edc3588bba8d472eec3518bbc88cb11945da447b88f62ed21f1cbb707c62eca1f2cbb707ca2ed21f0cbb707c22eca23cc47917692f365da8bcd17652f665dd8bd9177918f631e8bbc8c7718ec5de45ef8bde2ee230cc6191771119e2338bb488d711ac5da46578cae2eea2bfc57f1775160e2c18bba878f0f1c5d94405880a2ed202cc0591759015602a8ba68b2b16545dc45f38be62ee230fc61f177108b65dc822d175908f65dc823d174d1bee37d8bbe8bdb17b45dc461d977218745da424f864202040f285dd049d0b860f282e505c10b6e0f282e506420b6a1edc3db175908fe5d8823f174d038607880e087bf2edc5da83df176517f62fe8bb88bf717ec5dc45bb8b762ee22dcc5b9177116c62d88bb88b7f16fc5d643a58e2a0b940b583a486b30d645d8431386262eba17fc2ff175d0e8e38a816b06420e8a3a8c751177d0c461888bae85fb0bf45d7436186c22ec21cec71506420b941ce419383262eaa0cdc19b17550d6e1ad8bb0871f2ec41c78bbe8e8f1d1c5df47438e862efa181c303175d0e6e0b5832105ca0e6a1cfc71502d60c84172839e87431c5419082e502d60e8218ac315175d06860d08baa87132ebc5d583891761068e0d18baa86030c045d7435d86ba2ec21cccbbf07322eaa3a9c753177d1d363a68bbe8e931d245df435f86be2ec20d4c1a9175506b60d68baa835706ac5d541af835e2eaa0d3c1a7175512262448bb488ff11fc5da448189022ed23afc75f177d1bce5df8bb90de62ef229ecbbf0a7a2eda1cbcbbf17560e5c5d746238c462efa350cbbf177a1a845dd46d5977e1b545dd46af977e2edc3578bba8def2ec45df86f7177910b65df842d176d186e5df861b17710e465df839117610e2e5df838b175d2f4e5e98bbe97b72ed45ed8bbe8c4b2efc3128bb48c432efc3108bb88a732efc5db853917690dce1b98bb0817302e45d344a5977a12945db46f5977e1bd45de46f9977e1be45dc470397721c0c5de44a7976e129c5d4415d975205745d344ad975212b45de470797621c1c5de46fd97621bf45df452f976e14bc5d54155975605545d3441b9772106c5da452d977e14b45db452b976e14ac5da419d833a2eaa0cfc19f1755027604e8ba6813302645d3409b81362e9a0cbc1971755036e0b584310102036a236c46d176903460688baa81932eac0648ba688d311a45da4097812e2e9a23ec47d176903565d580d51769031e5d380c717692fb65df8bed176d0dd61ba8bb086f70dec5d842df85ca0c840f282de85c70c840f282e285b3079419082e505b104f6172816b02790b7619082e505b917fe2ff8bb88beb17d45dc45f18be22ee2210cbb908422e9a211cbb908462e9a302c605177102b60568ba68bf317e45dc46038c062ee2213c0810862109a217c5dd010210ba215c0810bba10c421540a981522e9a212c5dd0862109204fc09f174d02960528ba6814302845d340ab81562e9a20ccba708322ed220ecbb5083a2e9a059c0b3174d0dde1bb8bb097e32fc45df46098c122ee2306c60d177118463088bb88c1f183c5dc40b5816a2e9a0fdc1fb175907f60fe8bac8d1f1a3c5de46878d0e2ef233cc679177919fe33f8bbc8d0b1a145de429b977a0a6c5d446818d022ef2154c66501e20c8415442a78cca0c8415342ab8cca03c415542af81e20c8433282ae86a30d445d84299977a0a645d8429797620a5c5d4436586ca2ec214fcbbd053e2ec21b6c36d17610d8e1b18bb086df0dbc5d8435786ae2ec23abc757177d03060608ba698132eac5d38c091761054e5d88bab02a62e9a121cbb11772090c5d3441f97722e9c20f8bb48087010c5d3403f807e2e9a156c3210cca03c415642a581e20c84152428385ca0a0a143c63f050d0a16172863f0509189e3138bbe872b2ebc1ca8baa84672ee41198ba681972eac0658ba684632ec41188bb884532ec41148bac8c5318a45da40d381a62eaa06ccbab01b22ed2067cbb5019e2e9a062c0c5174d035e06b8bb4845f2ec41178ba684572eb41158ba68eb31d645df465b8cb62eea330c6611775198e3318bba8cbb19745dd4c07977e301c5dc431b86362eba18cc319175d0c5e18b8bae978b302c5d741f983f22eb210cc219175d085610a8bae8417082c5d6420d841a2eb2144c2e50c7e0a22184c309175d0c3e1878bae85170b9431f828a860f0c1c5d7430d861a2eba182c305175d0e4e5d58393175d0e365d5838d1761030e0618baa826b2ebc09a8baa8a6f2ed429b8baa8a7f2efc5d5853f176914ee5d58bb50a762eda066cbab174e03345da44d397562ea45d38bc517690fbe2698bb6820f041c5d4410982122ea2087c10f17510fae25a843107dd0eb61d6843107d50fb625a83ad07d90f9e25a8431075a0f9a1f8c4b5075a10c41f844d189a22eda243c4871769136626c8bb689ab13545db43c5878a2eca2cbc597177916665dc8599177916762ce8bbc8b37166c5dc4635977618d45de4705977a2ec43828bb889532ea45de84a9176d0a865d48bb105422ef2352cbbb0d4a2ef2305c60b177112162428bb497832e9c5e08bb48907120c5da446388c62ed2230c4611769117e22f8bb488ef11dc5da447588ea2ed2204c40917650ff61fe8bb4880f101c5da440b88162eca1dec3bd1765) (ReplayFast.packedGroup 6 0x356636a8bee8977096c31544b7970612ec25b4d578a1631526aac8211aa720143fe4d51805e0f1a6a7c6350d421bcc3454d4d840a01e26a5c6dd0bad308e31882791845352601b814901f5255e02989569a8f013c02c89578442025225bc95712b612dc4ae4d458f7e09ca637c70118dd24ce464809f1265350e05d80bd1a83015403c4d3f97a6301a69ec0bb026a029a10cc2150432078a69dc22103dd34e627d816898f310b46368c789a6f088c2db8c2907b534d62db83da9a67089c30a86e90bcf179c2a985e89a63343c4344d2f829200dc1648053044209cc04a8c1998321ef2106c05917e6082c1064bdf84762f7a696c2170436078a695c6150a4e1172694c1530359346e16485b71a35349e0ad81109a4b18c413d864e99cf0a3c6734d23822a348613d8d129a3f08742eb4d1d80a608840fb4d1b85820b241618d19841e304a3b6c495005215e43b683b89a2f10241e347e590761f9268ac40b185201f2689c495005215e407683b919e61e2a688c00101d9343e36282e29a1b0e240a981a89a17142c0b44d0985820b2c683c5af044a07da654c00719521f8263cc6970d4a18c413c86cd0af231e41384d0584c618aa681c1b50b0616dc2b94d018a921192106c20d03c533fe30985e499fb048c16e4cfb847618223c6c8050f1933e63b5800699ef0b041ba4cf58c6a20b62bc849500521e3c41683b899e7207c3f34cf1826a01ea677c21d0bb133b6132825b015d33ae00d807699d3160c2e8484b83720a2a424c84b1091339e21686f70d1d33962d78223059207da671c49b00760f2a670c59707d5337e2d88cdd8b661c2266bc4950d49335634b83ee90172114405855899a3047c16f45fb8ab61574303407f8bfe17ec2b9407b80f6002c03f4815902a1562662c7bf0f1d326624b84d0991700ec1e84c89837e0a9231cc639177501060178040990f00240098074990b159c5f74c8382a602ba1f4c0f902210f9e1f381e107d132060a78c7b815e31ae00d8108977f17245f74bbd8daa174a5ddc63709ed0ab6602804305590aae155837897731d940034bb78c42121a307c00717ce1d92306c60f0aca18325dac6f902ca1bea3b7c8050ede001a5d8c4c907892eb631a868a975700ec1e64ba98ada2fba38ac3d307f60ebc1e1468d8542325a2eec3f3084910c666b8baa864333545da41e58bba0c840f28cd081e303c4218868d17610b966628bb480c7018c5d6411d823a2eb200ac015175105ae38a82e502d6321a100c20117711a4e3498bbc8bb7176c5df4bb397762edc6458ba884071c5419082028cb319645dd459f8b3e2eca5d3c71502d60b9464443c387862eca14ecbb1053a2ea2332cbbf177632145db40a381462e9a020cba900822e9a276cc99176912d625a85dd08621994276410b8e2a042a5d7cbbb18d62efa05bcbbf175e02dc5d64c6f97622ebc63d8bbc98cb31bc5de4c618e2a12d42188c8298ab12d438a843118c931466408bbc9107220c5de42d1975a0b445d74c4b977231545d34c39896a312a02dc05b176530de61b8bb2986b31445d645818b022eca616cbb1177a30b45dc4c0b98c22ee25efcbad186a2ee23a2cbad18722ee2386cbaf175a2f7c5d846958d2a2eca2a5c4b502d61c54218854a832b06545d5419983322eaa0a8cbab176205445d4415b97522ec40ad8ba68207040c5d4414f97562ea40a78ba68a8f1c54218816b0a8d150625a8715086215022a2c71502d612d42a2454982d612d438a84310a91150e38a866506421c320b1c16b01e20c840b14169896a05ac2188542810303c4190808102d105860b580f1010205820b3c16b01e20c8404081668a6b2edc29a8baa8a672edc2998bbe8a632edc2988bb4834b06945d547418e8a2efa389c741177d1c2e38a85dd06421994385470f8bba0c8433287128e131c542ee83210e1d1bfe38a85dd0cca1c221b5c36b1761055e5d48157174d05665d88159174d052e5d5814b175105365d5814d174d1bc65df86f117611bbe5df86ef17711ae65dc86ff177901960328bac80c301845d3405d80ba2e9a16bcbad05ae2ec216acbb105aa2eb2166cbb1059a2eba167cbb1059e2eba2fbc5f7177118063008bb886e30dc45d8436986d22ec2255cbbd09562ea2082c10517511a263448bbc89432edc2508bbc8d071a0c5de467d8cfa2ef2259c66501e212ca265c4cb176d13262648bb689472edc2518ba8895f12d433284ae896303c425a84b08c7f12d431f87150d711ad638a86650c7e1ad235bc7150cca12d435b474f8e9e2efa33dc67b177919de33b8bbc899f133c5db44cd899a2eda31bc637177518e631c8bba8cab19545dd46ad976e1ab45de4281975e0a045dd46a7977a1a9c5dd46b397761acc5db403180622eca123c32103ca17741234245864202040f282448c571c542ee84310c5509362ee808106420932124c5dd03ca0204124424b8bba0c840f28081049504c60988baa82732ebc09c8baa826f04dc5d5413b82762eba099c133175d1d2e3a58bbe8d9f1b3c5df46e18e2a18fc17286e08da31b445dd46db8db62eea185c30b175d1b5e5d78bbf0dae2eea36fc6df175d1b765d786dd17751b4e3698bae81bf037c5d440dd81ba2ea232fc65f177505960b58081064205920afc16b01e20204190815e846f2eb411b8bb8846b2eb411a8ba68547))) (q (q (ReplayFast.packedGroup 6 0x18d435283e10a2210945f783f507e61b5412f862a87c3043c35283730b0618d42f48bbf0b4e160c12f862b1ab1097e2c181cf03ae097c2ec86270db90dce2c1810f06e60f9c22c83a707c2144421283f507e633a42ea86d50dba18542908277117629cc5ec81b919c212de0ee828287c3116425c83f3084a145c1f086a11b890f8630a8521096e0f8225cc58309721a8436a85e90ba112e622c85830c2a14841f083e7074e0f1c5c1804909720fac2d48b9886e7160c08786350b22103c1e986a506e6125c28884c90792109432f8bef0fd61fb41fa83f304ea1b2c36a86dd108a211c2ea87c70f5a1fce1028c6d18520bd42d78bc306fa0e14604437386e612d62058c7e86e7043c35284b5021e1a942f483731b2117a61fa86930a2e10921b9c10f0d4a160c31a83730bd215942cb8ce9075a1b740e981dd0c4f0a0c32f45e98d161a4428b82a10b3f1094278870886e7043c35285830c6a164420783d300760f343f587ed108a211c3e387ad0f7a196432f86cb0da21b7436d82750b3e142c2a3842509e60fd463685d504d609c41028c29051a0a3c2ab82f503e20b840a9837d043e0dca2cfc6a507dd12d61f984250a160fba14ec3a70b123542087c591081e0f4c2c18dbb021e12641f383c90fde20ec40d84b5053a184c61c80490096167c2db8c370b9a2ea41ed86eb0bd1167e60285af19b217940ad821f18f50a7608784b508b20a7225ac51109691166285842509c20fd41f985411b210a76087849907ce0a742db83e10daa102c67443e18c2a14845c6429d87ce102c20783d30b2212641e487ef1076206c2d78dab0daa336467483f5084a145c63e852302322562087c10f074e0a74285859e853b116408783e307c20e9c6dd87f3053a06d4115862b1b350a76207840b074e30142c183c7001a002c0188d4502b60a74676862688b3043c1d38dbb180a160c22c84c90a16109427083f3078e199400685471b49116608783a708b21fce288859f884a0fcc2cf445988b206d411585b7021e0f8c1f08dbb0c6616443f983f3084a146428b8dbd0c2a1b945c48c9707de2584146869701ce36cc33647f3874e160c1e3866519d2003401886150dca1b4436e8cd504ee0a743858ba50caa29da14ecc0502b60a7222cc10f1b760f4c2d784590a2217743f944598b5e103c63f83fb07e6109428c85171a8a36f430a86e51b562e744108527100a36843fe80bb08b136f636a86af0ea936866028d8319020d5c0d64c7f874e167a087cdbb180a36f41f984250a16144428c805518fe169c2e48ced075a1abc0e581dd0096043c1538dbe98ff36ec6de83f3084a144428c80550a2e142c27584e90b06103c63f8da11a8a06d42db8c291826174c16e86dc98ff012c06183ad0b5231fc6e24da180aa30140578dc70d5e18543728da112c22e740c1892c9b8f371430a86e5192a2e74582852706ae360a6e2c6d50ea936f62c18dbd036a16dc1158dc50b4e18ac1d686d50d5e074c0ee85d9041e0a0c3314dc58b6e160c6e0cc290ba936f66dd858307a636f430985a7075a07640e981dd009618ac36a86af1b82142c212866307ea17646e1c2830439370635785af180a16442078d4502b636fc24b8511079210943f783f7107602bc40d821f0bc936fe0ad8c050212043c00d80af06ae0dbc3ac4dbd8b0636f428584cf084a199432c84f109e6185437286dd05c21bfc1638ac49b7b16bc3f98dbb081e35140ad86330b2233546de4c45843a352a3f9c5830b22103c1e98497079219943f98c451b5536f62d785830cca1b946d5881b107620e4336828d192d31fe2938c7e9b77160c3198591081e127c1498c8b0fda1fc4423881f0f7a20f413786710cea09d434b86e50daa198a6bec1f3058e35f26dcc02f004908ae02f85b70456082c5f94835908a20d263acc751039320e0618c829b6f017c68d4d8d9b1a1b626dac63317de198434b82750ce236ce639826e9b631abc5f74daf8d660a043314ba9836a08e42db805f17e51f4642287d0859b160c5d4415980aa056409982cd025136b613b812d04de32e40744dab8b1e18546d4c6e50bc1369e03c8077040a32dc09a4da5829e04226a2c6330b1e0a4466c82c91a8a206a63ecc7d0daa0e443ad429d853a04426d1c5af044a07ca6d0c15b192e0d5c6044d9f8b6613da6cec0dd09ed366e35783ee98fb18542908c7c9b3309640d64d978b6e30a46bc480f9076203a43dc87b036936561a782731b271efc3ea4d918daa33a26c7c6330b1e1bac148866d1b1b31cc3c74d31836a2f8a43dc223059234c443d4d8b8ae218e402b8024863b09d4102831c9b13052c08445b981ba037c5dd85b909ed361e1228d8584ae1d7268cc059036a09bc1398277058234626c1c151192d36062af8662812702f40494d7f817a05040464d178b06345a6bec2051a9535ee36e8ce8855f1bec30442a9855207241574bbb8042037406f8bbb0ae535e62c186db081a17626bbc6dd0cb535d62c1857317de197c0d882830db935ce36e85d28d931b6c2068ce88c6f18dc3644bdf85822f7a6b8c53d0ebd35be10f822100b22fca6b6c27b0ed935ae09680ee9ad30e2c5e98bec9acf0a4441641fd836a07f26b2c11f05b9358e2d88bd899db33b43154d6184ea1982118c2310c11357e0da85bd0ae5205e42288169abb083c5f94d5b8d42) (ReplayFast.packedGroup 6 0x36420eacc1303aa0a7466a83e708be119c64f44ed96062bf43998b06891b0e041a341d589da0f9c233845f053a304c2cc85b119d2075432a8277092221fc4408d6283ab075414e85b109da0f9c233845f0b061754615820508ca168c2468c130072103c1e98897058e1ec43de8ca2912f16c42cc86351a0621f41c0839d112e226439988948f7b155c2aa8beb03e91ec63de87c1108e207c3f687b1079a154c0fa476b8b320a343b58a7189521a4243ec5990e0a33ea3b5c599051a0a3c3b2c705194d13b660986a5053a166431a81d50072103c1e9858310fa117c233827714e21d943b58847103e1fb43e084ed079a125c2aa8691051a09ba43ec583053a16c460986350b321a946ce81d519c2109c1d484f109e621f26cec5110a2e1a2a6bdc1b504761c3264fc5b11af5325637187251929304e14e85b107a6103c0ea80390b260f343f688470f7a1d946ce8633007200a40038c9f043a013c0da8d1918260a441654bdf85862f7a6cec3d3081e075401c8593079a366e3f688470f7a18cc6aec27718da09c26adc1b500b2304a43ec5731a0606c416382e104ee0a0c43e496b83b225aa6a8c14f0ffa0e0c44943c78c6a2fba100c5890c6a1a945f741d5853a07542cc8201074e358c007858908160f1a676c70504861822100c29d03aa166431a841f084610841f386a5040212a434586b90b062fbc36d83aa84030a7420f81d504020f9c66ac6a50c6a160c36e8bee84030a7420f8cbb03aa0f9c35285990c6a103c1e985830402335432f4ce183ba077c1d64cd5807609d433987bd108e1fb41e584970d22331e15982a48403160c2d883e70d4a166431a87050486182410083ad17de012402585c90b96350265dc1cb039a0eb264ec5990042008c6b14041874e010263fc6e70cd931f636886db09ed308601d860f07992fce34b86af0dce19ba5f1c13f02a6044c07e47f1836a16f43f8496b83b60eb23f8c23d17c507560ea84b48fd706d42de823d1ab91f9e0d9859b03851d6e14982f5807630820eac055053a16c40ea81b5185208f45f941d587a6103c14e85b10fd6301402a841f08460bd420681d50b4e17e430f861b075a072c0ee804b0f7602bc14882a7029e1ff42a3852707062a020eac2f5081a0fec1e9840f053a16c43f58c050b0600a402a86330b26107c21181d50f760a4416482730f7a1f04423881f0fda1ec43f383cd076e00142a781f703ea087c10280af0eb6174c0a786d50dba1b4409e85430dce04b416c89768f7730140ad8243015d07562c1804b00de01b406180c5075a174c0ea81df0daa1b741d2838504ee0a0c096896a85eb0f4c207829d0b621fac602841f00aa18cc2c982f50bea169c2fc861f0c360eb40ee8049009602bc03c815b02ae053c3fe821d05920b641bf86e715590bd660285830b6233a42ea86cb0daa1b74102827718da09c43de87bb108e21143f687c707920bd424b8381070a090c0618c808fd7160c01486330b260a4c01d849f18f60f3463687eb0fda1fc436e821d108a211c40f85d90fc21ef43cb83fb04de03fc07383b498f718cc2c98293007612dc1394c1f89521a3a5f3c149183d2efe37b84a29713013c615807894e300e45384a758b6e370214ec10f0852117c14e83d3021e2f3c3f688470eca10a4233845f14e92e0e1028c2918da16bc0fa4a758072160c538c029193e001c2db8c2b0ba9203e319849f052619d23f7c0c300ed1d6e019803b0eb51dce3b9800688b3169c22c475b82ae02ba234c80f0ab1116631581d90759043e20783d3021e119422f846708b211a42c885830daa17442eb856d0b6e1d6c13b82c714e21a843af865b05721fba538c633093209c41e48be70f791d6e3ad86a10ebe0c3432d475b8b2218cc24c8d4507920e2c3f8875f0eb6207c34b86e3107a19aa406c499193a20341e4493f998e1faa472cc2917511ff60a783a302b51fbe0dc82828b4707740ef83ec891b07640ed83ec88d30f4c20784590fe618d40878419083a119c234845f0fde1a9c24685830b46175a3f7c58307a6103c22c87f30c6a043c20c841d08ce11a422f8659091b1b4436e86db11ca30142c883ab092e12ac1e484f70fde01740ab80dd107602bc08387d5043e1ff21d5c4b909ee0eac06f848c91cb338c3f588450f0a31fc402c4910052309a3fec28d05421ba41c082c3068d1fce2c886330d3a1b943e2c4990cd62fdc1e4467385860a3c13541bb850606e40dd8d408ccb04b43394459821e117c23384590c4f160c3324459821e1074233846908be119422c84cd0d661a9437286270da21b7432a86ff04ee29d453888e5127e127c0c18c05029e320464b8da10f5b06fc15346278b0617442eb856d0b4719840dc8dc289470a843474459894618d408783df08321074233846908be11942c8840f07a6160c22c8497095212841e486590cbe1fac3f686cb0da21b7436d8275108a211c27b87850f8e1eb401485a300f604ac07481130261168e13a87f2897330140ab80dd021112de3e28cbb0799128e0878419083a119c22f8591081e0f4c31986e50b06116424b83c90cb21fc436886db103e20f433a828d05260a4460284a302b636740834459821e11941f743e183a612da1b9c589186d097e2d185970ae5043e08786350b060dcc2d3825f187207643158d5a84bf0dcc2d38583021e)) (q (ReplayFast.packedGroup 6 0xa4c41f8bf90ee210443ad80cd1caf14ec0d64e558dca1e64602815b1c4216bc6d080551c2a02c41ea8411017634ac6aa8daa8f33044c40787990b45394e2c18bee9ac335840744e5180762072727c15b192d39361ea876c9c97100c1e04e4980aa030c0584e478c26174a6dac78f0dba36d26ddc1531b753916203807a9117383c080439f873e075c1d048899112222c6094e4382ee05cc4a148398c6620e2658c2c1058e32c270cc0371c3137d62de8df49c8316c430d86069c7f0a4c7054e3d87a22fdc3354bf997f20f425dbc2910c6600ec24f82730f8630c43b888371ba2203c06686e7176d382e319803b093e382c1394e1b8c66386a71dcc730ce92eae1ea8411175538e628685449c67164c31982c3052238ca6f3c69d1bcd08461ea8527042120be02f82cb105d38de1398c730cd938d601b87729c671bac70dce1b0ce91d962cc82a10ec938c644f889d1825349e60282a11a4d38be3ff84c6822f00dc712811707111f9e15187e69c5b00e41ec8413079537a61658de89c57125c26b4e2987aa2f4270cc1491c31389e20380c71a8138960a4828f0201388e04a8c7798ee0d2a246c6e90919129625084a509ed3886602805f0472387e0ad80b89c3b00ec24d83ce99c70f6467148398522164424f88391c3731cc1394e19820230cc1394e17893e322a70ac0c700aa1d76602815b01611886382838b0c4214e4216875c8a3b129428e4e13817603540a0808a9c23030c0d24e0f892e1352706c57904f218c43288829183b1d8c60e4def8b3237ba702c5930076381424f8e0b8f822fd41e74d2f851e34ba704c21f068d31fe34c8c7e9c0f0f5c1dc4ddf8b2216bc6ef8ce49c0b0a3c16482729c071f4c1a746d989321b62700c6070c161b8c10f834e9bff189405b4dfd82860e0c1a64dfb82860e0c1a44df9885a14e426b4df7882610442cc85bd0de637d611e86109be70ff41fc4df18b0a06f26f7c7050b6218743034ded8b321c142d882430c2137ae27484eb05bd37a62de823b1a61379e372866a9bcb14e46f1c625090d37861ed8c8f05820d1a6efc7b510292efe2548bbe82cf035429d848082bf059c275815e9bbb16f46edc0591bb3083c6474dc599ce08146148c2b0b5e37126ebc4f50e1137561238c289ba7053c0584dd1852a050c0804bb78a7e2eda1d7cae1075e2b5a6e7cc49179d3736063861d1b97101c2414dc98b62166430d86f30c0d371e6388afc9b8b11a43d781f29b8710446e0c3d5113d36fe02a80b09b7b2fdc1e7447f8c4a14e423f4dbb848602d26adc5bd1ab512ce27484ef09652fc612186fb17e136ce12c824c9b4b184412d86069b43102c1e14d918c6209e46c5c46704e133b62cc8cec9ac716dc6474d518b260f226a7c497029e325a6a3c59903c6225c1518045038534f63798608908f18c413c88469a6713dc31e83aa9a2f16dc658c05f105f08e469844bd852609ba172c1d50af20f4c05383e7091e00a417283b90fd233cc3ba882f04f6349425e80ec822f045c6584d1598523502680c6970d1d20ee414883b0bad30766368c1c98071bcc216868a814f0f4c0ea8579005212541dc87e10ec6316c3f4840f014e00e45e78cbf0b621554413c27b04e21dcc160804f1856014c64740a7904e300c2548c0507a607542bc8029092a0ee43f487750fc21d8c318827b105a09c4077828d18da04ac10e8c97021a027c0534c0387a607542bc8029092a0ee43f08c5b081e00ec60183ca99f704ac09a8cf9822603aa601c579005212541dc87e90eea09ec601882c99df0ea42134ce7843e306e1128cd897cf255c60d81ee9773012c06d48478d9a192a3d8c03918561ec2422c5990c761ae434547b1840a1ec461444b7807612dc13848398dd620e2421c039093e2f9a41dc6cb0ca120e614a8674905716bc3b3482783aa18bc2c9857907a6103c13d882d005212543b686691981207e2ea85d1040a1b2c17d47db8522308a3ecc7db0fb11f3e3ed87ce8f4f1f6c3d34559903e156240ec81f19f1204e40f881c800f20ec003478990761e22408c83b107120264238bb8900f211c41547e3908e1f8a3e4c8470f911e1e42387868ec321143b047b79012201a3d4c8270f6d071642181c48ab320442ac4769902615620e2c7a90389001e3b480068ec31d840034cd980b216dc61481fe977735440ad402380462eea2dcc0230b7115be2b78d8a901b164c406420d836a0832276c4ed0ebd2fce5f986a497c72f8c0ad4b839706087266ac28d19cd32966a380549903301464045db8bb6186a32cc5830cb1168e01d85a2853b160c14e480f8b26203a651c50b1a01324e20a8d32982b02f469e4c138b32358a605c02f1a292f862d88be0978716bc5e14bb1874e2ec25f5c58f19b1042e285810a97bf1cd46494439887232925e4c03b17912c1e1138c0a960700e460a4467858e119a43ec5bd10f92bf60298d0691330e9c68b470d8b32353a1edc22307b50f160da870c83f706d40fd43c1874e0f021e1c3a7078506f61d383c480c706d4031411d836a04720d8c1b10379070e0d981c287f30ea41fc422b836a08aa44bc237045a078a440c527070a064243fc0470211168e149849f01fd117e30d845e853b1b7467741d5896a0a740ea8c130b321bcc3508d4f0b461ef630d8dc48b4713241f3846488cf06d45ef445f8b62) (ReplayFast.packedGroup 6 0x1ba430a83069c9310441ea89829c4305c413b86730f822fd45d5c591175505d6724815b1c4230146d0802902e20b1c02a8e730172087c75387850cca10441ea89d3155e0d4c0ba8aca9d4f05c416385af18b61eac0fb80051d39392672488e4806700cc74ec3d50eb939262d78da1005205c413b82c71d3a1e143f08ea502a601540618e490eb602d4019821f0b2210441ea83cd096e1fb42a88c11076e0fec6d34ea58226199274ec17104ee316c3b182710aaa2eaa329cc8f05821bac744829118621f4c6f045e38bc605c413f8e9d019a14fc3668da1005215e424a8e73080e120429d869f022a194c751c0ed1d431dd44194e9d8bc605c413f8e9d1b4200a42bc849507aa0ee43f087630ce639ca74fc3d507713a762f181531b4200a42bc8495018639246dd80330b22104474cc3d5197d372e27f813c8bc73a742f18dcc909f031c6e545e39d3a368424a857902e23a641bf827f0b22031c69b84070902120c28f86130c4a1ba4366873f109a213c40b87830bc6155c3284e9d9b4212542bc802902e204b413f83d507721fa43ba80ee9d370b0416287f092db0dfc4b6897b119a098415c839a9d3339d40b8812d04fe36840148579092a03bc3c58cf307720f5470a4e75822605c4096827f0c623a046d68ded0b223684014857901d239d43c285ad0b5e1d8c02f823904e20b046984dad893e36b2405c5af101536b608984bd05261f0c6d68771000203fa5eac02907ae2f5274ac3d71c39335624b8cd49bfb08747224df38d2e135a6e1c6e7195e1e5c61d8e510faa37ec0f68dfc9a9f088c50f8b0504b6091a663c62f0dce31fc72a828d052a353a388c5b500c237ca385c71109d21c2a538cc3b0faa37f23f5c0550fd520e601d828f19a61e563ca8344860f0c1c1a54799827e050c60280b0860f31d42f14177851a0a3c538417190723a546d081770b061b7402a821d02e216c46e4829d0ba6101c30f83d5060e04d40618075061f003c0088c12860f1b742c18635070622241d182bd0502196a0b8c21d00aa3a5436e8583107218d46d0817702e204d40618e7300ea01ec1478009080e02cc1ea8411150606fc1528cc7056e196a0b8c1771a6e087402a8e950dba160c41c86351b420c1c0da85b70456346c14e85d3080e370c0b88d030cb6165c31586a0860f05dc69b821d1d2a1b7441c82c90f3205c4063840703d60a7403d84810dd20e0c2d9830f060e2ab4702c50d0e1105c66d083d508222abc510830705fa260c565817d02e2240404e89d2976f053c05c401f803a007c60948398c66164c74a8da102ee160c36e8e990592333c7398e0510720f545db4e998b060a4431985b71a32336414e87c1047a101c734c8131cd1333e10e8055052218cc1648e890f821f0c61888130ee220dc3e98caf180a3a6469f83830dce0d1c66783489d3308743758d371cd232d433683470e6a07aa74acda102ee15e424a863104f6015410e8e9504e20b2474bc1b51a353a5601487c10f8633cc3c683b9077603bc1ea83fb0256031c03d4e938b260a5470e8c5705e93a46373869d0cdd3a3e05d81a49d1b186c3ab4df1801a37c26a1c3fb1a853a2e2c482109d1318cc14882729d0f12a460147f180be1fc2742c20f03fd36de16481b51b6d3a0e02f823d01713a0601d8e7f851e334c73ecc330f1d39ce6028e729cf718c42344e798b4a18aa73bc6a509a939d6318827b102a1dd40744cb98c6209ec68d8cb901dd06460c8818b017604fc3ad4cb9997209c2739c14f1c9139c61488bf29cd31044375859117d634d47344e6f8b120f02736c20f0b6e1762735c5851c952f2620885910b0a34d45e9839717922f1c734c20f0b6e02dc1ed85da97931b8c5e4842d0a7a1d625e4c2f506822f2269ac6e90c2a2f1c2f3820f1a69333e10f813f017132d611185af199d1d762c884110799084601781bc82ef015410e817702a632d20bbc21117a608740f58da117e22ea402a838b1cd205dc3ae41eb880e18942eb41778b2200a41ea8411159627e44808c2102ee07a40f589d314420d9c5574e6984222fc46d0838b018e0f542088acb1cd2056c4e98175129539a6089894a9ccb125413d86311cca03ba6f1c5670ab6124424a8db08a7f14fc0668de29ccf04ac0d44e1182a60e2409a8e109ccb1dd440a4e63805212546644e618d4a1a426aac76f0f6607ca108c21102a6015410e8cb5826a030c3ad807498bb0a842548d828eb7002400580b084031b7410042118eb637b45d485af0b220844602815b1b42015470a83d5017202c42088615043e02ec6958d550bc92ffe24884c4847f0464117c4a9192d08463ad8ded0076368402a821d042231746a08009005600b405880b3045e08fc1b6837117fe125c24d868f0d5a1aac0f14c5d8b2202ec06384110c2a149c1ea8c5d08b92ffe6f6803b042200a410e805502262ffc6a0807b001204ac0588e5f196a2f8a108c3fb0422101a5ffc5910176031c20886150a4e0f546458bff08b92ea61078ba89cbf03a413a827b0f331b742c186350cc11d6e3ad87991cbb030c6dd47998eb6090c3cc8e5b980a056c02a80b89b6b125c08447998b261d6c121849f022616c43cc82930b461b8c3c986111862156c2b38db49cab1a64317866a8eb739540a983890dca164c3ad8c051c91396613a826e8eb718cc01d849f101e)))) (q (q (ReplayFast.packedGroup 6 0x38924eec9e913ba11044ec4d718abe156c7434d6385820b246ed4d4d97ea20f44074d078b76016a67dc2930c6619c21c7c0c701610a5e14b838f06f132b624c8cac99e31bec1c58bd31d1932b62c88bcf079227e620784111c2926de13b8d8a86e7124c1b9487b8b222f3c61f85ea909f105c5e78c3f0bcd1ee6371887b09d6375a3bbc007040e018a1f6c3a704a3072c0e683ec849f16c43034207849e071c125405180c6105c01c8007044e368410e802907aa27e45e787ed0fea311c404877f1036014c028809319260e5c09a8bd31596260c58f825109f2081c09787770f71033606682910c6638ea23fc81307c3184c2f343af830e0b0c114cc311c0507ee1478d1b1c3106263bc87a10311001e0318ce703f63684014841700721644003827718da32b411483af07c2054462e863304e21f045fa8c71103a0f3457e8083031633641a989b687c3001c03184171b4207ec6738c6d04ee32b411483af005200e42c880bd080e120424185310c260f840298c2b0b6e3aac03d43e19012207440c87c10bca155c13843af9202235c47583d506a60d9c6f288f3070a062a114cc6d04ee00a403180390176213c0278053185633642db8229191e0d4c1d780d518ba18cc6788e28875f0f84203847f070a0ebc56543e184ee018c1ea80db07c2296a656c417007216441eb8cad179e1544678c7ed186209c2656c02907ae124465f41fb80c608745f981fb195a0f146d08029082e00e42c888090ec21fb440c877b0f0a0f3404a83d507ae37942038481090601ec29d8613025605cc2f386e51cbd07ee6d081fb00c532b60318da1017607ea18bc56d0aca0a842548e6085df00a473241fb878a00a420b803903f50ba63078bce83170f541eb8e5682cf087467840079a9a00a4177806319ce101c18b8007009e014c61585b7191e0b0413b8cad03161e144028ea502cd062e40b876304e2155c2aa86310bca160c3098a74800f101c0318ce7005200dc3b080070f0a1e843be87af1c26120c24086250a3e0ba429d812d022605041c2818a85d300a408a849117ae03b409582e900f6341c614431780c608745f9821d05de101c0318ce71a9a00a401b8761000e1e143d0877d0f5e384c684848100f6147c095813519f6044c0a0849501d2062c36e827506fa0c5a6aac5910bc935361778e6a997b1a9426b4cad882e018a627c29301fd309e2db82cb1bb1309609680bd11992a0e61387610f0929ee02c820f00e90f1610f822507890bbe03180371b4200a467382ef040a30a461585af1aa90bbe03184151b420bbc5418a7b009e014c04185b719b2323c1b383d513a529ee53d8da095070f5448042ef9b4200a40318415006e02ec67382ef1856213a177c063082a36846128ce7017600a401b884f009e014c2db8cd9191e0d4c1b3836304ee0f545d58acb13f2274c54187ed05de03cc3c380e8984b3684031821d14f62fce0278bf294f700a453d806283f708740fd804f109d07ee0fd8bf380a60b2c6b14a7b9c6a1fd45d54989841e07f20fdc1fb109d261e2498c24909f023c003877c83f7087c11282cb03f51e9e60282431c3d1e8e74a8cbd17a914fe2c48e4a897b09dc16182f283230a5424f8bf309b1061e13b867282eb09dc161827082e318cc25e406382ea37340ba81710b22018c095812d00aa031c203853f090601ec03b8613185200243ad85af016604fc0a9821f07021ba4164830680c716440ba817100c6301402a80c7080e385473980b10f32120c2408d3706fe055c30986251b961ba403d82c3185216bc18340cd85863a22031c1750bc605c406685b7018e101c6cb8c2900f612046a08063027a06543ad40cd8b2205d40c380cd1b42101c240851f0a76045424d84911d2a0f5c62784c4830f05d40b88187070a1894427418782ea05c46d080c7080e00a4240851f00aa044c13b82c71d4a1e1c3c487a30f9606446a682f282eb05c40c38175025a39ca0bac18702e21e9c0ba837f1ce5232e00d8db482eb061c73981751b420f540b887a71d36178c2c1898708be186c36a8c0700de01cc4658983087e26224c3c39f0a4e25e454d8acf023e372a0c3c17102ea1e9c74d8da107aa370c0b8898702ea2abc0c3812d018601546d083d50f4e3a6c2f18cad0b3218d44448e21016602c4119814d073a0ad415e8ca7051e343c53d4aaf847a33624c3c1751b420f543d385e302e20df41bf83811b92186c36a8e930d5e35c20c3c17102ea1e9c6d083d51d362abc65681710bc605d43d38da1030e01541ea8e311112388405881930336232c21e89869c43005c00c8c12955f05d46d083d5005205c43d38e9b0bc62abc6e1cdc9195b164c14a8e0a955f0e7c44482951b85061e01d80bb01860dfc0898143030e25b63d08c6719591e9e0ba82431cb605d46f6859304862fc40b8803b093e36841ea83cf0fea1e6c3d38be3016a02ec0618881825a044c44041759c42301402a896d0162055c0b88e73025a36842f181751b2e04f4724417582e205d4161827700aa3884739896d0f320dfc09685911a6e368401485e30b0616bc7538ea90f0a1b540778db10c6a10446a2496d817605d40b88e211ce604b46d085e304ee2abc2db8d97185210444b68eab80c604f2557c171058a04b413b841107aa2abc4b6811f05b138860ba8e211b4136c62488db09d53) (q (ReplayFast.packedGroup 6 0x29e02d80a7099e13241e9852d0a7214f428f80bd028a0eac2cc8c030d26157c20983bf084e0b941f984f3186e0594004800d1d0204221dfc6070c22184c10f845d18a602421d5c53d0a720f4c1d5405b814e133c26483d30a5a14e429e85330e821d1c38986f300b60eae0a280bd082600e45e887f50efe02444ab821f194a16f4742406197961f045fa8bd080b71bcc31786ef0dc60f4c3a887b70fb612e414883ab00c2037c27b882d0842016a1d5c56d0b760eaa030cc4b07a618bc3ed8753077e029403087670ace0eaa1dfc3d30c5e1f6c1df842105ca0eac2b88040877f0f4c31787db180a043462587670ace15a42b5859b0756009415383f919c20efa3edc5930076127c14a8dbd0ce91d4e2c98c4b052238fc3a947b7827e0ca40a18753980a12e408480df105a13dc2108d068ea31d443f882c90fb51d463a982c10dc60a443a883488ea704fc0a18c050972042406f8d0f09ee108474140a7899e132429e837f014e1d1c38986ef0f6e3a6c3ed8753028612e416e4753899e14f41bf80a70e8e1c4c3db8e9b0fb61bbc67e87528fb72aac550864115511ede05387130e8e14f41bf84cf0a5a14e40a28753176a104c27984270f3d1d4e4e589c50c822732136c0db04b2099430640a78a7214f405380bd06fe104c25a82e512d61d2c5dc88f2814f14f426784c91d36029c3a9874d0f6e09b23a5cce10e9509b61368c8d09791ede2d882050ba612d417285fa84db18c413c87db04da0a34347474b92d60e6a053ce9b099214f41bf84cf07a6029c2c982911c1612e43a582dd0d7e186c5f644bd86fe04b425e474b95522a8c3338aac814f1324267853d06fe3a6c2cc88450d261a3c3db87df15421904555874b0c0e029c25a47df85ba1f7674084b88f6f09e452c82b305091e7e5708ae90c822baa3b3c2911c021d4666287d48e93156c642456f8ade257421989548adf111c62f40238ada008c2b7448b891612bc31a474384ea05c2337c8c9087e254a0c1c1830b520612335cafd0f3e17aa324c1830c8f0f9c25a45cb83ba0faa2c4c58918aa30da266c4c310020ed21a8c21f03ed098e1f383a6837318c4138867319ed061602583ea8307060c26784cd030a104c0dc4185899a133c0c18185123a16a4129c04b05cd06160c284cf099a060c4ac81730302279c57a8253171a10fc0dc4253857a1d4413181130ff9061645484cd099e060c5bf869707a6094c2078413030a0af41a885cb123a36ec21f84370a0e2e345a686a504c60e742e48c4b17222af432482fd14d9172e4ac819d0b950d4620787430e921d442fd8b8d087e16c42e88c0700de24720c2c253082622a426684cf0306061406183508b9703944c84351923a10fc30d8b8c830b060c26684cf04a6104c20788a916fe16a434b83d3030a0eb40258dbb0a0e335a0c2c4cd099e094c20988a90d2e0f4c0c286a50a0e30220c2c253082622a426784cd030625642d4869707a60d4428386b502a60adc0c24351830613342678af504a6104c20788a90b3222dc45c85b10b0a37b42b986770cf22e4c1958a8e84a713342678183037328b45b14185951e03cc4f34183899e13341e98a2d037222a40c28351009606bc0c1864715c6243c12985cb08922d943988b3f0b922d9a323c413087a10ec694891f11ea0e0430d45cb84a6186c5b242538d2e1ce4357842d0b2618bc1e48bf5107a19c4129866a86a316a4173c3ad0969061645481b9145a133429382e70876186c57b818512b50b9e4a8818515c50ac63188d6c83730af451684cd0b520f4c45482b105ce1abc3a187490ea218342fd825706a209042e5843d0876247c5c08b95009619240f18a6f0372301a2e5cb65088e114c59f890f00de301a1a8c62f0b26104c5e88b5916ca2d9c3f6844708a6191c3b38b3f121e16b403785d285cf16a415e82b10d6a22a451684cd07a61edc2098bd116b22fd441e8e7112a2149c17380f313be064c072898a85cf149c1c482bd0d6a1a5c543866f06a20d6c1ab871b156e18345b386550b96298c17389fc8f6f0ac429388a9145a133434b83d31cba141e2c986e7070e053c64b828d09b7312c70d43878b2600ec14a83cf17ee19ba158c4cd0b521a9448d84b484a7141c19582b104a6136c1c346ed8cee15ca294c135035d03ce146813f01e6325a26dc7dd0fbe21243db86ed09b614a20c1c135118e10f40c18950918f149c48788c70876061448f875111e9246e17283ad092a012c5ac843d12353056172840a8463187c2d885990e0a08c2454ce3b145a104426784cd11522d8a516c2e5096922a62d484cd099e22a42c883d308220f24623881b0fea1e6c4a88055096a0eb4023804b121e02cc058818308a6087c09f814f02a62d942f3803b02020cac315875115c522a6208842916c6104421488a90b220f4c1e48c4710361fb461884b519ce0eb465d8a2d008e01240258249121e30d46148453182a17942ab8d5c9c7725ac25a4e358d2e198c32f86d70d3a18d2712c27501d9387e3e082d3012132d62d88613196933562888426985f014c61781ee98c700ec6698caf19aa318a3f7c12b025a1fba611c6311845377616082c905863772709c84318ae2f42701c5990d21379627984269b9b18cc14881751b99375e3c7863104f60ccc1384c23984637366b182729b87089c0484d8b806e) (ReplayFast.packedGroup 6 0x147c05e8141022600d41c1896d031d00d62d8859900721c142098141017a00d46bf809100a61d4201ac0bd0046147c3be877918761e0c3d087f7196631a44408497051a162c347821d0abe18b431a84cf00de09ec6d086cb0af2125432840238a3e14f429c8035004616c430d8377085a37245df8ced10fa33c42078113006e050405e8053025a06246bf4377806a008c29c853d0a3e0ddc05e84130c66186c37d85330fda316c61887f71aba35a45e9821d0e1d14ce5e88e2908b70f4c6d04377804600d429e829797e2103c12186fb0c660a5c22d815b06ee0a341bc837b19860e2a22dc59308b50a5e5f8840f0b261f045fa8e1700aa16c437d861b048618242ca859b0796056c14b87bb0182031469681e31a7e301c01681b1050a1b521bbc26f04e609dc160838b06ed14b606f8bb288b7044c24f8c8b08af1fd43cd85a28797156c2ae86088763125c1e483cb0b2600ec2544345825601d213ec3d518b238a20e2c6931859008e01184b480e30f5466d40238052008c24a8579006a14e429e827d00e2105405e8c1d038a0b2c2db8dda838b1de41128091031a05042168bbe80e301c43c28763038a2ea468b827f0bd101c601484950af201c45d481c504fb1f8474f41c598b606342168bab177d06362bc862f0b1e202a038c27f1ad501be2e985d90c260fec22d40238d5e008c02dc6350b063562011c539096a0f542c886af006a14b429e85330052160c36a866317de09d42b6862d0046184c02d83fb053a17640968d5d18521f043e185af0ab21e341d880ee80471abc2c186d517de18b42b6866304ea1d2420886270ba61004039821d00de01c42128dad184a008a02dc5910822147c6008455000a00e401d87f702b61eac3b18b8304de09c46ae85d3051a0b041c5874106e900d625a8539006a104402d8035031a103c35785390a7a14cc20980630992018c0e283d5077e12e465d8ce106fe04b43a5813d12fe25f433482a712dd07162c986d70fd6160c667418d881e14e438684c90b7500d629c83d5006905f661887d3069100f661d888a806b00d429c805b0d5e160c36a8bef0cc618b431a8275052209bc3e08bf51c5100d602d86af0b061b5401a803d17de198c3168275052209bc3e08813017f34dc3758beb0bce16dc6148e46807b016c36a85830d5e0f1a01ac05b0daa160c357852d0a7214f4299851f078e117c1fd85830daa301c01480350fda1fd43f1879b076a378c6d8840100e232bc011cc05004500d62c985830daa301c102845f07f616c40148035079a001401e8aaf043a0dfc74d812d02fa115c05f81c508aa06341db41c58fc21d8c6e6418d8a9e15ec2bb81f50c2e1eac41287c7038a09f4179417d8fee1fec3d587e503ea153c1db405b8a7214f40be818d068a016c1ea8579092a00a41dc87e90f9e1d3c3a98c071a7e1b2c74d812d04fe0bda3a9c205043a3a6c096827f05e51d3e2d88579092a00a41dc87e10ec6319c6318dcd1ae1016e02d8da0897b0bfc2e9434580b606340be83450a790f6e2bc849500523a7a1d9cc290bb10d1613d834507660f6c3e143b384f618c40ba83b304e10f6e3c68da1092a00a4076434584f618c41a2821f0446017c74b82710ec61f1c2db83db1d0a081425e4345868a044c602813f02da375c61887d31b6e1d3c73183470dd612a46f881088e9f044c1468291047d0d1613d8631068a15a616183b2868b0d146c9827087670b242db8d62831b1d3c0be805b0a7214f40a2818d044e024c16987d7068a0b0c2b4418d8a3e14f429c817d0e9e06321a2c34506960a3414782910dc610b460f418d828a02f401c83b30ea61df43bc87bf0f42063407187128ea7051405e809112ae1d4610f8cd88767051405e818f0f421e943bc8789011a0ecc001812d04fe03a23a7c05b0e9e14e20bec05b0a7205f43a7c40f0b77104c031417d8a7a0dfc5e9817c876702f40a285e30121060601b8e7e82fb147c29e853900b616ec1be861b0e9e164c1bf821d0bae0fec6d083d507661f843f487e318b61dd43fc83cd0e1e000424a818102fa03aa1d9c579092a0eca3a7c42d0de61d5a3a3c631181904960928d0e8e2718c46ee82708e1f186c6d085d707aa0fec22b45e9858218c413845e3843e08842de80591d0916ee02d85bb0a7a14e429685e306fe164421283f507e6368410e83d50af200a424a85d70bb233043a78741092e2c945948667014d16ee29e837f0a7215a62148050816f311c5e740a78ab6157c345405b899214e429684cf00b6029c05b85690d1e0a341e9856a8ad310443a087470e261e7c17284250bd20fcc191c5850ba102de02d84c9014e164429c8411099e0f4c29e837f0ad2157c316856b051a0cac191868f0e8202da2b4c3d30ad215ae41684b48ad314f429c84c900b6029c1bf85910822133c146832b06461a3c34887410ab618c405bc27b04e202dc3e08813178d0eae25c8d32814f016c267852d0a7214f405387470e261c3c27886c50d861094208879f06fe35146ed40a780b614e429e80a706fe1bac20884b505ca1d2c57640a78dd6104405382910f1e1f042c28e68814f0b9424a8b6080b7133c264852d0a7a14cc02d80a707560f4c6b384b4877f164c01d849f079e315c6e843ab87a6166460188450d1e18f414683ab1d0212e427b882d1a0d0eae21087dd09ed))) (q (q (ReplayFast.packedGroup 6 0x67c031840f1cee0ec45f7865f0fda1b7413a8c310ce508a63738e8918e6203a0cfc4c9197633841528e02831f075405c417d85221b9c0be8e8881e709ec389400b801603ca0c0c3df1cd5002e102800b0a7600e401184b5043a30ac1c2812d08ce09dc23a87cd05e505de1ef853e80db18c413d8029092a01b4620415187be392a079c00b007216c425a84070c3a00a42ea85d70aea160c3658495188209ec318806d9bba119c3288bf31955002e00580390a3e104c25a802907aa16c4036850b084e0fcc079813f02a212542c1816d1c521fb462d87f702ee1754309845d010620220bbcc2b101105c603e819f00f105462d883d500720ddc0a8816d8952388464e810882a316c414e83d50052104c2c98e29197e1fb42a88c31136d03ce011806d0a16002c21384e10a8e0fcc20984b507aa00e40b880f302a212544ea415182e2002c25a83d50072008c036850b084e0fcc2708547075216c414e816d02ed03ce0a88199032a03ca0bbc9d5033605441c08acc82db104c1ea85b1053a00a40b681950342217c4df8c13070238a410081770fd905b60b680e512ca066c0a8838112f105b614c893101760544079c3af00f501b60118413096a0f542d88171030201b44e9850f0a8e13fc27d8983162e04b424a829c80db06040058413096a0f542d88171129602f4480802302da260c27f806d0a8e13ac2538dcb01e620b414e418182e2104c25a83d512960604114819f031d08a64a589010106274c0ca818f9306039458b4181882612d41ea81710a5e2274014803910121dcc3f687e91c520d240c74171945a12d40058181045214d426784c907a600e4011896b19c216c40b887e118b638a42cc884506320ddc13643198b6200e420083770a5a388464e8d8909ed05c6011800b07a6133c0c082290a3e00e44b58ce108260c642d88cbb005214d426483490a5a0d3c1fd8401076e11542a685510c260f343f68c3106de093c3058171048a30a46ad817505a10dbe2ca8749075a31f40a580dd10fd0d3e2c185b119c225ac14e826d0ace165432f83ad03a60a0a136c5b1053a104c1368e290fda30c431989b684db09b462e4349805215ea18cc5b10052104c01c87f70ff6316c3f28e29079a166462e854d076e0ee41fd849504db18d414e8d7507020e7444842298826008c05e854709fe08a40258e3b01b508a6462890d01ca23320c0c4cf0992002c209850f0a5e143405e826d121e234448a8919028a199c01e417186de0dc464b403d8e0a128a005c4b5007a18b42b8856d001600e4011802902e20a4c40e80531856080468c86e7029235bc6ee822882e318b42b687c10f2e37341498d5d02e209cc3c78c69071204d413a82c10dba0c6208ec123010100f601e811d08261a5c0058593093e322c5fa883d19f5047601e84cf023a16ec735403d801600e40c08149052a0efc01e800b052a052401186e70faa0d241c085e3069d0d261a68349043e08841608744823b002c14a814900461b9c01c853b0a62057c669811d14e10efe0c0800b07a617a41df853a8bd30f4c0058e13030116ee0058039040200a424f8053103a20243cb87ed196638a429d457b8af212541dc456b8b26127c1e7447580521dba0c0c00b007206043e184b500521dbc029820083030a4c31981710f1e26dc13a86dd0cb905de0298808801700e42cc800b0a7605040c086a50c6a05dc382868b0ed61324445853f0f261e1c0148ea51012013c0298de882ef002c29d815f00460e0c0c086350d4a0504298811d028216640bb8ddd0f2a31a208ec383043e178c110839f025a16f44b1811d02790606005853b08ea060438244758016008c23a853d8d961b3430e84071a3d11d6005853b028200e423a84970992132c318853d0ed6157c725857904f632cc24a8793100e194229ece7d020111d6005853b0a721a5c26784750aba14f47254475801614e426786970a7616642b5860708ea14f41e1456b801614e4267853b08c215ac1e1457784ae0e8a2b5c6970a7b18c4014849504f6044c751864c8a73166434984d508ca11e4303434f9bba0d3a222c6a517590ebe1028c291856087411082c517cd0a664618199126109b6025826c840308ec66c4035880213da005c0350a5e002c25a83d504021c142d8859900720ddc3528635194e0a642098d7519de38c21bbc0290af2125431883b90fc21fa43b1882684031c142cc83d30992133c347868b051a33d2005c413001507ee0298760811b0a3c416400b8b62166401c80fb011a125c10083d50b0a2ec434a800b03f5080624b83b10fea1e6c6c5408d807200d4297808d01f605241478da10b6200a40c7878f105a15e424a87c119e60b4c1dd844500dd063e2d8859917b20ea41ea84271c6103ee0a481b5059234bc4ab85570ef6304468e408d811a052401a85990046133c07d8571036606d4701868b054a34bc110828f0dc6338431883af040103ee1e981490b62166407d828f0ad503ee0ea85830c6a2fbc5ec88a710ca1b74072819b032a0e044bd408d806a14bc2d88599007203ec04681d50b0618d442c885b0ae503ee0a4803901f6125c07e879717ea0ec40c4c3d51b4103ee0a485990072023435285830c6a380c14680fb0f2e0b4c4ab8d5f07520e9c2138dc0811b05241478e7d01f501be0468091185635ba01ac0390046) (ReplayFast.packedGroup 6 0x4360a286e90706089c4e789a901e315dc12b81c90499037e17980df01e20434352800b0a56008c25483f900aa0c5a1fcccdd0d250c5e18b8419021a14b407884a9180a008c00580df0dd214ec1c185510af611a4298852b0b0633a42ea84a70da21b740ab8709073e325c05782c3155a07e412a81e485a30b446ed4317821a14b40788c050d4a15ec2a884690a5602c40ab84a281bf03c408686a50aa214c429582f30952349c18b80df003610641fc42f38a7616ec0968551021a16e40148023070a11a417982050bae1b2c13b8ea518da1e243e582f685e714ec2dd812d0aa204342dc80290226008c1c285df04ea03a43c487cb18da0bca2efc10d0b0603c435286350cbd16ee2a8810d08d231122dcc3df1cdd168e1e9882d07bd15ee23d846d00c51546238846100c511a623c846b00c5119e4df89c51382217438a42ab8d8a1c22086c10d0a76044c1558579092a00a413d8d1307a6018c230846b0016008c07687850eea20cc3188591101614e432842ab87be018c23083c2826312541e1410d81e2002c01184a9021a1ba4233410d81e212a4602800b0b2214ac29d80230a3e0aac207806307a6133c23d83df08e211e42bc8131021a1a3c64b83490036056c3f086310e121d8c40586c30d8a14fc6ec4131881e30142c8828d05420e0c09886310b0202cc10f834d0faa1f4c3e88469105621342ef85390e7d0aae60280f10a5614ec00580230556018c1e984cf08f60f7c23885790aa20a8414d83830c6215ec2bb80b30b03013c6ef805e8af72bb43cf85678d761c222a8c579095230142c8810d069200343f0863110163452155c46505561a5c07884a909a9037e69382a101ba037c347870109ed0aae230846b01e212a429d82ab08cf056c34642ab80161644011851f0706119c5e385390e7a21343b187d1055614fe3188174855716dc02f81b50556346c10f8dd7069514e636586cd041e175a233c817109a1cf436583c18d9a347a078c0f100c611b4230846b0832103c00580230dca163c298852b09f630141e0852d08ce160c253883d00ba055c40980af043e17ac2d78a7488cf002c01186e501e2018c27d83c10a5a18cc230846b0832163c298852b08ce19d424b84b9094f160c27b8c7d0b661742233c52d180a0a34148815b192e132c08380dd08cd0f0600580230dca13ec319858f0d320f0472a866d092e0a341488e4e878303c40318461094e15d42bc83c0894f002c2c78023106e201c34c86331056211c6c78ba881e3002c01186e507a60f7c31984fb01e2129a27dcd4d06dd129e232847908e2133c264852b097214b4251c71108cf31f432c436f893e00ec2c9856b04da322a1a7c6330dce312c71b42e18ae6097c1d683bc85671dac13542ab80be3a1214cc6350b06197a0cfc4a9029e0a6c64b4131980a04fc635879881e31a646b6400b81e2002c0118131033e018c745841f0a160f542a384e309ca13fc27d85b1155e0a74096846705c225ca0e2c6a50c6a394a0cfc1310016067c12180f100aa0f4c26484cf03aa1e9c14c870503890a6601d856b0fea1e6c08985a28263067c0058055004618c425a829907a60b943d38ded0d3204c214cc4b50c6203c4005802300c6107c28583d50a8e13f427d82990d9a08742eb827b092a17d43b6871716510a6624a8b268263164c01d849f052615ac5fb867081e3002c06180f1033e28b46dd40f18016030c09880f1033e054c1c681a484630ec426a40f181e2008c09a86cd096a125470640f1801614ec031840f1d1604c407885b107aa030c02a819f02a61eec1c68c7b034a32c409a40f18d66002c03184210b3218d473b8583094212a432f819f056603c2098c00b00c61084061852f00aa0d3c09882310d4a18d47108e770b0602bc5f784a1029a31f2118c131069e002c026819f0b62002c061805502a608c467680af0c3200240218d2d0532078c09a8587050a06c2098c19f0016018c207834f096a128c1b78421009a030c297853500aa054c3dd80af0012005c00c8043094e04c40d0863900fe0aaa253c07500ee34b42e686b10b2a16aa251c53b00160f542c980c300aa067c3dd849f19160efe3f687e306910dbe29d84b507aa008c2c1857d0d321ad424a8b24869f002c0cf82428423160410842999a5a01d2026c0c3007e00ac026426d87a6103c031419f8016008c625819f0c6209b42c9829118fe20dc6188e8884db067c318800b1896008c136828f04e630c43e982990a76107c6fd8e750dc613242678538853309b4005819f189618c4147829904e50c661ed802e84db0c640cf80f30f8233cc1368c310fa612a40058c0518960154011853b018e107c29c83830f3202cc371821f06950c660cf80f305331f04679822884db002c2678063083e08a61ed84b4833f002c6258055004616c45578583033e164c31982910dce3a241148c4d1862301442087d30cea0a6418c826d0a76031c20f83830f3205f218cc0230dce138c272853509fe13ec2a182e312ee04b414e42998016008c28784230a5e02e41c18e0884db125c0058c050046151c061814f1ce632046da84210c0616e20cfc5830b62002c2cc86350d4a067c29684a9108a1a2c701850d05362fbc6ba84b909fa0ea427b419f8016312c011819f0a762f841c18143043e20e20cfc6a50c6a160c25a800b07aa)) (q (ReplayFast.packedGroup 6 0x103c0b084a90b22109464583f30fda0f0c3f183da82c318542c786e51caa20f441a8813109a36ac2f381610b5a16bc69b86cd059505be005802301be1854208816f096a0b944b582d1092a2d72168c5a70c550a0e285842509c2151a0b7c02d0016037c031850b084a0fcc1e18023005a018c28580df00161094270854700aa0f6c24a83d500521f843f488a116461d8c3ba816e845f011c02580b283e708ac31541739a363a220b7c27b0c621e3c13880ed051a03dc68d8d8282c31b9434c873a81e3002c01180df0c2a3552016c02d096902de285842a805b037c1ea802c810717542eb86e10b0500b607880df0016105401186150a3e058422e8455017602f41fd80b700a630ac5c4808319b201ec0168195026a06844ec89bf1332096c176862b1356077c14140b78016037c07884150046147c0b0861508ba02f4297853508aa0fec05d80b700f604d40b781f30b0612540b9842b162d07ce66c80f101be002c0118a7504b618ac0e6824d0852001a0b7c0df001610540788ce7085205ba0e0c25b0c560734124417389e2125436686e1164d05be3bb8a20816f002c6738205185216bc0f980b70f5d058600587f718b62f3a08dc61516ee12ec51a40f1899e13241e980df0016008c5e78c471036339c6498591082a18542f385e50dc61b942a785ad0aae16bc3478dc500b207fc1b18c8e81bf002c011853b0a62037c078815f07f207040b7811b07a6133c2328bcf0fea1dfc117855d02e60e141e2816105970b2c6ed4173882e2b9c479894315d205cc39485830aee2bac18b8212845f105c117838511e6250c0b9857714e908be1e28a7502c300e420b80530aee390c047411b801603c41fc815f01be14ac08d822f02c2046c00580f103820fe40af85750b0608742eb807b0616084c2d7807b02561644177422f800e08742ea85b5085d058600580f107f20f0a08dc53b01be008c1c2800b01e207040b783f90a5612d416882f306aa046c2338141045d046e1c2811b02c212a463c868e8237046c0918c6d025a25c21aacce705420504636846706ca0db450142f385a2002c29d8023070a03c40e0816f07f21b9456f8ad511361c5457942d181be12d400580f107f2057c298852b00460b442c786ff09de13c427a86bb094e175c2bc862f1b890b46168800b01be14ec011838501e207040b783f905e6050423342f385a203c4254868c85a3002c06f853b19ce008c1c280f1038205bc1b8836b18da280a0e0c47b08da001a0b7c0230016037c078815f07f205bc1ae836105a20d542988ce719b20bcc2b681c10c6a1b941638a1285e7002c06f8ce7004614ec078815f07f205bc1ae836105a20d5429582f30dca31b450942f386ba33641aa835906c20bcc0b084a90d1e162c356855b0aca2e9c2ea42f382360b1c096896685a30bcc68f416f85a2095c07883530016037c0b78249042507062af85d10baa1af4370831282df0d6c168825701e20d5c1af800b07f2057c29d8023039a07240e083a508d205bc2af85d1062617520b7c02305a2095c29d81c9074a07040e6835b01e20d5c1af800b07f2057c1bd8ca70dca1a6449789f702de08744cb8479862a175a234c0df0a56002c011856d0b6a0dec65386e50d3224bc4fb8087085e2dea1bdc02309961ad42c5435b85a2095c078800b07f2057c06f853b0046160c1ad824903920e9436e8d4b19d20c342b6866086b7160c00580f107f2057c53a42d18016037c66c822505a203c41fc815f0a76008c234837b06b611e437286a5054205044d1871d134911e65098c6d18890dee06f8053001608942d780f107f2057c1bd86e308f235f406f8053001608943d987b50f02208c2bd84a3082e16e601c808e8af7037c005857780a6089420b80390129128e11285af010e11aa23cc2250b5e2bf44cd88d50f6a021c411846b8b2217aa234c00b01e20fe40af80df0a6214ec01182c115fa1eac3e3846905fe352a234c58308d233a42eb856d174e0ae4359865a88d30b04365846900f6047c09e446986fa081409682f885a3002c06f8c1b05a10c5e16582d70dc10b4600580f107f2057c298802305a20c5c2eb84b5043a12543668a36862f13d437082f3862a0c4c03d42d181be14ec011800b0a6203c40af82d102820fe417985d7062e05cc10e86cd12710c5e00580f102be008c46d88df0e521c6446e88e109960d6c64b42f3801603c41fc85310a76008c179831687f311c4230800687830c5403d43178a7614c403d813d06290b462038cd905a20bcc03d83150dc21afc163899a85e708743708ba70d761afc15a837a85a30f044d3415f88f211ac00340f181be14c4295853b0016008c113814502be0bcc38486c509de13c427a86c30d760594168839f01e2358c4cd42d182ca05141c18227139a2674366820705a105ee20b8a3482bf037c29d814500460e0c00582270a56057c0bd82f30e161c2431a84a909e213d435d81650e921a4420b842f0536267c2bb89c285e7037c295853b0046002c086816502361ba41c182f301be14ac29d8023001604340b2811b0dd2089c0788a3912d2039449d417b8046002c374853b0706037c113852b0d4a1acc385810d02ca046c17983a30aee098449d896902f62382179c94915e603944c0415f81be14ec005852b0046057c086870b0e1218d435d86a51ca5) (ReplayFast.packedGroup 6 0x14d647e88f90c0a23cc21d843511ee23c4298cc61001514be2e785728a5732542958b010e462bea295c71f0e3a2be2277c1db03ae1a7c31f83d715a62cf43928b3888ef100c2c285d48617095c6cc422d85920d2a106c1db03ae1b9c35a869911ba290c52582610a2e286c2a1872f0d762922105c1db03ae182c2cc86b50d32104c51941fd8a2e109a0bdc0d9072a099a086c4cb0c150226044822c816f355c00540898456076c11386e9016e07f405d830b041a0224105810d04ae05ea105c41502350436115848707a6105c4278b710e722bb2044c20d061602dc374822b044e11dc28c810d09de082c2678089072a2c143998afe89df0c2c11584770a3204340fe80bb016e0df40d6442b8b0635ca105c30b045611dc28c810d03fa02ec05b820b072a06b2105c47709d2137418586e90456089c10586e10d9a293412b8b0a841711dc28c80b70856137427485b704160834041830b04561444374822703aa13bc352852108060f5c56a8257144d13be0ed81d70d6e134223bc20d08ed0226106830b016e1ba411582270112095c5208733148d02261c0820d061602dc37480890e662c12267cb0904ae292a265c48903e61752106c5b703b607640eb81c704b6083223bc30b03fa02ec05b86e90456089c10585b708ee11a41fec429085e0ff424484c985ca0f7a23bc5830baa0fcc217446983b6075c34f863f174a2e84525873904ae2c22185c22b08d20c2c38486c504250c2e185825b04ae1c2c05b822b082e144c28d8bfd0cfe11dc251c9c313c21ce44f14477845611860a48c96861716dc0ed81d903ae071c10641fd816e1ba41158227041616dc0b4830b03fa1b143848517082e28bc5fd88d68617089c374816904b2095c12d81710d761c2428d851708c20e0c1c081ab0616105c468832511d5118620b88f282d3118412c825704b605a447e4461948223841328261148e1ce450f40b78dd208ac113820b0b6e002c23080b708f6160c25188e104ca1754523861508ed128e10585b70456096412d892d0baa1854238447b83b6075c31f869f125e096452544618016082c2db822b03b6075c286870908f6138c35d81fd0a82096c2e985d70b061184249863f0d3e105c5af40b78176002c105822b03b6076466c821304ae096c25184bb0802102c20383f1016e014225dc5d7061601ea238c00b08061184238841707ae2c82253c00b02ce315420344a38dd20e0458286150946143c109840700f6048c0b2819489471ba41c08b050c2a16dc08689cf0a6e021c57684610bae020c35f821288f71b14702442b8dd208ac113820b0b6e022412b826103fa23644d08a41010e1b1451785170e11073e28d85190c1902261c0822b0b6e082c04489c7085608b2044c1db03b2075c0e78089112e096437488f715fe021c57284698a2e1c24278842e8113051450b81ff01120d0c042806515ca2bfc47b8517084e0362215c3810dd22bfc28d87090d8a0b0c552428b87023364145839f142e099c11080c485173364162842b01a6075c0e78407091201ec2eb848503aa04dc13f86e105161afc528442b81a6336421580578c2a336416284650b62115c27a84e500ae048c08f8083190e102c057822111b210fc2288a2f08cf0b94511446591da10fc225845115722ad460a8ab088af16c416f86bf0d8a0f2c2e9442b858a03c455f422d8b7a071c0eb81d903b608b410643f9882616e21e2c609044216f21d2c519084e13cc040438d89ba1384213437b89d60b721b6c49f13bd0dae2498e6e86ab02f405d802f06a90d96357800b09b10d8600584d086bb3674212435b87aa3a2a1acc02f1a810d5e11383c4868b0bdc102834486ab04d453d43178292370a17dc38b0ebd0bce6028bb685db34e400542db88ae0dba16cc00b07dd0a661d883ee8507360432e408b98ee022a0f9c2e50b09071628985430cf905c60b888f711f21cb447d417182e21ce4398892a82e32484397892482d3249c39c892c82c305a4005410f89c6139417140f7889a10ec47f82e5120903d62cc861b1a7903c616c84f505b5037e01d856a806700a440e402d80160e340d6402380a6368a005c0230016037c016805502c203c407a840f021e3a2c07b80c303da206c40c8c47182207cc019816702e208146148bc30b5e07120b8c02d01be002c0b0802301ea043c74580f1081e07b440d8c47006607cc07b80c30b1e01540b8807b001a06541ea836f1b6a0f220f9c0df01ea142c2ee800a83db1b9430a8dab0bce16bc3a841c582a602bc10f8cb681ef002c01180df050603d6005802301e21b9401680df00c612d407b80f50c2a10444b582d116ed03de016800b004603c437284fb1ce503d628686ff09c6151a078c02d038a018c07880df001610440b086350d4a008c30a84b51ca633844b586dd05a22d944aa80f5074a0e1457340f580c625ac16884110c2a39cc5d580f501ee1fd44f187d902a634dc5ee41c5805a0584005810f0d4a03c426a416f8b3a165c0f140f1801600b42c880df0822058435280550046185424b84c90a1212a40e2829900c63a2c645803b0d9613f413a8657084a1fb4623854707520fcc36e8c110f92206c061802902de16bc40485e101e207b437481e902a633343f782fa82df18d453a8d030b2e07ca0b0c02d01be002c011851f02de125c264850900c6))))) (q (q (q (ReplayFast.packedGroup 6 0x32e30a8a3b134628c42938c91082a032a069c0cf0a62015c30a82ab0e121aec069817904b2095c12a817109de0c6c09a852707062be20bcc057019e18540448223141a28ec52282c50a4e1cc41ca8a1881a7015c38486bb0d82337c15580cf0a621c2c044822303b61734682825b0b8a035c18d87b901a60e0c09a40d3942e21b450e85730e5619ec50d40cf80ae022431480cf0016034c10a81e70a1a1c240bc84e30bae15142a8820702f5079e06780570dd2079c238855083cf034c10a80cf001618a4044805704461ba40ed81d71a9611ec31f869f0176133c0bfc38302cd034e067862900ae1ba40448381058a034c12c825704aa081c2a885d700f605e455686bf19a105e6286856681a70224067805701ae0974130839f03423912067c6290112015c11186e9019e095c12e826101a605a45208a470e5a29340bc82c503ce284a0bcc257072a0c540bf896881a7033c130825d04ae18a404480570446034c1ca82170592282c50688d50e5a05fc508831512cd034e067826104ba095c314808900ae088c162828b01a62834396840700f6284424284890a06036635d86e103a9033e02b86e9011205e40678381058a2bfc0698aa4819f05e420382150c52022402b82230dd2175c11986d30e12146c28b8485019e096406c8145134105e6044805702f2082c36282ab09d60b8a105c17904160854314808900ae088c37481690176085a119c169017608543148d4b090a122423484c8842f101c25d41798112015c3748179042e0b24556421780ae022437486290e720b24562417984160854314808900ae085c28d817907060c2c0bd41798112015c314820b042a085c28d82230592280c4da825911ce05e4185421799be1c2423b842b0d76085c39c8731092a2e1a10bc21705922a9a10bc72d05922aaa105c62900ae1ba40448381058a035c12c8255040e082c5568aa70e5a2aac2038bc10d761074384420b87021ba46f582ab160a1cb458581e7880e1afc668807a81af0b141c082230dd2287c50180d39bd60aaa02bc08903b607640eb81c70b62187c069823300ae033c20f8be10c1a182c05a855b039e150c36286bb0ba6174410c825d0aa20e041628aa7154a1cb455540578112187c069823300ae085406b8261072a082c08f85270b6210ac0ed81d903ae0bb449088d311b2248c0f386b511da085c25d83d508150bb6044861f01a608cc02b821501ae09841ca820b023e149c2d8842b03b607640eb82ed0896114421f82170d6a2ccc5a88c1516d9085e2d8842b0b32085c2e985d70abe15842b182e1144627ec0f3846505fa09ec52f42ed947627fc0f38abf05fa09ec539420b823e149c2d8842b0d321664305820b04ce28ec4ff81e7157e0c0c17e8b9b0c8629ca133c5b10e52114410b85d303e62cd210bc30318961192105c92111a6236439481e7124a0c0c47640d78c3e034c11980d6823f002c2a584dd0a91015e06982330c3e035c105808901a608cc30f839f04ba098410b826705da0b142058057023e113421d88e905ca23aa176c2c5023e23ba133c26104ba082c04482c501a608cc30f8267087a114c227840b023e2aec1728ab2823f015422b8123023e321c057426781a608cc105839f04c2085c12e861f0515085e0cd810d084602d2105c089058a034c119861f0b62082c12e82610bae1754176855b0b0a0f2c30586bb05ca020c1ea84fd156623a42298ab0841708cc30f80d7842e031413340d38c3e16c4044820b07020b1406b80d304b2095c12a83c109de0bb454e844b154d13be04482c50702076c0ec840b09de1034005810d07e20f746f58a9a89df10f4229844f15ce0b94568440d95f2114421f8acf05ca2b921e0c2c5070216c429a88e70a6e37ac176810d98aa002a069c1db03b2075c0e38d2d01ae082c044861f01a60b1411080f1141a2354229844b087e015c50380b71411034e06b808904160b141c082210c3e09845018deb08ae139406940d781ae082c086825704aa101c2d8861f08ee175c2ea858300f6140c04186bb0bf6132c17284ef00150bb62eb86bf05be1394041410d8112082c162838104420434106c0f114050436105861f073e09742d884070baa01ec2ad81a10219082e30f82150a52082c20380d705da175a105c5290b62085430f842b01120884105820d0bae175436f83cb0a2e034c176c3c104cd034e06982610a4e0e0c297420d8b62187c0448221042a10ac294820b0a76103417680bb01a6098410685270706287c381852f82c2285a176c267072a051429380bd119e23640e782ec8a5314ec2d882150c3e10ac044822103b6075c12c82570a52002c34f863f0a8e14bc05e8167081631842478b8a8a8f10ac34f84070926059c1c18af08a53096410a861f0b6214a420384cb090914a612b82590b62085430f842b0a5214ba29dc5b1042a187c37186e70b3218246d2825904ae14ec29b84cb0a5302f429444cb880e132a29dc5b1042a187c215800b0a16129c2a48ca309de11da29bc5370e461c9447b453792421c9c47c452f84ae096430f85b103b6075c29a853702e205a430286010a762484489885710aa1cdc219892912121ad433b852e8a77076c0eb87350e722144429892312221ad433b84350ae6173c483453784b2076c0eb800b0d3e18fc23d89290c0a318448a84351215) (q (ReplayFast.packedGroup 6 0xca42c58ac315fe157c16e8303097906a608e8c130c6202042d8859907e6109c28b8511035215cc34585850d2e03920d4c08107e6109c28b8091016e06a40d787190e522a6433c8ba0835f2a5c5d186790e3a2e7a0d4c081016e024408e85b10b320e341f9842709d2145c28c8c1302da182402b86e103522a640df8679048a2e845ef8aff0606084a0d4c7250e3a0cec0c4867915f60c0c560418994fa0c0c540416d93de1c9438e8719138e27ac4f685cf0dc20c0c2b989b90cf20cd44d8414b8b0a0a3c628807e812302041f981fd023a02041f9840f0122087c11081b50b7a18242c6859b0b321b9c21385190a22052c4fa8149065a325c1058b0482971b9c01c8453089a0f343fa877f00de05240e340918102052c0488c15089a1ce422987230072149c1f9840f12062b540cb89db029233540e34091823a052c2d8844d0e661c8c2908081081e015c2cc860902da02440ea86a5167905b609f814903110246226873908a61cb43998723007206bc048877d05a6311c3c187d702da0d320a5c11d0296291c37385990b6218220a5c08107e605e40a5871f0e361c9c373811d0102180c2fe852100ae06240a489c913e627c4356839d060626ec19a8c89136506262548c97088a0a340df8631048a34643e08cf307b6102a0a5c11d0102149c05b83f3084e13a42758519029505fe1ce8134829725846ee8ac505ba04d44ca81a905fa038c53b411d885202060bf86e301021854113884f010b0f4c0c4408182fe075c0a580810b322c1c2098085023a377455c411d8b3216c437185210e661cb42298739089a00e408e81af01221df41698c470f061f5c1a6816d030718d4352876a82db0f3431882690a9a192a08ec13f029212a464b867f0d0a22c44598b1d122a012c170408583ae05fc0a580810b322c1c2d884130e061ae43718085030604fc08e85210e661cb40b684a9192e19fc5fe820716f104760c1808103ae05fc0a585b10b32104c35c88ab115a2f6408e8ae517fa0ca433f8a88823b081c5b786cd05fe0472103c5010dc20c0a0c1c2c103ae05fc0a580810b322c1c20986e3035e22b44558182835f114c39c819398ee02420c1c1d7029616c4040859902fe182c2098bd90d7227840918cfd1a1e07e408e83030b9e1bb45fe411d8c62174c5b785850e5203961ea8d6c810b0b040a4803701f604744328bd9051e18c46ca4081829605fc0eb80850102104c0d7854309ea1aec0c1816501ca1cb42298739122e065c57540e596de1cbc5728197032619bc4c680e516b5060e2d88207035e150c35d86c10b621b8c01c8593042a125c1e88bf5107a39542c182170e661cb4229844d16f2245c0c18b1e842f22ac4568ab90ae60cdc3008a2e842b00e43718057038e2ae419b8c97145e06fc1228212835f16c4371851b0a2600e410381c715720cdc1928c97145e06bc572420b856a0a9a0e3c593038d081e01c886313c2114c226806f18923282040c1490826020428d851306d902060a4854309ea1aec04089e50e5a2782042c14b02fe1b8c0eb86c50a86146c289808502920a54103843b055226c2103c05713c2128c4d7872d056a0e7418189e4810b104c16083fb040e27840a28c97051a102c299827d0fea02ec04287d9034e02241a342078b2600e40e3c733089a325c650828d17ea20f4319866c829705fc0eb841316d6149c0a58207038e1b142a184eb0a36005416e81350bc606a40d78a30840f052424f89e316ca146c2598542835f0ad43d6414b8826071c20981d716d614840bf82070a4e12a40d7814b192d06be5b58057053619fc5fe8b73073a0c0c3958b748297052c4aa86b900ae33f46878135131e082c0d782fd01c6299a105c599115e065c0688bfd0d5a1aac33b8d470b0e357a103c17f08261c0c0a489e30102048c0e3cddd157505fe0eb81c703ce104c5bb86e702fd079e02b824f0b321654373841316e21ccc396873916f62df457682bd0d6a0e7436e41db88262daa0ebc00b021a14c40bdc50902f6071e3748615082a2dda0bdc41302f605fe2cc824e82f71b9c24c8b6882f31464213417196a21c8c5ab416988262d0a09dc527023e285a069c7d3027e08b2067ce390015032e202813b00f502261c183810269015e0e3808900ae1ba411180cf0c2a032c0b480d309d213ac0b8825704b6081c6a7838302aa27d419282e3158905c602b86e90112088c06780cb02d2034c30a81db038e291c68285c91a9e29343988a410a16143c0b841698196015c06786150112088c37481db038e05a45238d0504ca035c0bf8d4e82d3032c02b80cf0c2a1ba404481c704b2095c6a7811b87060e040b340d383b6185406985dd0235034e069810d02d210f45ce825b1481034e069825904b624b421b8b5281a7291c5158265086e2382065c057019e032c38484f1084a022402b80d301961c2435d81790bae096c06781db1a0a035c66f85d90b0a07641d6805082f3015c04481db03b2075c0e3821904ba095406b40cb81a6015c06780890446146c286851702e2032c12c8255040e1d6c6a0417180ae033c30a808904461ba40ed817881a7015c06786150112088c37481db01a6146c28b817102f3341412d826501ae02d402883d3109d05c606985170a36033c29880570e16185404482230196095c20889e315ce2ff4194867f1515) (ReplayFast.packedGroup 6 0x1c7c5088a0f0b8619e42b9410b89d63792073c0f7071a104c290869f07b2039c08581b708b9042e05d8167016e119c20540e78d9a1b845128a49021628fa022c02b085217e401c84130c260114290869f07b233644ab877d0ef2311c3c187f71606117422a854d017602f41fd884702cd011603080570056024421485ed0bf2036407b804509d6146466c822105c6266a06cc2c105920b0c4c44045885217e42f6842707ee011416082c91a61011621384f3085217e402280f701ca0362022c0450fcd03960da822105c621a206cc42701b21ab434b83f301ce03946d083e303c600c461b40e58c620392073c3f709e610a42fc85ed01ee171c2c281ff05ca0f546b782e31409036625482d880c31b9c07380d907a6018206cc41300721b9c073862f0b261a6406c8e3c81f7002c64c40e783aa164c01c8413052218cc5fc80d9892e12641b04091805610a42fc85f50be200e42098149074a02443738593093e0a544d4886717f20884316862f1a05024601c841301f60e940a4802b085217e404881d518260e9c1ea8860812318c46978cd8810314342a084e30a85019e262879101f900ae04080d9005639bc1ea80d9010200ac0488b0f01ce160c64f8a7501e20b14559402b8102024401580d902622d22015c0670056020406c8439012214842208b1b01ee04bc26c84d1095207143738b3a825f05241d289dc81cf036404880670056020421c844108522c6a06cc3d301b216b42d886e9082a089c43d40d98122019c015808101b2039c097816881cf0204033802b01220364073812f85ca07542c2838d0baa03dc370821c81ef13a4278842681cf019c0158433089202440408913028e012c04080e7043a326c1d640e78122015c1c08ae719c20e7206cc5d719d20c8c1728169086608743668b748123019c01580810c2a111c396844d087616c4048832316260b945a340918102019c01584470e461ccc3968739089a10ec04880d90c2a16c436980e7159222344478adb15be2b5c28b85ff0a8607cc37640e78102019c01584470e461ccc3968739089a10ec04880d90da6185464f85b108a6149c18983930baa15f42c280f7032e039c35a812f162a27440e2867f08c104be04080670056111c229858501ee15f402583ac81cf2c440f98b4481b3015c073839d057a05c45aa8b1101b22d12073cadd15922b7c06c8ad68123019c015843b0e721ccc223852701020244073838d15ad039e02b839d057a0ae44a78b4b01ce2982048c6df02721412033c081001602442a084fd00ce347a035c5b10645019e00580910a8213f427284e30102015c1c0806b025e088416282df141a019c553412f801616dc67483230d9a123c5c3406b801602442a084fd010201ac61485d68123002c286850b02f501ae30a85b10016020402b822100d609140e4859b073a01f42a0850d0a16093a03ec2c50702138c27284fd05be33a43668aaa80d70b1430a85b1001601ac285854109c6139427e82df19d21b34508406b8c2a16c4005860d0c16143410185408057020402b809100fa0884015838100d6036c1ce81c9048a28bc21a8a2881b72b9421a8ad880d70e04110805714762be4033c24503920e72015c21d010202440158413168100ae0408091005601ec0ed8615086a110c2d88b190baa012c64d83ad0b0900ae02b8081012204d405e812f01b601ac033802a80fb015c040809102ca0164107802b01a201e403e80db0269034601785b714ea084c14e8575058214e424a8c408057015c0ee802b00f201f406880890746104c572416587020244040805902ca18540f38a751852336410985830b0e16142be85d70d8a1b84281807d005609e444b849514d60ae45774165810202440b6838100ae2d3c57c839d0742067415c89930ade038c539412f9242244421a8906812302040978165012205b653a8c290426160c2eb807b0d7e140c370409182ca0b140484165825e020410e81670bae01ec1c180bd062a23da048c12f0122020423280f1043a12ea097c0910c2a16c42078081017604bc0a3c58514ea17541108205043a00e41628c2e825f024430a82e5025e110c0a38b370c0a33641108a22828f015c392871d0e322b3c5998b35057a0e8c1ce81970606275c19d8ab0825f0b9404083d5161904760ee81e107c618fc34f89228123015c04882271476092c08e40918102015c0488605173a047412281c9037e2a4c1a0832b02f227a457c84e709e605941ce819702cd04760408a750b0a0b941ea8b308123081c51d408181020fcc0fe816d0122047404080b7173a1b9c2cc812f028d06de3fb877907f1051e1e28a3a825f05b404080b701220fcc0bc8a9300ae06fc122821303f227fc21384e909d6146416e89e9028a051c198813515f2264c17e830314e62e6c0db84f9025e1e743d4820882f30d040bc89e882db024408e8081016e05b437381c70c0a102c17283d5166d071e0b6811d00ae020405b8091038e075c103c22119b1075e37388791482145c2a186c10d7601fc51f85830afa1cbc3948a17147a0af435a41c7836606d4110824510ed05b608e85b10122020405b83f300ae166421385170c1206a40b681af836609140da41a9874e0b941ea88a482db020405b8091023a16c42cc838d07e6109c27485170a32304c0b6851109d606a414683410666))) (q (q (ReplayFast.packedGroup 6 0xc1418485870ba5005601f801d0a4e0e0c0058af9008a012415d852b15f62bfc394801509da1aec2a1802a8093002c54082bf05221ab2022c383003a002c2938af90c2a004c15b829b189614ac57d8699154a2bfc39486c509da150c1bd86dc807f149c1c1801d0016004c02b83a1057a0ad401f8a93152a18543948c4b03122a5a01fc2bd003a002c148802b89520fba00ec013008a103c03182630a42015c035801d0c9216a424b83e7005612641f5849b1826327471086a70092042444c8bbb02ba150200ec06b0026148401f805d003a020424c8b8f0a2602da00ec013008a103c03183e700ba0144035803f0bee17bc0098045081e018c2d385b104c614842c28c4b003a30141f5804b045e02d402f814f023e026a00ec013008a103c03182630a420a3c00e85730d061a1424d8a90803b005c00e8883017202cc08f819880bb0144035803f0bee004c022840f00c6169c34f869d003e08bc1f5403f80260114207806300a2169c0358263007e1a7c34e8c13003e388431a85990d16329c1f38013008a103c031805d030a02c202ec00f03661a7c2908515020a162415288c1056a1c84449403f80260114207806300a2169c03585b104c6148404885991bea184412083e707d616140ee803f0092012c625809b023e01746538573054a00746e9405d823e004c022840f00c6098c2b8863d00ba028c0a680e1029d017631d80b1003601741718ac7137a0d0453f8687054a042204dc8bd158215cc36382e30246049c05840918a421b9c5d080910a12150426f84ae812312645cb405180d616c40098045081e018c02886070b321654373869d07d62e94025843f125d014603585b1008a024404d85310a1a01442a084fd0646123c5c284351695026e048806b0b620114207852100262e6421f843512462d4404d80e50a2612645c740e58a4201ac00980b7816e150a04dc063009622f42cc860b047a026c04e80e518a21a0c3428c4b051e04440928ac081cb098c12f857307e20ef205bc6c5026102460358013008a103c03182630a421a7c34e85830c6a166460987031abe312c04887350e5201444428893117e03c418140518a82043402840918a4222ec443810f0a8101ae208804480a313f432c404587b2014434f80450dce164c31787c4808b015c022805100d61a7c29083d9016e004c04883e700562db407383eb03960774025811d025e2e8407285f9147a0cfc1a1832f152a27ac57d82a50ff9039600980e50263312c560412f8026108421188bd0d7217d45cc844b0b0a052c5a8807f08121a0c1d540e7917a004c02b81df0b4e16c412f8c4b158203945d0860518a2052c51e833d064e27ac3fe8afa81cb2e6402b87190a562e7c1ce83028123166434f8521016e004c0318b33114602442d880e50c7e16842b986770cf22cdc3048a85015a0d044eb40e5856e0af45428acf06560c9c59b86051445024634f8b330b4a17d42fc863f166e288c15b833f150901ae34f83d90a4218540358b331cf22cc2035c6150d3e148401582d11731014629083d9008a02dc02b805100d6036460986150c56024206cc8ab03aa228a05bc2631149024659881d516d501ae1ec859309320f245fa883d05223a42028c04507b21484009857f00a21a8c2d285a90dce126459880631146229459b8b2b0c2a145c245807e80a30f6429080510d3a2db40ea8b3280a315fc1ec85210c6a165c0288063114622942d585730bda0fd41ae40518c6a148413181d50b4e22ac5b5825f0c2a16c2022c01300a2011408f83d90026142c0ea854109c6137c27084fd084a02dc31a80d91ca6024403540d98c6a15fc3518bee816f1b9c2a18499095e2cba048c6970d4e1264257850680d70f6405b850b0a82138421284fd09fe137c08f86b71c42030c0ea850b0b0616c400f85d10bb217e4057814f0336126c2588889165a0bc44c2405187b20144015806b00c500ae2d4802a80d7142c2a084fd023e01ac2478b270d9a030c253406b816e0f0a028c69f07b2011405b850b0a82138427e842500a2124c592405187ce01440248585186d01461f38c3900d5011632380628057172c31f401380a212d402b802b008a18ac2d883d30026019601c837680a3015c01580450c56004c2d880391b420f541bb4045808a0f5401585a703be07340f0805704210116022802b0b4e16940ef80130826015c58e869f00162c643958737163e2b2c1ce831104f6296a009c061008a104c0158057002618ac1688051039a077c1c0839d049a2852009c58300c2011401c8413005616c403280910dc617dc4398875182615cc2c982910c6603643608bf91412150c24f84eb0a36343c00940918056104c022806100ca015c30881af0122304c1d388b507aa227c131800b0d4a22b438f88b28123011401c84130dce164c1488633151a2fe40df849709320a9c00586b307dd01962cc85f30bde1b9c51a4061843e081a009c2dd1d0a004c4654045805610a430c802b085217e42fa85f10122018402281d519b2088403283d909521112032c86f10e2304a022c0610056024408584290bf217b407b8045027e03940328d3105ba3a12032c0130036019421384ad021103960228145027e01840158091021610a42fc85ed0bea17c407b86130442014c073800b0952325c06c80e505c621ac5058a130e36) (ReplayFast.packedGroup 6 0x33642db812b058209341a5859d0faa2f643c4849504f603ba024c013003a1ba40228407171200ae1138039082e1644711809505821dfc1098823178d0096203802f07862e2420b83d3007200866e78094803b004c20380c700421ba469b8045003a0d64102821d18522f0c0248c1101a600aa00ec013018e01140108d3700aa101c00e840f004a01246148cd900f202ac006805100bb05b406840518b6e04fc2c886e90c26179c40d8823188e1f646f0828d020e03e46454049804a04fc01080130b22103c69b86e900aa031c20385af178e206c40c8823188e30443ec8049058a2f0c24681f7040a0a34002807907a20024006849707d1012609f802100aa004c063840700ae08740b380790286002400680af03ca041a012c0210026164420780c7008a34dc3748025178e31d411640458026101c08d4025802610742078d370dd2031c20382131852336416082ab00f602b404489cf06960c043eb847f02d900760108d370dd2004c063840700c60f4c00e8613005604fc0128213185216dc160807b011201141a585570faa1f943df834902ea0a72012c0211a6e1ba400980c7080e16bc012816707060b24022c591060d009637483810b220092015c0550026031c2038057071e1d6c05a80431baa3502012c5af058a0c1a00ec013080e2f04063802502ce0e0400e40258026101c5e0800b00c6008437480c700ae0e0c012816d0742035c1288246804b002c0638407043a1244065807b0bae033c18a8af28043004c06384070b322abc2d8861d083e093c5e0850d001612d401084a7043a032c2a240218026101c5e0800b00ae0e0400e8545074201f200ec00b00aa031c2698115092225140cd81a10eb601da00dc3d51a25005616082c50425004e00d801d0d9a0e04009801501860154161853f04f21f043b18cf30f8e0c641a28be4803b021400a81350036004c061805500420234017821d00e9006e009801d002a006c022802b0b321a9400585b11c420124012814d07de12d41ea86a50c6a12841d8840f00c633847298d75075231f2012c01b008a166400e86a50c6a004c00a80c300aa002c01280b1015e10c43028ca68093006c0228e210b3200743528635002600540618055004200ec00587f50f36014410f80490dc6329c222828d00ba10c4012405d892e04fc08040518d4a002c05981d509b1012602287f50fb21fb4618801b003a1a9431a802100260a3c62582b3068e09d41c08040808b00843748615082234dc25a85e7187e2eaa01fc3d31c5500ae005870302aa108c28e4021803a004c00d8015033e053c012401b802a004c00d803f029e325c24b82910041009600a801d0016004c02b80c3035a05fc0d3401b8dce004c27d828d0036125c010c5930dce004c010841109b500862c986e70c6619d441b8c31107a204c0098e8918960b0c69a401b802600540a78025055a0a34084801b00420a9c31981bf05e600ac41b8c3102e500ae2c986e7002a00740058013198e19b40ea8df2804b005437380130b2600ac01f814f008a325c0128497019a0a041c982be808b004c00a803f029e007400580c3086100fe373801309f500962c9801500260092015c593002a007400986b3004b331c41b8c311795005600a802b057a015c1d082b9004a16c4293801d0016004c01f8041008a0c541818c4b12ea25040718a50808b0874022858508161762022c3d519c22ccc52f8643166901062c186351aed00fe00a802b056a0af402b83a10a4e0074005803f0d3201041ea8ce105222a12020c6dd0b0a36ba01fc291152900ae00a80130056018c67084b4802b004c02b801d00160e0c29383a30056018c02a80150b4e009401f86e715fe17dc020403f802a004c0158063004a007400583830a4e01542d38ae51126225460984b5075a08bc2fb803f0226251a020c063045e0b9a01fc3d3001612a4318825311ee10dc01f8ad9051a102c6808d6c807f10dc56c882d081500ae293801d00160e0c4498895004a005400984230bea17e457f813b0dce0cfc19c834318262a0455289c70246058c081804107aa20b2012c0150a4e0e0c00e800b0026015c37482d10c56018c0ef83a315fe145c2cf40158a4e00740058015008a185402b802507460e8400985b10056018c10e8ce10b0a102c2ea402b803a002c2938015008a004c01f802a808b044c4ae403f828602ec089893280570054293801d001600ac08988c8805700740058527002a015c01283a3057a00ac1d08013043a099a015c11312bd009600a81430a4e0e0c00e800b00262be444a8893138e185401284230152027c052816311ee04842068db8804b050c4e38893112a2be406d8ae5087e23dc0348099013a025c01281cf0242058a00ac52707060074005801300ae301400a83a315f22254449861500562a046258aa5007e14ac57d8aff0e521b1427680450092036c572843f11ee01a402a8aaf024a0092024c42300fe150c342404595f216142e783d501b607cc567403f80ae00541d18383003a002c293802b15022be430a85b111262254009803f0d0219fc33c86070c122bfc2b980a10a6e10342c2403f8d2e149c00e800b00ae00541d1838315f21854009802b0b260d3a015c383003a002c2938057002a0e8c57c8615002616c40058893112a0a446258c13154a09ec52b8285050e)) (q (ReplayFast.packedGroup 6 0xa3c3c78c331a9101ae01f863100d504ee11384170bd5009e0138029037904e620b822700162fd440982d3179e179c18b83d3017611441fe848682630f5c691412f801610b43aa4129892a15e413d86310ca1049e121841f018e02ca092c579027e014c01c8495005200cc3b0878b0fc22f541dc800b021e05041c4827b1cce03ba091c5790b2215dc2d78e7b0ef9048615c816a823b1b3408dc57904f218c424a8029025a19447508080821f0f4c08484a906c1043613d86310af200a432788290ec61d843a380530582084a084c3d708b502fe1e98df8813b00a43324073851e0bd462b807c80db1f841dc403f8ad200fc3e0810c80bb1d0c141403f97ea31c400786d5007e0b2402e85af044633940f884b5000a081474e81ea80bb31c401f82c9001e1b542c18c07040a02fc036800b0d5e1ef437786f90de6186c3af845f0b622fd41b7805d061a0a0a02ec52d01e2015436480730802027427b403f807e2abc007806d0d5e1b542c183c7007e2fd41b7822b001e01b4357800b0daa160c084840f082218946ff805d0ebe0e6c15c828282132fd4007806d0d5e002c08483d3053104260078364807f01b400781090d5e002c5fa8039082e2f3c2c8803f07a1042600786d50b0630a460340bf80a634ea052c7710f1a344407f406d9026003c36a858300da042424c80bf0b222fd4638800f082e1044070800519ca38cc6ff407d8b22126c01d8c8b082e0382036c00f0daa160c603861b0b62081403e806d021101f61eb83d900f901b62c9849917ea31c41e483cf014a103c0028c4b00da087c0f7823c821b3a24084c00f00b5027606e809c80b71a8402d410586a202ba081c40f083e0f5c1ff40b98c5e02e207cc41f01cf031c5ed40e587f60ed41ea840681c7160c36a85b7076503861e8826d079d036e1e983dd1b41035e2c88b0281a7339c01c8bcf0b22105c74e808f0bca101c05d86130121033660888070c9a033401182eb15f903461e98bd11799033636586cd013102e634d83d70ed902de01c84130b263a62055c3bf014902461e983d7012102a624481d5090902962c98039079d02262d880888147096c126409f85820c6a04ec1570251026e5e9861b0ea902662d8861b0645025e5e9821d03d5024600584888117087c0f74089880e1752043cbcf17d2008a040c27f092a03ba03fcbd7127e387203ec61d0b62100c191407580161a5c26c406d8c1618342c685990dc60a4424c8e1a80d7346c60640578c6a015c5f74069844e019e20b887a80bb017c269405789221a92028cc050b3a0a8c11a81c28093126c033402b801a33aa012c28f1c31007609582ee80271254249818080230f4c26b400f8026101c00886e7003a00ac06380550ad200941028d410012003c1488173186205f43e9813f19960d1a012c051009215a401580550026031c00e80110dce009469b8bc30f6a304441187d317d6103c02e4025809215a401580550026031c00e80110dce101c30e841f00c62f041e9851f00161a7402b80770256009402e821f0166301424f838680bb0d1c1a582950f32134a012c61d0b62101c3e987d10f92213417c80250d9633a202bc06307a60154004802f0eb602cc24c8491027e087c261834b0fb2200a028c02b00aa00740088aaf18520142024c02b00aa0074008821d00922abc028c5b70ca5012600984070056031c10e807b02563504007835900aa004414881731cc61f0414e8d4b102632d2015c5690055011620380d502cd00ae0088291003a00443738061068e1f543df8e88803b004c1c180d500890046009801d00c2004405d80d5070605142b480490056007401c8013002203540a28383017601842cc85b10c3a37740288213154e014c04586e30e46181c2368aa480a3004c30e85b1003a00e4203805101e2087464f84770a7a15e403640518c3a16c42038c2914ea11dc2eb85750b061b2c03640498dd2105c0c9402b803a00e4009801101aa05141c180bb00c2015c1d183a1039200ac10e8407042633641818db30c3a175a015c01300ae014c12282c901161b8c37485990b6218743044011803a0184009840700ae004409f81450292059c02482c5005601441ce82b9057a0ad464b84a901e224d446a8a01141e13040438279140a075450440518056004c203801d00c200440a28167027e01241628045041900ae0098407003a0184008814502ce04fc02482c5008a015c12281c9037e0e74015834101e229e2015c01d00c2004409f81450092004c2038167058a014c028820503de1eac4268057048a07241ce824b008a00ac30280f11559014602b8013080e00740308011028a059c09f8049048a07241ce824b0c3a16c401c84770baa062c1bb85828093004c203816700c2015c02c8c2919b205b403c86130c3a00bc374824d109e07241ce818a8023004c008861d0b621664022801d080e00e402486e30c0e103c20d83af00f611dc26584ff05ca002c2a283d7034206544df4049802201140248ddd0695012600e80390026004430e84070fae1f44169884d0056103c04a895700ba2e22015c0130c3a16c42cc8045003a101c02b860b090612140d7800b004a160c6098a7507da0912012c00b0a3e14f434f873c8023011400e8013080e015c3748227004a01241138027001e004401c841700560ebc029807b0426) (ReplayFast.packedGroup 6 0x24032808503f20164018839b00c307740ef82b507d612a4023403180c63014115805f00ca053c1cc80b10192068c3aa862303c60eb42c38031002206c202cc4e309d2018c60287570eb2188c005816107d6053c06480b0807b009411e803d001e03d2012c69700120194012821300b2166401e800f0c36390407b810b071a0b7404d8bd302ba0e5c3ab405999b20024030800f00b2002c2548047054609340518d8480b3019402c81b501ae1fb4618806a80c318c42db82cb021e2f3c027c7ed1862357201ec697047600f407a869f0951009634b804f0c62166401c800900ca16dc0da8cd9042630a41008ddd00c208dc0078149051e00941398e41092e1f0420780470102211416982a51a7e359467e809300de0e64747404f80ca105401c85b70106000c0278c2b191e12d416085790c6216441ea84b70c8a32fa041c065082a00e42db8ce7096a020c0a4828f012a30640b5408380b2084c66c8009184e0d8c1b3835302ea00cc3e040658b6e019404182ca80ef160c36e842b00ee1762041c065080e33641098c2904020b541b383530106057c08d807b01c604f40d640e39852101c03282010106046c03d80e3096a04dc08e8d96823711bc23e80068107019410982d71852101c07184b50b6e05b42eb808301aa1b2c08d86da81c712d420380971852038c0f58c6d0af21b2c0098c4082ff184c6d4862480cb01942c2800f0c4a100c53a4065836a05fc3f08c5b0ec606141eb8065179e017c035406582fe1f843b1818507ae062401f85b700ca1faa0c2c17f0fc21d8c007862503122f4c0c2812e831314fc01f418582fe1f843b18bcb007d05fe0bf803f0af2003c3128bd5092a04bc3658bd3058631020bfc00f0c4a05f6148803f0c5e15e401484950f1e09ec1dd8c290ec60fec41d417b8b260a5424f8671107a20fc5fa877110860dba0bcc00b032105d613c81b882e732e401f417181be32b2010c039004105ae611803e82d3163c6f340898c3a0222048c3d5012103ce079803e811b023401f4167822608fa0b2ce81007d058e2078df6825f0024097415d9a16002a0abc3d306b50556248836a81eb16c407a4151801211120a6c3570bc5052e2488372828b30ac5f9410580b2302a059c0090b15029e0048bae813b0024653408580123192040c009014d01fe20c8710808f0024347401780121a4a008c28503a20a22004c011001e1c1c3828009081610040238017084a1164003401780220024023800f0e0a100438384250022003c3828007008e005c2d780090a62185420586e30b2210441f38b6b0bc2149c40d8c5d188e2eaa03bc46308e6001a023c4070011010e24482e509090026008800f0e0a005c2d7800919ce02143718c6d0b22105c335401799b20da41094009810a004400787050dc6015447285af0b220274063800902b638546028c6d081e02bc10f85eb103620646238c1103e207dc102800506b23504081800d028d002604e80c70022003c382859111ca16bc02a80850dc600ec25a801707a60f5c04880070016184c20785e11036311c3c483d1092e00a40a2804302a6011c09587ef035600241af80ae808f00a400580811979010e0968cf8802f00440078705013a12d401d80c70b2223942d786e3002e001c20783cd18b6311c3ff881b0bc2184c244851f0016126c00cc11517fd005e008800f0e0a027425a80c70b220154172814d0166350400b8019008e010c03b800b07ca2f0469685c10b8e1ab403f82d8819f054c016407f8d121a0c2b94077818e015400782e5029a01dc095807e813b004400787050b2223942d786e30c2a10442f0881b188e027401d8bab08b60f3204ec011001e1c1404285910dc6104447285af0c2a178440d8c471042354c40c8c11019e1e240ad82a118ba08fc04e84b4819f104430a8591001e23942d780550a42036c03e845d079a056c60280bb000a31b408240b380aa02cc1b88dbe810b05540a58011001e1c140a887070dc6164406786150bc2206c41087e51aa6055c05d80c3010a34aa0abc055043a0d646a083db029a0a742da8424819f05540a580550022003c3828151043a1b8c02280c706b201ec0658d41005204ac067800d029a0b9424486130bc2206c3c48e5f0232044c0a341558296015410e8011001e1c142078411018e35040a6c0090eb60dc4059414b8022003c38284170022003c3828ce702a21b8c0a58615008a053423541518b5a16bc165414d8022003c10e8bf30e0a339c01c86e3104220643c08c11012a34240a08213021e16bc43d414b8022003c10e8bf30e0a339c01c86e30bce2084427847508b5051e2548d26828b002c24a8cbc8043105c010413b8b4637e205fc013080e164409c858502a202fc03e4139807615e43d1800b064102fe3f68787130d01a61ed80be80231bdc01f863100221bcc034854f0b5e16040da806b0f8212d46798029092a0eec1a483db07f61894063809080d31bdc379803f00d215e425a4069807e18c42c88815189a15a460640118de61bdc371801100d204245e74069807e18c42c887ed188e30c440d8c0d02ea051c09d40118de61bd437b86e30022125c25481390f2e362a008c42d00161bcc37b86e3028a002c3e08011007e18c40ba8c0d00d2051e2d68d628273105c113881307c204e20a2c4d717ea0f4c5e74143807e)))) (q (q (ReplayFast.packedGroup 6 0x1435781f7043e063c26a401d80a216bc2c88021018e101c0318067043a0d6472285790039019e03180130042301402a800102b6031c057821f0c6600ac02885af0b2231b46ae87c118e2204c62185eb0dca01a2031c0210002031c70a841d080e01fc319802b00a216bc001800b0b2214b4054817f10361efc6ae821d00da0a740658d9e809f15e4177402b804200044fc40038002000c1ec841100a216bc0158063093205c4406804f0fda316c5fa8575043a0e2c5e98c310f0e1ffc41e8bc500f604ac09a81190a46019426382751c69018e015800300a20f642c8808300b612d4318802900cd013e00183d9000218cc02781708057000c02885af08220f642c88021180a00040ad86150fe6002415084b507ce00a4248806f00c60874015821f0142179440d87e5188e03941e48d41092e0034693402b8a420de4015838880df09dc30a80510b5e10441ec80550b220f9c03c80c3015e087c2f2881b0fca01bc5ea40798a4200ae08c811f1299000e0108055180a00040ad80c7015e08e42d780030002301402a815b018e02bc11c821f1c2a025c13b8c6d00560a3413587c1010a12d2001c0010042301402a815b018e02bc11c85af1c2a107420c840700060a84015821d00da31bc065807909ee00342558d26805712d4248840704ee31b40008c0500aa056c06380af0472087c70a8029010a1e2c077812b0056041a042cc7117ea07dc0028102800700040108c0500aa056c06380af043e385420780028107124c02d407b89321644000802102b6303c6c68c17051a1b8c1ba406d800203740ac40698002056c13b8d5d0f861e34077812b025a030c1c881a480b32f4c37882cf0b6618da010c00100d60f4c010841500a216bc11280530b222f3c04387ed0fea311c1028c110efe206c57e83f90bca0b0416380bd0c2a04d41c8805880cf15e4036402180d60f4c01083df005202040298050804301ac1e9800100a2101c67385af00a6164401c8417179e021c033802100d21fb43fa8c47040a1b8c09f82a118221dfc40d8afd011e179416082c70176184c1ba847900f5020601c82e880db202c03640698c6601a2035c03900a236842d7805300521dcc40487f510461dec069406980a2339c00180971aba0b1c6e387c080b32f4c18d400380a216bc2c786330dca17ac40d8811093205a2000c051007e01a424980030002003c164874718821f043658cf317aa102c04c4003800201a42c8800300a216bc0354003807e124c1eb80510b2201646ef880b000601b2000c069007e15342a780010af201ae164803f0e8e1f046388d1d189a21045fa8493001e01ac04080f51b92087c207841f03ee0f6400283cc810300fc16487470f861e343e08bf518e209ec00782231886020402a802f081603bc3f7809680df1efc354406b807e0a4436c406980a20b24005803f001e1d1c3e08c7117ea01bc00484a9085a01a403580470546020407a861b1b0e0042040cce50b2210446d0800507a60f32008c009007e09ec164800f01ea186c6e4809b01420044078808111c501be01f805105921d1c3e08bf500de00e4029803301a23682037c03f00a20b243a387c119e6002c007806f045203e2040ca5108a6294a037c813001e2fac207841101cd01ae01f800f085a011c146813a80d300fc007842d008e0a343c787c119e601a4416406581d2018601484b480bf16c430d82ae80a3017c02888e480bf000401f40598c6200fa028c05f103601440328001007e080420a8cd9043e164402c85e480bf000401f820100ca311c0ab8bce80b3155c2a98065000200fc10084150b6e0b2c01c8157009e0f32028c001007e0804614858300ca16dc30986151779000610982c10002019402888e500961d1a028c00f19b2087c00085b71b9a1f0440980510c361bac2ed4051800216dc6e687c119e605f42c2840b14e9012e3e08bf50a6500060008065007b18c413d80279c9a12d2012c59100fa322c2168497008d000603285b7004a0004013882f0fd60a3c6db863104e61f043e18cf310261dc40b283db179100c605287c2804f0004012869700ca009c00781630062164431882791b6e061c25b87c107a60f645fa8e0f191500c611e80f4804f00944724001804a2394012805f0002003c5e98065036a01ac3e08cf307b616142058e6c80033364032803d08221644012805f0d2e06d401880a1015a014401383d305ca012c03587c117ea1d741e48001092e05cc24982d8804f09e46db806500be06d403580590f821f0c1bf8cf30f1a0f6c2c2804b004e03bc0d68493001501460128db700be0df4028805984f201940da806b0f821d8c67987c707b61614025802705ee19040b94051806209e40128db700ca00f4208859100be1a5c0da83d305ca01ac3e0876317ea1f1c3ae83c90002125c023828d00960bdc3208cc8809704ac082403184f200946db800f00ca00f4208800900621b3c025874d0022293c532893d05ba12fc25484b88097012c0a78cfd06fe2a7a025c279002229a452a8331135900c6012806304f236dc0078065007a1044602805f0d2e002402c80310eae1d64311800b07d6074c0ee804b050e02c467e8a4e80630094031827919b236dc0078065007a1044028822b0d2e0024030839b006207e44258a4e80b300940318cd9001e0144115805f0d2e) (q (ReplayFast.packedGroup 6 0x4c00780290af2125401680218b221044010402d8002031c31280be804b00fc009401d8002001420b800f1876311c5e7802507a60a340134013800a00740098031048637b45f08c6d04ee00b43e08bf5096a00142078c7905ca0f541184031803a004c000805100a600ec6368277005a1f0401984b4805b00143a3818304d5007e028805300d60f4c040401d800231b402885af002600ec2c8801d0c621d1c3e08bf50ab215e46d0818107a61d7200ec0050002004c00d859104ee00ec02886350b0612d43528029003a007c24b80e10fda1fd43f18c310f0e1e6c3548ea517c60edc061802d07f606ec32f401f800a000400e8013096a00a4352801b00aa09dc63680510b5e00ec02384d5051a075413587c10f8631c45fa878d0eba3a9420380c702a602d43ad821f1b4d00760008005002612d401486a50b0618d400d859104ee31b402885af00760f4c1ea8007080e031c20780910c2618a426a849707a21fb43fa8c4718621e1c404879b103609ac7528be30bca0a34067804d03d202740dd816f043606c46088ccc80370004636803b00a2014c57e87b308ea12d200ac1310001004e009800104f231b431882710f861e3440284b480270014009801d1c42007c00a82431bda042409380f50036075403c401d800a0c3a00ac00100a200dc0298015081600a42488a82802b00040a584b500522a0a009c00100a20454009802f081600543f6807c802b09dc636805118221e1c57e806500aa1fba009c00104ee00a440284910f0a1e2c3b18cf30d52381a004c009000b000401883d300260014005801d001e00fc317836f02f61f6c3f686970dc61bac3f187c9013616c430d80f90692015418c801504fe102c2c287ef103d00c60008005003a00c4317807502f500c6000801d00260dbc5fa883d000a05e2010c071000100760008013000a002c01d849f06de1fd43cd8021003a03fc089802b826a3432010c0010026366c1b7401b80aa320a009c00100420f4c00d8e130025009e0008149006e222a010c00100360a54002803f1cfa00040a4803701f6040200dc001006e0144029801b00420f4c25a802919520d22010c01b002636840148579092a02da00dc00100a2014c01b84b508ea00cc3e18797052618cc6ae827318d2087436e81350712027a009c001000a0084013802b093e164c00080130302101c00d861d005204e43cb8cb301a900ae000800507a6127c05583de804f00042c780210c5e00dc00280510b5e014c0c0857908ea1da2010c001000a05dc014803700160144203805310121fb43c9849f0b26037c1e88cb307a6103c06a8480801b08746d0840b06b2352c06085a707d500160008005022a0b6a002c02100021274002800d0c9200dc08a80270dba0a4c07f879318620172013c001006e000424e8115052618cc61e8d5c80430004249849d022a0a4c13d80310f1d0016000800d006e127408a805100a60014000803717ea00cc5e6401d8526000200dc001006e01446d08053006500360008037093a04540288da100a600cc002c797189d000e4518bd88003003400180050b320004150801b0952011c0a886970079006e00680050002000c06d801b0486015425a80f50f760f9c03c80c28037003406d8005000616c401c801b0c6a0ddc25a401b80a2014c0068003000a166400082a101661d9424b801b0c9200a46d0401b8072183c716400d800600142cc800105420034254804702a21a5c08782b1030100362038005000616c430e800d043a011414e84770232043c690400d800a000c2d880010c3a33b401c8def081e09dc636800d021e36441bb87b108ed00362038005000600046f7861d0b6218d40ea8ce90eca36840aa865507ae2972002c63300060004002800b001a006c02a87bb01860a5c00e827b0d32009a00ec003000201543d387bb0186149c0d484230842103c2d8858302ae075406c801d043a01b42158d790c7217c42b9401d84ee0e1452f8121159d006e006805100a600e429987ed00c22022006c005001618cc02880030c3a101c0c08043018e014c01c801b002615e423a800c8037000c01c805100a6101c30e8177193e11d43e189b6800b000c000800501b6006c02a84990f4e1eec20780c31aa20464291829718b61a74717401b800a036c00d869b056212d200dc00501b618cc00185b10b06006c4db821d053a34fc1fd840b0d3a148424880290932133200dc04b000b000c0008005083e3852002c4070006187431985b100a2006c13d84930d3600146d0847701a2087406687ec803701440298407000618743198583193e02244db8c6d040a1f046798c7117ea07d42a78bd5179a3682006c27b0c6600043e188310e8e349432882c70d2e1a6436582fa800b09ec05c400380060004010815b096a00141508c5d0952051c0b38047001a1a9463c827b003608747134005896a014400e800507b606343f040058006002c01080010a5a001410e806d0dba00ac1c586af00b21d6437e82cd053a35e401a402b800a1b7410e8003003a055c319802b0b221b940f6881b10421efc62388111aa60ec4031828d04de19b413a86970505018e30a8021180a00040ad81111b0600342938d2b1a861152002c003096a00740ab86330056008402a80510b5e3014000815b18da35743e08c7117ea204c74e83b103da) (ReplayFast.packedGroup 4 0x3c216801d004500b60008025000e0f54046401d803a1df2012c0050002007c0098007001e10b413d8631051e09bc2d18024803f00fc003c4b5000200dc014801f000e07ec01687e107b5001e00080050022007c24a8579005200dc6bd82cb0b22105c2b2856d0b7e32fc1e98007085e367434b810c805b00440028001003e00a40098037024a07ec0918829025214f4310401f80020044002802900261a9400f8157082600b40408c211ca201040c185550f82396200fc0110b06087400f8088805b00440a240238002052401b841512ae0142009c0130037005425a40138022004c2d8801b08160a7200dc00500020044004849b0dba160c31a8115028605140288037006611d401484910f161e5c3d980ed1ac203fc07e811704ea04ac1468269027e0c7c1bc82050115004e00880010dba014408a8143044a004c20b801b0816368410e829d0bae07542b28937000a096c0e08249053e029a00dc01100021b740098115006e100c04b802f1b420114292814b07a6050402440138002004408a8143028a014401b803308ea00a4248878b0f6603ac07680231a1204ac18e401180020024002801b0b32004c0078051007e390420781870c621f046978bf5083e009c005842d0021009e6718000804b1f0c3b88026803712d400d802504fe))) (q (q (ReplayFast.packedGroup 3 0x5600380110055004e0038011000a00342c880510b5e31bc03f80c7043a060400980cb025604cc252804f0d4a005c03b400d800a00040088007022a007c00a8599048637b41ec805f081e148424d802718b61ffc26280190926003200ac4b50002001408a801f0046009400a805a804b00440038523043a042430a811f12ba25342d382d103b203141f8840b06b1008e00380111c21007e000800700220424063821d012e0114203801306b214940958bd709361dd44018018803b0014003841f1bd9004e0088dfc800f00040088013005a001c0a680250826007c0a486311a5e03cc1aa8e1e802700140128013000e) (ReplayFast.packedGroup 2 0x4e00080730005003e0068579092a00a401080070022025a006c03f0005001e0078003896a00040038005002637b400e800d00161664121805f002a149c0d481130b620f541728d210005004e25a8001000a0044006800b002a044c009803b00520f5474e8d210fda18d42c186dd0d4a196c3c380571c49)) (q (ReplayFast.packedGroup 1 0x6c0064001802a004c000800f07bd000600080110006001400380130b2200ec00a83d308221d740288bd3188e088c2d7812f103633fa00ac00f1b41) (ReplayFast.packedGroup 0 0x180110016002400380010135000e0018005000e10b2005c00b0007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529675 : (runProg 6 (evenMask 217) (s529675,get4 s529675 0) p529675).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5873 := (m.poolC false [5] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [6] [] 0 0 (by decide))
  have Z5876 := (m.poolC false [10] [] 0 0 (by decide))
  have Z5877 := (m.poolC false [15] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [20] [] 0 0 (by decide))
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
  intro h6 h10 h25 h35 h54 h76 h106
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u25 (R u10 (R u1 Z414 1) 10) 25)
  have u74 := (R u10 Z459 10)
  have u20 := Z989
  have u84 := Z990
  have u89 := (R u25 Z1235 25)
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u70 := (R Z5873 u6 6)
  have u118 := (R Z5886 u54 54)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s529675 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3726,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1074,Z5419,Z1074,Z1074⟩,(R u118 (R u70 Z1960 70) 118),Z2831⟩,⟨⟨Z300,(R Z4396 u106 106),Z300,Z300⟩,⟨Z1327,Z5603,Z1327,Z1327⟩,Z2078,Z3034⟩,⟨⟨(R Z538 u9 9),Z4860,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1529,Z5747,Z1529,Z1529⟩,(R u109 Z2363 109),Z3250⟩,⟨⟨Z794,Z5147,Z794,Z794⟩,⟨Z1610,(R Z5839 u106 106),Z1610,Z1610⟩,(R u113 Z2551 113),Z3388⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1143,Z5465,Z1143,Z1143⟩,Z2019,Z2874⟩,⟨⟨Z336,(R Z4562 u106 106),Z336,Z336⟩,⟨Z1386,(R Z5656 u106 106),Z1386,Z1386⟩,Z2218,Z3079⟩,⟨⟨(R u109 Z657 109),Z4894,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1553,Z5767,Z1553,Z1553⟩,Z2452,Z3271⟩,⟨⟨Z819,Z5217,Z819,Z819⟩,⟨Z1656,Z5867,Z1656,Z1656⟩,(R u84 Z2669 84),Z3469⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3857,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1174,Z5502,Z1174,Z1174⟩,Z2041,Z2958⟩,⟨⟨(R u70 Z380 70),Z4706,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1447,Z5699,Z1447,Z1447⟩,Z2262,(R u109 Z3143 109)⟩,⟨⟨Z729,(R Z4997 u76 76),Z729,Z729⟩,⟨Z1572,Z5791,Z1572,Z1572⟩,Z2482,Z3293⟩,⟨⟨(R u84 Z969 84),Z5259,(R u84 Z969 84),(R u84 Z969 84)⟩,(R Z1759 u106 106),(R u118 Z2764 118),Z3559⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4216,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1225 84),Z5556,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2058,(R Z2997 u106 106)⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4812,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R Z1498 u89 89),(R Z5725 u106 106),(R Z1498 u89 89),(R Z1498 u89 89)⟩,(R u109 Z2315 109),Z3207⟩,⟨⟨Z772,(R Z5053 u76 76),Z772,Z772⟩,⟨Z1589,(R Z5822 u106 106),Z1589,Z1589⟩,(R u113 Z2509 113),Z3317⟩,⟨⟨(R u84 Z1021 84),Z5287,(R u84 Z1021 84),(R u84 Z1021 84)⟩,Z1858,Z2808,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1101 u6 6) u54 54),Z5446,(R (R Z1101 u6 6) u54 54),(R (R Z1101 u6 6) u54 54)⟩,(R u118 Z1967 118),Z2835⟩,⟨⟨Z320,Z4514,Z320,Z320⟩,⟨(R (R Z1339 u74 74) u89 89),Z5627,(R (R Z1339 u74 74) u89 89),(R (R Z1339 u74 74) u89 89)⟩,Z2082,Z3042⟩,⟨⟨(R Z560 u76 76),Z4872,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1533,Z5751,Z1533,Z1533⟩,(R u109 Z2409 109),Z3258⟩,⟨⟨Z799,Z5153,Z799,Z799⟩,⟨Z1635,(R Z5849 u106 106),Z1635,Z1635⟩,(R u113 Z2556 113),Z3415⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3842,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1157,Z5476,Z1157,Z1157⟩,(R Z2026 u99 99),(R u118 Z2882 118)⟩,⟨⟨Z344,Z4628,Z344,Z344⟩,⟨(R Z1390 u89 89),Z5660,(R Z1390 u89 89),(R Z1390 u89 89)⟩,Z2225,Z3084⟩,⟨⟨Z665,Z4898,Z665,Z665⟩,⟨Z1559,(R Z5773 u106 106),Z1559,Z1559⟩,Z2458,Z3275⟩,⟨⟨(R Z826 u76 76),Z5221,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5876,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u84 Z2674 84),Z3510⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3880,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1178,Z5506,Z1178,Z1178⟩,Z2045,Z2965⟩,⟨⟨Z384,(R Z4746 u76 76),Z384,Z384⟩,⟨(R u25 Z1458 25),Z5708,(R u25 Z1458 25),(R u25 Z1458 25)⟩,Z2273,Z3153⟩,⟨⟨Z741,(R Z5011 u76 76),Z741,Z741⟩,⟨Z1576,(R Z5798 u106 106),Z1576,Z1576⟩,Z2486,Z3303⟩,⟨⟨(R u84 Z1009 84),Z5264,(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u35 (R Z1786 u33 33) 35),(R u118 Z2774 118),Z3599⟩⟩,⟨⟨⟨(R u70 Z286 70),Z4322,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R u25 Z1236 25),Z5565,(R u25 Z1236 25),(R u25 Z1236 25)⟩,Z2063,Z3009⟩,⟨⟨(R u10 (R Z480 u9 9) 10),Z4839,(R u10 (R Z480 u9 9) 10),(R u10 (R Z480 u9 9) 10)⟩,⟨Z1506,Z5729,Z1506,Z1506⟩,(R u109 Z2320 109),Z3220⟩,⟨⟨Z776,Z5101,Z776,Z776⟩,⟨Z1594,Z5827,Z1594,Z1594⟩,(R u113 Z2513 113),Z3321⟩,⟨⟨Z1026,Z5303,Z1026,Z1026⟩,(R Z1866 u99 99),Z2812,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3771,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u118 Z1111 118),Z5452,(R u118 Z1111 118),(R u118 Z1111 118)⟩,(R u35 Z1983 35),Z2839⟩,⟨⟨Z324,Z4524,Z324,Z324⟩,⟨(R u25 Z1354 25),Z5640,(R u25 Z1354 25),(R u25 Z1354 25)⟩,(R u10 Z2151 10),Z3049⟩,⟨⟨Z564,Z4878,Z564,Z564⟩,⟨Z1539,Z5758,Z1539,Z1539⟩,(R u109 Z2419 109),Z3262⟩,⟨⟨Z803,Z5178,Z803,Z803⟩,⟨Z1642,Z5855,Z1642,Z1642⟩,(R u49 (R u35 Z2587 35) 49),Z3422⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3848,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1164,Z5484,Z1164,Z1164⟩,Z2030,(R u49 (R u25 Z2902 25) 49)⟩,⟨⟨Z348,Z4638,Z348,Z348⟩,⟨(R u20 Z1399 20),Z5667,(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R Z2237 u99 99),Z3092⟩,⟨⟨(R u70 Z699 70),(R Z4927 u76 76),(R u70 Z699 70),(R u70 Z699 70)⟩,⟨Z1563,Z5779,Z1563,Z1563⟩,Z2472,Z3280⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5242,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1729,Z5881,Z1729,Z1729⟩,(R u118 (R u113 Z2708 113) 118),Z3522⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4030,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u20 Z1193 20),Z5527,(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2049,Z2971⟩,⟨⟨(R u70 Z390 70),Z4776,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1481,Z5713,Z1481,Z1481⟩,(R (R Z2290 u76 76) u106 106),(R u118 Z3189 118)⟩,⟨⟨Z756,(R Z5030 u76 76),Z756,Z756⟩,⟨Z1580,Z5808,Z1580,Z1580⟩,(R u49 Z2492 49),Z3308⟩,⟨⟨(R u84 Z1013 84),Z5268,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u35 (R Z1791 u33 33) 35),(R u118 Z2781 118),Z3606⟩⟩,⟨⟨⟨(R u70 Z292 70),Z4332,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨(R u25 (R (R Z1260 u9 9) u17 17) 25),Z5576,(R u25 (R (R Z1260 u9 9) u17 17) 25),(R u25 (R (R Z1260 u9 9) u17 17) 25)⟩,Z2067,Z3023⟩,⟨⟨Z512,Z4850,Z512,Z512⟩,⟨Z1516,(R Z5735 u106 106),Z1516,Z1516⟩,(R u109 Z2325 109),Z3241⟩,⟨⟨Z780,Z5127,Z780,Z780⟩,⟨Z1599,Z5831,Z1599,Z1599⟩,(R u113 Z2519 113),Z3326⟩,⟨⟨(R Z1045 u17 17),Z5307,(R Z1045 u17 17),(R Z1045 u17 17)⟩,Z1870,Z2819,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3820,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u118 Z1120 118),Z5460,(R u118 Z1120 118),(R u118 Z1120 118)⟩,Z2007,(R u118 Z2867 118)⟩,⟨⟨Z331,Z4544,Z331,Z331⟩,⟨Z1374,Z5646,Z1374,Z1374⟩,(R u35 Z2197 35),Z3053⟩,⟨⟨(R u10 Z578 10),Z4882,(R u10 Z578 10),(R u10 Z578 10)⟩,⟨Z1549,Z5763,Z1549,Z1549⟩,(R u109 Z2423 109),Z3266⟩,⟨⟨Z812,Z5198,Z812,Z812⟩,⟨Z1651,Z5863,Z1651,Z1651⟩,(R u113 Z2612 113),Z3428⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3853,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨Z1169,(R Z5493 u106 106),Z1169,Z1169⟩,Z2035,(R u113 Z2927 113)⟩,⟨⟨Z352,Z4676,Z352,Z352⟩,⟨(R u84 Z1431 84),Z5682,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2245,Z3104⟩,⟨⟨Z713,(R Z4964 u76 76),Z713,Z713⟩,⟨Z1568,Z5783,Z1568,Z1568⟩,Z2478,Z3284⟩,⟨⟨(R u84 Z920 84),Z5253,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1736 u33 33),Z5887,(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 Z2718 113),Z3533⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4090 u76 76),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u84 Z1214 84),Z5539,(R u84 Z1214 84),(R u84 Z1214 84)⟩,Z2053,(R Z2993 u106 106)⟩,⟨⟨Z399,Z4808,Z399,Z399⟩,⟨(R Z1494 u89 89),Z5720,(R Z1494 u89 89),(R Z1494 u89 89)⟩,(R (R Z2294 u76 76) u106 106),(R u118 Z3199 118)⟩,⟨⟨Z764,(R Z5042 u76 76),Z764,Z764⟩,⟨Z1585,(R Z5817 u106 106),Z1585,Z1585⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3313⟩,⟨⟨(R u84 Z1017 84),Z5273,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u35 Z1823 35),(R u118 Z2785 118),Z3612⟩⟩,⟨⟨⟨(R u70 Z296 70),Z4352,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u25 Z1295 25),Z5587,(R u25 Z1295 25),(R u25 Z1295 25)⟩,Z2073,Z3029⟩,⟨⟨Z531,Z4855,Z531,Z531⟩,⟨Z1524,Z5743,Z1524,Z1524⟩,(R u45 Z2339 45),Z3245⟩,⟨⟨Z786,Z5138,Z786,Z786⟩,⟨Z1604,Z5835,Z1604,Z1604⟩,(R u49 Z2530 49),Z3382⟩,⟨⟨Z1051,Z5374,Z1051,Z1051⟩,Z1920,Z2823,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3732,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1075,Z5443,Z1075,Z1075⟩,(R u70 Z1963 70),Z2832⟩,⟨⟨Z302,Z4450,Z302,Z302⟩,⟨(R (R Z1335 u74 74) u89 89),Z5609,(R (R Z1335 u74 74) u89 89),(R (R Z1335 u74 74) u89 89)⟩,Z2079,Z3037⟩,⟨⟨Z550,Z4867,Z550,Z550⟩,⟨Z1530,Z5748,Z1530,Z1530⟩,(R u109 Z2365 109),Z3254⟩,⟨⟨Z795,Z5149,Z795,Z795⟩,⟨Z1616,(R Z5843 u106 106),Z1616,Z1616⟩,(R u118 (R u113 Z2553 113) 118),Z3390⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1144,Z5468,Z1144,Z1144⟩,Z2023,(R u118 Z2877 118)⟩,⟨⟨Z340,Z4570,Z340,Z340⟩,⟨Z1387,Z5657,Z1387,Z1387⟩,Z2219,Z3080⟩,⟨⟨(R u109 Z660 109),Z4895,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1554,(R Z5768 u106 106),Z1554,Z1554⟩,Z2453,Z3272⟩,⟨⟨Z823,Z5218,Z823,Z823⟩,⟨Z1657,Z5868,Z1657,Z1657⟩,(R u84 Z2670 84),Z3470⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1175,Z5503,Z1175,Z1175⟩,Z2042,Z2959⟩,⟨⟨(R u70 Z381 70),(R Z4741 u76 76),(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R u25 Z1448 25),Z5701,(R u25 Z1448 25),(R u25 Z1448 25)⟩,Z2263,(R u109 Z3145 109)⟩,⟨⟨Z730,(R Z5004 u76 76),Z730,Z730⟩,⟨Z1573,Z5792,Z1573,Z1573⟩,Z2483,Z3297⟩,⟨⟨Z988,Z5260,Z988,Z988⟩,Z1761,(R u118 Z2771 118),Z3560⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4222,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u84 Z1226 84),Z5560,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2059,(R Z2998 u106 106)⟩,⟨⟨(R u10 Z471 10),Z4814,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1499 u89 89),Z5726,(R Z1499 u89 89),(R Z1499 u89 89)⟩,(R u109 Z2316 109),Z3211⟩,⟨⟨Z773,Z5062,Z773,Z773⟩,⟨Z1590,Z5823,Z1590,Z1590⟩,(R u113 Z2510 113),Z3318⟩,⟨⟨(R u84 Z1022 84),Z5288,(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z1859,Z2809,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u70 Z1105 70),Z5449,(R u70 Z1105 70),(R u70 Z1105 70)⟩,(R u118 (R u70 Z1969 70) 118),Z2836⟩,⟨⟨Z321,Z4516,Z321,Z321⟩,⟨(R Z1340 u74 74),Z5628,(R Z1340 u74 74),(R Z1340 u74 74)⟩,(R u109 Z2121 109),Z3046⟩,⟨⟨(R Z561 u76 76),Z4873,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1536,Z5752,Z1536,Z1536⟩,(R u109 Z2410 109),Z3259⟩,⟨⟨Z800,Z5166,Z800,Z800⟩,⟨Z1636,(R Z5851 u106 106),Z1636,Z1636⟩,(R u113 Z2558 113),Z3417⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3843,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1158,Z5480,Z1158,Z1158⟩,Z2027,Z2891⟩,⟨⟨Z345,Z4630,Z345,Z345⟩,⟨(R Z1391 u89 89),Z5661,(R Z1391 u89 89),(R Z1391 u89 89)⟩,Z2231,Z3086⟩,⟨⟨Z671,Z4899,Z671,Z671⟩,⟨Z1560,Z5774,Z1560,Z1560⟩,Z2466,Z3276⟩,⟨⟨Z827,Z5225,Z827,Z827⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5877,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2675,Z3517⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3881,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1179,Z5507,Z1179,Z1179⟩,Z2046,Z2968⟩,⟨⟨Z387,Z4758,Z387,Z387⟩,⟨Z1475,Z5709,Z1475,Z1475⟩,Z2274,Z3158⟩,⟨⟨Z751,(R Z5013 u76 76),Z751,Z751⟩,⟨Z1577,(R Z5799 u106 106),Z1577,Z1577⟩,Z2487,Z3304⟩,⟨⟨(R u84 Z1010 84),Z5265,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u35 (R Z1787 u33 33) 35),(R u118 Z2775 118),Z3601⟩⟩,⟨⟨⟨(R u70 Z287 70),Z4324,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u25 (R (R Z1256 u9 9) u17 17) 25),(R Z5567 u106 106),(R u25 (R (R Z1256 u9 9) u17 17) 25),(R u25 (R (R Z1256 u9 9) u17 17) 25)⟩,Z2064,Z3020⟩,⟨⟨(R u10 (R Z481 u9 9) 10),Z4841,(R u10 (R Z481 u9 9) 10),(R u10 (R Z481 u9 9) 10)⟩,⟨Z1509,Z5730,Z1509,Z1509⟩,(R u109 Z2321 109),Z3229⟩,⟨⟨Z777,Z5104,Z777,Z777⟩,⟨Z1595,Z5828,Z1595,Z1595⟩,(R u113 Z2514 113),Z3323⟩,⟨⟨Z1031,Z5304,Z1031,Z1031⟩,(R Z1867 u99 99),Z2813,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u118 (R u70 Z1112 70) 118),Z5453,(R u118 (R u70 Z1112 70) 118),(R u118 (R u70 Z1112 70) 118)⟩,(R u35 Z1984 35),Z2840⟩,⟨⟨Z325,Z4534,Z325,Z325⟩,⟨(R u25 Z1357 25),Z5643,(R u25 Z1357 25),(R u25 Z1357 25)⟩,(R u10 Z2152 10),Z3050⟩,⟨⟨(R u10 Z566 10),Z4879,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1541,Z5759,Z1541,Z1541⟩,(R u109 Z2420 109),Z3263⟩,⟨⟨Z806,Z5183,Z806,Z806⟩,⟨Z1644,Z5856,Z1644,Z1644⟩,(R u49 (R u35 Z2589 35) 49),Z3424⟩⟩,⟨⟨⟨Z88,Z3849,Z88,Z88⟩,⟨Z1165,Z5485,Z1165,Z1165⟩,Z2032,(R u49 (R u25 Z2908 25) 49)⟩,⟨⟨Z349,Z4640,Z349,Z349⟩,⟨(R u84 Z1422 84),Z5668,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R Z2241 u99 99),Z3094⟩,⟨⟨(R u70 Z705 70),(R Z4932 u76 76),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1565,Z5780,Z1565,Z1565⟩,Z2473,Z3281⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5243,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1733 u33 33),Z5882,(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R u118 (R u113 Z2712 113) 118),Z3524⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4032,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u20 Z1200 20),Z5528,(R u20 Z1200 20),(R u20 Z1200 20)⟩,Z2050,Z2972⟩,⟨⟨(R u70 Z393 70),Z4794,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨Z1482,Z5714,Z1482,Z1482⟩,(R (R Z2291 u76 76) u106 106),(R u118 Z3193 118)⟩,⟨⟨Z758,(R Z5031 u76 76),Z758,Z758⟩,⟨Z1581,Z5813,Z1581,Z1581⟩,(R u49 Z2495 49),Z3310⟩,⟨⟨(R u84 Z1014 84),Z5269,(R u84 Z1014 84),(R u84 Z1014 84)⟩,Z1818,(R u118 Z2782 118),Z3608⟩⟩,⟨⟨⟨(R u70 Z293 70),Z4338,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u25 (R (R Z1261 u9 9) u17 17) 25),Z5577,(R u25 (R (R Z1261 u9 9) u17 17) 25),(R u25 (R (R Z1261 u9 9) u17 17) 25)⟩,Z2068,Z3024⟩,⟨⟨Z518,Z4851,Z518,Z518⟩,⟨Z1521,(R Z5737 u106 106),Z1521,Z1521⟩,(R u109 Z2326 109),Z3242⟩,⟨⟨Z782,Z5128,Z782,Z782⟩,⟨Z1600,Z5832,Z1600,Z1600⟩,(R u113 Z2521 113),Z3327⟩,⟨⟨(R Z1046 u17 17),Z5308,(R Z1046 u17 17),(R Z1046 u17 17)⟩,(R u109 Z1899 109),Z2820,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3821,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u118 (R u70 Z1121 70) 118),Z5461,(R u118 (R u70 Z1121 70) 118),(R u118 (R u70 Z1121 70) 118)⟩,Z2011,(R u118 Z2868 118)⟩,⟨⟨Z332,Z4552,Z332,Z332⟩,⟨Z1377,Z5653,Z1377,Z1377⟩,(R u35 Z2198 35),Z3055⟩,⟨⟨(R u109 Z648 109),(R Z4883 u106 106),(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1550,Z5764,Z1550,Z1550⟩,(R u109 Z2424 109),Z3267⟩,⟨⟨Z813,Z5210,Z813,Z813⟩,⟨Z1653,Z5864,Z1653,Z1653⟩,(R u113 Z2614 113),Z3430⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3854,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z1170,Z5499,Z1170,Z1170⟩,Z2038,(R u113 Z2930 113)⟩,⟨⟨Z353,Z4694,Z353,Z353⟩,⟨(R u84 Z1435 84),Z5683,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2246,(R u109 Z3134 109)⟩,⟨⟨(R u70 Z717 70),(R Z4965 u76 76),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1569,Z5785,Z1569,Z1569⟩,Z2479,Z3285⟩,⟨⟨(R u84 Z923 84),Z5254,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1737 u33 33),Z5888,(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u113 Z2719 113),Z3553⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4092 u76 76),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u84 Z1215 84),Z5543,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2054,Z2994⟩,⟨⟨Z404,Z4809,Z404,Z404⟩,⟨(R Z1495 u89 89),Z5722,(R Z1495 u89 89),(R Z1495 u89 89)⟩,(R u45 Z2300 45),(R u118 Z3201 118)⟩,⟨⟨Z767,(R Z5043 u76 76),Z767,Z767⟩,⟨Z1586,(R Z5818 u106 106),Z1586,Z1586⟩,(R u113 Z2506 113),Z3314⟩,⟨⟨(R u84 Z1018 84),Z5276,(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u35 Z1825 35),(R u118 Z2786 118),Z3613⟩⟩,⟨⟨⟨(R u70 Z297 70),Z4366,(R u70 Z297 70),(R u70 Z297 70)⟩,⟨(R u25 (R u10 Z1298 10) 25),Z5588,(R u25 (R u10 Z1298 10) 25),(R u25 (R u10 Z1298 10) 25)⟩,Z2074,Z3030⟩,⟨⟨(R Z533 u9 9),Z4857,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1525,Z5744,Z1525,Z1525⟩,(R u109 Z2357 109),Z3246⟩,⟨⟨Z788,Z5140,Z788,Z788⟩,⟨Z1605,Z5836,Z1605,Z1605⟩,(R u49 Z2532 49),Z3384⟩,⟨⟨Z1070,Z5377,Z1070,Z1070⟩,Z1924,Z2827,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1076,Z5444,Z1076,Z1076⟩,(R u70 Z1965 70),Z2833⟩,⟨⟨Z308,Z4494,Z308,Z308⟩,⟨(R (R Z1337 u74 74) u89 89),Z5612,(R (R Z1337 u74 74) u89 89),(R (R Z1337 u74 74) u89 89)⟩,Z2080,Z3038⟩,⟨⟨Z557,Z4868,Z557,Z557⟩,⟨Z1531,Z5749,Z1531,Z1531⟩,(R Z2381 u106 106),Z3255⟩,⟨⟨Z796,Z5151,Z796,Z796⟩,⟨Z1622,(R Z5847 u106 106),Z1622,Z1622⟩,(R u118 (R u113 Z2554 113) 118),Z3412⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1145,Z5471,Z1145,Z1145⟩,(R Z2024 u99 99),(R u118 Z2880 118)⟩,⟨⟨Z341,Z4572,Z341,Z341⟩,⟨(R Z1388 u89 89),Z5658,(R Z1388 u89 89),(R Z1388 u89 89)⟩,Z2221,Z3081⟩,⟨⟨(R u109 Z663 109),Z4896,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1556,(R Z5771 u106 106),Z1556,Z1556⟩,Z2454,Z3273⟩,⟨⟨(R Z824 u76 76),Z5219,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1658,Z5870,Z1658,Z1658⟩,(R u84 Z2672 84),Z3471⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1176,Z5504,Z1176,Z1176⟩,Z2043,Z2962⟩,⟨⟨(R u70 Z382 70),(R Z4743 u76 76),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1449,Z5704,Z1449,Z1449⟩,Z2264,(R u109 Z3147 109)⟩,⟨⟨Z732,(R (R Z5005 u76 76) u106 106),Z732,Z732⟩,⟨Z1574,Z5793,Z1574,Z1574⟩,Z2484,Z3298⟩,⟨⟨(R u20 Z1006 20),(R Z5261 u106 106),(R u20 Z1006 20),(R u20 Z1006 20)⟩,(R Z1762 u106 106),(R u118 Z2772 118),Z3561⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4224,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1227 84),Z5561,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2061,Z2999⟩,⟨⟨(R u10 Z472 10),Z4825,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1500,Z5727,Z1500,Z1500⟩,(R u109 Z2317 109),Z3216⟩,⟨⟨Z774,Z5063,Z774,Z774⟩,⟨Z1591,Z5824,Z1591,Z1591⟩,(R u113 Z2511 113),Z3319⟩,⟨⟨Z1023,Z5290,Z1023,Z1023⟩,Z1861,Z2810,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3767,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1108 70),Z5450,(R u70 Z1108 70),(R u70 Z1108 70)⟩,(R u118 (R u70 Z1970 70) 118),Z2837⟩,⟨⟨Z322,Z4518,Z322,Z322⟩,⟨Z1341,Z5631,Z1341,Z1341⟩,(R Z2133 u106 106),Z3047⟩,⟨⟨(R Z562 u76 76),(R Z4876 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1537,Z5756,Z1537,Z1537⟩,(R u109 Z2411 109),Z3260⟩,⟨⟨Z801,Z5167,Z801,Z801⟩,⟨Z1638,Z5853,Z1638,Z1638⟩,Z2575,Z3418⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3845,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1159,Z5482,Z1159,Z1159⟩,(R Z2028 u99 99),Z2893⟩,⟨⟨Z346,Z4632,Z346,Z346⟩,⟨Z1392,Z5662,Z1392,Z1392⟩,Z2234,Z3088⟩,⟨⟨(R u10 Z683 10),Z4900,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1561,Z5777,Z1561,Z1561⟩,Z2467,Z3278⟩,⟨⟨(R Z828 u76 76),Z5227,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1712,Z5878,Z1712,Z1712⟩,Z2681,Z3519⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3887,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1180,Z5508,Z1180,Z1180⟩,Z2047,Z2969⟩,⟨⟨Z388,Z4760,Z388,Z388⟩,⟨Z1476,(R Z5710 u106 106),Z1476,Z1476⟩,Z2276,Z3171⟩,⟨⟨Z752,(R Z5016 u76 76),Z752,Z752⟩,⟨Z1578,Z5802,Z1578,Z1578⟩,(R u49 Z2490 49),Z3306⟩,⟨⟨(R u84 Z1011 84),Z5266,(R u84 Z1011 84),(R u84 Z1011 84)⟩,(R u35 (R Z1788 u33 33) 35),(R u118 Z2776 118),Z3603⟩⟩,⟨⟨⟨(R u70 Z288 70),Z4328,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u25 (R Z1257 u17 17) 25),Z5572,(R u25 (R Z1257 u17 17) 25),(R u25 (R Z1257 u17 17) 25)⟩,Z2065,Z3021⟩,⟨⟨(R u10 (R Z483 u9 9) 10),Z4844,(R u10 (R Z483 u9 9) 10),(R u10 (R Z483 u9 9) 10)⟩,⟨Z1511,Z5731,Z1511,Z1511⟩,(R u109 Z2322 109),Z3235⟩,⟨⟨Z778,Z5107,Z778,Z778⟩,⟨Z1596,Z5829,Z1596,Z1596⟩,(R u113 Z2515 113),Z3324⟩,⟨⟨Z1037,Z5305,Z1037,Z1037⟩,(R Z1868 u99 99),Z2816,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u118 Z1117 118),Z5456,(R u118 Z1117 118),(R u118 Z1117 118)⟩,Z1987,Z2848⟩,⟨⟨Z326,Z4536,Z326,Z326⟩,⟨Z1360,Z5644,Z1360,Z1360⟩,(R u10 Z2156 10),Z3051⟩,⟨⟨(R u10 Z569 10),Z4880,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨Z1542,Z5760,Z1542,Z1542⟩,(R u109 Z2421 109),Z3264⟩,⟨⟨Z807,Z5189,Z807,Z807⟩,⟨Z1646,Z5858,Z1646,Z1646⟩,(R u113 Z2602 113),Z3425⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3850,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨Z1167,Z5487,Z1167,Z1167⟩,Z2033,(R u113 Z2921 113)⟩,⟨⟨Z350,Z4648,Z350,Z350⟩,⟨(R u84 Z1425 84),Z5675,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2242,Z3100⟩,⟨⟨(R u70 Z711 70),(R Z4954 u76 76),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1566,Z5781,Z1566,Z1566⟩,Z2474,Z3282⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5247,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1734 u33 33),Z5884,(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u118 (R u113 Z2713 113) 118),Z3525⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4034,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u84 Z1209 84),Z5534,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2051,Z2985⟩,⟨⟨(R u70 Z394 70),Z4801,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1487,Z5716,Z1487,Z1487⟩,(R (R Z2292 u76 76) u106 106),(R u118 Z3195 118)⟩,⟨⟨Z759,(R Z5032 u76 76),Z759,Z759⟩,⟨Z1582,Z5814,Z1582,Z1582⟩,(R u49 Z2496 49),Z3311⟩,⟨⟨(R u84 Z1015 84),(R Z5270 u106 106),(R u84 Z1015 84),(R u84 Z1015 84)⟩,(R u35 Z1819 35),(R u118 Z2783 118),Z3609⟩⟩,⟨⟨⟨(R u70 Z294 70),Z4340,(R u70 Z294 70),(R u70 Z294 70)⟩,⟨Z1288,Z5580,Z1288,Z1288⟩,Z2070,Z3025⟩,⟨⟨Z519,Z4853,Z519,Z519⟩,⟨Z1522,Z5738,Z1522,Z1522⟩,(R u109 Z2327 109),Z3243⟩,⟨⟨Z783,Z5133,Z783,Z783⟩,⟨Z1602,Z5833,Z1602,Z1602⟩,Z2522,Z3328⟩,⟨⟨(R Z1048 u17 17),Z5309,(R Z1048 u17 17),(R Z1048 u17 17)⟩,(R u109 Z1911 109),Z2821,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3822,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u118 (R u70 Z1122 70) 118),Z5462,(R u118 (R u70 Z1122 70) 118),(R u118 (R u70 Z1122 70) 118)⟩,Z2012,(R u118 Z2869 118)⟩,⟨⟨Z334,Z4558,Z334,Z334⟩,⟨Z1384,Z5654,Z1384,Z1384⟩,Z2199,Z3058⟩,⟨⟨(R u109 Z653 109),Z4889,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1551,Z5765,Z1551,Z1551⟩,Z2433,Z3269⟩,⟨⟨Z817,Z5211,Z817,Z817⟩,⟨Z1654,Z5865,Z1654,Z1654⟩,(R u113 Z2616 113),Z3455⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3855,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨Z1171,Z5500,Z1171,Z1171⟩,Z2039,(R u113 Z2933 113)⟩,⟨⟨Z362,Z4698,Z362,Z362⟩,⟨(R u84 Z1438 84),Z5693,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2252,(R u109 Z3137 109)⟩,⟨⟨(R Z720 u74 74),(R Z4971 u76 76),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1570,Z5787,Z1570,Z1570⟩,Z2480,Z3287⟩,⟨⟨Z934,Z5255,Z934,Z934⟩,⟨Z1750,Z5889,Z1750,Z1750⟩,(R u113 Z2720 113),Z3555⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4212,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u84 Z1219 84),(R Z5544 u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2055,(R Z2995 u106 106)⟩,⟨⟨(R u65 Z443 65),Z4810,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1496 u89 89),Z5723,(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R u109 Z2313 109),(R u118 Z3202 118)⟩,⟨⟨Z768,(R Z5047 u76 76),Z768,Z768⟩,⟨Z1587,(R Z5819 u106 106),Z1587,Z1587⟩,(R u113 Z2507 113),Z3315⟩,⟨⟨(R u84 Z1019 84),Z5281,(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z1829,Z2787,Z3614⟩⟩,⟨⟨⟨(R u70 Z298 70),Z4374,(R u70 Z298 70),(R u70 Z298 70)⟩,⟨(R u10 Z1300 10),Z5593,(R u10 Z1300 10),(R u10 Z1300 10)⟩,Z2075,Z3031⟩,⟨⟨(R Z534 u9 9),Z4858,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1527,Z5745,Z1527,Z1527⟩,(R u109 Z2358 109),Z3247⟩,⟨⟨Z791,Z5142,Z791,Z791⟩,⟨Z1606,Z5837,Z1606,Z1606⟩,(R u118 (R u113 Z2549 113) 118),Z3385⟩,⟨⟨Z1071,Z5391,Z1071,Z1071⟩,(R u70 Z1954 70),Z2829,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3762,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1100 u6 6) u54 54),Z5445,(R (R Z1100 u6 6) u54 54),(R (R Z1100 u6 6) u54 54)⟩,(R u118 (R u70 Z1966 70) 118),Z2834⟩,⟨⟨Z309,Z4498,Z309,Z309⟩,⟨(R (R Z1338 u74 74) u89 89),Z5626,(R (R Z1338 u74 74) u89 89),(R (R Z1338 u74 74) u89 89)⟩,Z2081,Z3041⟩,⟨⟨(R Z559 u76 76),Z4871,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1532,Z5750,Z1532,Z1532⟩,(R u45 Z2385 45),Z3256⟩,⟨⟨Z798,Z5152,Z798,Z798⟩,⟨Z1631,(R Z5848 u106 106),Z1631,Z1631⟩,(R u118 (R u113 Z2555 113) 118),Z3413⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨Z1149,Z5472,Z1149,Z1149⟩,(R Z2025 u99 99),(R u118 Z2881 118)⟩,⟨⟨Z343,(R Z4624 u106 106),Z343,Z343⟩,⟨(R Z1389 u89 89),Z5659,(R Z1389 u89 89),(R Z1389 u89 89)⟩,Z2222,Z3082⟩,⟨⟨(R u109 Z664 109),Z4897,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1558,(R Z5772 u106 106),Z1558,Z1558⟩,Z2455,Z3274⟩,⟨⟨(R Z825 u76 76),Z5220,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5874,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u84 Z2673 84),Z3475⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3868,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1177,Z5505,Z1177,Z1177⟩,Z2044,Z2963⟩,⟨⟨(R u70 Z383 70),(R Z4745 u76 76),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u25 Z1452 25),Z5706,(R u25 Z1452 25),(R u25 Z1452 25)⟩,Z2267,(R u109 Z3150 109)⟩,⟨⟨Z738,(R Z5007 u76 76),Z738,Z738⟩,⟨Z1575,Z5794,Z1575,Z1575⟩,Z2485,Z3300⟩,⟨⟨(R u84 Z1008 84),Z5263,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R Z1763 u106 106),(R u118 Z2773 118),Z3598⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4252,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1232,Z5562,Z1232,Z1232⟩,Z2062,Z3005⟩,⟨⟨(R u10 Z475 10),Z4838,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1505,Z5728,Z1505,Z1505⟩,(R u109 Z2319 109),Z3218⟩,⟨⟨Z775,Z5090,Z775,Z775⟩,⟨Z1593,Z5826,Z1593,Z1593⟩,(R u113 Z2512 113),Z3320⟩,⟨⟨Z1025,Z5298,Z1025,Z1025⟩,(R Z1865 u99 99),Z2811,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3769,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u70 Z1110 70),Z5451,(R u70 Z1110 70),(R u70 Z1110 70)⟩,Z1977,Z2838⟩,⟨⟨Z323,Z4520,Z323,Z323⟩,⟨(R u25 Z1353 25),Z5638,(R u25 Z1353 25),(R u25 Z1353 25)⟩,Z2150,Z3048⟩,⟨⟨(R Z563 u76 76),Z4877,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1538,Z5757,Z1538,Z1538⟩,(R u109 Z2412 109),Z3261⟩,⟨⟨Z802,Z5168,Z802,Z802⟩,⟨Z1639,Z5854,Z1639,Z1639⟩,(R u49 Z2586 49),Z3420⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3847,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1163,Z5483,Z1163,Z1163⟩,(R Z2029 u99 99),(R u49 Z2895 49)⟩,⟨⟨Z347,Z4636,Z347,Z347⟩,⟨(R Z1393 u89 89),Z5664,(R Z1393 u89 89),(R Z1393 u89 89)⟩,(R Z2236 u99 99),Z3090⟩,⟨⟨(R Z695 u6 6),Z4902,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1562,Z5778,Z1562,Z1562⟩,Z2468,Z3279⟩,⟨⟨(R Z829 u76 76),Z5239,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1723,Z5880,Z1723,Z1723⟩,(R u49 Z2694 49),Z3521⟩⟩,⟨⟨⟨Z194,Z3889,Z194,Z194⟩,⟨Z1181,Z5524,Z1181,Z1181⟩,Z2048,Z2970⟩,⟨⟨Z389,Z4769,Z389,Z389⟩,⟨Z1477,Z5712,Z1477,Z1477⟩,Z2285,(R u118 Z3186 118)⟩,⟨⟨Z755,(R Z5026 u76 76),Z755,Z755⟩,⟨Z1579,Z5807,Z1579,Z1579⟩,(R u49 Z2491 49),Z3307⟩,⟨⟨(R u84 Z1012 84),Z5267,(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u35 (R Z1789 u33 33) 35),(R u118 Z2777 118),Z3604⟩⟩,⟨⟨⟨(R u70 Z289 70),Z4330,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u25 (R (R Z1259 u9 9) u17 17) 25),Z5573,(R u25 (R (R Z1259 u9 9) u17 17) 25),(R u25 (R (R Z1259 u9 9) u17 17) 25)⟩,Z2066,Z3022⟩,⟨⟨(R u10 (R Z484 u9 9) 10),Z4845,(R u10 (R Z484 u9 9) 10),(R u10 (R Z484 u9 9) 10)⟩,⟨Z1514,(R Z5733 u106 106),Z1514,Z1514⟩,(R u109 Z2323 109),Z3239⟩,⟨⟨Z779,Z5116,Z779,Z779⟩,⟨Z1597,Z5830,Z1597,Z1597⟩,(R u113 Z2518 113),Z3325⟩,⟨⟨(R Z1044 u17 17),Z5306,(R Z1044 u17 17),(R Z1044 u17 17)⟩,(R Z1869 u99 99),Z2818,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3818,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u118 (R u70 Z1118 70) 118),Z5459,(R u118 (R u70 Z1118 70) 118),(R u118 (R u70 Z1118 70) 118)⟩,(R u35 Z1996 35),(R Z2862 u54 54)⟩,⟨⟨Z328,Z4540,Z328,Z328⟩,⟨Z1373,Z5645,Z1373,Z1373⟩,Z2189,Z3052⟩,⟨⟨Z572,Z4881,Z572,Z572⟩,⟨Z1548,(R Z5761 u106 106),Z1548,Z1548⟩,(R u109 Z2422 109),Z3265⟩,⟨⟨Z811,Z5191,Z811,Z811⟩,⟨Z1648,Z5861,Z1648,Z1648⟩,(R u113 Z2603 113),Z3427⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3852,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1168,(R Z5492 u106 106),Z1168,Z1168⟩,Z2034,(R u113 Z2924 113)⟩,⟨⟨Z351,Z4674,Z351,Z351⟩,⟨(R u84 Z1429 84),Z5681,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2243,Z3103⟩,⟨⟨(R u70 Z712 70),(R Z4958 u76 76),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1567,Z5782,Z1567,Z1567⟩,Z2476,Z3283⟩,⟨⟨(R u20 Z894 20),Z5250,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1735 u33 33),Z5885,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u118 (R u113 Z2714 113) 118),Z3531⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z4036,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u84 Z1213 84),Z5537,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2052,Z2990⟩,⟨⟨(R u70 Z395 70),Z4805,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1488,Z5717,Z1488,Z1488⟩,(R Z2293 u76 76),Z3197⟩,⟨⟨Z761,(R (R Z5038 u76 76) u106 106),Z761,Z761⟩,⟨Z1584,Z5815,Z1584,Z1584⟩,(R u49 Z2499 49),Z3312⟩,⟨⟨(R u84 Z1016 84),Z5272,(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R u35 Z1820 35),(R u118 Z2784 118),Z3610⟩⟩,⟨⟨⟨(R u70 Z295 70),Z4350,(R u70 Z295 70),(R u70 Z295 70)⟩,⟨(R u25 (R u10 Z1294 10) 25),Z5583,(R u25 (R u10 Z1294 10) 25),(R u25 (R u10 Z1294 10) 25)⟩,Z2071,Z3026⟩,⟨⟨Z522,Z4854,Z522,Z522⟩,⟨Z1523,Z5739,Z1523,Z1523⟩,(R u109 Z2328 109),Z3244⟩,⟨⟨Z785,Z5137,Z785,Z785⟩,⟨Z1603,Z5834,Z1603,Z1603⟩,(R u49 Z2525 49),Z3337⟩,⟨⟨(R Z1049 u17 17),Z5311,(R Z1049 u17 17),(R Z1049 u17 17)⟩,(R u109 Z1912 109),Z2822,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,Z5463,Z1129,Z1129⟩,Z2013,(R u118 Z2870 118)⟩,⟨⟨Z335,Z4560,Z335,Z335⟩,⟨Z1385,Z5655,Z1385,Z1385⟩,(R u35 Z2209 35),Z3064⟩,⟨⟨(R u109 Z654 109),Z4890,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1552,Z5766,Z1552,Z1552⟩,Z2435,Z3270⟩,⟨⟨Z818,Z5214,Z818,Z818⟩,⟨Z1655,Z5866,Z1655,Z1655⟩,(R u84 Z2664 84),Z3456⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3856,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1172,Z5501,Z1172,Z1172⟩,Z2040,Z2946⟩,⟨⟨Z373,Z4702,Z373,Z373⟩,⟨(R Z1443 u76 76),Z5698,(R Z1443 u76 76),(R Z1443 u76 76)⟩,Z2261,(R u109 Z3141 109)⟩,⟨⟨Z724,(R Z4978 u76 76),Z724,Z724⟩,⟨Z1571,Z5790,Z1571,Z1571⟩,Z2481,Z3288⟩,⟨⟨(R u84 Z967 84),Z5258,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1751,Z5890,Z1751,Z1751⟩,(R u113 Z2726 113),Z3557⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4214,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1221 84),Z5546,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2057,(R Z2996 u106 106)⟩,⟨⟨(R u65 Z447 65),Z4811,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1497,Z5724,Z1497,Z1497⟩,(R u109 Z2314 109),(R u118 Z3204 118)⟩,⟨⟨Z771,(R Z5048 u76 76),Z771,Z771⟩,⟨Z1588,(R Z5820 u106 106),Z1588,Z1588⟩,(R u113 Z2508 113),Z3316⟩,⟨⟨(R u84 Z1020 84),Z5286,(R u84 Z1020 84),(R u84 Z1020 84)⟩,Z1855,Z2790,Z3618⟩⟩,⟨⟨⟨(R u70 Z299 70),(R Z4394 u106 106),(R u70 Z299 70),(R u70 Z299 70)⟩,⟨(R u10 Z1307 10),Z5595,(R u10 Z1307 10),(R u10 Z1307 10)⟩,Z2077,Z3032⟩,⟨⟨(R Z536 u9 9),Z4859,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1528,Z5746,Z1528,Z1528⟩,(R u109 Z2359 109),Z3248⟩,⟨⟨Z792,Z5145,Z792,Z792⟩,⟨Z1609,(R Z5838 u106 106),Z1609,Z1609⟩,(R u113 Z2550 113),Z3386⟩,⟨⟨Z1072,Z5408,Z1072,Z1072⟩,(R u70 Z1957 70),Z2830,Z3725⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529675 ok529675)
