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
private def s529709 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16846315707) (lf 57349) (lf 57349)) (node (lf 12148056197) (lf 98966985670680) (lf 12148056197) (lf 12148056197)) (node (lf 141300197728433) (lf 9297969755648862617644) (lf 141300197728433) (lf 141300197728433)) (lf 70925010280529)) (node (node (lf 774704907479498884) (lf 70926620958785) (lf 774704907479498884) (lf 774704907479498884)) (node (lf 131403384971431) (lf 6420241635954756255760) (lf 131403384971431) (lf 131403384971431)) (node (lf 8634004080183119200394) (lf 8855256909476329340980) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040927463)) (node (node (lf 115459056910483) (lf 3326231) (lf 115459056910483) (lf 115459056910483)) (node (lf 855785096552431766) (lf 819754091852234776) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 123709085573265) (lf 9371864829330008408128) (lf 123709085573265) (lf 123709085573265)) (lf 140203773485263)) (node (node (lf 88521357615255) (lf 3227993) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298023808193998979228) (lf 8855355975473992138780) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 103971162662587912732344344) (lf 8265105228598277226574) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 66528440377431))) (node (node (node (lf 1335443) (lf 1153060609606779068) (lf 1335443) (lf 1335443)) (node (lf 1450149) (lf 1008901984982138926) (lf 1450149) (lf 1450149)) (node (lf 55531042086981) (lf 8855364991469339918380) (lf 55531042086981) (lf 55531042086981)) (lf 123709890961569)) (node (node (lf 43433863667727) (lf 141304224751857) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288719377) (lf 7896044212248988041232) (lf 3288719377) (lf 3288719377)) (node (lf 100949364644900102929465358) (lf 8855401024664405458996) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9150666052579048063176)) (node (node (lf 30238650343447) (lf 3162419) (lf 30238650343447) (lf 30238650343447)) (node (lf 1531963) (lf 1144019866924613656) (lf 1531963) (lf 1531963)) (node (lf 8855446076609906933904) (lf 9298167925027583557696) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 8657969233)) (node (node (lf 8191075032088930599054) (lf 3178861) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216672799) (lf 8264925058224903012382) (lf 69823216672799) (lf 69823216672799)) (node (lf 1007709) (lf 1144046255204073556) (lf 1007709) (lf 1007709)) (lf 140204444672183))) (node (node (node (lf 10134560903) (lf 141304358887647) (lf 10134560903) (lf 10134560903)) (node (lf 10994736874783114616842) (lf 1008916280780783688) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5302198279) (lf 8265006131814288850990) (lf 5302198279) (lf 5302198279)) (lf 942183)) (node (node (lf 96217938911367) (lf 3162371) (lf 96217938911367) (lf 96217938911367)) (node (lf 7717969973) (lf 8855364976076177129488) (lf 7717969973) (lf 7717969973)) (node (lf 53331750412365) (lf 7896125297933001785398) (lf 53331750412365) (lf 53331750412365)) (lf 8389533773)) (node (node (lf 819742003734659206) (lf 3326271) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1126004372998013082) (lf 136347495596056) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7986667543) (lf 927851480038883400) (lf 7986667543) (lf 7986667543)) (lf 974963)) (node (node (lf 53328528777241) (lf 3178869) (lf 53328528777241) (lf 53328528777241)) (node (lf 105015911309487) (lf 8855301933377975222302) (lf 105015911309487) (lf 105015911309487)) (node (lf 2056347) (lf 9372081032898448162936) (lf 2056347) (lf 2056347)) (lf 70926621139033))) (node (node (node (lf 1269899) (lf 70927023841393) (lf 1269899) (lf 1269899)) (node (lf 12685025453) (lf 963849490866044944) (lf 12685025453) (lf 12685025453)) (node (lf 128107132035269) (lf 963865983540953134) (lf 128107132035269) (lf 128107132035269)) (lf 8929278100447367282850)) (node (node (lf 9731956873) (lf 3326223) (lf 9731956873) (lf 9731956873)) (node (lf 134153036562613) (lf 927827290380009496) (lf 134153036562613) (lf 134153036562613)) (node (lf 62127843385361) (lf 9298023806540972556346) (lf 62127843385361) (lf 62127843385361)) (lf 69826438324271)) (node (node (lf 12550660251) (lf 3293511) (lf 12550660251) (lf 12550660251)) (node (lf 103916399599773) (lf 6862972507520915324956) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332287348821) (lf 9372026963314640552008) (lf 53332287348821) (lf 53332287348821)) (lf 112434528969722038816768052)) (node (node (lf 106113677910161) (lf 3506553) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738356260897) (lf 9298122870339612098590) (lf 35738356260897) (lf 35738356260897)) (lf 6376054863) (lf 141303956283577)))) (node (node (node (node (lf 1106053) (lf 70926889558077) (lf 1106053) (lf 1106053)) (node (lf 11745419399) (lf 123156241842200) (lf 11745419399) (lf 11745419399)) (node (lf 7121298999747529801888) (lf 9297996777246626889772) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 106390194929471084095537232)) (node (node (lf 918828892453683332) (lf 116061638510497148659564608) (lf 918828892453683332) (lf 918828892453683332)) (node (lf 105015105872015) (lf 8264925050528321617936) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432139) (lf 7084387492795500675124) (lf 14027432139) (lf 14027432139)) (lf 16577781927)) (node (node (lf 5704458245) (lf 3211553) (lf 5704458245) (lf 5704458245)) (node (lf 1107989974220062870) (lf 1008905279020367896) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 114912724066449) (lf 8855365002464456196160) (lf 114912724066449) (lf 114912724066449)) (lf 131407143362735)) (node (node (lf 105014166282391) (lf 3408225) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738356211759) (lf 8855446047466539712540) (lf 35738356211759) (lf 35738356211759)) (node (lf 103972048137830297449857048) (lf 8855446074954330406990) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 66528440148023))) (node (node (node (lf 303109) (lf 70927023792239) (lf 303109) (lf 303109)) (node (lf 1515697) (lf 1008906383028650038) (lf 1515697) (lf 1515697)) (node (lf 11953940561512800755716) (lf 9298239971626505338924) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 123709622460577)) (node (node (lf 81605370723245044590043146) (lf 141304224686273) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 11879702701) (lf 9298023783451228373008) (lf 11879702701) (lf 11879702701)) (node (lf 122609573945487) (lf 9372026952319524274228) (lf 122609573945487) (lf 122609573945487)) (lf 7449960491)) (node (node (lf 10256632915856673923078) (lf 3309875) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4228341803) (lf 1008916274136809496) (lf 4228341803) (lf 4228341803)) (node (lf 14430134419) (lf 9372026958916594040896) (lf 14430134419) (lf 14430134419)) (lf 132507191877809)) (node (node (lf 8191210140077751713934) (lf 3309933) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 96114251527134608856891422) (lf 9371729702649489375262) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 1810635) (lf 9371954913417183887446) (lf 1810635) (lf 1810635)) (lf 140204310421687))) (node (node (node (lf 747680011046158471) (lf 140204310388959) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 102816082649227) (lf 1008919577168183374) (lf 102816082649227) (lf 102816082649227)) (node (lf 1468229559387799624) (lf 9371810776238875213870) (lf 1468229559387799624) (lf 1468229559387799624)) (lf 1925349)) (node (node (lf 7600770206283894702214) (lf 3227907) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1378164162030911540) (lf 963849490866536464) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 62127843434569) (lf 8855364996966898057270) (lf 62127843434569) (lf 62127843434569)) (lf 8389238829)) (node (node (lf 963870386419851398) (lf 3506497) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 95507501207548606221221916) (lf 1135024762163740696) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 135804653084887) (lf 9298086864632337252424) (lf 135804653084887) (lf 135804653084887)) (lf 16846348531)) (node (node (lf 53328528744465) (lf 3309941) (lf 53328528744465) (lf 53328528744465)) (node (lf 140200551866527) (lf 7527172388865490616350) (lf 140200551866527) (lf 140200551866527)) (node (lf 8389402717) (lf 1392682) (lf 8389402717) (lf 8389402717)) (lf 113643491687329514818043960))) (node (node (node (lf 11476787339) (lf 70927023808609) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994347) (lf 7600761199080276983824) (lf 34637904994347) (lf 34637904994347)) (node (lf 119311039013001) (lf 8855446057362144362542) (lf 119311039013001) (lf 119311039013001)) (lf 7852564549)) (node (node (lf 88520417992841) (lf 3522833) (lf 88520417992841) (lf 88520417992841)) (node (lf 1499191) (lf 963857187447488536) (lf 1499191) (lf 1499191)) (node (lf 101553901283135817486237712) (lf 9150593969139103825978) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 110621361578709332567638062)) (node (node (lf 4093911069) (lf 3359055) (lf 4093911069) (lf 4093911069)) (node (lf 106115557138589) (lf 9371729701549977747484) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332287348761) (lf 1080976068271833164) (lf 53332287348761) (lf 53332287348761)) (lf 136905641320629)) (node (node (lf 123705863938193) (lf 3359103) (lf 123705863938193) (lf 123705863938193)) (node (lf 96718788228421268288241696) (lf 9150666011339979096094) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 15101321431) (lf 9445854497302812360920)))) (node (node (node (node (lf 1597573) (lf 141304224768189) (lf 1597573) (lf 1597573)) (node (lf 466993) (lf 878307491996762156) (lf 466993) (lf 466993)) (node (lf 9445602264933327044768) (lf 864785692092792876) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 106390194929471083827036192)) (node (node (lf 25839664226315) (lf 141304359002353) (lf 25839664226315) (lf 25839664226315)) (node (lf 7010555477762724118670) (lf 9371729694952907980816) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832738501) (lf 9298023803242437673012) (lf 14832738501) (lf 14832738501)) (lf 16175145191)) (node (node (lf 5704687645) (lf 3424553) (lf 5704687645) (lf 5704687645)) (node (lf 8120639513) (lf 1080963973643681816) (lf 8120639513) (lf 8120639513)) (node (lf 132506252353737) (lf 1080969471202066496) (lf 132506252353737) (lf 132506252353737)) (lf 8855513644349823500462)) (node (node (lf 122608365609119) (lf 3514795) (lf 122608365609119) (lf 122608365609119)) (node (lf 69823350956079) (lf 8264916051025648255006) (lf 69823350956079) (lf 69823350956079)) (node (lf 136904298930377) (lf 9372026966613175435342) (lf 136904298930377) (lf 136904298930377)) (lf 113039213253971786519593014))) (node (node (node (lf 1351813) (lf 115457138711704186634747966) (lf 1351813) (lf 1351813)) (node (lf 1908921) (lf 918839888039215168) (lf 1908921) (lf 1908921)) (node (lf 112713432342661) (lf 7600878309163263246382) (lf 112713432342661) (lf 112713432342661)) (lf 8302034753247350751392)) (node (node (lf 113809185431691) (lf 141303956119745) (lf 113809185431691) (lf 113809185431691)) (node (lf 12953460909) (lf 7896107262643771342864) (lf 12953460909) (lf 12953460909)) (node (lf 1071978771065200842) (lf 7600923349557583544374) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 16846250155)) (node (node (lf 10256777044239291965446) (lf 3244349) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 103916399583387) (lf 963882476215304216) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973385285) (lf 7600977402648716738632) (lf 5973385285) (lf 5973385285)) (lf 1153054011731804336)) (node (node (lf 18144022437905) (lf 3244399) (lf 18144022437905) (lf 18144022437905)) (node (lf 106115691405487) (lf 9371765731446508404766) (lf 106115691405487) (lf 106115691405487)) (node (lf 1827019) (lf 9150666047623862812768) (lf 1827019) (lf 1827019)) (lf 9372063017957968363702))) (node (node (node (lf 9731907719) (lf 9445881521099734106334) (lf 9731907719) (lf 9731907719)) (node (lf 8633913990596238000266) (lf 1008923975214694486) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1468229559387799558) (lf 9371846805035894243374) (lf 1468229559387799558) (lf 1468229559387799558)) (lf 1925351)) (node (node (lf 7600842271574514024582) (lf 3318163) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1482805) (lf 9298122862643030704144) (lf 1482805) (lf 1482805)) (node (lf 62127843434513) (lf 8855446061760190873654) (lf 62127843434513) (lf 62127843434513)) (lf 13429788193594112835628)) (node (node (lf 48930482233367) (lf 3227973) (lf 48930482233367) (lf 48930482233367)) (node (lf 95509714816837451367415836) (lf 1135030259721961496) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 135804653068439) (lf 8265105225299742343240) (lf 135804653068439) (lf 135804653068439)) (lf 68727597867093)) (node (node (lf 87046200935750735069642768) (lf 3228023) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 140200551768223) (lf 8855355976573503766558) (lf 140200551768223) (lf 140200551768223)) (node (lf 15101304989) (lf 1704016) (lf 15101304989) (lf 15101304989)) (lf 136905775554793))) (node (node (node (lf 13758505099) (lf 70927023611969) (lf 13758505099) (lf 13758505099)) (node (lf 61027123585039) (lf 7084261372214724771856) (lf 61027123585039) (lf 61027123585039)) (node (lf 1044953874296242312) (lf 9298239972726016966702) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 16443547813)) (node (node (lf 14026940553) (lf 3277077) (lf 14026940553) (lf 14026940553)) (node (lf 65425170161687) (lf 864785690750451736) (lf 65425170161687) (lf 65425170161687)) (node (lf 114912858317001) (lf 900825484228100160) (lf 114912858317001) (lf 114912858317001)) (lf 132507192090831)) (node (node (lf 14832378013) (lf 3260753) (lf 14832378013) (lf 14832378013)) (node (lf 139101174472861) (lf 7084369465202851627036) (lf 139101174472861) (lf 139101174472861)) (node (lf 66526963769429) (lf 9150593979034708475980) (lf 66526963769429) (lf 66526963769429)) (lf 139104664461493)) (node (node (lf 1008911880453079196) (lf 3211649) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691421873) (lf 7084333445201925619756) (lf 106115691421873) (lf 106115691421873)) (lf 14967038159) (lf 9445854497302006923448)))) (node (node (node (node (lf 1597575) (lf 139104664395965) (lf 1597575) (lf 1597575)) (node (lf 1450151) (lf 900815593925050414) (lf 1450151) (lf 1450151)) (node (lf 1728707) (lf 9150449846254446313516) (lf 1728707) (lf 1728707)) (lf 123710025179297)) (node (node (lf 43433863553039) (lf 141304358969537) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959783715618958) (lf 819734302656217104) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465167) (lf 9298086853637220974644) (lf 5436465167) (lf 5436465167)) (lf 15638241481)) (node (node (lf 1243039680132513816) (lf 3260715) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 12953526453) (lf 963875879145439256) (lf 12953526453) (lf 12953526453)) (node (lf 8855446076609906966728) (lf 8855401031261475225664) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1974385)) (node (node (lf 105014031999119) (lf 3228003) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705591) (lf 7527055295275178770462) (lf 69823216705591) (lf 69823216705591)) (node (lf 1117015867454570696) (lf 1144031961552699476) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 113039213249465437307715638))) (node (node (node (lf 1543626759) (lf 141304358985967) (lf 1543626759) (lf 1543626759)) (node (lf 32438747504683) (lf 1135012670153392192) (lf 32438747504683) (lf 32438747504683)) (node (lf 1026930679425286276) (lf 8264979110216524578862) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 9445746396616225063072)) (node (node (lf 113810124972175) (lf 9482770506747171569856) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174817457) (lf 8855355968876922372112) (lf 16174817457) (lf 16174817457)) (node (lf 1071978771065200782) (lf 9298023804341949300790) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 8389484621)) (node (node (lf 100615985488007) (lf 3162431) (lf 100615985488007) (lf 100615985488007)) (node (lf 1126004373065261226) (lf 1008919572671741976) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1761367) (lf 8855355999663247949896) (lf 1761367) (lf 1761367)) (lf 1153054011328954544)) (node (node (lf 53328528793617) (lf 3342703) (lf 53328528793617) (lf 53328528793617)) (node (lf 140200686117047) (lf 7600923336363444011038) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056403) (lf 9372063005305799114848) (lf 2056403) (lf 2056403)) (lf 9372058511608756486326))) (node (node (node (lf 13490069641) (lf 9445881518900173848766) (lf 13490069641) (lf 13490069641)) (node (lf 103915728511147) (lf 1080987068958376032) (lf 103915728511147) (lf 103915728511147)) (node (lf 5973352521) (lf 8855364992568851546158) (lf 5973352521) (lf 5973352521)) (lf 1990891)) (node (node (lf 10035389081661512728584) (lf 3211535) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 7852236853) (lf 9372026932528314974224) (lf 7852236853) (lf 7852236853)) (node (lf 62128917192781) (lf 864793388674187322) (lf 62128917192781) (lf 62128917192781)) (lf 69826572574799)) (node (node (lf 10671595675) (lf 3162439) (lf 10671595675) (lf 10671595675)) (node (lf 106115557187741) (lf 1144046255204073496) (lf 106115557187741) (lf 106115557187741)) (node (lf 1108004270019068054) (lf 9150593976835685220424) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 68727329169461)) (node (node (lf 87046201075363972785569808) (lf 3342711) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 9371810785588751483038) (lf 8855364983772758523934) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1135030266232406172) (lf 2015350) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 141303956299961))) (node (node (node (lf 13758603409) (lf 70926889525345) (lf 13758603409) (lf 13758603409)) (node (lf 105015240155279) (lf 7895918111459421437968) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893214411) (lf 6863008549512073887796) (lf 13893214411) (lf 13893214411)) (lf 7986864231)) (node (node (lf 114910844690577) (lf 3211543) (lf 114910844690577) (lf 114910844690577)) (node (lf 105015642742935) (lf 95663149137944) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709085573321) (lf 9371846814931498893376) (lf 123709085573321) (lf 123709085573321)) (lf 132507192058031)) (node (node (lf 18144022421519) (lf 3359063) (lf 18144022421519) (lf 18144022421519)) (node (lf 7084401006900703232156) (lf 9150449837458353291292) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332287234073) (lf 9298276018015710412876) (lf 53332287234073) (lf 53332287234073)) (lf 1117027414004498612)) (node (node (lf 1351843) (lf 783715955024183312) (lf 1351843) (lf 1351843)) (node (lf 106115691323553) (lf 8855220876281263800364) (lf 106115691323553) (lf 106115691323553)) (lf 14966972575) (lf 16980599019))))) (node (node (node (node (node (lf 90117) (lf 9372081034555501134010) (lf 90117) (lf 90117)) (node (lf 8412526040113556504708) (lf 100066497314840) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728417) (lf 7084369473998944649260) (lf 141300197728417) (lf 141300197728417)) (lf 53332287299617)) (node (node (lf 918820095555354756) (lf 70926084087873) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 105015105904783) (lf 7084324422609508073488) (lf 105015105904783) (lf 105015105904783)) (node (lf 1679437) (lf 9150404814656219037748) (lf 1679437) (lf 1679437)) (lf 16577798375)) (node (node (lf 3557007385) (lf 3473689) (lf 3557007385) (lf 3557007385)) (node (lf 1107989974287311014) (lf 837768490630152216) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 132505178595473) (lf 927847081992372288) (lf 132505178595473) (lf 132505178595473)) (lf 140203773485231)) (node (node (lf 88521357615247) (lf 3277145) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564735) (lf 7896134290838605381660) (lf 1564735) (lf 1564735)) (node (lf 103972048137830297584173080) (lf 8855401038958056620110) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 69827109511255))) (node (node (node (lf 7158066364012550996100) (lf 1139548161054572732) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1515685) (lf 1008913530592428078) (lf 1515685) (lf 1515685)) (node (lf 46734412128261) (lf 8265105209906579554348) (lf 46734412128261) (lf 46734412128261)) (lf 141302345474257)) (node (node (lf 81604190059559036492267526) (lf 141304224751841) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4362477585) (lf 7600923328666862616592) (lf 4362477585) (lf 4362477585)) (node (lf 131405666967755) (lf 9371909858729212428340) (lf 131405666967755) (lf 131405666967755)) (lf 1925227)) (node (node (lf 47830836387863) (lf 3195187) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228358203) (lf 918844280247222296) (lf 4228358203) (lf 4228358203)) (node (lf 8855446076609772716176) (lf 9371954901322555981888) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 111225898279995991730552880)) (node (node (lf 8191210140627843104918) (lf 3195245) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216607263) (lf 8855220868584682405918) (lf 69823216607263) (lf 69823216607263)) (node (lf 1007711) (lf 1135043453861691476) (lf 1007711) (lf 1007711)) (lf 136905775440087))) (node (node (node (lf 10134610055) (lf 141304358887615) (lf 10134610055) (lf 10134610055)) (node (lf 10994736881380184383498) (lf 1080976071694614604) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 6912925769) (lf 8855301942174068244526) (lf 6912925769) (lf 6912925769)) (lf 942187)) (node (node (lf 113810124955783) (lf 3187075) (lf 113810124955783) (lf 113810124955783)) (node (lf 7718002741) (lf 9150512881256066826256) (lf 7718002741) (lf 7718002741)) (node (lf 62127843434573) (lf 8855355989767643299894) (lf 62127843434573) (lf 62127843434573)) (lf 8389533741)) (node (node (lf 963857191810515078) (lf 3350935) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548349) (lf 1008923970718318616) (lf 1548349) (lf 1548349)) (node (lf 103367511432038939215151126) (lf 8265069196502723313736) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16577896691)) (node (node (lf 35736342732817) (lf 3195253) (lf 35736342732817) (lf 35736342732817)) (node (lf 105015911309471) (lf 9150449838557864919070) (lf 105015911309471) (lf 105015911309471)) (node (lf 9224371956932425629850) (lf 1163278) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 70926621122649))) (node (node (node (lf 1400971) (lf 70927023841377) (lf 1400971) (lf 1400971)) (node (lf 12684992677) (lf 1008885487810838544) (lf 12684992677) (lf 12684992677)) (node (lf 128107668906181) (lf 1144009971320127534) (lf 128107668906181) (lf 128107668906181)) (lf 1876069)) (node (node (lf 10805715087) (lf 3375377) (lf 10805715087) (lf 10805715087)) (node (lf 134152768102564) (lf 1080949679992307736) (lf 134152768102564) (lf 134152768102564)) (node (lf 62128917192721) (lf 8855355991966666555450) (lf 62128917192721) (lf 62128917192721)) (lf 110621361578709332567834702)) (node (node (lf 12550627475) (lf 3342663) (lf 12550627475) (lf 12550627475)) (node (lf 139100906021037) (lf 8264925057125391384604) (lf 139100906021037) (lf 139100906021037)) (node (lf 66526426882133) (lf 9372062992111659581512) (lf 66526426882133) (lf 66526426882133)) (lf 112434676543674628493180980)) (node (node (lf 123705863954577) (lf 3187075) (lf 123705863954577) (lf 123705863954577)) (node (lf 70922862583869) (lf 9371909846634584522782) (lf 70922862583869) (lf 70922862583869)) (lf 8523604055) (lf 136905641107641)))) (node (node (node (node (lf 1138821) (lf 8658067517) (lf 1138821) (lf 1138821)) (node (lf 15503581351) (lf 131952334995480) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545776) (lf 7379562415175108132908) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 106389051217826615441096736)) (node (node (lf 918828892453732484) (lf 116061638510497148122693696) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 131404458746023) (lf 8855220860888101011472) (lf 131404458746023) (lf 131404458746023)) (node (lf 13758980293) (lf 837768492375031860) (lf 13758980293) (lf 13758980293)) (lf 8121098345)) (node (node (lf 5704687641) (lf 3244321) (lf 5704687641) (lf 5704687641)) (node (lf 4362543159) (lf 1080962874132037656) (lf 4362543159) (lf 4362543159)) (node (lf 132506252353741) (lf 9150512907644345892928) (lf 132506252353741) (lf 132506252353741)) (lf 140203773255855)) (node (node (lf 122606352326807) (lf 3440993) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738356211743) (lf 9298239962830412316700) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709622509769) (lf 9150593980134220103758) (lf 123709622509769) (lf 123709622509769)) (lf 65428660084791))) (node (node (node (lf 565253) (lf 70927023792191) (lf 565253) (lf 565253)) (node (lf 1450121) (lf 878307492936286266) (lf 1450121) (lf 1450121)) (node (lf 11953940565910847266820) (lf 9298276000423524368428) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 141302345441441)) (node (node (lf 81605370723245044590043142) (lf 141304224555201) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12953460911) (lf 9371810759746200797200) (lf 12953460911) (lf 12953460911)) (node (lf 131405666967695) (lf 9372080995515052818484) (lf 131405666967695) (lf 131405666967695)) (lf 16846282987)) (node (node (lf 10256777031044749778950) (lf 3326259) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 105016045559979) (lf 1080973869248479256) (lf 105016045559979) (lf 105016045559979)) (node (lf 16309182611) (lf 9298276011418640646208) (lf 16309182611) (lf 16309182611)) (lf 141303419314385)) (node (node (lf 1318945) (lf 3342701) (lf 1318945) (lf 1318945)) (node (lf 96114251527134608856825886) (lf 810734799982854174) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 2056413) (lf 9298239994716249522262) (lf 2056413) (lf 2056413)) (lf 140204310192311))) (node (node (node (lf 1122313) (lf 140204310388927) (lf 1122313) (lf 1122313)) (node (lf 6862972516324592599178) (lf 1080977171206242382) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1468220762757857286) (lf 7527172397661583638574) (lf 1468220762757857286) (lf 1468220762757857286)) (lf 1990885)) (node (node (lf 7600842263877932630150) (lf 3260675) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 168232929902644) (lf 1080943082922999824) (lf 168232929902644) (lf 168232929902644)) (node (lf 44535523123217) (lf 9371873831031705026614) (lf 44535523123217) (lf 44535523123217)) (lf 13429788193594113032268)) (node (node (lf 7896026205551422750854) (lf 3547567) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 95509714830349899919687724) (lf 1144031961552699416) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 122610110881943) (lf 9371873840927309676616) (lf 122610110881943) (lf 122610110881943)) (lf 16577880275)) (node (node (lf 53330676293657) (lf 3342709) (lf 53330676293657) (lf 53330676293657)) (node (lf 105015642808479) (lf 8265042151815214858270) (lf 105015642808479) (lf 105015642808479)) (node (lf 8389369941) (lf 1540156) (lf 8389369941) (lf 8389369941)) (lf 113643749955258445145505848))) (node (node (node (lf 13624270987) (lf 70927023808577) (lf 13624270987) (lf 13624270987)) (node (lf 34637770743823) (lf 7895909104260166680592) (lf 34637770743823) (lf 34637770743823)) (node (lf 1044953874766045380) (lf 9150593962542034059310) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 16443580645)) (node (node (lf 97317584773263) (lf 3178773) (lf 97317584773263) (lf 97317584773263)) (node (lf 4228309015) (lf 1008893184392282136) (lf 4228309015) (lf 4228309015)) (node (lf 101553901350691461298487312) (lf 9372026955618059157562) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 110621361578709332299202606)) (node (node (lf 10805813403) (lf 3178833) (lf 10805813403) (lf 10805813403)) (node (lf 139101174472885) (lf 6715425576528734748700) (lf 139101174472885) (lf 139101174472885)) (node (lf 48934106505241) (lf 8265105227498765598796) (lf 48934106505241) (lf 48934106505241)) (lf 139104933028069)) (node (node (lf 123708011454621) (lf 3383707) (lf 123708011454621) (lf 123708011454621)) (node (lf 96718788228421268288176160) (lf 9298239963929923944478) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 15101321423) (lf 9445854497302812360888)))) (node (node (node (node (lf 1138823) (lf 139105067245757) (lf 1138823) (lf 1138823)) (node (lf 860209) (lf 837765199141748782) (lf 860209) (lf 860209)) (node (lf 9445602263833815416992) (lf 7896071249239915102252) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 106390194929469984315408416)) (node (node (lf 43431850270731) (lf 141304359002337) (lf 43431850270731) (lf 43431850270731)) (node (lf 8781505959783715651750) (lf 6715425569931664982032) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 990906280989769924) (lf 7600959377255090946100) (lf 990906280989769924) (lf 990906280989769924)) (lf 15638257865)) (node (node (lf 5704687621) (lf 3162411) (lf 5704687621) (lf 5704687621)) (node (lf 12416639157) (lf 1135007169977434136) (lf 12416639157) (lf 12416639157)) (node (lf 123709085524113) (lf 1135012667535818816) (lf 123709085524113) (lf 123709085524113)) (lf 9372026984762365821102)) (node (node (lf 87421577519247) (lf 3539297) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823350956063) (lf 6715398556030482104350) (lf 69823350956063) (lf 69823350956063)) (node (lf 123159866687688) (lf 9298276019115222040654) (lf 123159866687688) (lf 123159866687688)) (lf 113039213253971786519461942))) (node (node (node (lf 1613957) (lf 115457138711704186097745982) (lf 1613957) (lf 1613957)) (node (lf 1908873) (lf 918841539252813888) (lf 1908873) (lf 1908873)) (node (lf 1026932878649893058) (lf 819750795330633774) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 9445746397716005191840)) (node (node (lf 87420906365063) (lf 141303419248833) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879686289) (lf 8265042144118633463824) (lf 11879686289) (lf 11879686289)) (node (lf 999913480378728590) (lf 8265006136212335362102) (lf 999913480378728590) (lf 999913480378728590)) (lf 15772246187)) (node (node (lf 100615985488019) (lf 3277117) (lf 100615985488019) (lf 100615985488019)) (node (lf 138001394393259) (lf 1080976068271767576) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852466261) (lf 918844280784126024) (lf 7852466261) (lf 7852466261)) (lf 1085498367650955440)) (node (node (lf 35736342749209) (lf 3260783) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691405471) (lf 7379535385880762466334) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056415) (lf 9298240000213807661152) (lf 2056415) (lf 2056415)) (lf 9372063017957968232630))) (node (node (node (lf 13490004103) (lf 9445881521099734106302) (lf 13490004103) (lf 13490004103)) (node (lf 8633913991695749628042) (lf 1008923977362178134) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1646665) (lf 7896125293534955274286) (lf 1646665) (lf 1646665)) (lf 1990887)) (node (node (lf 1187857) (lf 3326211) (lf 1187857) (lf 1187857)) (node (lf 499765) (lf 9371909838938003128336) (lf 499765) (lf 499765)) (node (lf 53331750395977) (lf 9150593966940080570422) (lf 53331750395977) (lf 53331750395977)) (lf 13429788190295175299116)) (node (node (lf 5972959257) (lf 3260741) (lf 5972959257) (lf 5972959257)) (node (lf 95509714830349899516968988) (lf 1144037459110920216) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1108007568621101266) (lf 8855401035659521736776) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 68727597867061)) (node (node (lf 87046201075363972919820312) (lf 3252619) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 7084410014100092207262) (lf 9371864810638310735902) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 16980353229) (lf 1769560) (lf 16980353229) (lf 16980353229)) (lf 136905775554777))) (node (node (node (lf 10537279621) (lf 70926889590897) (lf 10537279621) (lf 10537279621)) (node (lf 91277957943850287122169894) (lf 7379409277394614468624) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1044953874766045320) (lf 9372026949020989390894) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 15369543845)) (node (node (lf 11879587985) (lf 3293461) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091735) (lf 1080958476085461016) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085573325) (lf 8265042170506912530496) (lf 123709085573325) (lf 123709085573325)) (lf 132507192090799)) (node (node (lf 14832607389) (lf 3293521) (lf 14832607389) (lf 14832607389)) (node (lf 139100905971885) (lf 7896071240443822080028) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332287332377) (lf 9150666036628746534988) (lf 53332287332377) (lf 53332287332377)) (lf 1135043461982863588)) (node (node (lf 8265006124671624773776) (lf 3244417) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691421857) (lf 7527055302971760164908) (lf 106115691421857) (lf 106115691421857)) (lf 17114587351) (lf 9445854496202495295672)))) (node (node (node (node (lf 1204363) (lf 1153060609606975708) (lf 1204363) (lf 1204363)) (node (lf 1515687) (lf 900827139535339566) (lf 1515687) (lf 1515687)) (node (lf 1613893) (lf 9298023798844391161900) (lf 1613893) (lf 1613893)) (lf 141302345490641)) (node (node (lf 25840603750411) (lf 141304358904033) (lf 25840603750411) (lf 25840603750411)) (node (lf 8781505959233624260750) (lf 7896026197850478526480) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028331806735) (lf 1008905279020630068) (lf 61028331806735) (lf 61028331806735)) (lf 16712081641)) (node (node (lf 1243039680132481028) (lf 3309867) (lf 1243039680132481028) (lf 1243039680132481028)) (node (lf 16711622837) (lf 1008911876090232856) (lf 16711622837) (lf 16711622837)) (node (lf 8265082710607389065360) (lf 9298122889031309770816) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 8657969263)) (node (node (lf 122606218043535) (lf 3260771) (lf 122606218043535) (lf 122606218043535)) (node (lf 69823216705583) (lf 7600842271570151194654) (lf 69823216705583) (lf 69823216705583)) (node (lf 136354476007624) (lf 1080987063388209236) (lf 136354476007624) (lf 136354476007624)) (lf 140204444672243))) (node (node (node (lf 122887) (lf 141304358985919) (lf 122887) (lf 122887)) (node (lf 25841543503883) (lf 1135014321366990912) (lf 25841543503883) (lf 25841543503883)) (node (lf 1026932878448541828) (lf 8855274920576303972398) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 843877)) (node (node (lf 113811198713999) (lf 9482770506746634698944) (lf 113811198713999) (lf 113811198713999)) (node (lf 16174686353) (lf 927820693713305616) (lf 16174686353) (lf 16174686353)) (node (lf 1071978770998050958) (lf 9371810780636921724982) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8389484589)) (node (node (lf 118208171532423) (lf 3211583) (lf 118208171532423) (lf 118208171532423)) (node (lf 1126004373065261210) (lf 1080977167783411736) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 7986683991) (lf 9150503904843137646664) (lf 7986683991) (lf 7986683991)) (lf 1990771)) (node (node (lf 53330676293663) (lf 3375473) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691307167) (lf 864777995511398430) (lf 106115691307167) (lf 106115691307167)) (node (lf 1728667) (lf 9298276037806919712880) (lf 1728667) (lf 1728667)) (lf 2039929))) (node (node (node (lf 1138699) (lf 9408965512754617893054) (lf 1138699) (lf 1138699)) (node (lf 11879686315) (lf 1144037461594194016) (lf 11879686315) (lf 11879686315)) (node (lf 48933703852101) (lf 9150512897748741242926) (lf 48933703852101) (lf 48933703852101)) (lf 1925283)) (node (node (lf 10035389090458612408334) (lf 3244303) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 134702859493557) (lf 9298275985030361579536) (lf 134702859493557) (lf 134702859493557)) (node (lf 53331750395921) (lf 8265006138411358617658) (lf 53331750395921) (lf 53331750395921)) (lf 69826572574767)) (node (node (lf 10537361547) (lf 3211591) (lf 10537361547) (lf 10537361547)) (node (lf 139101174472891) (lf 6862900449926877265948) (lf 139101174472891) (lf 139101174472891)) (node (lf 1108007568621101206) (lf 9298167929425630068808) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 112434676557187077582389332)) (node (node (lf 88521357631633) (lf 3375481) (lf 88521357631633) (lf 88521357631633)) (node (lf 9371810785588483047582) (lf 9298086841542593069086) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6510338135) (lf 2097280) (lf 6510338135) (lf 6510338135)) (lf 136905775456473))) (node (node (node (lf 13758734481) (lf 70926889394241) (lf 13758734481) (lf 13758734481)) (node (lf 131404458762415) (lf 8264852992934283558928) (lf 131404458762415) (lf 131404458762415)) (node (lf 15772262603) (lf 7600878312461798129716) (lf 15772262603) (lf 15772262603)) (lf 909415)) (node (node (lf 7674638256168252850312) (lf 3227927) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135802505322663) (lf 1008901980485435416) (lf 135802505322663) (lf 135802505322663)) (node (lf 132505178595529) (lf 8265060184905422045248) (lf 132505178595529) (lf 132505178595529)) (lf 140203907735759)) (node (node (lf 34636831121431) (lf 3490135) (lf 34636831121431) (lf 34636831121431)) (node (lf 9298023808194401697964) (lf 9298023790048298139676) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 66526963769369) (lf 9372062994310682837068) (lf 66526963769369) (lf 66526963769369)) (lf 1135041812513980596)) (node (node (lf 1368227) (lf 878297594512916496) (lf 1368227) (lf 1368227)) (node (lf 141300197744801) (lf 9297942734051098345516) (lf 141300197744801) (lf 141300197744801)) (lf 17114587295) (lf 16980598971))))) (node (node (node (node (node (lf 90119) (lf 2072701) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 102265520603160) (lf 1368103) (lf 1368103)) (node (lf 141300197695649) (lf 7084387488397454164012) (lf 141300197695649) (lf 141300197695649)) (lf 70925010280481)) (node (node (lf 918828891648376964) (lf 116061638510497148659695712) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 131404458746027) (lf 6862972500923845558288) (lf 131404458746027) (lf 131404458746027)) (node (lf 5436448837) (lf 9297978767246163886132) (lf 5436448837) (lf 5436448837)) (lf 16577847527)) (node (node (lf 5704491033) (lf 3522841) (lf 5704491033) (lf 5704491033)) (node (lf 1107989974287310998) (lf 918833285130780696) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 123709085556937) (lf 7896134310629814681664) (lf 123709085556937) (lf 123709085556937)) (lf 131407411798191)) (node (node (lf 105014166282395) (lf 3293529) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738356244535) (lf 8855364982673246896156) (lf 35738356244535) (lf 35738356244535)) (node (lf 103972048106303450790821912) (lf 9298122896727891165262) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 69827109511223))) (node (node (node (lf 1089541) (lf 1153060609204125884) (lf 1089541) (lf 1089541)) (node (lf 1351817) (lf 1080959579020197934) (lf 1351817) (lf 1351817)) (node (lf 11953940565911115726917) (lf 8855446056262632734764) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 123709890896033)) (node (node (lf 81605370651179753903570950) (lf 141304224751809) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 7583834161) (lf 7896071233846752313360) (lf 7583834161) (lf 7583834161)) (node (lf 114912858300559) (lf 8855446060660679245876) (lf 114912858300559) (lf 114912858300559)) (lf 909419)) (node (node (lf 47832447000599) (lf 3227955) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638710399019) (lf 927851479636181016) (lf 34638710399019) (lf 34638710399019)) (node (lf 5839167571) (lf 9150666030031676768320) (lf 5839167571) (lf 5839167571)) (lf 141303419363537)) (node (node (lf 8191210140627843104910) (lf 3244397) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 96111964126363120197550110) (lf 9150368773764572102686) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1827037) (lf 8855446079352376918102) (lf 1827037) (lf 1827037)) (lf 136905775308983))) (node (node (node (lf 11208351879) (lf 140204578889967) (lf 11208351879) (lf 11208351879)) (node (lf 10994736881380318601226) (lf 1080976073842098252) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 6912925775) (lf 9150449847353957941294) (lf 6912925775) (lf 6912925775)) (lf 1594336947366314084)) (node (node (lf 113811198828687) (lf 3195139) (lf 113811198828687) (lf 113811198828687)) (node (lf 7718002743) (lf 9298086833846011674640) (lf 7718002743) (lf 7718002743)) (node (lf 44535523155985) (lf 927841584434233398) (lf 44535523155985) (lf 44535523155985)) (lf 7583932461)) (node (node (lf 963870386419851410) (lf 3375425) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 33539064438813) (lf 1080981565829988376) (lf 33539064438813) (lf 33539064438813)) (node (lf 135804250415315) (lf 8855365006862502707272) (lf 135804250415315) (lf 135804250415315)) (lf 16846332147)) (node (node (lf 53328528777233) (lf 3228021) (lf 53328528777233) (lf 53328528777233)) (node (lf 105015911243935) (lf 9298023791147809767454) (lf 105015911243935) (lf 105015911243935)) (node (lf 6510321749) (lf 1228822) (lf 6510321749) (lf 6510321749)) (lf 66528306077785))) (node (node (node (lf 1663115) (lf 70927023841345) (lf 1663115) (lf 1663115)) (node (lf 846773498580123812) (lf 1080943082922508304) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 119310502109321) (lf 8265105211006091182126) (lf 119310502109321) (lf 119310502109321)) (lf 958565)) (node (node (lf 11879456911) (lf 3440913) (lf 11879456911) (lf 11879456911)) (node (lf 134153036538020) (lf 819741997224149016) (lf 134153036538020) (lf 134153036538020)) (node (lf 101553901350691461298487368) (lf 8855364999165921312826) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 110621361578709332567834670)) (node (node (lf 6862900449933387776138) (lf 3424585) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139100906021021) (lf 8855220867485170778140) (lf 139100906021021) (lf 139100906021021)) (node (lf 48934106603545) (lf 8855365009061525962828) (lf 48934106603545) (lf 48934106603545)) (lf 112434676557187076642734132)) (node (node (lf 123708011454623) (lf 3219847) (lf 123708011454623) (lf 123708011454623)) (node (lf 70922862583841) (lf 8855446048566051340318) (lf 70922862583841) (lf 70922862583841)) (lf 8523604047) (lf 141303956185305)))) (node (node (node (node (lf 1204357) (lf 8389566525) (lf 1204357) (lf 1204357)) (node (lf 12282290311) (lf 774708756574732316) (lf 12282290311) (lf 12282290311)) (node (lf 9445602264933595545760) (lf 7527136367765052981292) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 106390194929471084095537184)) (node (node (lf 1171471) (lf 116061638501487749844697152) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 9150368766067990708240) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432133) (lf 8264979113515059462196) (lf 14027432133) (lf 14027432133)) (lf 7584161865)) (node (node (lf 3557007365) (lf 3293473) (lf 3557007365) (lf 3557007365)) (node (lf 3825655833) (lf 1135006070465789976) (lf 3825655833) (lf 3825655833)) (node (lf 123709085556881) (lf 9298086860234290741312) (lf 123709085556881) (lf 123709085556881)) (lf 9372026984762366017742)) (node (node (lf 105014166282383) (lf 3473761) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823350956087) (lf 9372026939125384740892) (lf 69823350956087) (lf 69823350956087)) (node (lf 136904298930391) (lf 9150666037728258162766) (lf 136904298930391) (lf 136904298930391)) (lf 69826975031351))) (node (node (node (lf 1122437) (lf 70927023726655) (lf 1122437) (lf 1122437)) (node (lf 1908913) (lf 1008908582051905594) (lf 1908913) (lf 1908913)) (node (lf 11953940565911115702276) (lf 9372062976718496792620) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 141302345375905)) (node (node (lf 81605370723245044522893318) (lf 141303956250849) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11879702673) (lf 7600959357463881646096) (lf 11879702673) (lf 11879702673)) (node (lf 131405532717199) (lf 9297996782744185028662) (lf 131405532717199) (lf 131405532717199)) (lf 16040943819)) (node (node (lf 10256777044239291973655) (lf 3178813) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 105016045559963) (lf 927853678659469336) (lf 105016045559963) (lf 105016045559963)) (node (lf 1089988771729391762) (lf 9372062987713613070400) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 141303419117745)) (node (node (lf 18144022470681) (lf 3162479) (lf 18144022470681) (lf 18144022470681)) (node (lf 96114251527134608588390430) (lf 7600878300367170224158) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1810587) (lf 9372026971011221946454) (lf 1810587) (lf 1810587)) (lf 135805189939383))) (node (node (node (lf 1677860873) (lf 140204310257855) (lf 1677860873) (lf 1677860873)) (node (lf 8633913991695816810658) (lf 1117005968225271886) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1468229558850879494) (lf 7600959373956556062766) (lf 1468229558850879494) (lf 1468229558850879494)) (lf 1876163)) (node (node (lf 7600842271574581174410) (lf 3285391) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 168232929935412) (lf 8265105194513416765456) (lf 168232929935412) (lf 168232929935412)) (node (lf 62128917192783) (lf 1080963973643927606) (lf 62128917192783) (lf 62128917192783)) (lf 13429788193594113032236)) (node (node (lf 2214797335) (lf 3178821) (lf 2214797335) (lf 2214797335)) (node (lf 95509714830349899919687708) (lf 1080987063388209176) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 135804250415255) (lf 1117002666804412488) (lf 135804250415255) (lf 135804250415255)) (lf 2007157)) (node (node (lf 53330676293649) (lf 3162487) (lf 53330676293649) (lf 53330676293649)) (node (lf 140200551833775) (lf 8855337962174994251806) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101305037) (lf 1556542) (lf 15101305037) (lf 15101305037)) (lf 113643749955257345633878072))) (node (node (node (lf 11476885643) (lf 70927023743073) (lf 11476885643) (lf 11476885643)) (node (lf 61027123585067) (lf 6420178585559972954128) (lf 61027123585067) (lf 61027123585067)) (node (lf 972891882211803272) (lf 9298167915131978907694) (lf 972891882211803272) (lf 972891882211803272)) (lf 15638241477)) (node (node (lf 114909770817679) (lf 3195157) (lf 114909770817679) (lf 114909770817679)) (node (lf 7986470967) (lf 1080950779503951896) (lf 7986470967) (lf 7986470967)) (node (lf 101553901350691461298454544) (lf 7527172407557188288576) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 110621361574202983892762670)) (node (node (lf 12684861595) (lf 3211601) (lf 12684861595) (lf 12684861595)) (node (lf 106115557073053) (lf 7896017197248293535772) (lf 106115557073053) (lf 106115557073053)) (node (lf 66526426882073) (lf 8855401037858544992332) (lf 66526426882073) (lf 66526426882073)) (lf 139104933028021)) (node (node (lf 864779649745649808) (lf 3506559) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 96718788228421268019740704) (lf 9372026940224896368670) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 17114603743) (lf 9445854497302812229816)))) (node (node (node (node (lf 1204359) (lf 141304224719069) (lf 1204359) (lf 1204359)) (node (lf 89464347826477860477239304) (lf 864786796906020910) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 1614019) (lf 8265006130714777223212) (lf 1614019) (lf 1614019)) (lf 123710025179345)) (node (node (lf 25840603766799) (lf 141304358969585) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781442908838841073806) (lf 7896017190651223769104) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1695823) (lf 9298059832039456702516) (lf 1695823) (lf 1695823)) (lf 16175145189)) (node (node (lf 1243022086335823876) (lf 3195179) (lf 1243022086335823876) (lf 1243022086335823876)) (node (lf 12953526455) (lf 1144014369366392856) (lf 12953526455) (lf 12953526455)) (node (lf 132505178546321) (lf 1144019866924777536) (lf 132505178546321) (lf 132505178546321)) (lf 9372026984762097385646)) (node (node (lf 105014032031895) (lf 3162467) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638576148527) (lf 6862972508620426952734) (lf 34638576148527) (lf 34638576148527)) (node (lf 136354476007638) (lf 1008923970718318676) (lf 136354476007638) (lf 136354476007638)) (lf 113038991888536552793096246))) (node (node (node (lf 13221798021) (lf 115457138711701987074490430) (lf 13221798021) (lf 13221798021)) (node (lf 8560118009300832780424) (lf 1008911880586788928) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 918844288368394372) (lf 9297978763947629002798) (lf 918844288368394372) (lf 918844288368394372)) (lf 9445746397716005126304)) (node (node (lf 113809185431687) (lf 9482770506747171700960) (lf 113809185431687) (lf 113809185431687)) (node (lf 16174686381) (lf 8855337954478412857360) (lf 16174686381) (lf 16174686381)) (node (lf 1071971074416656526) (lf 8855301946572114755638) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 8389533803)) (node (node (lf 118208171532435) (lf 3309885) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015911211163) (lf 113255335444504) (lf 105015911211163) (lf 105015911211163)) (node (lf 7852433477) (lf 7896125307828606435400) (lf 7852433477) (lf 7852433477)) (lf 1153054011731607728)) (node (node (lf 53328528793625) (lf 3285391) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115691372719) (lf 8855274911780210950174) (lf 106115691372719) (lf 106115691372719)) (node (lf 1826971) (lf 9372026976508780085344) (lf 1826971) (lf 1826971)) (lf 9150697582724241866934))) (node (node (node (lf 9731907717) (lf 9445881521099733975230) (lf 9731907717) (lf 9731907717)) (node (lf 1417261) (lf 1080981569252753494) (lf 1417261) (lf 1417261)) (node (lf 5436416069) (lf 927837186387722286) (lf 5436416069) (lf 5436416069)) (lf 1892547)) (node (node (lf 44532435656719) (lf 3350935) (lf 44532435656719) (lf 44532435656719)) (node (lf 7852236853) (lf 8855446040869469945872) (lf 7852236853) (lf 7852236853)) (node (lf 62127843418185) (lf 9150666024534118629430) (lf 62127843418185) (lf 62127843418185)) (lf 13429788193593710182444)) (node (node (lf 5973155865) (lf 3293509) (lf 5973155865) (lf 5973155865)) (node (lf 106115557187765) (lf 1117024657037197336) (lf 106115557187765) (lf 106115557187765)) (node (lf 999917878962176150) (lf 9371909869724328706120) (lf 999917878962176150) (lf 999917878962176150)) (lf 66528305913909)) (node (node (lf 87046201075363972919820304) (lf 3277175) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 9371810785588751548590) (lf 927828390294700062) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 14832738461) (lf 1949806) (lf 14832738461) (lf 14832738461)) (lf 136905775554745))) (node (node (node (lf 11611021445) (lf 70926889590881) (lf 11611021445) (lf 11611021445)) (node (lf 97318524510351) (lf 7526983229984559317008) (lf 97318524510351) (lf 97318524510351)) (node (lf 8560262142083443753096) (lf 9298276001523035996206) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1099005867796758692)) (node (node (lf 14027071633) (lf 3326229) (lf 14027071633) (lf 14027071633)) (node (lf 135802505339063) (lf 900815587817930776) (lf 135802505339063) (lf 135802505339063)) (node (lf 132505178595533) (lf 8855337980866691924032) (lf 132505178595533) (lf 132505178595533)) (lf 140203907735783)) (node (node (lf 990895282853224602) (lf 3342673) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139100905971869) (lf 8265006121918684200988) (lf 139100905971869) (lf 139100905971869)) (node (lf 48933972287513) (lf 9298239989218691383372) (lf 48933972287513) (lf 48933972287513)) (lf 9298276040563618513076)) (node (node (lf 1008911880453079184) (lf 3277185) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 141300197744829) (lf 7600842279266732589100) (lf 141300197744829) (lf 141300197744829)) (lf 14967038111) (lf 8523849851)))) (node (node (node (node (lf 1335435) (lf 1153060609606975676) (lf 1335435) (lf 1335435)) (node (lf 1368201) (lf 927837191689322542) (lf 1368201) (lf 1368201)) (node (lf 46734412161093) (lf 9371810775139363586092) (lf 46734412161093) (lf 46734412161093)) (lf 123709890961617)) (node (node (lf 43432789794827) (lf 141304358904001) (lf 43432789794827) (lf 43432789794827)) (node (lf 1450033) (lf 8855256889685120040976) (lf 1450033) (lf 1450033)) (node (lf 7449731147) (lf 1116991671688134708) (lf 7449731147) (lf 7449731147)) (lf 16175145161)) (node (node (lf 1243039680132513796) (lf 3326251) (lf 1243039680132513796) (lf 1243039680132513796)) (node (lf 16711688377) (lf 1080969471201902616) (lf 16711688377) (lf 16711688377)) (node (lf 8855378520966094717072) (lf 8855446067257749012544) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 7584211025)) (node (node (lf 122608365592719) (lf 3309923) (lf 122608365592719) (lf 122608365592719)) (node (lf 34638307647519) (lf 783713202218582046) (lf 34638307647519) (lf 34638307647519)) (node (lf 778333) (lf 1117024657037197396) (lf 778333) (lf 778333)) (lf 136905775538359))) (node (node (node (lf 188423) (lf 141304358953199) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 927851487487967304) (lf 58827831894059) (lf 58827831894059)) (node (lf 5839118409) (lf 9297996778346138517550) (lf 5839118409) (lf 5839118409)) (lf 942181)) (node (node (lf 96217938911371) (lf 9482770504547611443392) (lf 96217938911371) (lf 96217938911371)) (node (lf 8855301943827497320592) (lf 7896134284241535614992) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1712209) (lf 8265042165009354391606) (lf 1712209) (lf 1712209)) (lf 8389533797)) (node (node (lf 118209782210711) (lf 3244351) (lf 118209782210711) (lf 118209782210711)) (node (lf 9224227824150619963546) (lf 123151745450008) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973401623) (lf 9298077857433082495048) (lf 5973401623) (lf 5973401623)) (lf 7986913395)) (node (node (lf 18143888220177) (lf 3457393) (lf 18143888220177) (lf 18143888220177)) (node (lf 140200686117039) (lf 7896071241543333707806) (lf 140200686117039) (lf 140200686117039)) (node (lf 2056395) (lf 9372063014101892137072) (lf 2056395) (lf 2056395)) (lf 70926621139061))) (node (node (node (lf 2885804043) (lf 2105473) (lf 2885804043) (lf 2885804043)) (node (lf 11611234469) (lf 927820693310210064) (lf 11611234469) (lf 11611234469)) (node (lf 99135754527527676485861384) (lf 9298086850338686091310) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1990851)) (node (node (lf 82209907429036952849072136) (lf 3260687) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 134702859460773) (lf 810733698323546136) (lf 134702859460773) (lf 134702859460773)) (node (lf 62127843418129) (lf 8855301948771138011194) (lf 62127843418129) (lf 62127843418129)) (lf 62129856700463)) (node (node (lf 12550643867) (lf 3227975) (lf 12550643867) (lf 12550643867)) (node (lf 103916399665309) (lf 7084261378811794538524) (lf 103916399665309) (lf 103916399665309)) (node (lf 1108007568553951382) (lf 9371954905720602493000) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 112434676557187077582389300)) (node (node (lf 106113677910173) (lf 3424633) (lf 106113677910173) (lf 106113677910173)) (node (lf 9371806279240076607646) (lf 8265105202209998159902) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 6510338127) (lf 136905775325369))) (node (node (node (lf 13758603397) (lf 70926621089889) (lf 13758603397) (lf 13758603397)) (node (lf 131403519221903) (lf 8855148803294062952464) (lf 131403519221903) (lf 131403519221903)) (node (lf 15772278987) (lf 819754093865517108) (lf 15772278987) (lf 15772278987)) (lf 974951)) (node (node (lf 10403111059) (lf 3277079) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322647) (lf 1080959575597105176) (lf 135802505322647) (lf 135802505322647)) (node (lf 114912858284177) (lf 8855355995265201438784) (lf 114912858284177) (lf 114912858284177)) (lf 140203907735727)) (node (node (lf 34636831121423) (lf 3178841) (lf 34636831121423) (lf 34636831121423)) (node (lf 9298023808194401697948) (lf 9371810766343270563868) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 66526426767385) (lf 963883575726997582) (lf 66526426767385) (lf 66526426767385)) (lf 1135043461982748852)) (node (node (lf 1400995) (lf 864780748316999696) (lf 1400995) (lf 1400995)) (node (lf 106115557171361) (lf 7084360466799689891884) (lf 106115557171361) (lf 106115557171361)) (lf 9371954918370892693662) (lf 17114816747))))) (node (node (node (node (node (lf 141837671120900) (lf 8658067573) (lf 141837671120900) (lf 141837671120900)) (node (lf 12282355879) (lf 13086916632) (lf 12282355879) (lf 12282355879)) (node (lf 141300197630113) (lf 8855274919476792344620) (lf 141300197630113) (lf 141300197630113)) (lf 70925010214945)) (node (node (lf 918828892453732490) (lf 116061638510497148659695680) (lf 918828892453732490) (lf 918828892453732490)) (node (lf 131403384971407) (lf 7084333429808762830864) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249052440094493458500) (lf 9371765743541136310324) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 16040911015)) (node (node (lf 3556974597) (lf 3178785) (lf 3556974597) (lf 3556974597)) (node (lf 9076653869361651826838) (lf 927840484519739416) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 132505178579145) (lf 8265069192104676802624) (lf 132505178579145) (lf 132505178579145)) (lf 140203773452495)) (node (node (lf 88521357582479) (lf 3318163) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356244527) (lf 8265105201110486532124) (lf 35738356244527) (lf 35738356244527)) (node (lf 103972048137830297584074776) (lf 9371909873022863589454) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 66528440279127))) (node (node (node (lf 73733) (lf 2089087) (lf 73733) (lf 73733)) (node (lf 1908901) (lf 1144009973803499566) (lf 1908901) (lf 1908901)) (node (lf 11953868503918762827780) (lf 9150593961442522431532) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 141302345441489)) (node (node (lf 81605370723237347941498886) (lf 141304224686305) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7583703057) (lf 8855301925681393827856) (lf 7583703057) (lf 7583703057)) (node (lf 131406606508239) (lf 9298239976024551850036) (lf 131406606508239) (lf 131406606508239)) (lf 876587)) (node (node (lf 47832447049751) (lf 3277107) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094124075) (lf 109956800512024) (lf 4094124075) (lf 4094124075)) (node (lf 16309215443) (lf 9298239982621621616704) (lf 16309215443) (lf 16309215443)) (lf 141303419363505)) (node (node (lf 8191210140627843072142) (lf 3260781) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96114251527134608856891438) (lf 9297942726354516951070) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1810643) (lf 9298167937122211463254) (lf 1810643) (lf 1810643)) (lf 140204310421719))) (node (node (node (lf 11208417415) (lf 140204578889919) (lf 11208417415) (lf 11208417415)) (node (lf 102816082665643) (lf 963883580894396494) (lf 102816082665643) (lf 102816082665643)) (node (lf 5839118343) (lf 9298023799943902789678) (lf 5839118343) (lf 5839118343)) (lf 1892581)) (node (node (lf 6420178585566483398790) (lf 3219847) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 168229171806260) (lf 9371873810140984098832) (lf 168229171806260) (lf 168229171806260)) (node (lf 53331750412361) (lf 7896134305132256542774) (lf 53331750412361) (lf 53331750412361)) (lf 6778626093)) (node (node (lf 963870385950048390) (lf 3473729) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723570745373) (lf 1117010363385823256) (lf 68723570745373) (lf 68723570745373)) (node (lf 119311441748119) (lf 9150512912042392404040) (lf 119311441748119) (lf 119311441748119)) (lf 16443662547)) (node (node (lf 35736342700049) (lf 3277173) (lf 35736342700049) (lf 35736342700049)) (node (lf 140200551866543) (lf 9371810767442782191646) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510321741) (lf 1310752) (lf 6510321741) (lf 6510321741)) (lf 66528305946681))) (node (node (node (lf 10403045515) (lf 70927023808625) (lf 10403045515) (lf 10403045515)) (node (lf 1433647) (lf 1143993478645219344) (lf 1433647) (lf 1433647)) (node (lf 128107668971721) (lf 8855401021365870575662) (lf 128107668971721) (lf 128107668971721)) (lf 827461)) (node (node (lf 14026940559) (lf 3457297) (lf 14026940559) (lf 14026940559)) (node (lf 1098981675520925860) (lf 864777994168942616) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 101553310987325458780586000) (lf 8855446063959214129210) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 110620845065368920025317422)) (node (node (lf 1286173) (lf 3391821) (lf 1286173) (lf 1286173)) (node (lf 106115557138605) (lf 9297942725255005323292) (lf 106115557138605) (lf 106115557138605)) (node (lf 66526963769431) (lf 963882476215369804) (lf 66526963769431) (lf 66526963769431)) (lf 139104933028083)) (node (node (lf 106113677893777) (lf 3416479) (lf 106113677893777) (lf 106113677893777)) (node (lf 70922862567457) (lf 9150593953745941037086) (lf 70922862567457) (lf 70922862567457)) (lf 8523603999) (lf 141303956054201)))) (node (node (node (node (lf 1335429) (lf 141304224768245) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 864785697394393132) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9445602264933595480224) (lf 7600923344060025405484) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 106390194929471084095471648)) (node (node (lf 17043571204107) (lf 141304359002361) (lf 17043571204107) (lf 17043571204107)) (node (lf 131404458745999) (lf 9297942718657935556624) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832771277) (lf 9150449850652492824628) (lf 14832771277) (lf 14832771277)) (lf 8121032777)) (node (node (lf 5704491013) (lf 3326241) (lf 5704491013) (lf 5704491013)) (node (lf 4362543129) (lf 1008906378532012056) (lf 4362543129) (lf 4362543129)) (node (lf 132505178579089) (lf 963875879145603136) (lf 132505178579089) (lf 132505178579089)) (lf 9372026984762366017710)) (node (node (lf 122606352326799) (lf 3490145) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738356146207) (lf 7084324430306089467934) (lf 35738356146207) (lf 35738356146207)) (node (lf 136903762043081) (lf 9298239990318203011150) (lf 136903762043081) (lf 136903762043081)) (lf 113039213253971786519593046))) (node (node (node (lf 13221568645) (lf 69826975227967) (lf 13221568645) (lf 13221568645)) (node (lf 1515657) (lf 1080966176089964602) (lf 1515657) (lf 1515657)) (node (lf 125907840344261) (lf 7527091332868290822190) (lf 125907840344261) (lf 125907840344261)) (lf 9445746397716005191888)) (node (node (lf 87420906365067) (lf 141303956250817) (lf 87420906365067) (lf 87420906365067)) (node (lf 16174686383) (lf 900799095949033488) (lf 16174686383) (lf 16174686383)) (node (lf 131406606491791) (lf 9371783759039157452854) (lf 131406606491791) (lf 131406606491791)) (lf 16040943787)) (node (node (lf 10256777044238889312262) (lf 3195197) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 138001528627387) (lf 112155823800344) (lf 138001528627387) (lf 138001528627387)) (node (lf 64327403610181) (lf 9372081002112122585152) (lf 64327403610181) (lf 64327403610181)) (lf 1153054011731804368)) (node (node (lf 53328528793629) (lf 3211631) (lf 53328528793629) (lf 53328528793629)) (node (lf 96114251522628260181950494) (lf 8855256897381701435422) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1827027) (lf 9372081014206750490710) (lf 1827027) (lf 1827027)) (lf 9372063017957968363734))) (node (node (node (lf 4899151881) (lf 140203773386943) (lf 4899151881) (lf 4899151881)) (node (lf 8633859947400709554314) (lf 1117005970372755534) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1468229559387750406) (lf 8265042160611307880494) (lf 1468229559387750406) (lf 1468229559387750406)) (lf 1876131)) (node (node (lf 7600842271574581174406) (lf 3293443) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 168232929935414) (lf 8855401004873196158992) (lf 168232929935414) (lf 168232929935414)) (node (lf 53331750412305) (lf 8855401025763917086774) (lf 53331750412305) (lf 53331750412305)) (lf 13429734147099646853164)) (node (node (lf 5972893719) (lf 3195205) (lf 5972893719) (lf 5972893719)) (node (lf 95509714830349899919622172) (lf 1117015860944044056) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 135804116164759) (lf 1135017065582329928) (lf 135804116164759) (lf 135804116164759)) (lf 66528306159701)) (node (node (lf 87045020344130017658339344) (lf 3211639) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 140200551833759) (lf 8265060166213724373022) (lf 140200551833759) (lf 140200551833759)) (node (lf 16980386013) (lf 1605700) (lf 16980386013) (lf 16980386013)) (lf 141303956300021))) (node (node (node (lf 13624500363) (lf 70927023743041) (lf 13624500363) (lf 13624500363)) (node (lf 61026049810447) (lf 6715326490739862650896) (lf 61026049810447) (lf 61026049810447)) (node (lf 1044949476249731208) (lf 9150666020136072118318) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16443547845)) (node (node (lf 114910844559503) (lf 3227925) (lf 114910844559503) (lf 114910844559503)) (node (lf 7986405399) (lf 837764092583575576) (lf 7986405399) (lf 7986405399)) (node (lf 101553901350691461164236816) (lf 7600959383852160712768) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 140203907735787)) (node (node (lf 12684894365) (lf 3244369) (lf 12684894365) (lf 12684894365)) (node (lf 139101174472877) (lf 9297969746852769595420) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332287332425) (lf 8855446073854818779212) (lf 53332287332425) (lf 53332287332425)) (lf 136905641205941)) (node (node (lf 1008894837821505680) (lf 3178881) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115691421881) (lf 6862972516317008347180) (lf 106115691421881) (lf 106115691421881)) (lf 15101321375) (lf 9187586568371679461560)))) (node (node (node (node (lf 1335431) (lf 141304224719037) (lf 1335431) (lf 1335431)) (node (lf 1368229) (lf 878307492130979886) (lf 1368229) (lf 1368229)) (node (lf 1663171) (lf 8855301941074556616748) (lf 1663171) (lf 1663171)) (lf 141302345490649)) (node (node (lf 43432789811215) (lf 141304358969569) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781505959783715651726) (lf 9297969740255699828752) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7449747535) (lf 8855364995867386429492) (lf 7449747535) (lf 7449747535)) (lf 16712016101)) (node (node (lf 1243039678521868292) (lf 3244331) (lf 1243039678521868292) (lf 1243039678521868292)) (node (lf 16711622839) (lf 1080966172666970136) (lf 16711622839) (lf 16711622839)) (node (lf 132506252353681) (lf 8265105220901695832128) (lf 132506252353681) (lf 132506252353681)) (lf 9372022478413690945710)) (node (node (lf 105014032031887) (lf 3195235) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576148511) (lf 7084333437505344225310) (lf 34638576148511) (lf 34638576148511)) (node (lf 136354006221000) (lf 1080981565829988436) (lf 136354006221000) (lf 136354006221000)) (lf 113039213253971785714155574))) (node (node (node (lf 1105927) (lf 141304358985975) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 1008913531800387648) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 7084387489496965791790) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9445746397715736690848)) (node (node (lf 96217938927759) (lf 9482770506747171700928) (lf 96217938927759) (lf 96217938927759)) (node (lf 12953460881) (lf 7896125277042280857616) (lf 12953460881) (lf 12953460881)) (node (lf 8781650092566125297806) (lf 9150449851752004452406) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7584178253)) (node (node (lf 118209782145171) (lf 3326269) (lf 118209782145171) (lf 118209782145171)) (node (lf 138001528610987) (lf 963883575726948376) (lf 138001528610987) (lf 138001528610987)) (node (lf 102762974726248130400632900) (lf 8265060189303468556360) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9445818464106941382832)) (node (node (lf 35736342749201) (lf 3309935) (lf 35736342749201) (lf 35736342749201)) (node (lf 106115691372703) (lf 9297996769550045495326) (lf 106115691372703) (lf 106115691372703)) (node (lf 1728715) (lf 9298276029010826690656) (lf 1728715) (lf 1728715)) (lf 9372063017957162926262))) (node (node (node (lf 13490004101) (lf 9445881521099197104318) (lf 13490004101) (lf 13490004101)) (node (lf 4094009387) (lf 1080987066810892384) (lf 4094009387) (lf 4094009387)) (node (lf 5973286981) (lf 8265069182209072152622) (lf 5973286981) (lf 5973286981)) (lf 1892515)) (node (node (lf 10035244966473436872712) (lf 3162383) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 958517) (lf 9298239956233342550032) (lf 958517) (lf 958517)) (node (lf 44535388905489) (lf 9298239977124063477814) (lf 44535388905489) (lf 44535388905489)) (lf 1957999)) (node (node (lf 84628054252200188107210760) (lf 3342661) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106115557187757) (lf 1135039055815114776) (lf 106115557187757) (lf 106115557187757)) (node (lf 9076798002144061571222) (lf 8855446071655795523656) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 68727329300565)) (node (node (lf 87046201075363972919787536) (lf 3309943) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 9371810785588751548574) (lf 7896134291938117009438) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 16980353181) (lf 1998964) (lf 16980353181) (lf 16980353181)) (lf 141303956299993))) (node (node (node (lf 13758505093) (lf 70926889590849) (lf 13758505093) (lf 13758505093)) (node (lf 131403519221931) (lf 7600770206279531741200) (lf 131403519221931) (lf 131403519221931)) (node (lf 5302231115) (lf 9372080992216517935150) (lf 5302231115) (lf 5302231115)) (lf 1892455)) (node (node (lf 14027202705) (lf 3162391) (lf 14027202705) (lf 14027202705)) (node (lf 135802102669463) (lf 918829986595848216) (lf 135802102669463) (lf 135802102669463)) (node (lf 114912858316945) (lf 9298059838636526469184) (lf 114912858316945) (lf 114912858316945)) (lf 132507192058063)) (node (node (lf 1302559) (lf 3490133) (lf 1302559) (lf 1302559)) (node (lf 139100905906333) (lf 8855301932278463594524) (lf 139100905906333) (lf 139100905906333)) (node (lf 66526426865689) (lf 9372026965513663807564) (lf 66526426865689) (lf 66526426865689)) (lf 1135043461982863540)) (node (node (lf 1008911880453062800) (lf 3309953) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115691389089) (lf 8264925065921484406828) (lf 106115691389089) (lf 106115691389089)) (lf 17114587343) (lf 17114833147)))) (node (node (node (node (lf 1597579) (lf 9445872513900345000124) (lf 1597579) (lf 1597579)) (node (lf 1908903) (lf 927848737299611694) (lf 1908903) (lf 1908903)) (node (lf 55530505183301) (lf 7527172396562072010796) (lf 55530505183301) (lf 55530505183301)) (lf 141302345474265)) (node (node (lf 43433863536651) (lf 141304358772929) (lf 43433863536651) (lf 43433863536651)) (node (lf 4362477615) (lf 7600896307069098344464) (lf 4362477615) (lf 4362477615)) (node (lf 7449731087) (lf 1144013269855010868) (lf 7449731087) (lf 7449731087)) (lf 16712016073)) (node (node (lf 1237015) (lf 3457327) (lf 1237015) (lf 1237015)) (node (lf 1116998273120780468) (lf 1135012667535654936) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8855446076609906966672) (lf 9150593972437638709312) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 70926084202577)) (node (node (lf 7010483411371519295630) (lf 3342691) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 69823216672815) (lf 7895990176750040891422) (lf 69823216672815) (lf 69823216672815)) (node (lf 761931) (lf 1135039055815114836) (lf 761931) (lf 761931)) (lf 140204444672215))) (node (node (node (lf 9597689991) (lf 141304358953151) (lf 9597689991) (lf 9597689991)) (node (lf 10994736881380318609451) (lf 1008916278633300040) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 6912860233) (lf 7600923345159537033262) (lf 6912860233) (lf 6912860233)) (lf 876647)) (node (node (lf 113810124955787) (lf 9482761497348356702400) (lf 113810124955787) (lf 113810124955787)) (node (lf 3959873589) (lf 8265069165716397735952) (lf 3959873589) (lf 3959873589)) (node (lf 44535523156041) (lf 918834385179476022) (lf 44535523156041) (lf 44535523156041)) (lf 7584129069)) (node (node (lf 118209782145159) (lf 3277119) (lf 118209782145159) (lf 118209782145159)) (node (lf 1126003273486385306) (lf 131948912214040) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 65426915254295) (lf 9371864833728054919240) (lf 65426915254295) (lf 65426915254295)) (lf 958579)) (node (node (lf 35736342732825) (lf 3482023) (lf 35736342732825) (lf 35736342732825)) (node (lf 140200686117023) (lf 8265006123018195828766) (lf 140200686117023) (lf 140200686117023)) (node (lf 1663131) (lf 9372081028500401651824) (lf 1663131) (lf 1663131)) (lf 66528440393817))) (node (node (node (lf 1171595) (lf 70927023841401) (lf 1171595) (lf 1171595)) (node (lf 12684992683) (lf 79170474541072) (lf 12684992683) (lf 12684992683)) (node (lf 119311039013061) (lf 9371873826633658515502) (lf 119311039013061) (lf 119311039013061)) (lf 1990819)) (node (node (lf 10035389090458612408328) (lf 3293455) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 103366442524836) (lf 837755296490422296) (lf 103366442524836) (lf 103366442524836)) (node (lf 53331750363153) (lf 9150449853951027707962) (lf 53331750363153) (lf 53331750363153)) (lf 69826438324303)) (node (node (lf 10671579275) (lf 3260743) (lf 10671579275) (lf 10671579275)) (node (lf 139100906021045) (lf 7084324429206577840156) (lf 139100906021045) (lf 139100906021045)) (node (lf 1777753) (lf 9298239987019668127816) (lf 1777753) (lf 1777753)) (lf 112434676557187077582258228)) (node (node (lf 123705863954589) (lf 3449251) (lf 123705863954589) (lf 123705863954589)) (node (lf 1581121) (lf 8855401012569777553438) (lf 1581121) (lf 1581121)) (lf 8523620447) (lf 141303956283609))) (node (node (node (lf 13758734493) (lf 70926621089857) (lf 13758734493) (lf 13758734493)) (node (lf 96218744414351) (lf 9297870661063897497616) (lf 96218744414351) (lf 96218744414351)) (node (lf 13893197963) (lf 8264961099116549947444) (lf 13893197963) (lf 13893197963)) (lf 843815)) (node (node (lf 14161207443) (lf 3293463) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 1144009971319816216) (lf 135801968320663) (lf 135801968320663)) (node (lf 132506252353743) (lf 9150503900445091135552) (lf 132506252353743) (lf 132506252353743)) (lf 132507191861423)) (node (node (lf 34636696838159) (lf 3211609) (lf 34636696838159) (lf 34636696838159)) (node (lf 9298023808194401632412) (lf 7600959364060951412764) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 103972048137830297584173128) (lf 1080977167783460942) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 2023543)) (node (node (lf 12148121765) (lf 1080953530431176720) (lf 12148121765) (lf 12148121765)) (node (lf 106115557105825) (lf 8855247897879028072492) (lf 106115557105825) (lf 106115557105825)) (lf 1843297) (lf 17114816699))))))
set_option maxRecDepth 524288 in
private def p529709 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dea79dc7b11bb11ebe32586471136189c3d78dd30a76376279cc4cd098234e279bc7af1bb13cd6352871b10161b323dac7b51bb13cce16982cc9e6319f42264f2f8d4e08fa796c3df0759211e33d88469e5700ec02e80069e53054c2c04e018e821912386cdd50e1a376a1e2c3c51b99051e0a38dc4908f127c70043b1876237323dbcdd9108e3732219c039000d0fae2198dce87d3003400d808084230fa410883ea817b030405e80228087010c02f80228f67194432c87ae8e4b1ecc32987b68e1b1c943864f2788d2125c6e84f25896216dc2a94f23892a1124225867b007637542558dc2828b17ec2f9814484a70c7444c840a82b7056c0ae82529e43089c11682649e3f089411582649e3b1a7427d87330de21bdc3304f1b828a371278ccf191ae622046b74f1990fe220c6b84f179e2e36f44388db09e2f22044358db49e2b05dc0668dc31e2a2a2c0508ac09e2b025c04a8c5898b705dc0668dc318b62b0c0508a8c98b7025404b8c5a828b051400a814884a337240fe82509e270d2c788c92113c624b276ac0391da90a0e1418dc29d3f18f431d87bb0fbe3a7c3c84f0f8b2e14142ca4f0d8832151c3a3852c9e170ac420943b387663732784c6150a96164a783c73f1bd70b5c6f54f0591aa24aa781c2550d9d3c064a789e512fd0fd61fa8dcc9087210c6ea4eff918625324e2c9d31389238646a88e091bb3bc43b048cd919a237277ec3330662170a77dcdc300be020277cc70d1ba939e673c8920923b235448e4ef78bda3b3a77ac91513ca26ba3b9c5d30ee51fb64f2893a8fd31fa411887ec819303246e14ef38eb63bc64a989b5138d3a6674c88f68e6b1cd4116872e9187230c4904eef92561d7446a89ca830b06146e34eed93c62532775c9d312493ba646e8ee7936a24fa772c0030d4e095c12149a7919a269a771ce57139d3b8646689189dbf24944e989169dbb180c0e8432b86563722769c327048537ae6f58ed305953b6e39f82d505953b666e481fd049d3b5e3a187cf0f613b560bc81289da7249c4da899a84bf097c6e54ed193c623da071c0e31b853b3e2e6862e9d9b202c765c2570da53b26297866908493b1e39e87bf0f1d3b1633d84970e3e38aa761c71d0d4a1b8a067c4ab0e4a033a760c3a3073e04c2067c6850e2903360668013019d3afe0bd812a9d7b1b3c75dc91313c6268223dc47b08f21c5a6adc8a91166356a75bceb704ae3ae61438dc89d6f095412b8dc900be07f4357824e95b72b6c3cf8ad09d6b099c13587110d5e3722741ce8301493ace3008eb18e4213924c2c67b0d4a1c7437348d191a2261247fc8ff130e275a45dc8bb1bb522f645e8dda9cef39dc4ae4eaf9c26265a743c67b091a374424b8e871c521132756c9e312b127de445890d130e27da755c1d711ee278c4834971936a25c2754ce2909cd23ee47d89d312793a9e70f88fc8fa71f4c6e94ea586420ca46e482871cd93a8e4b588d793c6235a750c1fd00c6008a74fc82b1bb53a762c28e9b92b23a664f1897c9087210c6e64e9792c21914468899c9d0f12347434e95882a122c03284808a07140c07d4e938d3a13ec2394e9191b63a3e4e9895c91bf237c4c389b69d1b097c6e58665101a0b543ae4e8b8e4a3742744c6cf0d96095440283809ce7105439d873f1ce53a1e6e8871d1cd13a1600186a9048939860fe8e609d07236c740c9d311f539fe097890191aa2402739ce731bad1ee63dc8dd89cfb03cc15a80809cf719b433982349cf3278c4e04e7793a626c2706c06304be383273ac9291caa04ba720c73f1c8139ce33786609ce3120c3654e4d8d0a3932737c5031ba139b60fe8e629cd7105421d4e69890612342748dd09ccf000c12a8e658d4e090a731c0630d5e094a730c06304a5397e39e8665118f231c4cb86449cbb03d424680829cb71d041674e5991f2395e4f289229cab234447f4e539bb21a1442587b90cb21c5a728c9e31225393e46888de9c9b212c38b4e4b85a6053c08d4df5829e37d2724c3230591391e0a7853d025d391631e863b0a761e62721c2f10261390616a82cc9c7f245471ec9e511b138ee22c8499089938be7178dc49c7318043e0857e9c6f09446e44e3593ca2452719c2d7059938c6071818d03e91f5e31e832705990fee1fd8dc689731f5c6ec44b5896a16c425c4e2f8086370a716c1250235234e46a88d29c5711342728e2992b2278c4b54e259c4a389c6c5887f1a0d389e43e88831a1538966c68d8911023422711c7991c43275470fc9b512bd38761278dc887b70f6c6e64e1b8ee6375a023c0471b8938666e28dcd1b8e06240fa462b8c56371a70bc8bb0b2222da70ac9151c2727944ad4e1187c620241a54e0f84a63722706c32b0495382e0a7802b0a62045a704c0251c0f14c4215479785a604523c9c7930c821e5a702c415086a174c4114e038cfa1264700c03b089937fe229845f1ba619f401d853b089d37f631d863f0da537ee31e86430da537e6229845f1ba2125c2244df78e7a0b5c17682ca9beb14f40954df38d4a1c746ee4df18066378c0414def83fa099c138824f00d2370a6f6c6a904da1bb26f5c73f0c8937a60fe833100da09426f3c04301da061c0644de584da0c9411f4de381a6039c07a8dc31b8e09c4055c17d015302a400280aa9bc3120c6efc0e70a3d377633384850d95) (ReplayFast.packedGroup 6 0x37340ce8dc28c33374c30c8dc6831f371c0c78dc2894f37542538dd08c37376c30d8dd08c2f376c30b8dd28c2b374c30a8dd08ab3047c3bf855f0ab1209642e874d06862092410c85d06862082411c3430e9a208a0f3c1e71b8d07a60f48dc6816f02dc6e140b38166370a0f0c1e11b8d03ee0d584bd011a03ea280c5011ba103a66e380e91b8513f627e8dd08a2f145c6e840af815e370a28ac5151ba103d66e380f51ba1039e6e180e71ba103c60788dd0816302c46e14e179bb6385c6e943d787ae37321eec3dd1b990cf61a18383046e0cf21a0c383046e0d020bac343035605d219dc38306860cea383c7071ba91bee37d8dd48def1bdc6ea44ad9baa12b46e144af9baa12bc6e1470b8e163752062c0c51b851bfe37f8dd48e131c246ea44b3811a12f425944bb8dae023425d44b7811a1b5c25e84b68187030c6e144b18dae12f425840b98172370a05ac0b51b8502fe05f8dc2817702ec6e144a59b8612946e844a99ba212a46e140cb8196370a1ecc3d91b991c3e3878dd48e271c4c6ea47178e2e375238ac7151ba903360668dc28497092c6e4424d849a37226f1cde31ba11c963928dd88f571eac6ec47ad8f5a37623cec79d1bb11e863d08dd88f531ea46ec42f79bb20bdc6e243058efe047c1c18304879f0f3c6e641398272371209fc13f1b890c0e3bf838306050c2608f83830efe0c2217acdd905ea37321e1c3c31b990bee6ec82fb1b990f2e1e58dcc87830f046e643cd879a373209bc1371b890ed61da8dcc916f22dc6ed40e181c2370a6f8cdc71b8638c46e6418d9b9a371c0c68dc2851f37346ea828f1b8512ae6ea8dc309563742022c0451b8500fe01f8dc2860f0e0c3bf811f060d0c0608f838306010b7e1a182de85c71d3417142e186861d3417044079bb6101c6e3472d9bb61cb46e843f99b8e0fe46e643ff9b960ffc6e3427d9baa09f46e140eb9b8e03ac6e143f19b960fc46e6427b9b9a09ec6ea47299baa1ca46e840f381e6371a07ccdc701f23742077cdd101de370a072c0e51b8510066ed84011b9503de07b8dd084f3373413c8dc284eb372413a8dc29bcf37446f88dce917322e46ed47758eea375a3bdc77b1bad1df63be8dd68eef1ddc6eb437f86fe372a1bec37d1b950dee1bd8dca848f091c6e4426184c2372a12ccdc904b2372a12dc25b1b91098e1318dca84bb09746e44265868608dc13242e586861d34172435f86be372a1b9c3731b950dd61ba8dca86d30da46e542e786861d34173435d86ba372a1b3c3671b9506466e681911b8d06160c28dcc87fb371c1fe8dca87ef371c1fb8dcc81c7038c6e341db83b6371a0b7cdcb02de371a312cdd10c4a371a316cddb1b8e18b46e846299b8e37443148dd281db371c6e180ed1ba11fbe6e38dc51b86379c6e845958b2a374a0a0c1411b89050e0a18dc4829305246e244738abe1d343bf87ee88df157c25e84728837106c25e846e8ceb1d3420d867488e3157c20d847088d7157c25e841b08d511d62af841b097a11d22c9c5931ba538161a18dcf0e9a3812290c5211ba1166e2cd8dd28b2f165c6e94437886e373a21ac4351b9d10e621c8dce8d071a0c6ec46859baa1a146ec46898d123762343c6871ba91d0e6eb87431bb1212e6ec8dcd109637522a6cdc51bb215346e942fd9b8a373417e8dd88fa7375c3e98dd88e231c446ea451f8a3e37426efcdc31bbe37426f0cdc31bc2374228ec51d1ba113d627a8dd089e713cc6e844f789ee3742278c4f11ba114362868dd08a17142c6e8450f8a1e3742248c4911b9d122e2458dce8a1314246e8448989123742249c41b097a124a217c42f1b9d12366e7848d1ba1141e2838dd08a0b14146e8485990ba1b5c3bf838310b112d604686d7097a12d2024c11f011a0122236c55f097a106c2364de99b9637a46e4432b9b960cac6e646b18d623722141cdcd0506372212fc25f1b910a166e68dd5050a3722357cdc90d5e3752124c2491b9101a66e180691b9107f60fe8dc8805f00bc6e744318862373a019c0331b9d19be6eb866f1b9d105620a8dce9bf3373c6fc8dd29bdb20bc6f642878016002414384ab01953e2e18a81f49f1300f422b8df51ddb10ac47bceed11ed3e1e22b853b1ae13e16291851f08a612547b54f83905e039c6e182710cfa127c37688df1bc53e060bd814d02513dfe10382929dab053476a4f7d892a19f42a084509e9b19e441786e4818f002c00480c702ee3d327bdc2671ef3031c6e14f7785ae23d47b0811c9eeb278c4754f7386260b9a7b8ce790ec523d639f82d70595235646a88f48f6317c42ae84b110961ec26b8c42b1ece3c8a0a5c14b1b89309e43688671ae21b146134f6f88563d9c22448b5916a376a7b6cdd30e321c6c29186271bb53dae2158f69889a3d9e756894c9ecb20347a04f6391aa258a7b0c8c311d516662cc8dd29ebf0c9c11f4f5d81a602a27adc00f0016099c1378e1c9eb3045c0978ed111d53d5e01c814d1eab05e40954f538cf23b0a758c4851d613d4601e85411d7f053475f4f4f892e26127a6c03d02613b5e76b8dd89e9710b4215848308ae146c3138dd2849f003c0058281049d3d264058f4287030e046e54ecd8d4e3b327a3c03d1e8b05340bd82eb02510bce17c82f304693d0e352871b0d953d0639f82d70ec639e41664f3f93c6230279ec80b07ce)) (q (ReplayFast.packedGroup 6 0x3a1c6e74e6b9cd6373a72ecdd11b8e39746e74ea19d42372256dcadb1bb139ee73d8dce9d6f370c75b8dd49c9b37346ec8e4d1ba93ad675a8dd49cc737247318dd49cdb37247368dd49cc339846e44e0d9b9637247068dcc9ce739cc6e74e899d12372a746ce8d1b9118e62af81ab10ba12f431c41df83be371a0f1c1e31b8d06266e38dcd031237120cccdc51b9a06646e14133826637120c3cdc71b8a061c6e1463590ba12f40d586348c5f157c42e84bd0c5d18ce42e81ab0abe18ca31bc1ab0abe217425e863690ab21743bf838310a9068e0d5811f0706068a318c55f035612f431841a9823e0e0c04681a8834306ac08f808d0341069e0d5811f070602340d346239ba2188c6ed46219ba618846e3461f9ba6187c6ed461d9ba618746e841ed83da371a44dc89b1bb5224e4498dda90a7217436b83830efe214a42dc6d707061dfc42d485790ba1b5c1c1885690a3217436b877f10a10f261e48dcc832737140c98dc2832b37340ca8dc4832f37340cb8dc28303371c0c08dc48307371c0c18dc29077376c41d8dcc906f376441b8dda9073376c41c8dd4908b37544228dd880df01bc6e4406d80da3722035c06b1b85019e0338dc28663372c1988dc8866f372419b8dcc866b373419a8dc8865b37341968dca865f37341978dca8667372c1998dc88dfb1bf46ea40c18182370a1e8c3d11b990f1e1e38dcc8a9f37642a78dc4827b04f46e245459ba615146ec47a78f4e37623cfc79f1bb115763bf811f0ab916362c68dd28b17162c6e945479ba6151c6e2413b827637122a9c55f0efe154a2abc77f0abe047c2ab4555823e157c2aa455b8abe047c3bf855a87ab0f546e647f38abe1d3442e87f28fd721743bf874d0fd51fc642e877f0abe1fc244bc8971bb5228e4518dda915b22b46ed47a38f4637623d2c7a51bb11fa62af874d0efe21743f4479b8f3637622c8c5911ba5163e2c78dd28e8b1d146eb47478e8e375a3b6c76d1bad1da63b48dd68fcf376c3f38dd28fbb374c3ee8dd88fb337643ec8dda85b7372c16d8dd68fc3375c3f08dda8fab37643ea8dd68fc7375c3f18dd285bb375c16e8dca806b00d46e74293870608dc36b829285230e0c046823705211cde42e86d7097a1cda14cc6d7011a0e0c14c42958dae08dc0468294852f1b5c1c18237011a0a5a0b5c16b1b8d0d861b08dca82e305c46e3417382e6372a0b6c16d1b95223e4478dda914f229c6ed48919122376a408cdcb1022376a40fc85d0e9a0d0c40f48139b96204c6eb480f9bb6203c6eb47678ece375a1b2c3651b95205e6e58ddb102e375a40ccdd71032372a1bbc3771b950d8e1b18dca826b04d46e240ff81fe371207ec0fd1b890de61bc8dca8ef31de46eb41a5835602341c181a4833f06ac08f808d0706067a140cdc90502375213fcdc904fe370a17ccdcd05f2371217fcdd905fe3712146cdd5051a370a145cdcd051637523edcdd30fb637623e8cdd70fa23762020c0411b8913e627c8dd08a27144c6e844659ba611946e744699ba611a46e844679ba6119c6e844639ba6118c6e745118a2237426ffcdd11bfe373a3a5c74b1bb11d263a48dd88deb1bd46ea473190ba1b5c398473590ba12f436b87348e73217425e873889f713ec6e844ff89fe37423b5c76b1bad1dc63b88dd68edf1dbc6eb466b8cd6375a338c6711bad19ce3398dce8cdb19b46e7443b8876373a247c48f1ba1018e0318dc880bf017c6e146818d02375237cc6f91ba91c9e6ea87271bb509de6ea82771b913a2e6ea8eb91b85210e4218dda894737542518dd08de71bcc6ea46f18de23752377c6ef1ba90a6e1c1808d046e1b5c14d433f846e0d0c19f4339846e0d0c1c183389bdf37bc6e442899b9a0a246e14101823e0402230cdcf08c2374222fcdd31ba2117c6e7472f90ba1b5c25e872e8e671b5c25e8732903721743a6881a903b21741a1874d10391c163828dd48e071c0c6ea47018e023752356c6ad1ba91aae3558dd48d671acc6e4441390ba0d0c0d58412876f0edc6e6436d86da372a1b7c36f1b950d5e1ab8dca882321740d58383082122be4578dda916322c46ed436b86d6372a1aac3551b950efe1df8dcc881721741c18343081507760ee8dc683cb07946e343b9877237321f7cdcb07de373244fc89f1bb5226644c8dda86b70d6c6e5440983560e0c1a18408881b21740d5838306861032207c85d07060d0c0d5840e86e30dc46e541eb83d6371a1f9cdcb1b8e0fcc6e6435986b2372a44ec89d1bb50eee1dd8dcc880b376c2028dc6916722cc6ed48ab9156376a452c8a51bb50ef61de8dcc83e307c46e341f583ea371a0f9c1f31b8d07de0fb8dc683df07bc6e345238a46374228cc5191ba1146e28d8dd0915322a46ed48bf917e376a41ecddb1baa20f46ec4895912a376a315cddb0c56374a450c8a11bb5100e6ed8dc70806372a395cddb0e5637423e7cddb1bb21f3c6eb47df9bb6374c3ef8dd6902b376c40a8dd68fcb376c3f28dd2907f37346ed883f1bb112e66ed84b91ba50fee6ed83fb1b990fd66ed83f51b9538c66ed8e8b1ba9189e6ed8dd30c4e37421e9c3d31b9903460688dc28a9337642a48dd29083376c4208dd4909337544248dd88a97374c2a58dc48317371c0c58dc4833737140cd8dc28aa337142a88dd8909f37544278dcc909b37344268dd8833b) (ReplayFast.packedGroup 6 0x124061413b8182014460a84df09a62a0c606813980f23752060cf0f018204e4601830d0276304c3c5823d00a230541508157009a167e54181db1ba90a862ed89051296264c7a540c19e1e1e2c11e8051182a0a846058f7301da030c0608a83181e2fc40268f830bba238c47489eb129625a44c9860b0b3e171c2508c0d0dba141c60b4f738f160a8460584691e1e08f40098009009208245f88dd503b62a0c04c8c0f09e2021242dc8c5000d0a863c5805108a6164c7b9804f08a63c3c3c5823d00a230540048c111baa3c7c2e2815903b617545418f850c1626344df88e7137a3e0c15084b90f3e1f4c60e88631836042c412837517f90a862fa81a91506114c60a855d0b7216dc42d8c1d05422fc41e58f7e85430a8404c8c0f09ea12ec60b868d10da1c8a7c1c0c101ba0a845f8485b9f06216c0d4885509563e1e71885209f0b17d42ef85dd183a303c3cf80c303523e0e1e78f7f85de300a7b9c4530f1601442cd48419082001a7b6c7cb1316277c4ee4f4b8c163c9e2e28c109e4b1db45fe4f238fbe3c8629a8c109e1f014411e88cf81ea07d2420ce1311891e2e0288c150e2b15cc608423d80a230540da8b8f047a05442b4813b182508f60288c1503822d7c0e48a8300f208f2389c7150ca21c4a11ec051182a07245418009047a303c27e8f1e8847305c60686c1183508f60288c15036a2e3c0e08b5f02b2072454180b3092a08f42118519093e38c2211c0b30a2a127c2108c1d117a12e42c78c130a821e3409c8c02884321040d28842847b30340288c15036a2e3c0e08b5f02b2072454180b3006e004c0048a0f18223c7c28a845f093e305c210842310da21f460e8c190bf6163c0d081a5182604e442583d1079211146018bf1180a092c3c5809f047a19144ce8781930e233c003405180123c8402885130a1a3c7a028cf0f1e4201443c080fb05760ab460b8bf11b8617bc6ea85d100f218c4606853709aa302a6e1cb8f02fa06b40508b5f181e17442f586351b853c3e7908f0f182638bc0598123171d3c863c08a83037a06c45af8b8f0ba217bc79080d50c62030c29b8c0f0996302a790cf0f1826004c00480850a0a13cc605843d181d3c3e3c0814d00123c3c2c58f1f1baa1e0409d8b8f036201e45414f1f981630445088c0d083a10d2787c5e90f02002450881511c5e04ec5c7817d036206b45418b5f0ba218c431985010a2614346078c0b093e115c42184370c8e192438647819e1a1e04717814f1e1e304c0048a110c5618a4310858d0b1630446ea8c19181611543c3866f0ea2306c412816e9e1f3c343c08e2f02462e3c0ef8dd49e1b07a46eacb5f13db041460847878b1610e23c0c01300122a0c3c38781171e021404b8c0f0bd6278623c84b28f0f2a0c00980090f0e303c04b8b8f03be02024bbc57518211e1e3148009142213cc27c8c0b08ae10d23c0c0130012077c0f180808bc713cc60a45cb9c621bd44318c1c811b0aec046453788a6162c2c88dd518222bc460c853713da172c60d87511e1217b431a85d1020a2d7a2e5cc190b9e18d42d985ed0bde3c245c78755103e06b45fe837516bd14de2c88af108a637542c58c170e42306460b868b0622304c60885250bc61f344f0899112ee3c24449883d18361e1c3c085cb0d6a1b0435e85370c8a0424785c99d085225564c389549e1330646098c1d0f061a146ecc7431e6d178e60c8c170d16304c29287510eaa306c5fe8893183a178c3c187250d0a1ecc3e583130e1e276c10389eb12f227a42a18301106937566058af10b22162c6ea871d182d375e01e844c9bab1a744f6873705762a0c0de81b116be2e3c2e885ef0c6927b660c8c131822229c44d8c1b183a1d443c187431e6e191c70d4753971e17ac0d881ad1b862a0c5af8c170ba2226c4568631183a30643a98dcd13da162c60549ed88a627b26e6cb8f1b9a304a4f6c2bb14221ccc34a807300f210dc4bdc48518191d4e4568c1906222e3c44d8c1d0bce229c60d87f50dfe20cc1ec89ed13d226444f5897b13b63754605868f0f9a1d4c406835d17f937562f3858b1822304c29281230f06150a6e1c5eb15e22e3c0d68b5f0ba218c40d88dc3108630746ea84d51816162c2c88c131b9a30626eacb5f1506374603c8c0c9b872bc45c781b11b862a0a6e6c1230f06372617e8f1a9b8f15a46094dc3836a305438e85008f6311e425842879baa37246e182871ba11d367c38dd08daf3e2c6e344bd9f0a37421c1cf831ba108de36b8383046e3dfa063c0c71b850d0e1a1874d1ee5047e08f84bd0f6237326b8cd711ba137167b68dd0849f37241278dd482b7056c6e44145828a37123d9c7b31bb1374e6eb8dd31e1a371277ecf271ba5376e6e88dd31e12371242ecdd11e1e374a3d7cddb0f5e37420d5c85d03560d0c7854ef7868608dc7904ed7846e0d0c78f42f39b9a0bcc6e240bd817a370a021cdc50086370a767cf231ba11dfe6ed8f4b1ba1157e2af86d7097a1dfc792425386860e0c1294e9f9ba63a7c6eb470d8e1a374275ccdd71dae376a067cddb1bb237546e880cf1b853a9642e855f097a3bda74ac55f10ba12f476747738ee6375a6e5cdc91dfa372a23dc47b1ba9140e6ea8ea51b8502360d5808d0a053a4e2af8e929b9f3a546e74e539b9a394c6ea4e699cd2373a6adcd5b1bb539f673e8dc69d0f))) (q (q (ReplayFast.packedGroup 6 0x130426781391819052657885390aee052460a85930a56303423684db1505052629c8577182200cc57880510292136478f414995e2014431585390092118c7a5810516be077c0b78b8f0216048c5fe814906260b7c11087388aef2bc40288049181e15dc3158721182e374454184cb1816118c24c873900be0abc0654dd195e201446e8457795e2014460a84cf15061264071456b95e2014460784c1182a131429bcdd1150513665788c13181615ac060859688db2bc40288c0d01c211b460b869d1ba20aec57880510092012c6098a11182216544f681db171e048c0a48143062e00340858bfd09b214d417186730875136639c87de88db136426e8c15150614dc6e840e18096304c26a8af0809711b401980e10be2012c042805f08fe12ca025c46d0aee12440258c0a8aef37542f880e11506137c2708c15182e3a544568c190afa2bc2025c46d08f237542f880e11ee610bc2598c1100be02040b58533009611bc34f8c190aee2bc2025c5f1141e2844115804b00a6008c578852902aa170c3a28f1c88db375422d8c0b08d711ac119846c9bab03847b98a831baa30542c5862b0c42302c26b8c0d08f227b403e816f092628443c3880b0cde209460d4dd581c22a0c26d8dd481c303847b9c05115e13756606852b15e125de605897715e103862f88a1115e2374460a8dd501c20aec60684d31816016434e8e930836163c07184b3096a16f42d4847f00661bec044843b0e7222e40b788230cdd3d2e6ea8c1718262bc42b287210c553c3e0c38f791e1b006c0a14dd5982a305c26c8c0d09c62a0c0708af082732a0c09c8af09ba307a44f6cb5f13da2bc2186c8ad061a30626e6cc0f1816131c7868c149b871a5439c44bf8a1a143c60b80ed0a12303c60a8af10ea615e424f84bf10fa030460c49e19816303c21e8c12920b1c6471886a50d9e2684471c9e3132a19ec322452b8bfe038454181c903ee17540fa85f902b211e40248a0f1422137c2718c0b182e238c4828431085e12cc258818d018a02fc37886fb17e2008c3308c1d073614ac60288010b8524162ea849292071d142e148e389621bda3c5c2d10239038627b85ff00a203842fc807903e1038623c84b301c11d4e6058c1509e214242838c0f1506305c0e4804d02aa17743a989bf131a3d2a3a9c2a701bf239c06f44c993a6254421440c19822132460a85c502162ff40828b5f1816164c02780c10ea61f7c3098535131626344ef89bf12ca239c22e82130d1a305c718850f09ea2a0c607849f01b91d4e60a85d50ea6305c4368879183a306c3b683750fee207a3a9cc150a1e13d454181f5181e17d424685350ed21dbc3e9876d1836218c60e85cb10b2063404cc3d101322fc22e5ca0f1422172c36ec6ef0cc1030660a84c709be303c54185f101811326608810b17fa0c6c0828b5f00922844314858d03be16446098b8f0246050c0068157087219bc33982e282af11546054155982e283c508814f02aa176c26488e7137e240c0ab8c150bd230442ba85770a6604140858531181630645af8bfd03d217443b68a8308461414218862f09a21f3c60784790966154c29480428bb7304c26ac5651821132660b8c110ae615d42bb8533020a042c60a8c0b18322d7c5fe85e903d21db45418423054e14142688c0f08f212cc06b41578e2a055a25fc0f5182a1774308898d137e239c5788e31182e2a0c153804d01bd0c362bb8c10827738bc022830681c3014407140c180a2038c60a84c701810156177813080a30c34541805100b2302c02a8c15036a134c2638b8f181a303c05c85f913c101561868a8300a201540708499181d01561868a8300a2016402a85eb0276278478f430d8092283c50881bd0362072406a8b5f171e305402f85d10bde054c31a85371816135c27084cb181a305c607807d113603140118c1d17e205340cc8133073e300a028c051061a30540da81c1171e2d7c05c8c0f09823742186c051061a303409d8c0f097e302c0a98536827704ec2f580b901762e3c5f881ad16be174431a875311360e8c60e430d80be01245078a1100ee01e40a9802316be14dc0d68c0b171e02e4607843d1826053409a413b982e04ec0a985371816132460780b9171e06b4150c07916bd04ee60b8c0d0846130c26a85cf181e302c2f582a080a303ec15d82ad182e2fc40288c151b8617bc09d8c0d084613542e78c0b054318c429b413b8bde1734318853718161324060c9e1181d01460e084d91ba22d7a024c051182a030409d8c0b00a601240e481b503822a0c5c78b5f016603ec03c82bb181a136460b40498276302c02980c100a230540248e2f061a2a0c15084e30b3f106c34e8c16861b01240608e2f0932303c028830d08f201e425985f903e10c361868c19009203047178499181e12d40288c15002600245078c0d09b2305c37d86f10dfe022460e8bf11c3a076c13583db027e3732186c78b0092030471780470276302c0298051182a0024508869f0b1e375420d82a103b63c6c18b8079181a10ec26c8e7b0576305a150c499181e305454181f509b6062c606823d891612ca024c0c100a230540248c03024a04846098b8f0bea37540ed8a83099e136c6078c0d13c2030a024c13b1816014c028820d047a07d402480e2847b083409d8c0b0182014460a823d181e133c2cf423d80a6) (ReplayFast.packedGroup 6 0x1d643f5831b17f902662cf8c0b182215d42a6867d0a7201246ed80d900e6209c02788050fee215404c8c190b1a10fc39e878f139a278c4f788870e32146422ec5d3103510fe6088c0b0aea167c06c854d0092376c03987f710aa026426c8c188133167c6058c110aea153406c8073009e303c02487bb0f7a166c31482a70a1a2a0c0d88b8f01320662153cc0b18223034309845c8543006c0a540d980e60364449888f182a3064150857b15e10a8603980d9111e30644488c170d162bc418882a11316277c4ee87cd18220124449804f054e146429a845e854f01cc06c888f15e2224c024875308a6166a150c04f181e01cc06c8893182a17740248f270c1103665788049054e189c60a804f181e177460d85c90c1226344df88e71316277c4ee82a1117e38c460c831101b2114c34787cd0f961cf4332849f120a120c073851a81b330540278c0f0092302c28a849f1506072402680d8854f0a8460c804915e215f42bd8c0b182a14142888422854301cc0248895112e108c2508073112a108c44b8c15009e0124229852105422bc2039c07318162bc41538c150af2166c25f82a7182a14dc287807318162bc42bc8049009e303c60e85e5087e30442e286091312279c4b3859b0fbe12e439e8c1b11761d5c38c8e310dbe1274322899513c62684367841d090d12fe29b850f15e201cc1538c15009e012445085210a320a8625f81c1054114de039859e8a1f30741538c1510d230644318c1b15e2304426c82a7182a30744368c170a1e21a460c8af118221a6c3f5831b02162ff2287cc1d054e30544348c1900e6302c57885790f4a15346018121171e143c6088af100e60a9c02780490a36053408281db16bd143e60e82a7182a21a460c886d182e01cc6058af10af20124060c50f15060724060452b8b5e156a109c91d0481036e4f189950c8901ce024804f181e307403986d9182e14dc1538c150a0e30342e385151506179457881c90c1e07d44c689bf11ce15dc41785e3183215ec188852b093e084c06d45e395e21c5425c45378092013c6078c1d00e61b6460b851515060a9c60a882d0a6e07d42bbc49f031901ce1538c15183a0124039886d10c621a460b8c1b1832141c28a8a83010e14dc57885d7182205bc41284d982163c92039c453054e012403984a18ea62bc223bc6410eb501ce024804f1c620a9c28f80f508ee01cc5af4477854e30540e08af080e7013c0248e31054e147c02c88bd01162844039847700923c8c22f44778d3e11c421d42a7809e303c60e85e5009215dc316861b0bc614142888513181a108c60b8a83010e11dc45186d9054e3064389868b0e4626ec4f5896913d2128404b8b8f02b206941e584d91069178e024857712ee189a2bbc0490aee305c2858511181a302c2f186110b3e163460c8c1108ba1ef4309c41d0cdd184602486290b3e15340a68af08bc701242bb8c170a2225da2bbcc1d0092219c60c85770a0a167c4bb858c8b3f013c4f04577983a218460d8867183215dc3b68c1117fa042c5784577809e1c646078c1d0db2022c4308c1b0b9e219c60c845d0b221fa43428ef90ff2206a045c6470c923be2027c0490b3e305c0278c11011630744368c1509e613e460685771815022e2f1804f0b3e305c02485f70fee184c0458c1510fa184460c83170f42214442a87eb09561c2c1e7869f0d2e2fc45c7845d012a13dc54145e3809e167c60b80491836108c43c85e28c27184c4f6408b8b9e022a309c7f71806013c2eb808b182a184440f836506ea301415f8bfc8c23013c2cf8c1710fa30643fb85f71822283c508876b0ece1674428879f0fa61584609459d8e0e1c04330445d981a30445088c0b083a0faa045cc11009e012450884f309f23034605841d07d6206c3374087810e002c04540df933e1912027caf1009e306422e80490c4e166c0248af1009e306422e8627182a167c60b84fd15060a9c0e4804d0b3a26344df80de88bb01242bd857d182a13e4605404f8b3e0124027845d182a13cc451842288bb1c54578404f80921f7c0278c0b1e42117a027c0490c4e3054578859f182e013c22e84f708f22a0c0e481f50bf21a342cec6130b3a1842346c2a70d1a26344df88e7137a037425d872288bb305c34684b90fbe1cf40248627182a1eec60684230b8e20144478c1d0bbe18244c589df12ca117420e841f0cfa1d6c4e089e3132a1adc32245db9dd623d22cfc04909f613d46058c0d182215de78f841d006515ae29c85928a6f0724578452b9eda182226cc7851805135640286cc88db00f4228430d840e0c020abc5af0b6a04020a4c9e5121102c605a80b1004504e63a3890281c300cc02140518012004c040404b8ca6386a024c04b00a2305409c85cd009211e4249404980a230546e88c0f0292014460a804b15e2012454184d1182e055c2ed859101c2304477e85351e12126437e805f0195055e2c58531182105260ab804a827325ec025405195e20524541846d15e20524541804b00a214ac6078dcd099a01642cf40e18d3a106a025caf10272012c60a84d91b8d012e5788051027214dc0258c0d098a0384607404b89aa304c02585e9181e3a54268830d182d11b6606856b09a611b4605414989b6133c606852b181d04e601981491826012c60784d9182a162c6058f1f099604e226cc04b181e)) (q (ReplayFast.packedGroup 6 0x157e785855f0d3a1ccc1158e928abf1254229867b0a7611244ae89d3136226141338ec3105e209c3528faf12be26d44ea895913c625ac2af846b0e3a1d047e4848308f213942588d970c0617e42b883fb07b60ba43ca4f0b8cf612542298f0b0d3a1cbc39987df04560abc15d841b1f9e14e42f88449096225742db847f13a615744d88e2f1d863de441781989f9f3f247e6c479096217ac2ca4fcb882a3042785c6a50cf612542298f0b0a7217c422484b112b6105c23c89e5132e3804331866718213c2e38e86a50e8219ec24a84531e1611e425885a50bd617e42fb84931f963e944148faf1362274c78d89d10b2a0ba43dd87909f97150401e8da517be36b474381b9105220bc3ef8fa29e17114c7858fc9882a19bc608455f8be2157a7e3c71f0c0236927e2c2e91e353f0e35286671c013f060bb83d69f7f274c4e88790907720ec4014fbd8a66053c2c249cd93c62732773cee713653eee1f981ec9e1700ac7854fb98c0605442c345778aee0b2a7dbc7411c361dec3dd82d10f2a3b8c1654fb58fbe386a49cc9e312713ece02f819702da0cb40b24fb185a605a41658f6102293ebe33c871f1f5b20a43714fab87e60f627d4c01b1ef1084e10989b89bdb0fd445d49eb8e8219e41768ded065227ac4d84fa78d5209bc1204f0b8cf21a9424286671e1638027d2c7df0b293e8e1fd88bc9f430fec0fa4f9f9ea63e767008f9b936226664e9899892ef25dc0fe4f99859e3bac49e4f97890610ea7cac9c51361289e0fe8e0e92ef09b41948977144d3e4e32f813900c2008a7c8c7bb0f82210c1fd88b8920703f407f89030d56170a7c7cf8d0cde1abc48189dc93db0ca44f689da9f1b00cc337849108753e2e421843e9f0b1d041778dc69f0705840d24dc780c607f416582cf05a60c846e34f7f83123c6a72dc2ed1cb53dce325877c9d0703540bc8e82815703540554f71856a1ce272dc32913b6245c4e989251cb50c2606a817901490c16182821b0611240e01080fd01fe240c3304f6d85a20de27a5c32112cd3cfe02e84329e4f210c1ec4f258d3e0c5c2394f2384ce09ac0318e1c849b07f41264f21902e100c45f4f1f82ba0cea78ec0630106021c018825b04693aee1208ebb0d993c263858f369dff3a5460e4efd85a21dea777c641059d302e3a18827105a302a733c8271e6d39260fe86af0cc138f64a68e1993c626b26edc339145d375674a843a82c7017c133826d1c3a058c730495193a625446e8c02b0851058e02f825f0b3e0cec7bc816300ea02c26e6c25f1c39371e12f8e36983b053c5a64a0f8e861f3c41f8f368acb366c2b28a0e983317ac74a4973930e25ca60ac6fb0de21bfc39c82b90cc228d4510839114b5304e19489da982300cc21d4c0d8e861f3c41e8f3698171f3c79b47ed92461fb41d24c058e7e0b547244c038f861d6a5fec03902fe04a2578c05d15e12d7e02d806315e309ac0564a1383f208d2508c3fb03ed283e59f8b450ac22d324f6c91713d73bac16749e9843208a41804149829223b24f3c0d301aa278602f808493bb00cc75049db8d4e1f2a4dec6650e7e0c8c4068f71059126ee2e68630933f07d43018151131b2bac58d81b714c5262e3fe88569313201c7a146eb84e21c7c41686e98dd218fc3754433805610ca4bdc1fd00d2008a4bcc1610d1d25de3478a1292d305fc01c832900ba09ac16780ad1c7a248a2e4c0631c3a096c2e44967850a398a4b2c71f0c0e13b2482c3f5117923ce0c681f491cf06640a548dd8f76224639f889091971cec448c2d70ec1223e175849c8fd3053c3e6c2d70e0d1f2e02e826b04891f2629a802b0cd22374215476f93a625423a9c41116351c8e3328f648e2b399c12f47078a6a00ac334811b0dbf10ac35bc4d911e11a5e000811a8d1f1ffc1a0415f8bf202fc0af81a48d17139c345894e8d1b1a2c4d146118c22253a345c9e512d9186e1f98613831a07c2308c9e50c1f25b427246098e921edc3dc45e58d5209bc12245e3800e178679f894c8b971eec3e9873f05aa20243348eef0599172612e82348b8f1c64373459f82c20cea2bec2850e1d15e632587b88aef24a408d8575930e23ca2adc8cb000d150e41b87490f7114de19083d68a4b19a429a802b11ea3bfc215450f93c6248447a44d9936a254a25fc1ff05cd12864f589e8893b12e4243c83f0e4910fe1fd83da88471aa4136832904890c4629e803d08950556341846e818319bc3bc409981b201cc0248c110132030460a81550be60c4460c857110fa21d42a68c1718362bc428a87f7150621540e48e18862305540608c15013230442c7857315e105560608c150132114c6088073009e303c0248c130ac2117c0aa8c1915e21d4c29a810b17fa1dbc3b4876d1836108c2e58515093e2a0c0e482a7830e07d20aacc110182305460985610f761652060c099182201cc0278c0f009217b428285110a26305c2118a830fee03042c5845f0c5216446098af11832178429281b106221a2c5c781550a8625e44f589db0a6a1f220aac0d900e621543c483cf1805030604c80490a0a144421185cf0a262a0c03985ed01b218cc578804d02a902665788c0b1822036402485750b3e153404c8c1b018230642cd88730f7a305c28582a6818330442cf8c0b0aea0364024858d182a21e460b869b087e0304153443f81b2) (q (ReplayFast.packedGroup 6 0xa3c64e80d300b2038c072843b090601ec03c8a0d1cc614ec3018ea90891398e33784631cc5283675b81691b7a28343578e1c9cc70a3c7178e630ef61de4409858f1fa9240e32989031f25398e16d82dd05e608d4722c1fb0d0e083a6dec6a705a63adc19382cd1246249c4f289b512b624646de4e438cfa0bbc01e854112561134190850312be0a3c4da8e6d11fa27541938131025e254c0bb814d104e3eaa709c6031e5137b601e8e46932b1d0433e84330956114c0158667090a10a44a689e31242265432286a30d4e07f47458dc71cc60bb41908f33065532767178199051e3de2495c7410cfa0bbc01e892b059d326e2a68724982305fc7214a7d8d4a1c6c7d64433806a12d427884331f91266641f8a0e886700d401d867b092a114c21986670a6200ac7b5495d84aa095c0318084886726642298035108e257c4da88fd12ba274c4d8895b13ca248c46284b509f613f427c867b092a1f4c2b885390be2153425d847d1eae3cfc2198a7d1e420b4c7eb883f1f4529f6352871b0dc61b9c413882d04ce026c0488f171cc22a9c1d98a7c93d71c6c3714999806a12d427889991f91268e1778e46933319ec2298035108e256c4f289971f85254e3a0854105de1e62469c0e301051d36298802b0e9919760b380828833234c00343d38b822082150c9e5134505564d880c79332191201ac67b02aa13e427884fd0952129406382a10d4a00d440a8817092a114c1e987cf1f920b4c24a84530a6200ac7ed86671ede080464d856719390f4e1698eaf1fbe198c3338419182100d6229849502aa13e427d80c705421a9425284a909fa19ec01a865d0e861d1c75789530cce0b4c7c68fde806b114c24a815509f213ec06382a1006a0f4a4a9c67b0e8214ec757844912be26d44ea89530f761e3c413882f1bd9254e45a88bf104e0fd41768e4487a71a9433d89530cde386c3bd87cf05a214ec4f58e131f6e0c8417482ef05da0fd40cc828307a5254e298802b0cce3abc21587cf12a63c843bb89b502a60b44478811a806b055427880c705421a9433d80349fbf1d0429d8e1308920c84191832712b607f4034828313ca383c49186b10596170c17781931c5e3de201acfdf082a19bc21d8e1b0ef600d43f082de9fbf12542298fdb0cce3abc3e78e1b0eee19c416f4e138e8214ec16684491c26248a4f5c67b0e8214ec4f5844907ea257c45f88bb136a1eec41389d50f1d3abe29d8e011d5e11227bac18303e53d8e0b680828543114c0aa84f109fa031c24a8f6305423f224d6cf7512b10a8638d86a50cf614c4015866708563dbc7b5894d0a7214f401b89e3135a1b8c373882d04ce066417e82a11ef13f760c3841103313f6e117823108e13f66115822d08e13f564f385c30a5b106407f852c9c9714c40158e4a9f9b10642964f638cf61d043e088290a761e3c7108448818f031c7ea881702aa117c27c84fb0cce1a943ef867b092a114c7e6802b05a63e9429c854d089225644ad89e313ca23ac4918fd7107e22f41fd81691ec53f5e19182eb058d080616f81ff040227823cbc1690f2d3f560aa845f09f213c427d80c709fa114c3ef88bf1faa1d0c70d87770ce20c6416f836906ce021a7eac6670d4a19ec7e6ce01132e27944ad8ecf1f8f14e42ca40c782aa117c33d8495018e157c3e94f9b840e0c0a6dec44d0e5f001412140c782aa11a4233845f09fa13c427c867b092a114c39786a50cce1c6c2ca85390a9a11244ac895b12ba257c4f189e513a626d447589a11246265c4d888fd0c8a1b8c373805f104e20b41338dbd100a1b3412a808713c2059c0048025018e3de4160818d1ec7053408a4dbd8e86386c3bb86470c92193c33882d11e760ba418982fb058e031c2e4823513c20c9c1304a0f85fa1c924f3ce2f032603f40a1492b92563d8c226472f82aa117c33d8565892a157e41486a50cce1c6c7008f9b0dc5058e6da8dbd10ea36fa0aac55f0e86055434e872f0e661f3c11082290456106c33787791c360b7c40b41558abe1d0c4f3846b082a19bc0aa85f1096211f423c8565087505562af81630f9e279c235866f0e86283c23c84b10ef2386c2da881702aa08947e34a0f8abe1d0c4f381630f9e3ebc2b2846b12ef19bc73541558f9e3ebc23584150e8611bc0aa822d1f9e3cdc3da8a0f03fa209c11b89768acb11ac20a800f00ae3f3c237416393ce11ac337855f0e8635cc0b18564930b054c0b741638e3a18046b98a5708d6105433d849508a614e42f88449096225742de85b708fa11fc4e985550cc226c47178155130a01640b1826703323de26b9c5eb096216a431749e78abe1d0c33d849508a61f4c4f385390be2162c22484b112b2257420b85bd0b5211e44f189d3134226c476188271ae622d445e8817100a37cc337843b0ef200d418c82de9ae71c746b9866f0ef23f4c70d49e78abe1f4c7e689e69fa7208478b836b1a5234944348d1c93cf157c7e98fc90fa63ebc38e8743090a290c5228fcf0836015c02c8ab9166616542f5862b0c3e12c40e389e7037a16fc67e8b8102ea0db27e9c55f0fa612542298fc91ae71c7433d84851ae6132443a88691be63b0c7e8ce191341132633384851d6238ac4b7800109913f3e34c86830cc13f1e11782de8acb1c7c30085651f8d3ebe23e87b30bee12c2785c4b10b7a215a2b8c7d30b29) (ReplayFast.packedGroup 6 0x13e2490c1fd145d2316169870183fa1d044ca82ca8bc302ec01d8453124a199c2f0846b09e213f4380869f08e2015c0158531085625344f188c1000e3cac02d825f01091c062f0846b132e199c21986850e8602ec01d849508a600ac2988f6b085635c4320894d0a7214f44f187b51e6e0bf449082e90e0227b46e345e1932e249421987430176114c3e985e109e213f446286af1c6f07f412f80631c6e021c1b2835d0eed23163a187d31f2e1a1401d849500563cac46289e512b63b3c22685390c823cdc4f6884a9f5b09ec11a45e18866265c3a187d30d0a305449286670176114c24284b3082e11f423c847f0bc207f412f8fcf0836015c02c80848bc300ac21485e11e5524964cb80bb007610cc24a8453124a11ac27d866700560b4c2988f6b085619044a689e31182248479582cd0d5e0c8c7774ddb9a4e348443e8d2a924b10cc4cb86850e8602ec24a84530fa630544058ddb09e213f427d82d31f2e24943578eef06460f8c163892113c624b41a5834d04aa059c0434f978d0a0ba470e8f4b8a9a1ed2777c6851e95249601d805d0d4e0c9c12b8243122a245c4f289d312b62494777844c9e97212c2be4e4780ba1a9c193825704863b7c1634e1d8d0a0ba41758e0190963cea6edc80b023e121439084b30b7a16a423c88211aea375634e873899ab0ba41654c158be217dc79b4a5783fa0a147064a2d8d3e1fc2437c82710de3c5a4cbc453092a02ec01d867d089a256c4f2899712461d0421986671c021a8c35381fd00c628b412f8e1d050a0bb46e34a2d85a628b2517c3231e9528b60fe87411b8e265616682ed1e95246633384851ba120560fe80631c6d1cbe2f585f10b29193675b880b0da9047e1158994817710cc05d86850e8612ac257864d082a19bc724811f1bb61cbc34f87cf08de1804390822b00ae016439c8dd5102a295c6da86610e0a1aac634891905fa1e9419489e70682339a48cce2f19a20e7c0cc8c9d0ee7006c0a0472f8e5e02ec3a1864d0cde1dcc48c48158df6295c2ce4773886612ac39080bb0c9a047c6ed86010e5e19bc20a86850e8612bc3bc8e1b102620641af862f145e3f4c79d869d182a0bf2397c433095602ec326811f1bb61a143a184150cde39242578eb70e5e1a7c3e7846f0c021c8411580571dae1ce46ea8c248e5f10cc05d86850e86193420a866f1c920c9c75b86a7023e12ac25784ad092a114c66a85390a9e1dcc41e8f3b05fa04f409b872f13c624b419387791c360b444028815101e0d442e1833902ce019c0b2472f92b2244c397844a8ee710cc25580bb0c9a047c6ed86010d0a1d0c20a866f1c920c9c2578e1b1c8e003c21d8dd50ee628b47c9c7fb1041391e3428743082a19bc33086ab1f1a20826edc66f082a1a143a187d312a215343bc8c0d19aa3cdc390835f145d047e326866f082a02ec21984ab092a114c08f8ddb062225644af89e3136a25ac47e8e470d3e1f3c2378eb300ae3e5a723c03d0d0a1d0c3bc8e1b102e0d7c723872105d228bc79d4ddb823e00f4326866f082a10cc05d86850e8612ac24a845308c61f4c4a88779102e204c1b5881906be1c845178f3b1e6e14e42c5844b1fa6257c37f8739136a27a447e8dbd07b128be3428e4910961bec2ce8329145d047e21980bb0d0a1d0c32684150cde392425584ad092a114c193811f062225644ad89e313ca25ac49180330876120c759883d0f9e3cec3bc82e905a20b1a08fc6850e8610543378e49064e00f424a87d30ef20b4466a85390a8a112c4ad89e512463f5c16382e9023d335634287431c920c9c6068f370e42212c37d88451bb616724a8c66f0e861f4c70d469990960a3c387464d886602ec3428743095612b4229846b0fa633542a687b51e6e303417e86fb0e161214390895100be140c7c9864f0d32193420d81331c1d3e4e24287791c3620641af849319c52546333880b1d6e1b544a889a499ab10cc2558fab1e7e02ec23587d30d0a1d0c2568f93090a3eb417583011e761ed437d883d0b161c846618cd119aa124c43a881919ad3e4e21984ab1f563cfc05d846b0fa61a143a1849508a612147d682eb1f260c0479d86fb108a20f4390877719863f0e2e988209f5b12ac2428667007a1a1424a845310963cdc29c844b12b2278c4a68dd09f5708bc118841a9f2700f41688fd7124627944ad844b0a721ed47c7c31306013cfe10e821f0835038620a80e09e6720ac3c84ea990163a7e39086d08c9b193434c804300ae106a731c3e30699390e3dd87df10561e4a707c05300b23de26dec177031a053409546bf83fa1abc35f4a0d830e3de24cac22d08351afe7458e0e81771d0433e8433095612bc256849508a6017c4ca84150cde00cc7c68e431c5e240c73182ed0a060b3c49189e512b625b4224853b08c6119421d86bf01a602ec071807b00f239a450687210fbe246640b8e1a8d7f00cc20a866f0cfa140c3a082ed059e248c4f2895b089214ec21d8483089a001449389b5133624644e7896d1f1a390c717890300be36f435f8dcd83fa1abc7458dcc8d7f0bb435382431c02095435f8e9f0102139470d816f0c0e205a6dec4150cde00cc7c68e2f1206017c6de81fd0d5e3a2c7c78e6d1ef21a1c2cf85c90ff61f8c70d4e63886612b42578995082a19bc0198f8d08a612547218e2f1206017c3a0867d0956))))) (q (q (q (ReplayFast.packedGroup 6 0x1d8a830c26720bf38bc065505d8cf61aa432289270599416e4a69059800210a282bc9271c3e113a4b4c2eb12d141562a28fcc9e671ef4799505392c6238405350518a5e115c215491d8cf61aa448e8422a09f18b4290504da04210b2825c4830869412633288070e361b32823c9c311f1411677c8711104e099c1d7438187020f7c1d2504382f60f941d6504182f60f941d447658f861d9281fc4b90c4e166281ec499092e1a14357883d20773a2c38b503982ee05fc07681f4a06f12e43158598a06b203476550338b6616d419e5031925e0d3a817c6af050a289a778c669085a3bc43b1502d9c5e25ea815c91304a20c841d3491d923a037a748c4511d220292814c8270751409e4218e310e254096338866b08753a1622b867b0a7a00f4227895b1c6a252c742842aa047121469e502192aa26a280fc4830a35407607a8086a03726444fa41a78a9a26620cfc1a70b6a067a80cc0650901405e357901580c6097c12850138d4e036a808c0c713493b2e3538eca9ed319ec24b84551ed21092807c40b19ed37ee26c89c70ede26944068dfb0ec540367b3844ea0170bc40bd81309f0f18b47c34b2782a22c9a804c48508b63b22803c6490e2d401602f80c8a0073d0c800c48312b93ffe710844e9ffb0a3c06648158d5e20527fdc5b30b721572412c6270b35207641285ab10393fe62458dcf0c9210da7fbc83d0e193fd613b8ed89fe71c5c1578ef89fe31c64390883d01153fbe74587190e213fb639f82d51fd7248416646998d0a1a627f4c67d08913f9e29c8fe5830e3c6a7f1c3210489083e342823508760bfc023820e9fc33f342e14fdf8b861d2c7ea4fc584aa3b627c6c0690506289a7c4c2ef05953d9629c84488f9310cc33484530f9211ac297802b1ae210ac7b1c95709b223544e3856d85ae22442b6811a9eab00ec29e8f3982a23d52795c9211ec93c3e39f82d51ddf20343b1499b8cf61a944cd4e2d900a22ea3e4c43308a612543e48e2d0a9a19a40158535085613644e3894d1186386439f82d70a4a2244166876305d21eec40387251332209c41e83950cf63b4e35286ec9d6b1c846ee4eaf907a12e479b4e2d88a610cc334802b0a6a10ac4a68ead092a00f4716844a9d1b059c0b78e5d829a045a716c669005614d4215895711aa0b5c71685249c7f016407d4c119c7e09024f2c67b0d4a277a4f1c93712ad277e74b844c93a71a143a488451e6d2746322892693871a9c46349b3905e26ca4dfc03b0a8230424dac961135126ce1788798933b1aa446347c988661cf433e866908a6125416b8525005614d43e487891edd266e46388c912b6255422680010855261e39e867d118e036c322895b1382249c224875d0f120b2a4a1c2ed180925064a18940926f250c49b490f9286243a486c987121925864c389608c8b26d4322455b936a156a4c8c9b51365001e4e980069303274c4c048ef93a623ba4c7c9d313a1216e4f2885a929f27944e1494b93ca253a497c9e5125d23b64f288ec9183278c46048e9929623a248fc991131d24464df891e842b277c10a464593361912464c99d0c8908564888214800f232400348c19182001a481c64b1205379e2468de69c8719f475745c983fa17222e5c5cb09711ebe29c87ae9c7700ac7c44ddb9bb622fa706ce430fa536f66de8198911f0ba4447498d931a07d2465c8cb0e852d7e5af805e9c1338bc7874dc58e3a37126fac73f1d1937862428de09bdf00f47694a7d8cf229f24a9c67d12a537960308f628dd7126c37549898cca2622605c82f1815303e0198e5c819f20f40674c0d8d5237923c3c4150f0d131e2638f38945f00f46fa49dd84e23ad24d1ce090065259e01d8e3a92430c9c490495f8d5e3bba2f2c05d0bc925663428c0c924710544ee491583fa259a489c26d1bdd1cbe0fe8e0c849707f41254435882a10d21f5c41507d510e620a8438886f105421b424f8d5e093a0adc1fd02b5013e0278c0e840707e4101420f83f6083a240c4170901178620a8f8c88770a0413b8234886717843378415006610cc278843a88671cbc2f0866f082a02ec01d8433092a114c49187430d0a3924489883d0f9e303475c8c150a7212cc22585b712b615544f282fd122a304a489c5e10cde1054491874308661a14724872f017612542298a2f090611e475984b312d617c42fb89e30f722564489831118260bf2491c72f017600ec219849508a619f43a0853b1c0625644ad895f13c627944da896b122a248c47e89d5145e120c23c8eb3096617ac2f885f90bee268c4ca88171e561eec7e287949e5722d445c8719080603542744a2f8bc23f22397c5e1017610cc229845f0cde1054019843b08f212cc2f885f70e5e1d0c34287d31e6d1cbe20a866f006610ec23c84b30bf217ac24184951c0625644ad89e313ca25ac48a8923145e1f7c3974ed385de15040974a2f8e421394274860701a626544cbc16f03dd2656462892584ae28ba2f0c0bb007610cc24a84530bc2265c3a18685107a1f3c6068f3b0a720ba4225895912b6278c4f2892d129a24544928667132a11ac70484f109fa13ec45a88bd100a205c1ef895d145e018c490808302ce0d3a517c05d0d4e3b4a4cac4530076125429c844b12b2278c4a68667124a257c4da88fd0a9a04c40bc817f07f600ac45e8429090a13ea492c58b08d6) (ReplayFast.packedGroup 6 0x19c613089e0879b1c6c88443cba20a0534133828f04f20a2438d9115079a0f2c1dd83d10ce214e429e87250fa61f6c3988adf153a14d459f4adf892e2cea338c71b0cf600f488986a7220236f447e88f91c3e269c476844f153a199c22b86450e761cfc33887d3005a00c479d86830e6208d428e82db090601f474446718e76115c333802b0cf600f488990d90e7e059c74687d3022a107479d82d1217a191c3384a9d806644621e6d105222a0a3c38d867b051209e4133814d007a444c353805f21fa032401f8e850a7214f47ac911900562b7c0b383cd078e0f043928a9d0fb6049c3988aec95bf199c33d80830102120c12a86cf1342269470c876f0dce10f421443cd8cce00ac29e85390e3619ec133803d0d4e2b7c7bb87430fa62a7417a83cd17673cdc341823504c60b743238202953b3ddc3e9871b04ce2a7447e87251322209c3724adf8cf60534353812715be191484588f1087a045415f8bb2953b1c6c0a681291eee1f4c39283bd153a1d0c3da86830e612a7665a81b715393dde01585351eed3d6638d814d22113a1602f9105222a032400a8fb321fa0a3c38d867b051209e4133814d007a444c88091190cce0fbc190832f078e0f0486c816702e60d941ae8361010a122433886470c961ee484d85311d0919c601e911b0e761cfc3bd43ef8cce00ac02f80c9007e43f433d814d007a444c35390d902ce447c323864b224604bc7ac88fd0a6a2644338866b0dca08d441382f507de0f5a891c02b029a0ba456f8645118e23c44d781170dca14c429a882722431f4c79d50d98d4e017c04180810906095436790d913423b4480982c5025d447e015867b029a00f4353911b0e761cfc56f812f1eb223e429888ed0fa6045488ec2d10ef12b7e0a682e9058204544758e190dca209c56f83d6a237199c015867b0d4e191446380c711e2256c4d28117089e107429a90bd0e863bf256fc2c505822b7c1b48b02a233123428e84370cda1cc2880c67b092e44047a75115851e444638d814d01ce442624b87351675441601e91130d4e19f42a0911102ee36f447e8ed11322241c88a9119220a442433387410c89442602f80cb0012269c884848d13c2147421b82550e32198c33788070d99442601e8e1f089e11b40a68607099607440b3910904c2020288cc03d0a8219f407380e52206403488bc03322114456133828f105242fa889c2830e5d444688880cd220a0a3a888c5410cfa00f402f80e701ca440c14780d100124034884510f900e443633286caa2171ce4388500d88aa403448c51098872191c3248dc30e21441e3e987b4a20b20a447f51038e42150441486a5092e1b8c880ce7708d943fe17e854d1efd43f6004800b019143ee0a9854d1e3543e60718ffca1ef095487ac74105de3db2879c05f01a143c63de873d0f1d43be31481f491ff05344a988ff1bdd3bf677e8114a1db00f42ad4ec783323c6a2c1cec70a66275c4688582a1d71aa410986e4a1d3017c07180c8a1cf1fec7e150e58d0a3a2c81d8e6d019a21142cf50e38cce3b947664ffd831a3ff2870c5e90c613b9633389a1134a39443b78ee50851437e8338130a1bb23f447c89a71cae1b3432182cea1b7173c410440d881a08a420750039016400c79a50d98d9e26847688e51025605dc0668267047e0a0a86bcef70e6143562418082a1a71a9433384850e3a37cc1a386cea18b095424189e0a15300f43a086670d4a42a446389cf21893e3619083271f1920ee01c883aa0771abc81d505785de415a868c3a901420e9a036c06d032a0cd40ad81649c47388c22850578e8200f42a09057059d42e63a090b8904b1f7c41250cf9dc61e626ebc455092e375a866c5ed0c6542ee3f883170281424e33e874106460bb485d4fad8e8200e4849428b9c9a0a2c7d650cb80ba09bc37388df0159432622a84850c0e3b12863c3631db143163a082ef0a82254c3ca88290f762092861ce4905ee4306335820ea17f1c6c37250bd900a3d0c40b50bb905e42e684687989c031a1417e8e0091cf38bc17e88e6a16f18f416750b5907e3ae279cc039213a3ce41f9445d900e3be46c7884508b942ce3fd8e04a16300ec22c849908953fd635782591fe940f634286af1fee40f422c844aa05f0cac81750af8d5e0a1472650ad8a721142855c8270e4942a633d849708aa277a853c5390b314296352871d1e9e1b3c1338fc4a147203416a86650e7e26844d288c3138a0b2c3ae82e90f7610e43258f3aa1431154701483b82fe20ea84fc0e713c142760bf82eb02613ba60568ee90755426e2a285490b85426671780690506425e0cc80d0a12b00f429e844ea1273e243c08928a1231cfc29d87bf1f120bbc72b89cf0f2941463349050a11f1164188508d9dc60b3a41dc1311cb20b3a408c81110753db616782cb06423db2845c6a90dce270c4d750898c9210e2843ceeb059942162468436a0db03d4836815102f2236c740812aa107095407a80809dbf3b7c166483b865e20ea840c28f01a1401e3239006a0ff210c389507d81ce41ee02f90799c5e066406450778e32148283ac68d0d9541ae1fa906a980719946014efb81ce3bea839c84b07ea38c431384b9117941c62a485fca0df05dc78d506d81a603d40bc80a2a0d712e445c506981c607b2601c8071805419e29c8596a0cb17fc2c05063900e)) (q (ReplayFast.packedGroup 6 0x67424b858320f2205c4a881531649150e16e81af1c5e10540ce90c500be00cc7fc80e7091a3f846f280cb0192146c28e80830c8e193c0cd80bd0ba20abc1b980ff02662a742a185c2a1931cfc16b80df11aa0452862c4970cca1a9433d873f01be031c78289b111ea3b0c1cf8f4e964b116459242dd835e38bc16e9085830e43a2827c7190e36413a1c1c2ed1c190b760ce90850d4a0b740198383091a3f844f0851b0a3a19b413087310c4d42de31389b2a12319bc1f542dd8d4a42140ce882f0cf6054c29d8383091a3f8428d866f0bfe0b72842c19d105e19ec24b8ec313623bac81bc0331bee0f2a4d9c7df0b310fbe3a58fcc835f0fbc4d9853d0a7206bc81f83ef00be00cc0738a9d091a098404243ef936614f429c81af07de40dc0ce867b035e26cc29c853d092e0fbc38e86a5105a1cd47618d91135e0a848428989209200cc07190c4a10b1f4c4a885991026186442b43ef892e26cc29e8539035e00f433d819d210a191c324864b0cde0fbc25c888f1e6e3e0441388fd13223b0a1f7c71d105a0f9430383ef100e27d44455085833a19ec01e81af136614e429e84970b0641e425c90851d8626c47408f44a10b00f441387250f660ba47c088fd11f226444d38e571e9e09b41cd8069216e429283cc71d105a1cd43038d911aca36242f685cd0c6941a620c89b8a097395c17588f4936706744d990478066442281cd03902613f86019908487df1c6c41686a51322269c37283ef20913bf62e18dcb0d62289a760c7d30b3526ce01e867b092e11b44b189010f5e3b0488048ff9bda0e8451741af807a19ec0ce882f0a820bc43d781af0cde1cf47f089b313ae39548058ded0c52411a0d7c19d105e15043d7803d1dfa06bc31388ff208f0bc4805813101da100c0bb81f4835f067441785410f5e1a9401e867b0e3610e4004800b208e06bc076504785e20324065817704ce04c47a6899111f93f8638d86a505e220bc40390f10f7a27544eb89cd132239544f786e502620e3c4434efd85e220bc6f688ff9caa275c4a947af8cf6125c2368e771d85160e24183ea87df095448943c184da1aa47a6437380be038409a80c885bb1efc2c141af82f60534178812d1caa275c3a089b2833b06741fa81af031a05bc07190e9019a07cc7fe8e2f04ce18b471e9068835f017c1b981af1c5e066483e80d104ce38f414741af86e606740a681af05ba0a3c81380cd079a05dc4a68ed122090b760ce8373035e0534333802b07ea0b740bb91050fb623f426c83cd0efe189c29a88170fbe22e441388ff107d0b7633d819d06e606bc0a686672226017c1fa80c9019a00fc022826704f23f8471e8efd208e20fc3a187cf05ba22dc45c86470e321ebc79d83c107dd0b761fa883f0e861f3c45b87750e560b7416d8234a08f37bc3a090469dfb199c01585351df938f61e68e3d1e9d3f8633d86670056205c29a8fe11dfb1dfc848894c835f00f40a686670056444c35383f501a6039c22a83cd090a25344ab894b0ede3ab476888c311aa25b44d2910502ee0ddc14788430e26401c1ed83d90e320ba419086cb09de0b3c2928805035e1cec77e43778cf6125c226437380be412c83c8033033a43240a6904b00660674834817706e644141bb9109891a10d2882c03d145e04ac09485390a820ba424e437791fa23e470f8e571d090dce82580332226017c0ce8817087219b41bb867b0e3a125c882826106e61ccc16b8c96a20b199440286a7010a120c36590d99342424639f9012a0d319ec019911300be06741fa80c9019a00fc022826704f24364834848d13c210dc28d851d010619bc73d862711360d841eb82d721220bd286cc0332226017c40b8fe106ef12344f083770105412e019911300be039c8258e2f03320344133828f0cf61c7424b83cb1f6719947d9504b8066067482590c9851e210c8038438a0d344047f0853d0a822542825c0e7092e1c740a680e51eb219b43998b3a8a1f0ba42874fe18cca125c38e867b1f671cfc84541018a5204027acc0330871084e1098f4e95bf14d416b873f15be0472781c74101b53a2632986470a6214d47da4e858cf600f424b844d08da116429c854112a2127417488f49ca7059c0f8419d833a06341f98e3b82de41a21f8c069205d0f2e3378438833b017c0ce8e2f033241f406480d10e42181c0698267051e3d3c24b8735136e35144b9845509d6098e019904a833b444c353805f007a053488283cb04c6212c72687130c92196435686ab0e320fc406680cb02ee06740cb8009002a10e433387db1c7636f4094853905d2394a71dc8fd134e2ecc041808109063c0a5d9c1730b86426c7e647db8a6238ea1f8ce4d0cb2212c389814d007a039c07287390d361ecc70e8539025e23f426c9117079b115448c4263879644140a6803d22261a9c02f867b0e36444406680cb033a065c0048015007e01141e690c90fb614e429e826307e2098415e80850a16164a131c66702ee3a1417482f5079e04a447e86450e761cfc3e98bb28407098c16e82029d0b199c65a87430fa61c943da87b70d061cc4290851d0c3a12247f04cb580560b5c29a873f02362b7e46a80de8fb7199c33d803d22261a9c6de88fd11f2387c4d3864511da113c22b873b0cce00ac889873f21b21f4c0b38e8d022a107416890bd0eed0f361e68a9d091a) (q (ReplayFast.packedGroup 6 0x3ec472a8001025d3b9e17584449c0f00ac22b8e069d7f1a9441690be9ccf115c84a4ddd8a42146c38c8e70932f14d40159051085a18a480f485984aa021a429c03d118120de01e8ebe87031eec2cc42c18e7a20ac79990f105d20bc47f3423790b216cc42941af9d0224f4821419d835e067482e912d0e8608dc28186850582205c3e7883d1e760ba441b87cf0d0a1d0c1c08ff6906f1d0c200c3cd129a230c16382d10eed0b0611b9119033a140c02f81af0cce44b482e82c102de038c842803d05d6100422286290a42146c38c8483106e05dc4cb893d134a1b2c3678255010200240658267074a21941d7499780563a04775876f02520b1c085842c906f18a40718996888b00ac22b85311dda37b2200c743079a25343b78ed1118626946f682c71d6a1f4c16888050eed0b0611b8dcd223244b4342819d0a06017c0d7866720ba1d0c01583e50582039c22288370e3210026e6c05f1b9920de3a187d31f2e017c073913f0a06148428e861d0c2a12243bf803d029a3cb409482671d021c4c49e90288eff1f4c34287431c5e153406489d30f6a064c2e181331ba510063a187d31f2e44fc1f285030efe00f40a68f2d0252099c47e88f91d0243b472b893d04760b1c1d490dd05a2209c40284008eff0f9434285031c5e153406580c913a63cdc3da827d03260d0437e82f708223372222d13f07ca00ac22b853102a618143ed842b1c5e25344a580cb127225fc13385890b020eac3dd85391ccd0b061f28455079a12143908607129625b475884ef01a644fc1e6876f134a252c4bf894d1272230c24285030cce1d0c6ee86cf100a095416087d31f2e0e941d482c704ce209c1688401a00e1dd2160c4550a620b042228e12846f06bc333912d20ba067477388170f9e100407382370c5a05bc84284030a3607cc7ba88b90912123c0bb88370fb60cc684d8598846f06740d7905d225a3b9c20080e7102e1a9433d805f0cce08dc12f82c10c4e146c244848f0efe0cc4199909b207d1dfe773905d225a017c40b823704be1f3c3a182510703192470d42c1a27e00ac22b853102a61f6c2158e2f129a255c065893901b6235413381170236059c16882c3058108de0ce805f035e41748968ee70802039c89f87cf102e1a9433d86670e8600ac194826d0702189c29087190e5a08dc41386e5136226e43b789410efe0ebc7448f4a846f09b4194913f11720f7c7968e2f0a9a032c11b87249e5b00f41758f8111f723ec1d243818652199c01584570a62054c215894d12ae394449c901311aa08fc08b811b04aa059c16882c185820e02200c67b08aa0f3424b871d227625346a28401113a3ab43998d4b08921a0c29c8c0a9dcf1a94896867b00be06bc333905d033a1c6c416913901ce3b9c0b79085007a0bac8a0825f1df6002487e80cb02ee099c8a186e50fa618a44d889b920722504796514185d619ec194826d0dca26c44dc8e81128237b41d383af0c520f7c0bb81f29dcf20b433d805f0e860f9489f914104be450c3e98ee7064244dc13389130196194401b8e2f1e96410447d8f809dcf4504128824b0ca2099c7a586e51dce0eb28a1c67b0056115c29887db085638bc4a680cb1c32099c3725141865209b489bd137075544fe0bb817b1c5e032289ec62903ed40e674090a7207144ee352867b08aa0f3471e84970e3a25346778e1907221b8a89cc71b08aa125c39a8d44a26f3b9c3724f4b85d20bac7a551358d4a1c6c41686cf1fa21b92899c54d0b3144c60c380d0a25b41740d7819d0cfa017c333912b04be44b4897ce8b0d5e3b62896d12b04be0bb43a0882f0d4a1914463892713aa26bc88d82cb1b8e1e4419082d10c9219643dd824b0eea099c40b871b1e9944ae3a083290d4e418e4e8911aa0bb06bc015819d0cd214d439f82d720ba038c84282eb11ea149449388c308aa13644e090630efd41760ce81af0cd214d439f82d72256017c01591111c5e44b42a6905d04be44bc47a82cd05d20c8428182510cf6431435286510cb21ac406d80e70f722534064877f0bf6215a82ed11105ae44b42a6873f0a6a19a4194905d1e820b343428807124e3abc41e84d90cb20f34386512f8056249c49484d90aea10ac216811d08aa120c0b380e7010d44b622b81530e0d44ae16b873f035e14d4334802b033a19f417688f5124e230c26c8645138210b435c87629fe320ac3e087928ecb19944038764835f3fc40d7819d0a06017c019816f01c6020c040848304aa097c1e586a70e7e0b5c33282cd124e3b844d38645047e1b4c367867d04ce201c38c883d0e2544a6019849108693fc67f891278cde3d6288dc74105da0b3a7f8c19d035e140c39f82d7059a249c77091111c5e3fc402f803301ce123406589e104ce3a2c12a8f2e9fe3067488882d70e7e06bc28182cd125215d44938ee122361a147ac864b1fe2447c41e903b200e1a9c13382450006448c892c54d1d5d448e0a985330235447e16b873f059a230c4f789c10cca0f9430388071e821d7444585330f76209c2a68f368d7f01a435f511b8e7e19940d7819d0cfa0bb447a89270c8a446635186a700d23a2c88bc25f1db144560348e8b01a1444601e910185d63e0416ece5911e906be16e81af210b38bc8424ff98e7e031a592c69b0e6d2a762a685438fa6165a16ec5430cde3f842a1866f05ba) (ReplayFast.packedGroup 6 0x2dfe01581531c0e255c46a879695df0f14717805f03b23d7c0ec9147224e125c22a8b7f00f234c24fbc3c51c5e017c0ec907d033237ec06843c58cf6076457780e72286199c4fb83c50906146c3148ebd9cce3d9c70343c595de039c4fb904f078a07648a186670d4a067483b81770fb618a46068ebd1fde095436789a1139a43ca7f7c18300be3b6412586b106753af60ce83c503b22bbc8a1866701ce27dc8278c0d20ee05dc3ed86290a36148433d8267055e09fc7e8872b1d7a01f6018802d00fa08d420281f69fa3202c75f8fd11e853af67f787df0b35303635282571d7a303283bc19d0cf60f1457780e703b2450c33390fd019a099c7f782eb088a2092369c2d30da53fbe8018f479fa23afa4fbc3c515de039c0ec91430cce06741f0814d02f61f6c7a384830a3637142ff862703a6202c41689f69e8f0f140bd814d033a0f8402f8aef01ce07648a186670d4a452c7f780cb001245147a3890b134a074c36785ff20ed3d1e7408f469fdf06747f783c481b3099c1f0825701b244d410c82170436099489c514b819a3fbe133817b07c20c8c79640d984ce095c149913505560aa406c4aef83b22bbc7f780090796375e1e68f671bad452671e83ca964f095c606826d1c6a2c9a8a3c4850cde160a8a2c25512ba02042ea90d782b205d27f7c05f03b23d7e0658dfb84ce38f48934b27935e3d3a577c3c5033a038c8a083e11fdd2b763b783cc878b017c0ce83c509062b74073851d0a362bbc0c6862d21fa0334042828304f2435a577c3c509062b74073851b00be067457782830196033400481972086020a577c14d03b22b748a1866700560f14241819d228e2bbc073851b0a3a07648a1805f033a43f4066808504f23bdc39886270a62115c5934add878a12148a043c583b206746fd80e7228600ac3339147078a0a0c0668177031a053456e43c5833a37ec8a381d92286199c01580e70d4a0f140c6904f019a1b3c1338b05934239447af43c5a28e039c0a683c5019a2bbe0bb8add9ed223ac4788ed1134e3cd488243c5a28e039c13c8add006243f413283c515dd2b768a38279029a451413281ff05a62c1403f8adca28b451477d815d15df05341938aee9ddb0b4c3a08eeca28b039c77d914513c1451e073805f04aa095c14180cb049603340048335031a3bec4ae91458baa05d28a1c66f1fc137ee352805f0e3a45043338dfb0d9e26847568dd69bf7067412a82570506092c1908dfb129a0f328a0c1d9224d44ee35f90af06420b4c1a88f111f1144e620480d8a25b0b4c1918348a1e73b04706c2f10a8238342cd50dd85a63f5a86cc2d306460b32864c00907953e263a08f88a0bb0c8c88d4f459da23d12815c5311f693fbe015819d01a6038c0a6817b039e242c4778f689baf19ec6eb4f69829a1e5a6fdc19d05a63ab446182cd0c82375a4f1c92d06a1265e1288321105e446c1768e57127640aa446ce551bd907660ce82d903b219944468dfb01da3da475b8ffd203e3e1c4cb89e31c213da60ec819d111a42146fd80ed101a1a94332867b132e25343b78ead134a399c3148ddc9bf7223429a802b0cca067416c8485085a255c6fd88d51d6e3da408e488d833a20340ec82d91fde03b428c905d1ffa407c7c383e31c2224bc4f8848d0a3a146c38c85ff0c521f0c446505d83b23fbc076805f00663f84246866d0a3a146c04282b50e6218b27f7c665033a20340ec82d90066038c86490d91d6e407c7f783511c220d2c0b383df20ba14cc86e505d83b206744068665219200cc86c905ca1bb18ac0fb4fef833a00cc86c8eb70cca203449989a7086a10e424186470c921b547658feea1b306740ec880d0cca432416c86a50e3a436436689a11356386449b867b092e3d3c761839107360d2a86cc71d0d4a06740ec880d0cca432484280e304aa257424186cb13423ab470c8ed10cf6125c7a78ec308da244c413882f105a23fc29c84b90f654326071818d1ffa0334352871d04ce0a0c7a78257135e0a8436650bf8e3a3dd283fc11b11aa272a7b4c16703b2421407185350cd209540438483007a3da281cc455085540a6717818722291b4e08a86d311d53f9e0f880b703ed1b4e4618fd683b3067416c8fe707c21b4c3348535101a40a481c81d920bb407c3915039a052067440686d30a6a00ac7f383e115c238bc0b482d904aa017c07380c9032640e424180870a36410e2e88174a07319a42168957064624dc1a6501f86420c9435f46d3833a3f9c1f0816905b240a440686650a320d4c0ec901e8a3300cc073848d12b90766352816906a624cc49a89a7121a3cd436986cd09061c6428e851901a617fc313815303b140a60ce8fe707c205a416c880d218a3adc1a9901f925a230c7f64fe795c206647178fe7051e43ca7f3cae120fa2b8484c86a90cf60674406866504ae1c7486c86cc9eeb1c64390907e97b723c447689a71212074c0e785ff01a63772570c14d033a05a416c873f22223dd47f3867b15c200ac3348115219223ac35186a9118601a41418bdb05993f9e39f90af101a3adc1938fb186a23c441664ae1829a06740b4867b15c2199435290c9004a44225edc321144d2b8633d91110e7e00f40a6819d02d2125c5708033101a199435288c722523c1c4ad817508a217040cb81271c0a2f6a7bac5411ddb05347c482ef1252)))) (q (q (ReplayFast.packedGroup 6 0x26bc2288539216e1a9438d855f0dc60bf43e990aa98ab231c3a08a9c91ab11541e6878b9ece211a0d6c8df00fa084c46a81ad0cf600ec24f866713ee0d1c71e802b18aa016c02e832b04be09443c58167196a0fcc89e4cb58cce1a940e181c5037a341c2af8cb51bb9341e1fa86271a0d3156352867b10b61e044ad89af1192114437387410a721c6c556c2fd093927de01584570a623daa0d6c8d511be01f424f803b0cf6084c5568c55035a06241f989f691ab01f41a388df093e00ec33d821301a6315471e80f5035b199c35283470056067402d805d0656097c128878b02ce06b46ee855f07ea205c1bf41ad805614d416b873f01be238446a80a9035a046a3c5c6590c92199c3528adf1bba157c3c588172055377632c865105fa1534883478b8d4a199c56f802b0e82157c06f83f5102e23543c5837a95bf00ac56f4c5591be00ac03e849f007619ec22b85310cce3daa420c841108d27de22a845721dd237e0199109224e147440682d900fa0974031871d0cca1a9433d873f018e037c4d289b11e0a1b347a782cd04aa099c190824a8a3b01f424f867b04261a944fb834711be31547f09143091a198c28e87190e7e05543734c5581aa2ece1f9818902de07b246fc07d068e27dc352849f007619ec5d980a711be393c24689b70b8e14724fbc07d13ee2ece1a386a50cf6016c02e832b04be09443248fe11e9e26c48938b9d8cca3fe24fbc07d068e00cc06988df2211265e41386e291bf127c01d8f4f11be029a499c6a500ba09bc12b8240904b2e7404b8c54842701f401c821313ee1a9433389330cf6127c75e899701ea18a44128ead08a214e42a080db0e7e27424cbc9f70cce24cc352802b04262ecc03e8179029a05a4768910510160f9c4cb4bb380562eca698c6291e06209628d84830cce00ac4a689a1085a377429a880b10492ece4758f68926727dc33386a5042601f41a3893300b60174195825f04a2192432c8c0d0cf6127c5d9816f01ea413c04386e7090638647024bb380fa127c10989f70cce24cc02d805d04be0cac1288c0d0d621acc32c8649068e05340bc8dfb0152034c698807d093e19ec70284830a36021c04286270c2a05b4006855f176538164d0894d0cf6199c015842d0a6a42a43e990bd1c3534c633d86a51c323b446984dfb8cf61a9446d8e4f1d0226dc698d10519331c6c3734c0d8cf63af2499c07d068e27dc01582130072001c42d88db12652f6e3a088c8926701f401c867b093e02b40bc893296ff199c7034b0585a63eb24fbc213208d27463e98598926723644d786a500fa029c37380d3209d084e6eb82128c9b19e43a089d11f110976137825713ed084e03e821312661934133826f160a0974019807d09360cdc1699127101a38141728c98960b00cc8448e60879714cc1e54aef806610d24fbc71d0d4a126c02e82411ca238d44d089af0dce18ec75d86cf139b20348a34933806601f4326826704de018c8448ed88c9b00cc4998434842701f41a3864d139a095412f80030d4a084a4e6c07d093600e43268003068e255c18480a701a605bc01980871267120c49949579c9e26dc7a7464d80fa0d1c019864d00b60174195825f21120942499c71d0d4a3d3c8a489b1135e19947478eeb05421b2c4c488051d091cae031825f0101193603e803920d23d3a1a3c26704de1cba13fc7811235067605380d9800e236a03ec19d03b203640b4908501c601f475b8ffd203e09fc8a18f870056199c40583e31dce18a428d852109061c6436a89a513561dbc49b842d02220d2a13fc19d00fa03640b480e31ffa27dc84241cf8e42193203ec19d01b205a484280e303b21a9433d81cf228200ac3338933209e00f475e86290a36120c03e86cf1342269470c8ed1139a1dbc21681051c1a1f4c2cc8539025604bc1ce83a10dc901f60ce81cf01b205a40718933209e450433390850cf6017c75e86290a36120c60685210d4a059c12a83470102377400489a101963864133827504fe3afc395807c926745040ce80d921a60fa681083cc839f1a940ce80d902d2038c02f816703b2063406690fd04ce0a0c041914904ae120c246904f0cce2c1436740d9833a017c06c8eb7039e38bc84283c5203e0f8449980e707d124ce8a081cf210a067402f80d9078a0f8475b83cd12ae24dc89643e9a25a032c4968e510da50f16717828f212d073e0ce80d91d6e07641e2901f039e0fa457791431f0e199c40583e3069e24c449988ef134e382c314851b0a42120c38c864c95df06741e289f7a2820f344a688c321b91b4e1338f2f1d150fa60ce81d9078a0534893802b0da5073e06980e701c6449c0a683e102f60f340e7890f12ad0f160ce80d91d6e017c0ec828f078a3ff406580cd029a05dc864802b0cce0fa4813880b07ce44ec353899797b63da21f4c667051e07640ce91471eea0f344a6876f1da226943269104878b06740ec80e701c6449c01583cd12ae23547b440d980be07640ce86a50cf60f14717908513ee0f8457780e72286032c89f866704ce0364241851d0a361c645bf8627105a0c8c89b40d9878a017c7178aef01ce03240c9819b0196099c0ec91430cce42144fb867b0d4a067406c8fd116fe189c3ef851b0a42123c244871907d21b3c4d08e191e9a44ca1f4c17507c209541f48dd30b861ac42cc89970a99) (ReplayFast.packedGroup 6 0x1a94471845f11d627044c28de7010544960198e6b0cde0b5c39f8aef08a6008480b82cd124e24a44618e1f0aea24b44e0912502ce261422f913702de20341a6835107c63adc7018fcaa26f1cfc16b9017059a230c49689271c3e198c88f8e03226a3adc1f0912ca23f192c323911ea26b19f4701912b1b9926160b380331cd619bc16b86631a0e3c3c4c28118a24b00cc735866f0e7e0b5c0109017059a230c4e0892d124e387c33686490c8e2bbc00d80890106449422f84fd01ce37fc7fb8d071805449602c82551c3e405c16b845308de449412f8e11101a3f2c1a58e0307c2038a892cee1202e1cfc32586470cc6276c35380e30c8a19f488fcfcb0e42447a80bc32106520c8c80b510784f63922879c9bf1d4e380a877c6850f69434e3a082ed21b2434a1cbc8f50e7e0b5c1cb82cc980b3014869cc11059d433e13880a897a300e484e4bcd97ca2f442698bcc9bcf1a9433d90c51192039c727849f1bcd42de41387b89f97192c323912498230c841949014909f09ac864427b8d4e09ac02e8c1115e1008601984351f9642dc42781570d0a212c32587b905f600cc00d864904f60bd473d8f370f760ba4010897708a6119429e90cf12fa3ef2867ced11bd9432602e8240a16f008401e81570066150433e8aef08a6113c4ad89772157395c00d86650e7a270c7f6902ea0db3ab4809846d050a125438b4fef9c3e27544a94ed78d5a373a427c157004214a476b884b109e157276bc5290a72008401e815700663b5c577845308be118c232858f1cd6192c33786731e3212542f8844b0aba256c72b8e1d11e93c663238663200e42ac142828f0cfa1a9c24c8f189daf00cc21a81570a5200842ac85550be242bc2fa8d3100ba1a9c2f48539003600cc7f787190d3a3f2c76b86630cde401c28a8e31100e099c04282551d753fbe857805d0d0a00f400d87131df2099c32c906d09323b5c34f8f3b076a3fba836d06d0a3d3b5e02e803d093242c4237896300b22384041808506123b5c0b750818f9e1c8439c86010c5e3072698c01b002a420213dc27b1a621c3a855c64b0c92212c1458ff301161ce47b34f2b8cca3caa854ce1f1bfd422617787410f29055e019815712ed121e07380c882af055c84486a50042199485481ad0a7a114c33d803d089e258c756890112fa37b47de82e90f761efc3e18486a153125439f867b0a7a3a5c23641578a52422401081570aa9422684490978066117c21a5089804200cc21a9077892e00f433d86a5209f00cc735902b8cc619bc78cc4530e7e277a6fdc0331bf63c643368436a04f10cc8a34fef9c4a20fc45e4f6785ea20fc3ec8f3a9e331a746fdc7331a630ad415d8084804300cc010897692cb0ba41ed48dd8d3a1ccc115846e8e030fd440b88b8804300844b28aef08a6006c0198f1908be118c23288dd1cd619cc6988701124e387c7018199193a03941798f1a8e030b5c3a0867d0cca37ec4e0801b11ea3eb438082e90f123e1c3ae895b100e380c0cc8fee9a63199433e8741092e34c4352871d135e191437189270f1a23d246ec02112ca2bbc22988dd0cfa0b5c00d8f6712b6395c3808f878d4e397a78cc02112ca2bbc00d80331a0e1efc78c853b1ece256c4a7866511213d9e22990211d9e37fc1e24f19804225943df87410cf200cc68386a50cca224429bc0db1381008629b80210a722bbc22988dd91ba256c698c679006639ac3528e5f0cdd237633d884708921c3624a870c804300cc7b380208e1b125c83e40218a6e1534386813700423f2c33186470cde39cc352853311c627044488c030f7620fc79d470d806634c229bc0331a623c642a6803311ba3c647008aef204e1184342884b0a9a04dc09a853908a6008400d84151d9e0f1401d844f0c763e1c330870d0cde201c3f985331e820c7429b50279e321a14425854d026a14e4577801b204e42c414783c51c1e3a4c237870f0d3e196470050279e32153401988dd92b6253c73586630c9619bc700853311b93c6629c8aef08a6006c01987411e32117c33e8e6b0cc619bc16b902112b6395c4e18700a04319f47018449092a0f127f7c8430cfa40bc1fa89c307b6256c701828e9fd71d8c7878805100e0fd442188b89e333c644e080331cd6198c33785330f7e22427e8c16f181d3eb61698fea9e3300cc78c8f2f8cc639aa78ccead0e8204d429c8aef08a603fc00a8f191e5e19dc2a9844f202617c401d91149e5f005457781350e823c6422980ff1e5d3e1e0198f678c9239aa797cead0a72154c33e844f109e17c48098f2e9ebf0fd429b4f2f807640ea78ccead0a72114c22f867d0892380c809849522293a160b781f09c0b19f406d4dfb9186404c3804965806610d417e803308a637240bb8199031232d44b2868510961ee4698c64b1cd525963dd803b08a600cc24f884712b6258c75688ed11c225ac4be8965093a1f3c0a982d70a66448c08c858900060714052496588a634c422f80d512c934c60a986050b12341e2998976996b0bf44cc8725104e212c24f867b108e3a3c4d889eb8d4a27aa62ac4910916170a56fc67b108e39dc37648df9e3233f214dc49f108e39dc37442978536086414b4213a0ba0bb43a090ce835b01f446f88d50cf600ec24f866713ee1a940d6821315be03d469890fe95bf19ec33389f70d4a05a456f8c5512b6)) (q (ReplayFast.packedGroup 6 0x7063dd88830fbe12e433e873d0892387c4ea879503821e3a152c69f070606d403285910b1e126426784cd054a038c56742a5899a133c24c82a501c61f7c45081f715a220348a443f98f761f7c25c873d0cfa19941fc89c30d7e40a4190905687f319f44ad89cf089e1e5401e82e91fc90e0e89c81b500ca163c34f84530c0e45141c187df09721f9c02c8499099a130439e867d07f22254332805f0bbe1a9c4e1901312b6268422786cb007a203489a83c48bbf1abc745903b0d0e17221fccd1903962d121dcc669101a3b947654383966e072c68241bb9b0e21c468241b580ca163c229913903760e0c3ef8899114a22bc38983b91d160fe426784cd159e2d146d580b717be06d4406840287f319f4829844887731cf433e84991c0635f46c18d8512b61d5c35a88c6870706ec89c80650b1e1eec229860707060ae41fc82b7061612646c184e315790e0e34f831d03761fac89c80650b1e114c2ef84991c0635f470f89d507062cdc30383b90c1a2f5c0ee810517050ee666383b9076a1ce438945df8376181c89c80650b1e1eec22990f9061719f4415830b030e3c6c174850321710c2e33e803d05e2113c710879283771a7c2c787d309722b6c0dd8499099a133c30382a581c61ce456741bb8972181c03284530376112c01e803b210906ee3dd869f0b1e1f4c25c83df15b63ab44f78a9480cb163c34f8453086644e403281bb054a0c7418584b915b6102c4258c6686170c7424a87bb0cfa1fac39e844907f622bc4b18e1f11c227543ca878f05d20bc41d0839f1e36061c0c580a90966138c26d84791ad90a960dd8065227210cc24a858f0f76114c3ac84b90cfa1cf42248e1f13aa1e543c78a5509c6247c0e0c5df071a0c2c15281c107d9295625c867d0e7a1eec3c7879505d22954535c38d21123dfa52acd191142203468d47598e4210cc0dd880915b6163c34f8739103a36aa0ddc0650b2206ec0698759129305bc0fb47598376136c27180650f92105489c84330b1e1a7c201831d22821fac37d879b14aa35b4217859c8377019489c8433092a16442c7869f08a6252456d81bb063a0fcc3ac81e114d600f4225904b12b52a56390880718ce209c4434a6b8fd63c6c3d08c668eb3163c21980650d3e164489c8453092a252456d81bb0eb22984564810514d51d661b481e706e22a54564875915a106ee0dd8aa5154207da0ddc1bb02ee3a12550c88310f62a8437d8b451b2e36ac085837519412a8643d88711b3236bc5a5810b06ea328a0ddc1bb110621c443d8aa117c61bec5ef4aa18bf202e425985bd0b521ce440d8daa837706ec58c49498f7612e4201867d0e7a112470f89d50f2a1e3c2d0891f963218340dd8aa48c1b0ba40bb81211e3516862ef838d042207064a289490942247c41985a10c1906ee6878bbd03b604145b940658f92119489c8433092a163c3dd84530c0e12e433e873d0892256c70f89d50f2a1e3c5f08aa103822db40dd81b5039601945de41bb892a2c640dd8ae900cb17e405c803b096603ec748806500ba3fd25b6c3f507422db25f0c607039207342718b19115e2d12550c607097219f4219873d0f76125422984491c3e27543c788270b1e2a845308be1114a20345a44be18c0e1f242328433163206ec5f08ae89543181c25c867d08661cf43dd849508a6112470f89d50f1e209c4ad87c908ca163c0da81cb15422db45de8be18bf202e4259808d0b7a16a44118e1696db229445782b701f602e45f08bdf0d6a397a550c1cb0c0e2a94452880d15a10706303914b14c22b240e58aa5114a0fd45688399154207043ac835906aa2db28a5c0d52232397a8a4c16f228b451426781c9166d45163038abd14c213340e58acf115e2a928a0c69f0b1e2b6c633c721100e1ce46cb8b451b5636b440e88711a320dac0858ca095b7181c89c85910b1e1a7c3dd82290fd61c844038c6705720aec0fb8adb1b5e20740b74daf9b5e21c468d4adb900e211437d913d15b6133c6c2513d8bae206a633c8071b5620741ff8d1910e236b43d0884b108a333c40d83890bae319c15681f6a27316442c79141227244f28a0d1410fbd44e689c867b08a6125c2248e8f1362163c303871f1d861cd4438882d07f234628a0c67b08a6125c224895b09721a9472f513d8e3e1cd46d25139a27210cc33d8453092e11244ad86a50cca44ee39f88c6a2731a7c2c78497226f1c743998d82a24b19dc33c8e48a12701a4065828321263a2a829cf8712b53f8e49388cd01513d867b081189ebb42c424c803b20a5281646889c894030fec42186a71fc60f5a4bcc033082a00843ecc0230c9e39aa0fcc1f90cae1f644bc8eb905ae0b8c500497992f220fa3ecc65f0cae1f647b38f3b12f30ca44bc8a049cc700f41bb817f093243cc226844b0c7e14e475788070e421b3412a80851e463d72469c16f11a522360b3816911a500864c280331cd619bc32586490c8e2bbc229802100360bac60289271252230c70f8e55125a00f4446845f06ee449416a880d1e56405c8888e6301c63adc041816706a1398e01e82eb21e642745fe8539020a398c757512585d630144938ee1182244440b780890106097c4ed80e2911b00840198e6b0c9219bc4c282eb180a22344944c058e7e30126f3c8c313821d824c2c0331cd619bc39f866315de008400d9125218a) (q (ReplayFast.packedGroup 6 0x3edc493863f224a3b8419487cb21090fe618d838300ca019c03c87bb08a611cc51684cd0ca6196439d82ed0a5617fc44b88ad1df219e43ca89d7139e234472b83f90afd14ae0328383063611cc516806700f21a7c26686530cb21cec3a2852b0806156407581f48ab301941c1831b08e628b40338079099a149c0c585528a570bb43dd90d905a60c8c78289d90f26209c4178ef9115e22b429581f1027a167c63c44cd8cde1dec40b88a3114a228440784cd027a07c4295c2d306463c7c5818c8b0ae63232266c2ed05a6320463d84cd18fd11ce03287bb08a61f84300874105da3fc44eb89cf11a2395c71c83f98b0e042c165431b8706019434f847306363c9429982d705da31f21c1c69f00ca0e0c23983b9845e11ba1c1c69f00ca1eec229838308ea14c4015805907f217fc24282a287070194033866f07060ee2261c66f1d2a39aa1fcc189061607d418e87f087731a7c2378553045e01642f48a2d06150e0e0c4869f00ca019c0dd87470a52050485d846f0cfa0ba41fd80591f6e228c0fa430b83123e82183c52b0ab10a962d285b109250a8e2bf8f01084d09260fe82490045070636690010d9506fe23584148377014c23741b382ee06cc01d90b10932258c47081bb03122bc475041bb8c06035455f41b3830e0664301805f12f6032c01182930cb628a452d8ef9071a22bc51a407980ce019434f87bb08a610cc3e4846f082a0894117805300ae01643f984730f4a1e7c03c81b3092a06ec1888e9b1f7906ee0da897b028202fc0c3802302a607e20dac533026a0b5c17181b50c06054c58441b583ea0fec63e8bab0742327a0d9c4150be2125401d90b10966258c75685b708fe11e4470897d0aaa00840a0802302ee07f42998af10afe180c0c4407980ca10cc3dd84530bfe06ca033c0650f76114c03385ff00f210cc0d9c4950a6615fc4be897f1d5a253c224863b112101e6032869f00f203ae02c846e816f39f439c407980f22cdc05b80650d3e11bc117821d0456019c229815301d606cc39c87211b0506ce45188b1112e22b43e78d851a0a361c33e87f5061e0a8c224896311c244dc38981b3071a0c0c66341b384ce0fb47fe8285128a00ec02e84a1015a179c41940eb8a6635f203cc0b700ca1a7c2378053045e087403384970932134426281b300f21fcc45685331b2d01e607588b1112e22b43e78d19168a1c4c6d681c7051e0e4c1c68bdf00f2333a075c5cd1d2a18e407541b3845606cc6b640b780ca1a7c237822b00ce2af424b8499016e2adc2618acf03671ce445640b794c2014c03380650b9a2b240a98ffd0a6602dc31780eb8bde43a205bc22f043a22c444b87cf154a2b4c1c68393153629e403cc307030d019e032869f00ce11bc02c80b70366133c03c40b780ca1a7c237805900ce1804301843300f2138c26d80eb08f214cc6cb8895115e02dc0fa8d0f0bf212cc47980c5072231820d9cb370ae635f2075cb310ae6359a05bcb4b0ae6366203cca610ae62b22033cd9500ca019c24c807880cf01945a1815300cd02be219908480cf2d0c6ca838300ca019c03ccd810a6610ca033c0650d3e11bc02c8acd00a611ac5a18495092e13442628da51ad610bc2ea8067029e3822033c22f1686294452986f30dfa1be43308067029e061a033c1f5019217f4457806b00ce1fcc09c406580ca16442c7845301d601e401d849901aa112c6c08acd1d5a0164046896b01f6369427382b30d8a308a03cc0eb227216442c7806516861a7c0da8acd0376345c0d98bdd017202bc03c83e5029a0f1203cc58f0b2201940da8acd01d62d0c34f8059083606ec68b81b317ba02dc05c81bf170e44e43dd87df09721cf40e08895200e00cc03c8e6a838319f46328713104e210c3c78389070e42320ddc2b7054a22944578da71b4a1b0c3608c2300f635aa0dac0eb0b22163c0328b430362071c0de8bdd1a2e2e1c0dd8da509ba35ac03f81b5184622943618da683770c7445782b9029a3f72075c58f0b2201946ca869f01d607040dd830b159a13446d282b905490c2e5a181e7070506ee0dd87de838303ac89c858f08a607041854383820a2e1a185c499092a0fe20e0c58f0b2203ac24c91390f76114c0e087d3061637c2152c7210e7236920e0c0650b1e164434f81b5100e1ce46d382bb103a2522075d13900ca16442c7869f0f76114c6c0843301d6070415281b509710a9668b867d0e7a112470f89d50f1e1e541748a6a8383114c34f858f0b22019489c8d81086603ac0da81bb914a100c4068da6836b163c03285910e423692075cd81036a03ac15c8738836b1c6425c88a10cfa369c224895b1d5a397c4b586b909c903ae37f8c650df636a468b839110ca369c0758acd05761ce2075c0d303ee07d447985d70bf212cc2de881a80cb16442c7869f08a601940da9139070603ac115805300b211940fb91490bbe126426784c111e62a941f1901f0fbe12e41dc909281d70e0c89c81b500ca16442c782a50376126426784cd01d623cc0fb8acf154a45241f1872683770a9434f841b082a0e0c89c81b500ca163c2298a471a0a07042d08d8310f606ec56d8d850dde1bd433787670cc10a9634f8383227206d4032858f08a60a942efcd050382360c39c85a18fbe07046c187bb09722254450867d0e7a361c6c28449101a387c2d089d50f29) (ReplayFast.packedGroup 6 0x1c64174843509061b3c4d089a91da225cc09681c709d5163e3328455090a124c2c7873d0b4319f4702905b13bd163e1ef84b9107a22dc69f86ff0722312a2abc0bf1eb114ae08085ff0c56189c05f84d107c219940ec84ad0c3e02c429580330aae10e2295c455092614ac69e8c1f12961b0c3074557a23219942ab85598e7a19f406f8f050a0638ca2abd1111f9514ae22a8dd08a531cfc71945278cfa44aa058c483090a160c01084150066193c05889e089a30f841ef817d007610c405588db1dd609ec239837b05a21242266c67d1cbd124639f9017059911ce16b847288eb120c273447386421cfc166427b84aa09ec12f443184ce09ac3578063222d109e13889570155108624284ea8377191c3258f368367279c7ef40bf817e04068628626817f16442c586170c56187c0d980bf020206ec1fcc67d1b9a0e36332912a870719f401e8541089e3a9c80541bb88a61a1475789d30e4a1d2c17481bb2222279c2e185251dad06ee25681bb0b85040605f81b30b22162c22986170c4e18ac2ff80d502fa04043428eaf0f66192c24c838309661f2423c85bf1cd60694004800d2222050a1c1cef90e2e1c6413384ed1d4602a2080c62b0c4e114c07540bf836616442c584530c2e189c315861f1136227c449883d017e03ae0be80d5093200ec701896311c202a4578826716be1abc88b40bf907a1cf441c882708a603ac1c683f913ce0bb408080bf01fe170c29284ad1b9d040632c86ad1fa902fe28184530e7a0fe41c18421017e01ac08086531fa91086229873d07f2108425687c91faa197c070442188a61cf41fc8e2f028e140c08086530caa195c3438fd500460c0c2408fab08610fe633e803d0a820bc47ff8798870719f428182ed20ae0e0a1c6c177071605ec1c1ce2f13ce050c07f85250b8612b476b40eb81d61afc19483828593099c1d640eb85920c8441382ed01d60ea2164c17702f638bc4f3814301fe1a3c2e184ad222906ce2c8858b0c560f84164889f112620e40d9901f07060e340bd89e706750e362c8862b07c20b2444f88930366407c1c188390b3e0dca1c1cce119b21d4466f41b38592224c44f862b07c2164430b862702fa0dcc21084990b7e12cc0d9437397862eec3a88bc4860f03ec15682bb0e250b26313862b059203541f08499060e1f2408f82491c7e2a8a183c62b059205f431380d50c2e187c2328373060e0954406825700c61abc76c825104ee03ec7c18a7e86e70f844558823093205f42de85c1096606945dc430788ca189c31582c901aa0f8422985ff060e22cc393880d01f62aa2183c03b093205f406a83e104f61abc183890702d20752183c4991d5a235c70180a90d0a099c38742c98c5616442c5901f1d6e0b22124cfab04910b261648f1103f10b2639f82d512860b2417487248493047c20441f987c205a489641bba222279a0d9cd031a161d44686410185da4114075c5db1279012e323804a817b2d5c59986c915e501e629385530e85019e1748f3a80cb114c3dd869f00ca019c03c81bb0282053c05e80eb049208bc02b81010bfe17a42c3897d1d5a3b440fc81b303be42c487441f99d2a1fcc1b984c28203092411580650282053c34f831b0492015c07580bd00ca05040a781bf0d3e019c0dd807908a60c1c3e781f902010dce29883728493019434f846e83f314cc52f84cf166904060a787bb0b0e092459e897d169a14cc76888af112a1f3c4cf810103f10dce52f8b35098a2cba0d9c14f115a22c40f68177025600e40fc87cf0a66297c59f84d1166904067288ed1007204bc09582e902ee05fc1eb81ed07b6057408081b28637180439c872116990a8e57d8b1b07222d4a112c2d11f1107e60bb818d05e204b20dac4831cd502f60a0806500ce01e43dd84531f7225f44c18ed112e23d5c05e869f00b211d40698603029e06fc0dd845301ca017c01989790906124427787210e3a06d429990e1167906d63f087cf036a008c29485570bea17a4575817b1a6102f60a080650f76114c7dc897d1da23d5c301814f037e1a7c03381bb00f2401402f81770bea032c095800103f200cc4bc84910c6228241248b3d017a2d342998529055e155c84041f992fe23b44c184d908a611d429884271c16015c241865c82831a7c0328067037601e43dd84530282180c0a9858713061364075822503f240140cd8603063618dc151431b8c06401402f819b0332032c31b83e5055e2c6c18e8fdc83f3054c30181f906360e0c505891906e50e0e45788ad112a263458d8b53027a06641c68b0e8637180c12485e90c62225c2e6831b165a137452e431b89a21b6453342a3969a092653184d1167107e6802805f027a06640658e8b12320dcc50182ed03f10896032814102a6114c3dd86030b0e25f475690b081d7019434f80ea836b07ec50941b384ce0f5c190824900ba1794500414180ca06fc34f8067037601e43dd845305461e942a8846f08d608ac10e8225045e015c02c81b321623ab44be81410bfe15fc29984c30f9d05068588ead12fa25ac24c87bb028218042bf8d0709063aca0d9c1870ee603220a0c79f0f461e943e781b503660502151c0650d3e0c6c23a822f00b208740158531070601e43dd845305da0c0c54c8cc5098a133c151431b863619bc1c18065037e01e41fc82d10ed21db43a082ed0596)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x189c31585ff09263ab446b849903a21154313810109d6126424988d7118600ec31580d5017e069c0bc83090152449c02e82670cad069e2ff862b0c4e02fc080806709263ab446b84eb09320744421861700661af489381a7115a3d6421a823d0115069e4618249034e110c39e90130cef0a14462872e83a300ec06a84e712ea243c0e88e031559074606a814d02f20c240e8805b00ba05a481744eb8926230c7568067017e040431384530b22380c4ac8999111e23d2249c6270c5603542ff896b092625ac4a686270c56035405f8101108617fc24c84eb0e3219dc1fa868b0c1e1f7c40b88b68d1718ac31380d50bfe25ac0808067093213ac05f8843125a1a2c38c91271eb200ec06a88430c8e192c3468eaf04ce0a1405386a7099a2362346c6470d1d19de421892d0e3205a433b82570d191af63328667224d1a3e324870e8d1b0b4c49083510692201440683df0fbe22da33bc71912be0a1435780630e1e3b6416987411f5a248433b468b8e32016c02e895f050a1abc817870f1db20b4c3a08fad124205a433bc67704aa0d4478286b50d7a037a32ece831ead124e229865c80cf02fc08088430c2e189c31585ff0a72162c2c6849304c6019c124896b006610d421c848b0932035427587190966022a124c03b1d5a3b447ab81a7093219f422840678d1602fc080828f092610542c6858b0a72210c3158033224e10e432386490c96193c38788b300ce0664021813707b5019e3328ed1029a00f41248067025d1a2e3158627017e040429c858b09261a2c03e8495095a0a3c421861f0bfe25ac4d08033224e017c21c86650c8e192432586730e1e1c6445988a709d6034c64e846d0c7e19f436586cf1ece203412a82e3102202041bd815d21351a2e03e8495051e210c2ff89631d5a24044b5803300be10e432386490e1e1c6445984eb01a632740a6803d025e36f44b2465f8a721124225867d007a1532249c58d0b1614e408080bf0c4e18ac30f85ff090a197c03e84ad00be11541e68493129a2c8c756814d2042069a32fc48501aa2b744b784550cbb1264273465b82ce020232bcfed0e5d19563d98e4c8c23035425981790b7e11f423c847f034239ac0dd85411c0619f453c895b1f0e03ec15985df850a3b62124c73d0cfa150483641018c4e125c05f862b0bfe040406a84b5035a114c4238ead12d61c7427641018c4e092408080bf0c2e17fc2ef84530b221844241867b092e1c7435284e51c5625b401e84cd034d184601980211cd641dc32780e08bbf06b42edc4b10b1f11e457742498492189a2abc4b9034d14ae333903888eb25bc3b78918884f115433d8497090a1c7471541018c4e0404124c5ff08aa125c24283cd0e3a1842080c67b0c4e125c3ef86170c3e17fc3378033224e1c743c38e6b08a6120c2458e2b007600f421340bf8c4e02fc3ef81010cde092440b89510efa0bb43a082d10596249c4c88475105e125c7a94475817e0404124881712a219bc3a087df05da1df416882cb1252395449388cd1c36185c313862b0c3e11d47a88e2f0cde10540198903091639aa23ac4990bb5092605f81010cde185c313862b0c3e17fc124912708a6162c4ac852b01aa126470180331d5a39ac4b584748a57256433e91270866114c33787df203e3b5c82b842793ce04e470d880f1fa9092631583e1017e040430b8627084e254445388ab0e3a125c1248d08884f189c24b842713623bac82e4427905e3d4a124c66f086612c423c83ea8203189c0808497017e040421384950fbe189c315861f093201f42c5807d0a5611541c189e71e7e3eac1f08169049205d45bc8b730f120c0c5b8452b88aa3734194911b124e136448c4427892a189c4ac858b0b1d0406313845502010fe672b893b075104b674090de8203189c31585ff02020354242868b1231040605f87df0c4e18ac30f85ff0cce121448c894d12963ab4768896d09ce139402f80d30e3a04044ac867d1ea2112409683e1226904b67178667025a10cc065912b1d1504b6242807d095a124c6768d3b113e1e0c69f41018a72112441b867d0a9902fe30b86270c56187c05f85df020214d422a812d0aae34ca096c4850c4d04062138101025a194c1fc852a8ca7407c16c880d1d6e0d2c49688c30921183e3348535005640e2306c6e3073e1b9a2f2c97109d5109e2ef86270c56109c2f245e785aa3c4c7f645e58bfe18ac313812d0bbe05f406a803b0bca179c46d88d71dd6241c0ea81030921067602e819c8bcf05f406a80a915e22d7c2ed82670d5e289c0b48ed9064207544068255206224222f2c17d01aa075c483890b11ae23bc05285db000605a416c81148bbf02fc2ef8626825b02fc313812d0bbf12542c7c49900f904b605f8627025a163c242853508aa34ca2edc0d502fa10c4054458f817e2bba096c62b017e185c313861f0aae00cc0964557892614d42df847900fa05f40d28bd4825b120c31583e1025a199444988a7100a02fc31385ff0916155c03e80d50ab2022c21c45598e3a1a94365868d09d5155e30b862707f212cc258852b8cca189c31591190a06155c2ac911e89a300e488043f9a22218aa0ecc6bf0d5e3a2c863412d8bfe18ac31380bf020213441f081d9095a0f7c30f8665223214ac12a858f0066155c323864b07f212e441e8fcb1e6e22dc79d817b0a72) (ReplayFast.packedGroup 6 0x5f43c181af9096283a047c08f0c961964268803b035e1afc4938f5908323e1235fc1af09a2023c325803b1c3e3d64346c453084106be333868d011e1cec268803b008217fc41582f1035e1df439086190d7e1ef4403875b11091afe178817f10561d1442a8305202e2ec465781610351023e04786bf09321eec268867d0a8211b470f89d521111afe0478591035e1a34823412d86421d0417782ce811f134401d808f02fe0bc43bd812d09a20bc40bf8041105624f43c283e308621afa3c2c3ad0752099c13583211cd91df60bf80d5029a0f947558f80835f1344178817f008220ac01d86290c3a067c7c0815b035d1dee04784d108a61dec1c186288ef7114c26890f3011d1d6e4f789f31da227145fe875b02161d723b9c6a70d961b34241825504ae05bc0444767a0262702346c4d10a8219f401d868d00c640bc8068eed0c511a36015854100ba156c42d88fd12b63d5c85086288a5719a429a842a884319f42a0844e8833114c02085ff0066117c24c867d0e42380c715895b09063e1c4bb410780561e02047c4d105de023c2cb8453020e249c4948e1f1caa3b547018628820f0bbc3a0803b1f1223d416782d106421de448a86630cde0174353802b083219f406f408f89a20bbc3a0803b0a72162c34688f91eae04bc314808f124e3e24167852b020e0c844a682491229023e29c84d10e820bbc2c5868d11f23d5c314803b025e437c02085ff09b225c429589291186270404791270cca201c3de82d70eb9023e0158781011e027439084208a570bbc7c488f50216041c29591268d1b00ec72b88f5059e449c190802b122a017442d44d180761a14346862902f213443e987430ece212c79b8f970b16437c8a188f911da00ac7b4885b0ed3016c02e902e8ecf1a34314819f00820f9426887430fa605e430e815b02f21a147a5901711f63b52285c06307ca2e5c7308ed9081a0d5a0adc3e504ce10c4135840d02d21abc5ae815b02e90fbe1f785c289a31a34314850b09a2212a285c041100e1a3431481790076142c29c858b0b1a1cfc3ac8f970c963f8433482d71eae14d447c894f0ec51d6616e81308a171a3431487470f76164428586490eae3f82285c68d0e8e16443dd86290d0a1d6477c850b0eae2bba3acc68d0e8e164431484f30eb22bba3afc2ab08211d663dd87578e7e00ac29a82d7029a41fc3af47478d0a1ecc2cb86c189f2144477c468d8076010434684530b1616443608665100e1d1c0dd80410e4217fc24c86270ea200cc0da474780821b04403868d0b22162c39085ff104e212c0bf874721de19641759017180a230c72b89ef1276222c1d783e308611d1e02086c1100e199401d868d08a61c842ff87470ea3126471584e50c7e41d23a3c7a9109605fc360866500761a3422980410e421a142ff8483090a00cc24c8e6b020219243a384ed12d625b475688d705422d7c7314747890600ec24c884b02fe209c02086c1100e1c842ff80d301aa143c4f7888b07c605bc13d80868d831a342c8858b0d0a1d0c79b90ef104e212c17486c109061c9e2428fc88d83114c02087210bfe1b0424c84e48db300ac2f189188d8310cc01d896b093224e446b817f02022bc435786b90d7f405c1d746b993ba3c8c34e8f708d1f1f4c6ec468d8932010439086850c56449c0198f59086a1924346845d0c2e370c4248ff28d1b18ac345c033086a122c2f584b28cef2e2c6cf810516ad195e80b8f408c571264313c0410bfe187e22a847588ea3ac230bc4990e421a14894912700663d6440384350c92193c339866d091612cc22e8739045208ac7f982b5055e0a2c4228f2310363172275c805100e254219ac059060d092602e88c0834f0bac292410182fe07f4194896915e2190c46c8e350f9502fe1d582e9216d019e753846c808302fc08088430c2e189c315861f00ce010414781a700fa12b4124867d066a38bc0cc87410886124c27580fd02960ba4308892709b20f34893461185960b3c169832107ea0f62275c8430272170c40786ab1022200c1698321066e0b3435389270d7a1912249c0ff1ba5110e16b844307e21afc0b48eb7101a0c847d844438cca0a3c42186a70c8a249c7d688f507ea259219ac67d00fa12540a6854108da0bce4b189011bdd09260808041034e01f425680bf051e019c42186170c4e187c25c89590d0a3abc0dd89d313321ecc34c888f0cca23d43a585c31166249c0cb84d9134e0f641e6832d066a160c81a41a7817e0404020828f00ce210c313862b0bfe114c2c881a7049225644cc87b30d32223c32a88f50e321254493897109c90926229867d049238bc0cc814308a6017c64e83c501a6125421984e7215625b2124c67d029a00f42a0844f168e2d2c4b187851cfd069e2c880bf0202010414780671086189c3158483090a008420a80331cd6193c803868d0376010c24a88a70cfa053401e854120561ae45a4404180ce02fc08088430c2e189c315803b034e120c24280330492114c2c8846508c639ac0dd867d0cc619bc339873d1c063c644ad861113860a1402042498c4e069c11ec48504c5010633686730c9e19243238033082a008405f81011086185c313862b0c3e1c3c80388b30e4e12cc2df847f0046011c020823505e6023418f83d5010605d41ae41d191b6236477589c30ced069e0808067017e)) (q (ReplayFast.packedGroup 6 0x38420d9c60f00650596036808f124e13640b2860f006606ca0b2c06d0e7e0b5c04788c31382059472b893b0a9a002c717850300be010431480e709561d1c1f2913f0196209c13383aa836701b439f82d7011e249c26c88c3138205944d389710016140c020860f0e42201c33281b3210a0f94329911f22320fe67388e6a83670104390854d13a6002c02f85ff092a17ac256859708a6139427681b30906034c2e8808282cb01043dd8807015f19943ae406d8016140c020806d015e38bc02281650e861f4c1fc8627092a01f42c5840087f31f4c3a191270cde162c3bc8f8f21dd0596415911b1dc6254a057c06d0016140c020816507f220ac88d89271e0a13644ec83cd12a602bc89343f98016038c02f86850e861f4c1fc8187210a15347848f7887f31f4c3a1800b07f2189c24a807d0b163cfc200cfab060243ba1fcc7d30e86002c02f91270cde162c219877921de032c189830c82cb01b4005850300820f940b2803d02f60bac7c0815d11fa23e43a187d309b2395c1e682c70cde44720b2c04107ca01b4005850300be05940bb83f905da20ac88d89271cae136449d83cd074e449c133843301a10fe602086850a9a1d0c3e98f371f2e17b431a85cf080217820b2c04107ca01b4005850302ba1a142a687430fa63cdc7cb88270bda0ea431a893d15ba17820aec2ed10560fe488d406d8016140c02f80410c52185430e80e70956056c19a83e500fa44fc33384530b161644282806d0196099c7458f2d0a4e1dfa036c05f00120054717808307061d0c4e98fcd02b9002e02085ff00760594314800b0012004c03683e502fa405c0ca86af060e0cd423a802b04aa143c12f8781121a05a40fc84a3125a024449c8419074a1a143a187d31e950c1e40386651e8214d4275419580760174609891712363bac0838335011f0b5c248406d8082023c0b286290c3a002c009801500da056c00486150d4e134428686850a9a212c30487b91e361d2c0ca85c280db1abc142806d060e3b62251c3e502fa07520adc48909461ab480c414b87ca05a42068b5c8017002c0b286290076052c287815b020e091e22f904682b7010401d808f02ca18a430a861d0016052c287815b121a405c0be83e504aa17fc02e86af1246097c0b482d3101607e40ea85e7125a02444618419058e172c3a18f9682b7405c0be80fd034a056c1a1802b0f020174357825f0a1605a40ba824716b5143e12a891b126a304c0fc825e86871234010414b8016059430e86150c52023c020814b001a006c07e80ff060e1a9c268850d0d0a153442586090f72170c32c848909461202183c6af060d052e047814b06861abc142806c8687002c0b2861d0c5201040a586af00c60c1e12f8285144e0f9c0b482d310163e4c0ba8b7b16de0c640d5414b82ca023c01d86a709a2143c1a180330a19002e0b286150c52023c02083070036002c03080630d4e052c268850d0a1f15340a3450d82ca00ec1a184eb88be4422268c03b05d20bf433e834308be0cd435e8f0682970f940be9017034a304c1358e5b1c6a153449d814b05d20e92183c30708eb059419a86670056023c249861d0c2a18a402081af07ca05f480b846508ea1224286808102ba17043558175086210642a687d313a505762e1815902da05744058821176d11d60478165066a00ac33381af0c5201041f2817d08ca405c2ff8089010a059c06985170a0207544838e51118624e44ed911b0d5e1a143e987431e964112232d01708ea119433e874120c511960168031002200ec342854d0fa61d0c79b90ef1e960bdc4138785127a001c02e86af1db209dc2324475805a00c4008800f202e1a8c3538f231db209dc20c86850a9a1f4c3a190c321dd11968608e488833434c17687ec835f00ec0d783430d461a9c2ef43438e8219f433383390c8a031c0838927122e01744ca8a56835f15343e981ae867319f45ed433588be450a183c165007601044038665060e1054246803303d200843278022860f1cfc16b802b0a6a3d043b183211382092440a41e988be3f820b2c0410bfe126430f81e902ca12640209129224e1c84403833501aa18d42d985ed1036363c56282bb060e08cc39c433582ca449c894803303d23b5c04784990082186419c8f590c9619b419a85470a590ce60b281e90c3201047ac86ab224e201c39084990cda185c3de83390fee363c6c9873904521faa19cc64701163fcc39c4335900e1c8440d85c31b1e01840b580b683d31a2c0b2c08f09320104229858b02ca17ac3e484b30866118c2de85a908f211fc31a81e3808217fc0198e6b0e42206c33981e901a6078c2768f1b0a1e25aa0f4c041100e1c84041808503be05bc78d82d906863dc4653416588a6126401d80410bfe11d43908165090638ac31d867d09d61d420b2c04108ea00ec04784990b220cd426881e90e4200cc76b846308ca18842c589851cd6192c3378fcd02ca10643de80631b1a3dc40424165a1fe274c87785c305fe0bdc0c0806102d637940b283391e3911d62298499008217fc23a452b805614aa0f4c4990c4e0cd4268849908c607a402080f30e421ce45c28d7f020a2cea268c4990082035431a85cf0ba2134402c80fb023e0aec2f08721100e363a268ca5d1576041453443358b22162c04784990bde18642f680d5066a2af453b8ac3158e) (q (ReplayFast.packedGroup 6 0x1a943648c11058609b411f42c39b96405207ec02f059215347178041001602f4416862907ca1f4c3a1832f0cf617fc065913f04ce1c6c75f89b91c3225044f783ad11160ba4402804b0f6902f6164802f0fa60cb430e8615017a15344738ddd01fa006c2528480857f0b0c47140bd8c52010415f83e7065a0cbc1b9861d0016053438d8b1d06ce0ac404380bd07a605d21b3c62900820f9c1b98b1d08260c641698b0a857f0cb4017832f06e60b24314814d0fa61d0c00580410e360afc0b3808714ca070c58e836706de1dda15fc00b00821c6c0a687d3086a2b8c5aa8a6510d621dc0db8b5916ae2bb41ba8365079e2c2c58b82bf162110d60a68b1d15c60dc41b680bc80db117c848402f805e01b439f82e9001619ec314804111ea249c21a91130d521914331866903d110d647a88c3125a0b5c1f3880902d23ddc28c835287df114c292845e865f144c280807c80db039c036432d8a0a13cc03e406d80821854005862900da0cb40d185c110ae056441683e5005e0cbc5908aab037a2df21b9c51109fe01f2196c02f00da0b2430a862900160104196807d09fe20b41f2817b065e2f045e387a110ae2f0c3fb887317890cbe18a89e908210cb6020800b105a18a41f2806d02f600bc30a85910a2613e4066832d06e618245e3432d862a1d7a017c041001600bc416862900da05ec30a832d065e2b940d185c110ae2c52197c02f05d601b2196c06d029a18a20a3c7ff10ad00be0368629029a051c017853500560b5c383845300fa1254005867b0082046c4758e1913d5051e22f807d09e62bba017c06d0c520104017858b0b1a01f427f84f3029a051c144c53515dd051e5a08867167d00be017882705921c942c8807d018a13cc27f849500da00f4005873f15de19a40a389e50512107419686db199a04946cb432d98c20494619428985121b6c617812518a50a2666181251ad9051e33d814705121b8436d89df083a2cca144caf7083a2bd20a3caf90db62cfa017c82705921c942c8807d0a0213cc252861d0c2a00bc1ee8321028e017c7bc8009086a172c197832d07dd051e00a8fa8805f209c16487250b2201f427987dd0f760a2413c8147086a0fac0178e7a828f1cfc00582830d52099c03e849500da19ec31480410cd226744d786e710c21d5a036c2c9001601042a6806d105a151a036c2c90a9a38bc005867b0c520104293849500fa114c289845f0cd201b40a38f1b0a56006c0cc894d019638641338ebe80db1254717867b05d20bf41f2806d0e7e185c0658267075a24f435280c68a4f002c293807d08a6177c22f461780b6247403446098fee215a2efc6690a6a1cfc4cd452789f2149c3dd82c901ff15342cb40fd91ce0bf407e80ff0e4a1edc2e145278592153431485270a8f06646e44527801619ec02085ff07ca149a296c73f21b1149e40389eb20362222164c2c900fa13cc24a800b008219e4293855f2121149e00580411052145c3a086790f7a149c87887910a720ba41768ec68a4f002c33c804110520b2403e849513aa26444f542c98016010441482c90a2f3fbc28642c98e8213e422f85130b16002c02088290cf218a471786a50cce191402f907d127e032c17683e500da0b22286c541007a19f4210847508d910be3308fcf083610ba285c7430fa61dda1fbc5ad0675073e2a6818705ee3c6a036ce2f02ee3c3489f400b80160fdc036807d092a1244255406d87ee002c036828f039e017c229858b0b2210cc1e2850b10961952285c03d0842258c48084a3829a37ba1fbc1cf0016010440383f700fa12ac2f586350b9e1734894845520450fde005806d051e073c020858b0b220fdc42586550e8e06ec2f587c90c6a00cc2e68e6a87ef1644229873f00da073c005805f00821ef4251850b193a0f1407287c908c60fda285c67d007a150417784211c421e52251c28f00be039c2558c9d18b600f42a082ef0eb10fde40387210e7236ec1f8c5cf0c6a16cc40d41cf8016017c020862901c6073c229858b0b2201b40c6828f1ffa32747078f79092a10cc3e48009008a118c390880705ae0fdc1f884a3124208a4495873912bd0fde332873f0d4e1dcc4c389a11096230c66a8724839f002c07181cf0a1601b40c683f703d9142e0e7850b046208a400580e30c5201040b788090e423adc40e87391abe30a456b807f09ae35d2285c629224e002c03e84950c4d073e005807d092a18a40e784918c4e449a0e7c1cf0d0a002c03e849501c618a402087210d7a201c3138033092218fc036818d109613ac75b90a30d9913ae0b78fba892301b4005862900fa12540e786bd0c4e00cc02088070e421a1402f884b0e7e124475b881d12420b4c7f682e12146179c4618cab18021dcc43589c11be9073e005807d092a038c314805f008217fc33e86bd099200cc893806d0e7a3274248854108da256c1508263039d13263908455099113464ad894b0a5512b673d8f5889471abc74585c88923373402f8721100e199488c90110ee511d62298165892a01f2036c00b0082140c036873f02ca19f41768f330803273c72b911a82cb01b439f800b0a0601040b282eb059e395c49d84010c5212ac8208ae1104e162c2c8874688030594005806d0a061cfc17582cf124e13640d988c3125a269c01e805f00820b5c8808721100e19943b98dcd1d6e) (ReplayFast.packedGroup 6 0x21442d5863483c7048c04a800b008200bc38f85ff0fa6125c33d81e304ba01f422984c9006619bc735848309ca3b144b5803d1c3242144f59079104e283a12ec0950246002c01a87d30b2e078e005802f092e048c2c5849082470254017800b0082048c29c858b0bd201f424a81e30a9a19ec258846d08f2256c577894b0c1d078e33c882921e227544c88a7c8247002c020802f0e3e125c12e81230f92047c0e385351afd071e34e8736824700bc005849700821c7c39a880702460fc46c785eb096216a431a41238cca002c020802f0e6a09742c88453012a125c38f8123210a36346bf803d0e9e2792091c6190c420104403800b005e1cd412e846308a6025424b805f0e3e12c42de84791036078c0e38b57024636aa12ec09500160104017871f00fa17ac25885bd0b5211e431a80e30e6a206c4038ad71aea135c6af41c781c6017c0c3818d03be020c0d5c03308aa069a029c05300b2032a07ec069031a0a0c7bc409583560254017800b04ba017413786a901fa010438f91270d7a201c75d8255038e034c06a816f010e120c36589a1041738647a741c78016010401780950d7a03f48938807093617fc1318558835703f404a802f0016126c020871f03561cd44059127103a363c2c781c68247048c5f541ab81fa02540058041005e1c7c39a81ab2122201c10582c90bd612dc2d4881b04c635d2164c041100e002c017873501fa025424d871f1b1e44a440d420b8b6616ac10541ab8b9a06ac2d9820b8b7216f435882c2835717340058041005e1cd407e809509361c7c0d59127100e206c6c781c78bd612da0d5c5b108f206b441688571b2103f6315802e817b12d40d640958b22162c229802f0016126c020871f0bfe19ec01d8e2b108e120c74789b10dd6109c83b8a7d196900be00580410c5200bc05e80fd035602540e3845309f2211c74789b104150a5619590148417127c10583e70e363422105c67b093e0d1c3528c98838f002c05e81ab012a094407e80410e362bbc0e38cf5041633f20e3c00b017a0944020871b0c520a5457780fd038e0b24197841d167d0cbe00580bd04a203f459942c9801602f407e80410e3618a414a81c716550a5600580410e3602f40d5825101fa2ad455c8acb083a2bba105c41d1a2106c62a68dc88357144c28081ac812b002c05e802f03620d1c005802f036209bc020871b017a02541d983b7077e0eec07e862910160cbc6df882900c6398412586510cb206ac18e8f3a8363002c020871b017a02541db83bf077603f401786150c522a2c639882915fa06f45b281590342153439287d3059220741b84095801602f412880fd005e18a4020809504ce082c3528665100e1c6c0d8829500ba3aec12a808706e20da416b8ca68363201c40e8beb15ae06c45ab4295817a02541da800b00821c6c1e7820b07620ef414a43cf801602f407e802f0c52163478d8179175e2bb40928bde852b0104403861d0016405432886590d623cec40d88290f7a3702105c00b017a0944036809505560ed41de80fd005e010438d820b052a19e44148ad917da025c2af4295855602f41da83bd0016094431480410e861f4c79d86470ca238dc3bc83190825082e00580410e3602f407e802f0c520a5410583cf02f22fb4414874322410f3e00580bd04a201b4020802f093e19ec2af87d31935025600580bd01fa00bc3148041012a09bc38d8a8b174606c457e40a78076029a1b3c05d04de127c01d80ac812b002c05e80fd005e1874020836706561c6c4058f93012a31c21b3c00b017a03f40178041065e0d9c38d8347101602521b3ce61001602f407e802f0c2a0104359871b174612ec78a432f817a18740208e610ff22084397409595ae02545f542c9900e1c6c63842518a0a13cc0d640fd8a2213fc0d640bd805e187430a862900160104138817d04a203f442b87ff0b7216f42e087fd0fee0694164840d017a30445ca42c9834a05f41f28271178a2e5c404829705850a6624f8c5e84a300bc314817d00820f9400582710c2a094416480fd046e215c3a1854d0b7a17043fb81a500961ed424f84bb05ee2e6c3af8bb881fb00bc30a86290082002c07e81a502b220b41f28299005e18543148041001603f40d28159105a09c405e8c6316d2041457f42c98082002c416862907ca00bc13886150fa61f8c11b80fd034a056414c84110ebe0adc57f8b69037a2a4214ccb211a2a04145be4251805e18a40be800b04e21854020819f01fa08dc42b87430fee1f4c1f28e1b0eee19ac38d825117822e5c157873084a30c64208875f029a0ae457e40fd82fa20b41f28271178e2ea405ec75f0556086c14c402f8c2a18a4005804105920dcc196832f005e1d0c3e980bd01fa0d9c32482510b16386c3fc83d286cf03f4020800b017a0cb419783730c2a18a41e7858b06ce0f4e42b814d0082002c4168dc516b10f3e07e80bd005e0b243e9874306e61854314800b00820d9c42b872503761a3c3bc86891f1d0d9e0bd882d07ca17040d1871b17da2f043ff840d18222ed207ec0bd059200bc3e9800b0c2a01042a6825100be03f2128c98b0f6503f607e84a5092a00bc2498041001602f431483e5065a01b41b9867b0c3a18542ff882d0d4a1c6c33389eb135e386471a82a113de222c40583670d9e35dc12a88570ffe09441948ce286cf)))) (q (q (ReplayFast.packedGroup 6 0x12c2022c0170d7a02c4245804500d202d423190a4816b02c438e86a5002e1af424586cb008a01f432886b3096217c42fb80db016a201c34740db802e01f4058871d0d4a1af424586cb008a19ec24a83390e82255406389b11d860f344179127101a444a05dc069025a289a05ac4b91f5d02c600b823c808b005c33d807d0e3a1a940df8009002600fc02280b50d7a02ec24184850162160c8a38dfb0106036c24889a081b7095400586a50d9a412409c880504c20db473d87e7117d02ee00b86bd037e01f405a8e2f001219ec005871d0d4a02ec367825513c211e46eb84b1224e17c44c485990972414c28640bb802e1af433d86a5134202ec1bb80da837f005c0df823d01a6038c24080170d7a01f424a800b0e3a1cd43038d570ab2201c25b44818902122e00b86bd0cf61a944d080db002e08f435e80bb002e0dda240c1bf01ca005c35e848104da01f411e867b092a1c7435286cf0d96095c40283f50916209c7cf883e896f1154893448b801622e445d87e50e65120600b807d037e08f4069867b092a1c743528f4f136226dc35e897309d2031c22a8376837f06fc1338f4f08c726c43b780170d7a19ec35280c7079a0dde39f9126837f005c03e871d0d4a017c7bc85f9047a06fc1bb87b1212219943678255086b00cc4f04377802e01f42fc84b108aa11e4625826d1bae06620dfc01700be3de411e81bf0cce02ee22a80ba837f005c03e85f90bb502ce13883468043180c2774017802e02cc01087c900be375c8308e3c817726844d28ead0ede41641bb404380161f7c2644021804202cc24b867b002e114c38e86a5008600f41bb895b12c63ab4747892f054224044b589b10dce3b0c13381bf0cde02ec066817700be00cc73584831cd238ac21a818d0392181c88244358cde00cc73584830d4a20bc1c8882d07361f4c3a189510ef2201428082d106960b7e1a682550cb506fe0df867b092e114c021803d06ee3a3c4d88ec3104e256c1508021001602cc00b871d0d4a00cc83b81390906444c4c485011f0e41aa0dfc67b092e114c021803d06ee3a3c4d8871d0d4a1b9c4b1890112b60a8400b860d04da00cc09c8f8101a104e6332880d038103460b7872a8087010c86280430cca02cc71784970cf6005c38e86a503321cfc06389b10dce099c21a4043804202cc24b801701760edc0cc84930cde00cc2f09085076e39ac0c9819b0906122c62a90790272203c7da40218166125c00b84530e3a06fc23588dd01a2118c05d8a4b00660b7c84283b70086180c0cd80210902362216fc49705bd118e86280d085bf0c4429e89630f5e240447f40d1892e114c068843305be00f4332873f13c90b7e24b871d0cf61a9405980d10866199416f86e704ce005c7178199086b017c7bc42df8cf6047e89d89ae81a323740598497002e114c38e80d104ce3d3c4d88e8f062241ea068c0cd031a06640a88b3a8167125c33d801708a61c743528847096a258c747890113621b9c1338271016623745608f1501aa2f6451781888167125c38e867b0d4a114c4238e8f13621b9c13782711d86256c72b84b5002e02cc231811f08c60ad411582290442086439a869d04de09c41338e5700c61cbc2e4824b0cb20c8416f8e410fbe0302059c00b04ce2b0478a80d517b21cbc0c480b300ca150459d87d3024a3b6a059cd89104e36344348fa2802f114c38e86a501a6005c24d867b0076211c756896b09d2120c242904e80e305fc867401781a2002c059807100d2005c24184b701a6114c38e867b092e055c7a784e91d86099c4b5896d104e3ab432f843501c6362484c8607105e12e403d87b31db110d615084830d4a10cc72f8989097243144cc40d1816601c40348017090612dc02c80d308a61c7433d849708de13a434f896b12da3ab415084490a7214ec21a8faf0866199485240b3802e120c06984530e3a02ca038c0170906034c229871d00e202ce4db8973016501c6038826d1e9d01c600b84ff12d6034c038896f0ede0342280c805221a205a068ce190906114c38e86a512323a1c0ab8f4f006e066413380d10866199439f88e289ff005c24180d308a61c7405944c987ea22fa25bc2bb08c5055e24b803d09d238a41bb40b3892e13a2011ce2f2261005e38e80e508c6005c24287c9092e359200bc023002e017c20a815700661f62011c0e508c61c7471780b5092e35942429076802f0394231805f01c61c7425b8485082a00cc0108023002e02cc05a817b092e2f62011c97b004609b40fd8293144912de072846300be1c745228a43092e35943e480b5094b00cc010802289231cfc06d44819376002a231c69d0e650bce179850c887b002c2ca44359b0636342b18d7e884f14bc33490511ec63dba210cf730eed104e2e8863287e3343468d843d19ed0f4e2f988550f3d0f3e318800a87770efc15c841111390ede717900482f705f40bd8042876b020428480888763119c350436982fe06a45e4432f8d3a1c42164c7c30fe634ac1588c2a84bb099c14286a72191078e229848321c61232091c6af08761c5a04ac03d08410106015855a806b19e441782711da500be02e8fa68017025409180410016097401a9127092a078c33c802f0bfe132212ec00b03c619e404a802f00820b2412e910321090b260058041005e1cd40f188290e3e125c6c8425d8bda) (ReplayFast.packedGroup 6 0x42d4219854105de15748a38cc081d703ac1328257064e0cfc60440eb802e39b476c832107660f24387873901d632e461a8b13053e0c3c13983ed1222251a075c25505de3ae425f8f2b05aa3fb458688c3020a278a037c01700d639140238013043e086403780eb0d5e289c0908123205e3e2c19b87210e72202c410895f05de335a091c01700d63914037801301d61abc5138ed904be06ec00980170d5e289c2de85bf067504862d285a9096503ae00b806b1c8a011c075817f04d60bac5c940eb80de005c0358e45008e1a1c10b821f04323e2c390873901d61c3c1ed86ad0d560fcc259826504ae202c2d28821185103ae24c80170bee212c25985410cfa16dc23c846d0aba256c6b68f87204d01be00b806b1c8a1264023821f043201bc0758f8b1eea1ce46648bd902422cea075c17f04d62e6a037c01700d6391424c80470d0e086c10b821f043a0864357815702461c440bf8739113a2e6c5dc8389175901ae00b86870436085c10f821d05d2083403582ff05f21d0405c86af093200ec33e80eb00de048c4138e230a72057a037c06f096616cc2da85f10286006c0c5406f8b7a16fc037818b9db2289c19d825e81d703ac01d8499002e01ac05c86af05fe1d0417c82e9031604f40af84b30b7a01bc76c8a270b3e097a0afc67d002e1abc343821b042e087c10e821902461c44413873911362254711853b0b2903ae24c801700d602e435782f90d0e086c10b821f043a086406a80fb02fa0a9c00580eb157e048c3888a7707762a8c0e58a5c81d701ac06a8219043a03ec17c817d054e005c05c86af05fe086c0af81b701d60f842048a70836f002c53d8a6d002e134c53a8479096639b40db843082bf057c2fc8f83144d0a9e17f821f043a11bc22c853b14e604f455840b985fe396c17c406b8072126405c817f00d62bc4113c8d91c6a304a035c0170d5e398400b86af017201ac1748687043e08641908305044e212441e84b32215089e00b86af0d0e086c10b821f043a0864091870f096617c439c85eb12b21cfc41d853d097216520ddc4b3036f16cc2da833a8173126401c82e9002e0bec33e85410e8211b44ad89631c3e395c48082cf02620c840bb8179017239b20abc0170d5e1a1c10d8217043e087410c81230e221ce4421412d8c5e002a05cc741124e27541678321064e0fcc1ec882710861e4c3e0800b1d0901c648c88f7026101ae00b86ad0b6e16fc2d88687043e086424c806b0e221c5c39c8843107a05fc0d4855d0a822f5a035c4990b6e16fc20b85b10072083417481fb08f211fc022806b0a7215743d582fb02fe06a45e88bd3173223f41cd8e1f10761904228406b88fe11e420b820d03f6129423c85bf0b621f2422a8d350a820da417d4045890a129200bc071096a01ac07180450cf601c424a845900d6034c38e8017096a08f4274896b1d5a112429d85391c323b0c7a78157017206ec301812d096217ac6ab8bcb05760e8c399869b133101ae0dd804508b201c400b822700d6180c09684b10bf217ac5e58ab3036e33ca096c0450c0601c400b871d0b6216a423c83cf1a6e355c242812c8377011422c80711ae6122a035c04508b201c433d8495002e0ddc03585ff0bd6226c45684b108f20a9c22d844d0892000429c853b084e06ec1f542a7808a116403884b50cf6125400b871d228e38ac272803d12d6061c7568f65080901ae1bb804508b201c425a867b092a005c20384b10b6e11e403582a7228e34dc24084491a6a3a3c2aa89b11c5e061c7bd8f4e890314ec2b387cf1a750a9e038804508b212d433d845b212a0a9a22dc04512b6252c804812c880f01c42fc81f4880b011422c8017228e33b469f8bc91a6a0e4c29d853d0f9e26621bbc04508b201c400b871d156a0ddc6ab84db1a7211e425885a50b6617c42fb85f91aa622f445d81f30a761f3c411816e86ef011422c8071002e1c742f584b108f208f469c4227808a116403880170e3a089c2f584b10b5211e41e7862f080622ac4598d5f139a34e2113c04508b2005c38e845b0916101c20183fb092212041bb840507f6100c203804508b219ec0388495002e1c7435288af113a22a439982270d2a1a4426486e31ac626c42b38e8f0891132659381fd008a11640388017105e132425885f1218a302a264c41708fa19843a182d505ce203464a4491808a11642458071002e1c746ab889d0e66356c6ae8691101a451c6058d370be21ec2245c045002e1c7439a86011aad1206022860107f6100c22c80710cf6125400b871d0ae615ec2b484491d1e26c4761882f1a9a1f3c45288af101a357a22dc04508b2005c301815316510dde53284df165504b6038847908fe37ea06dc2e90c2102ae22d891880e3005c03e81ad04e2011433d89671cee3d3a022c0170e3a1a94022812d06ee02ac06d851d04e219ec7a789b71c9e01c48628a9c817b0fcc74240ab808a005c05580bc88c7035423140ab808a0ddc24d803513623bac00b903680e309c424d80ab007205fc03890cb08c7034c01980d086ef235402241bf805614d416b873f100e3bc209ccfbf136104b600b812d037e268409c8df3101a202c131c7df0417002c2cd4139825a06fc4d080170e3a1a9409c86bd224e203436541bf808a09c41054139802e098a096c017035a036e25a8044816b002c2c940b1982a)) (q (ReplayFast.packedGroup 6 0xae467c429d905a1c6c15a82b118e634a413683e304b109d607782bb04e231ca06ec71b002e20b402680dd05760ad415c8087052e3404624827104ea10d467c841d1a290a5e1f283e302dd09d627d805f13c2002406540dd801631cc13880ef0a46064428f404d905a005c38d829d04ea099c138826d01de0cb414b84f10a0e364456c8db50bba0a7c5ac8da1039201342e280dd0c1623a44c9429f802e03bc03484f1019638bc38d85071e2a114c33d8299a12a258c4808a2e852f005c13a827101de099c136867b065a120c416871b0d4a01f424a84f50dc636d46b089af05420a6414b856f1b410a6603481631e2e201469486d10d960ac4333824b0a320d6a14bc483002e01a433d86a5105a1c6c24a86e3135e0a844c48e1913de26c4747832d09ea36d456c847909521eec3e9850d1c5e124c7bc818703260f940e28887171a202c2ea8efc84eb20b400b871b04ea31cc28384f5053201f213ac82d002e1c6c15682ab055e2b6469483e504ea0cb42798d91052e025c5f6429783be2e345ac81051b4109d641682ab0e360abc69483e307ca0a9c13a829702de3f9a13ac2af053e09d2153c82d0e360abc1558d291b6a21ec6df8f170906125437489af054226243b68ca91b42042c5ac429f8e36127c6c8428b987230ec5428879038a30f41b88b6084ef0c941f1826d105a312461b9033028d09ce00586390b4a18da129c22d045609cc67e84db09ae34741298cf484e708b411584e309c2137467d8ced04a711bc005421b9d2a002a10bcea50015084643782111a4a21b468f421190d2219c68e420d9e9623d2102c3290755076e0ed8c4110fa310a0edc88110fe31a20e5c5f7096506ee07c83ff057906de60c800a83430ffc0fa41918f92117a0c5c78b0851055e13580e481431abc10c822904560282053c721081608c418a873919a1028611682770b9101ae24c80a6808f0f3420a4019845a08ac11482570141004e00b872110160f8c00c806b00260aec15a82b9008e27f47918a8680271c8440583e3003201ac00b801313fe011c5538a8b05623c8a009c22d045608a40098017056e310c13580a18d5e1722035c06b1a4e0adc56b406b85760ae4554401987c6202c3908017003201ac35580a102ae1ce434a86910462102c51d8a39188e198413588011cd902861f180170ff61fdc0378739046239b4205826b064a30da037c5bd0b6612cc389406b87c61c8400b806f0d0a0284035881d10421d0c2e785d70ba6062c39c81910816094c18c80c1090a2e046b481051665064667e8c43204e27720c5c743002e1a141f1872104621f44335840b0bc2121446f8a3114661b72035c0a1002e01bc34283e310161c840ab87390dde1bec34a823100d6102c3d38a3b147219820abc3e318e2349c205840f062a078466b839d17d5028600b806f0d0a202c39080a100ce03ec39c8c7102471c3c13586ae81f70f8c40582310816311c13583a31cda167c5e240a187c6207441085cf0ba603ec39c869d0d3608c40509147081633ec4348cfe81f7005c090871280df1c8400b882b00de019c40e88210ba6028439c8713204e35da050c0670ba620741f18231081617842428d0080cf0f8c40587211a5e019c6df406f90161c8400b88550b4a17ec2fb85f3104201bc39c86ef00d501be5f58d8f014231c2035c3e31016005c118868108160fc451c86b9188d006600b806b008e0064415806f0fee20842d2885480df0f8c3908aab00ce2b62023c6ab0d5e208413583250b5a0cf45424019802e01ac00c8047104101ae1f1880b0e422b5c55480678e7208c42054047864612642d6812106762a7a00cc6850b6616f442284b30e2d004e00b8219043a01ac7228047003203540bc80fb0026067c1758a6e8027086410e801901f6005c0358e45008e05e406a8499006e004c343821b042e087c033884b00de1abc0ab8a27205e257c09083370e723ae440682e705aa208c54b406f802e01ac7228037008e126400c80d502f2019c4258219043a03ec10f805d0612236c46c8e811c6a24947aa800b00de0fd424e83db07aa15240b081a080df1c8439c860715a9006600b806b1c8a1264023803700de05dc033801881d713344ad40198316005c0358e4500260064075902f00ba0fcc03781910d0e086c10b821f043a0864145884b09661c3c23d83d50e723ae4091873f06421a9c12a8243122e0b5c843418b803203ac1f9806f032205dc00b806b1c8a126402380370d0e086c10b821f0432196435684b31eea062c6648cb10e721bbc1088ccb128a128403388350b4620c2033c5410cfa019c02a418b85de005c4258e1d0e261ce475c84b905ae0b8c0a78b0681d701bc00b806b1c8a1264023815f01d61abc13582eb1861057e2fc84b30b7e06a2075c01700d6391424c80470d0e087c10c81b6803301bc0bb801700d6391424c8047006e0064343821f043203ac0af818b036f1c5c38885fb0e7206a441e85bb0a820bc42ae8cc68317192432c86af04ae441a0afc0eb00de005c03584990d0e085c10f82191eea055c0c2826504ae308439c884307f61c5c1ea86ab067d03ae037801700d6391402380130d0e086c10b8205043e086409085f9096616f42df85b70d5a11e40d480ea8247004c004808503b60222075c5f902be03ac41088230245057e405880d0247) (q (ReplayFast.packedGroup 6 0x5f40d040d98056017406c4159809a006406e804f0142120c3538257109e39444d08ecd0cce12320abc019009a1ca4027822b044208b41148713087603bc06e8157122e304a0abc76f013103be39482ad09ee1c4a027c0f7009a1ca400c822d0452013c07785230f9210cc22f87c30fe6055c0ac886f1e2e220c6dc415982b206ec0de8d2d056230b20decc27056208420ddc2550d8a309c6bd41599b62349430283fe82af08a411687f30f86201c1f1881d059235e43628dba81df013402784a70032037400580ef07c6202c0ab817d0c6610342d685cf034a2f120abc04d00320374312814790160f8c02680a10d4e09ac12b8325109e3944496834f02ce081415882a9186e3e4c62340ef81de03e60b7807281df002c026804f094e18cc2e8807384c2021a027c04d00320374394822d045608a41108713009e10ec15582a90016021c14b85d100e6095c0b7817d0c66054c2f78ae681bb1ca413e84ab0e25018624c8d64809f1ca428f40198032099c0ab8147009a0284135805f01ca033406580f9001238bc0288085052e05642ea81a302de07240ee880b03c6306a00cc157028e013410c8061009e06f410280a101e606ec3908217049a00641ff80dd057a07cc37a86ef0bf621540f580ef06fd07ae2e9881b0e8607ac4fd89f9150e2a2433088810ed62a320f5c743045a08ac0f58a231442315c33084cb0cde106c62741eb899e137c50e8a1f085e31320ddc219091e06ec405801903d509365fa8bf917ee0aec2678a80840b03cc04341bd809e01840a3804d039206f42ea816f101607ae5fd81e38fee20820e4c219003205ba0dec04f00c2055c0a38bf517e60a5c5f882b7057207ac54084c50a3d06ee39481ba81bb1ffc06e404f84560884026822d045210ec13e8c13009e018448b876f052e055c15682ab028e021c1578099042e07da04cc483091a199c0158429085a114c298800b0a41013e1158221009a08b4114843b04fa017435382ab055a051c4138099009e2a0c12080971c6a24ec1024099809a0abc15582ad045608841168229087601840ab814704ae05bc0438099091a07dc00585050a62115c6784099842e08da030c157028e0134116822b045208841f281bd08760ab415582af04fa026412b806104e608da030c17d07ca055c0a3825904b6147c290848d00c22efc53881c915cd0186333817d07ca051c02685fb033e06942e0806102c205641bf8081103600947ec8464813305f404c819f171d06f61f28147009a06f40e2872903c60af20e2c60704e631020dec2b90372103415b814704b2096c0de804d0572103415b835904e906f615b82b9081a06e40a3825904b6093413b81bd10f2071213bc147056e103415c81b904b2096c0268276838b2a3c0e28b66837b096c5448b63037a2bea13bc35b04eb405c145425ba19a002a12cc48f02e6021a126ca8b18d2072457e4157828e013437d870b02ae093415e80a104b20ffc0dc83df092a209c255805d02fa00ec80b8ee884b3013405081570e16051c10c880b00320c945fd8bef0fee20842d6833c849b055c026870b0df6078e07b80f303731c84303827318d1055e02681b902ae02820dcc04d037212ac13580a08373013437d81470e42076c10b81b883b708b411580a104d610d4242841b08aa34e20dcc721028e013438586fb057a1254050826b00be06e41ff8607184a08e467383590102187c01941b99016095c1268c28828f013415982b50562051c0dc81db01420984135880b064a078c2558721154e349c129824d8fee3f0a0f1c2370a3e078c29041db8372051c15482b1056a0acc026822d045208846218a17188228540ed872110f2311462387f7049a096c28f85d3104209641b18329186d096e253859d10aa1e6a126c76b0cea1fcc40d845f0ba6148a11bc721154e34242678d1c8373096c0a382a905620ad402681b904c2202c11b8c471a4e09ac39084aa846f1fdc86d41b98d4e051c15482b10566095441381b9109e09ac71a8c3f150e24ec04b83ab064a09820dcc5ed00160aa4159822d0456033403e805f01960024237832d0106104c0ef414787c6098207cc5fb0bee0332077c1610681013638d804d01de0acc15a82a901f20f8c11b8259028e09b41948c3a81f303bc15482b1056a013438d8c4304da09644058d270fee20842d2885681df013400b871b037203e412685fb0bee09d413880ef019909d613a82b705723c545d1427598862e5c61f82bb019a025c543424d81f206e4026871b028e215c3fe87f71226093413a82770572304461b4277982230ea13ac71b04ee202c15c8c7081f3013400b83df07ca03e414e423787ca0f7c11b85b30bf617b42fb85f303e603341388275110221ec14f8a6d174e2e945cf913d0fa61584412429f84e20e2c62d87a1093e30c213ac0cd15122e8404b8c568373013415682ab055e1c6c14e8aa704ea0a7c0b781b9028e215c66e87fd182106e62fd85ed178206e468e429f9016349c3fb85d7104109d614e8c1716ee014414f814704ea0d1466e429f8bf617b42fb8bc103e605f4802429d87ca0f8c14b82750bf617b40f94275828e215c06ec7f706fd0136416871b009a037415682ab05520abc6948297010d0376026882d002e1c6c06e8275053a021c14b829f04e231cc15c8c48853f10d422b8fd91ac2) (ReplayFast.packedGroup 6 0x12940c7821a80cf0ee43f940138032004c39c806708aa004c34e8231043e08cc00c84ac80cf019c009869d0d3608c403784990032351c3e1800b1a8621d44408d4919de102c1b582d7192501be03384990026006403780170e72029c34e80af0dfa1bcc04b80d9147a02e46a540d98032004c39c869d096d02be24c84b71899029e34286f90dea20ac62f406f8026006439c80130d3a08c413880670932006425b843107c6102c67740678026006425a812100de02bc118869d014e019c25b843107c6202c410900e817320ac0224067814e12d400980af0dfe1bec03781210032206c21880fb00cd029e25a8013015e1a6c37f86fb00de04840538807103631d463b87c310d2002c63640a7896a004c057869d0dfe1bec00c80a7105612dc62840a78dfe1bc437b84b7014d02be00980190e71029e50c8a1b008902862a6843c80c3002c2b5404f8b023a6409540458e86370c3304013809e004c022909108aa004c02780450e4201368a38d38808b013c390804500260a246b44045809a01140278013098e1c8430084d31a8a01bc030859b0b2615341e9882b1ac101860bf815f1799004e390804d008a181c02780170076004c05780a1014e207403084db090a1304218816f170a00cc6bf8e6b0222043c3248c97033a0d7c80a4061809e1c840098060814f004c390804f014d02be40380a78e4e0182050cd8f098235d2009c0170e4201340228607009e10cc403812100de206c6ba84db15ae02846df870b002610c463840a190e2349c0f3867680df16cc2de84b2809b1c84005804d0c5e173c027806f100e14cc6cf406f80de35a424285e080df14c42f0404d801617b42f5804c808b011439080a0808b1c8400b804f1ade296400c80af00de1c2c3828db5014e0a44103820919a2036423f8044814f013c0318d6f090a409c01988071b66207412f901506ca0222037c04f1ade31a4218880b204e20746d9404f809e11e40e5872100de02e402781b71b6a20ac34280a7024631a2053c721009e06dc03784791056036466880b90d0a296400c80af0e0a081c14880a7096616cc2da85f906762f941c98d1d06b636cc42f8db10f3a198440382a50cdd029e00c901507c6029c68e40d9874203645f240af83f607f413582911441025e0fd829103f901be0278479039602e4027847900de099c13586af0e1e1a1c342882b096617e42f8872117da05fc1c78f1b012e34a2037c7210c0202e4057806f18e620ac431886918e231bc2e9881b0fa502be027847901b202ba072c7dd0b3102be072886910c621c441580b9009e1c243828601003202bc0bf8bc117d62fa43ee840b06b62ed41cc830d175d02be2a68f1b0d1e0ba4103873f0522371c16b88c3138202ba072c0b9009e181c0db8479096616cc2da85f901c903be205816e81cb2d6480b8ceb067605bc5c681f106aa040c65440b9896a013e00b804e816f1d0c3e98f96812f0c54181404f8e42013c04b84991b12181c05c80ef016e1ffc42a85b50bf6051419d816f086207c40728c5881df05fc2a08bd91b0617ec7fd885481cb0c547cd40b9893202dc24c80971b12180402780b90c0e153407780e51e3503be6c4801905ee1e847128d8d08160d6c43a8d8e81cb2cec34289dd18b21c0c422859f02de2e1407281f706aa040c64b40e58d0a0784712845d0fa502e60278499109205fc5ec81a902c202de80b8ce4809f025c0278721093236246c886011056218c43486851b1e363477c85d30fa61aac40d40a18932362204bc00b0436085c026c5ef0bd20134027c82d0e3e126c6c8404d8e26006424c80490d0a3be439086590d5e2f643dc829102fe02e2024c82b0a76361a00cc22b045a00640278721009202dc04b83e5052e03cc039804d01420394005849908b211bc6a240e5893236244388d9081430f7c072404d812e0f9407980b7052e01cc1ef804d01420124135804f055e03941ef822d045607dc005849908b211bc6264097816e0134050804904d6013c00c809705720abc15d81c5189205bc41580730d0a11ec0778499187d03be0e281b703e603662fc84b2812f1c8406c8c43055a2a9c06a816f00e6025c072c1b703ed025e3908aa71a1208dc04b821b0bde2f0206cc2ab03720ffa05bc04d0142012402e826b0d4e013c39083e31016095c1928ebb109e19943338e510bc224b44d0834f1d5205a424181468093013c02680d905720ad405b83e31d6e012205bc0d900be013405086a7009e08b407780e502de02dc01983e91d69039602680e504fa017c07c8f7901de036415a82b90142013c1f2860704e607140248d210472336c0b087fb068103e606c82b505720394026827d009e00640288e2f02de05343038273054503be06c82b50572017c072804d04fa013c00c822d0456201440380ef00fa032c22980511c5e05bc20d846f07062542077c0e5095e10cc25b815701de086c13980f882af218c43d8cf881df35744328cf281b3013413e80a1009e1c8400c80d901de0ffc3038273037236d4415839b07461a146738be50e1e0584355834081df0364158804d04fa0394027872110163adc80f8c2917f2301c7c985d303b50366072804d04fa013c39082bd04c20f8c405901f19ba2a9c69390e704a5013e00c804d01ba013c0778157092a13cc01d81590142123406c8af102ee))))) (q (q (q (ReplayFast.packedGroup 6 0x134066405780ae016641582ed074d015e009882b01ce017c1338f7902ee0bb41d4404d892a27ac2554049a036221a022c93d1dd6446a01fc60507ca00647ed87528047115438340138092008c40483e300260114071805f064614b416a89271186136449681b305be3842011c02305d20124009804501c6017c03388f508aa249c01989a70e42201c332877301a1008e02c82eb00260114071802302de00fc00581f700b2017c024804d00de015c019406f82de020406883570652201c6564067808a05bc024801301c6017c02c81a711ea00cc493808301a2269c24186a70e42443a026c36f03560202011c04900260114071803f00b2002c00c83e31012008c205804d103a32e46908aa9163e137c092806519ed013602480450026038c01f800b0032008c20581f702e20f8c02c82eb00cd008e0248023007e088c3ee804d05ca0c7a033c809196632dc65c8869103e1fdc65d404d807e008c3ee804d008a0c640ee80491012004c02280e3007e002c16c806f18fe2dac6428b011526019c08284db0ba632fa037c2eb00b101360248013008a038c02c803f0046002c02681f503de1f7436b83fd063205c416c82eb00cf20246418c7f190a21a440f87f7190d0126009804501c6016401f800b00321c84024804d03ea08c436b83fd06320bac39c82d319010126011803f00260114071805f00920314061806e80931c8401180170d0a00fc3e9874300260114071800b003201f46ea80491e76022c78b87791c3608dc189840b06d501260248097002601f401f80230a8a14e42298045030605dc00b8067108a170c03885e0812f004c03e853908a605dc00b8ed700e3016401e82eb00e1012601f8023009101be3e9800b019610cc2cd4067801621240c784af20e1016601f8013004601140e7818700990126005857080470114009802300b2061c78d853905da0122026c045007e002c009801901c607d407781ee804720ac009851705d2008c29c80498cfa20ac3a08799139e395c00980668047004c0228187009204ec174814300360c0c3a08207004601344e78e5700cf446c00b8502809b19f44158045007e002c00982c10f2210cc1c04049808a20ac009867d009a01640c380671e36012429c821305b60ff418f40678026011402c8187007e002c07186d680b320ac0098516809319f402280130091013633e8045007e004c3f180498582273c72b8df6808b0064024804504621ce2022c01300321044022807d1baa0122022c607007e002c1f28a35146e01340248013003212bc37b86fb0de21bfc69181c510560e7c1cd83a3008a32cc66d8bbf02c2068c09980e100af1154292404d8092181c1f2803f0016004c00c882d038e1cdc03e82310822348c2fb8f0a8093181c1f2803f001600643908d1d08220c640058b4d194a042c6cd403f802600643008049092a01f4390804d1baa00fc1398151169900fe01f80170026012424a807d00ae3a2c357846f0d260cba02bc01301c6017c02687210092125403e805900ae1a7403380c900a205bc0a7825715e5019e0098049092a01f402b869d01c601343908601031e019c77f808680af004c01f8049092a015a02cc013007e012424a807d00b23bdc23740598026038c01f804d00921254390807d0c0205bc02b869d183a016424a807d0d3a053c53281ed098a063c10d8b3280b3038c02f81e521fa14f4469821b029e17a45a2405788de01f201fc04d0032004c02484950e4201f43008233007e015c02c873900be43a40c780670106086c0a7831a80cf077c14b81dd1a390136024849500260134842801904661ce40098049092a01f402c822f07ca09cc2088236809b004c024849500fa019c026846e80cf004c0248495210901360098049092a01f434e82310e42180400c83e504e6104468e404980320124026806f0f86180422c8013012e019c6c580b108de087411780af1b72029c37f8c6b073e0e8c1c88cd317ce347c1808fdc814f004c053850319d102be37d80ae81631a74057c7211b61029e6d8801910c208446db840b06b5025e300801300fa025c3908d56812f1f0c6ac869b0df61bfc3f98d5d189e0c5c1cf8cbc80df1f0c22c86010e3e01bc6ac8b251aad01be38f87c30c02019c0e38db0809b180422c8049003201340374079949210cc51f406f8e421ce46ab84331b11013602484590c02004c335804d0fa21a6c34f882b0a76355c03e8a3f148235746a8871f0bee01e42ce404d88b2180402687c11b1610cc6ac404d8cd6116430087430d06013403e8a3f14821a8433086f108fa02c2026c60108661a743908d888093004c00c8097009a01f4235866f009211bc34f869300de1f043a180a70c5e173c70d40a78bda17a479b40498026006404b804d00fa11ac139821d007e03a402b84c30bda063c2f480cd0192012400d80690e86050c149853d0d0a019479b404d88b200640db85eb086618bc2d585a70b9e029c02687430cd61f4470d40a79056215429d85531aa9013639087390099025e22c809700ce029c03e40678d3e019a053c5eb0c5e173c053852f100e353a053c1b715dd025e3e1845900de17ac31785cf012e14cc6a640978f86025c11987210e72201c6dd40978f863a4c29987211b3901be03e846b00de11bc34e87211b1901be5268a4f04e603a401f805f200a) (ReplayFast.packedGroup 6 0x25c033801b002612ac01d8495018a450c3338b7f13ee253432088c321b1031600980b91016006c33280ae817f173c31940b9812e004c82380b90cca201c033801b0a5e195a05cc01b002612ac02280b902fa019c1f280972286115c3338743095610c401d84950d0a2dfc015853113ee25346b88641202e230c49c8539017e0b3a05cc067008a006c00984ab0076125405c8483091a123c062874308ae199c064894d1c0d032607a84a70956056c7568e511d9e304c29c86af01a20b0c0068fcc818b115c33388070a5e1f0c764894d09b23ab44e38477089902e60b7801301ea006c2558431012e00ec043825504be1a9c02e8241122e246c775808f020e450a04bc0670036004c255803b092a10cc3e484fd09e213e42308097017205bc043827b02ee07ba05cc01309fa13c43e4803300ce10cc27c8461012e379427d801b095600ec253849502fa18140d2827b17ca2f3c3628b90812f201c00c83e3103a0234302840f1a410236019895d07c61f0c009801905b20234607808700c6099411181ff08161fcc647408d900e059c1a98049126227143b2406780260644005801b002612ac0228019017203d4078808d07ca05f404b880b00ce103c2a6819f177e2f145e0887d103a1f4c5e140978036004c25580b901ea05f41f280d3008a125421880a911b62334775893f018a405c1d282eb0a9a025a062c0b901a6125400d8013095603d40be8431044e02a205cc01b002612ac0ca801b002612ac02280b90a9a05fc2a2803b094e12540ad86af018a09ec12c82c2818b006c35780130956011401d84950172153408083e31016029a061c63f1bfa1b3424187190a4502e635e80450036004c2cb87d30163201c057c0490cad019e005804507c6019c2cc880b0fba1f4c40e82d905c23242053c17f202e0bac86e82d31186395c496893b06960e9412a8f22812f1a1403186af04be3b64047870b0d1d019e005801901ca102a00ec8451e75006e33d801d04e23afc4d88e8f008a006c009803b093e211c22884530a72450c22b8542803b19ec00d882d002600740338495086627ac8a189b100df199c3b78e0680cf0074033806f1c5e017c00980e70cf6032c1338ebf13621dbc04c8b7f12f10076033806f1c5e017c00980e70cf6006c022800b0fa615342cb84330a3e032c04c8267003a2532038c7d300e1019e03780130cf6011400d801906e61cc43e8869d2286019c33389b10ede381c899406f8cf6011400d8013003201bc1b987310fa21a748a1806700fa26c424a8e8f08da399c85340718d0619ac1d8406f807a017c00980e70cf6006c38d882d008a013403e845300a226944d88ebf04ce09b478a80cb00120a6400d801300160cd428f86670132400c4a68f4501a101463b78e8f01324254005851e809b125421989eb228626c43338ebd1d1e002c3e9801fa14e11b200dc01b003e26c4775852c803f007c00d83e30cca201c38d882d002619ec75f806713d6099c138826d08a61254073805f0196092c00480510642400c4f08167134a26ac4d38483091a1dbc49b89f5084a0d343aa8886803f006c33282551e6a2684461852c80371a9433d801b04aa097c824826d1e8d007670c8ebe803719ec02680130036125400e8ebf04ce09c413680e700be032c06891111c5d007600989af05422624241849f213d006e33d804d105a004c4f589b7135e393c1508de31312120c4f08085010e00ec00d801d003e2d7c0bd816e809b19ec026826d0cca1a9408f8ebe809b00940198535009a120c403871b105a011412f805700e225344a58e19118627c444387bb0f8601bc33d8ebe80e300cc29584530cf61994352811f00cd01be12f89130ca219641064067905a3afc4f5827102c9015e00983e5052e4072026c665209a2622022c013008a0f7c1f283e3052e013438d805700de1a9407a80d104da0f0477a806680df0bb435286790066199c0378f9d078101be12f87410c8a249c7b64057809a011414b83e307be0e1c1c2805713623bac194825f0e823db2033c9db047e095477d404d808a004c41583df07ca0f8c14b82ed009a03d40318dcd0d5e034412f8fd108621d0480b8dc7004a021c33389271cae120c26c893b085a0ebc298806e809b011417683e50026405c3a082cf1cb6249c02f84ab1c3e14343f740498a6a14cc123404585da01140268049012e1cf433e8f32809309c4024404d80ce0134022882b05da01c404b853b0f25025e80b840080e31d04176882b04e219e409c805680cf011400983350cce1d040388067202d01c6022874102ba002c009817702fa03d40f7816702de0c8c40590d905a63c441a6406f801605dc0be88ce80cf09c433c86a502aa015a026c74105da004c3e08335008a20ac026901700e201bc03390d080e3405c2188f99074d01be3a0867d1056011401d82ed1c46150429c80130f820cd402690170016006403383a902ee05f407a8f1b03ea1b5c2054067927a24fc7758ee1132901662298598809b19f424f855e808b20ac009805f008a0c8402682ed0e82140c19483230cf2097c12582670092015c4d889b9131e25043c883ad0f8205dc19a8565090d012640387bd10561c6c0248056809b20ac28b8e2e808b011402640578cf23afa026c01301ce20ac02c82670cfa015c71782f10a1a0ea474781771362)) (q (ReplayFast.packedGroup 6 0x4e208bc05f08ae1d0c3e7810f0cf600ac2988117210a234c24a82d3111a11244d6811c822f115c0158531022e01f424a81398cce3dba08bc1530a6200ac02f846b01ce020c0b3811711e213645bf41338e861f3c0878fc9024b005c24640f78e861f3c087867b0a7204cc01d849f08a2256c756897d024a00cc00b80f70e5a450c246845301de17fc3168d071e5104ce3a187cf021e19ec09184571fb201f424a84490257256c092c94b16fd048e00b812180be38bc088c48d12f1043e342883d1e75042e02f8486820b120c333842c8207114423a844e8203116429d8e38814b05dc0c480d5014903fe2298e031bfd03ee74790ac81f3134407440f187be0fec0b4834881df148c219851e81db0b6439e80491ddd03a633e803b089d039639e80b91f2a29f2070c0d3015205f407a40d98056199c21540d182a6100c07681870c5a07d2064c641089d02fe33480be818b1a9482440bf8a6a3bcc29540b9900e19943b1875d0a661eec3de80fe8163002c3dd859a815f14e409740a7895601f2051c6a511c5006e3a1801b1c3501d6138849f15bd01be0058ec080cf00ec460404580d21fba018c6851c91006e29887d28033115c7674013802600c400c401380ce028c00980e700ea05b401f806f0cce3b9c005801b030607ba00dc01300ea028c073806f00ce00fc0b6805f0036405c1f2913f008901be24680331bc90116175807d08a6017c0738667005600f47968f8104ce23f406584d900124354214403f83260eda018c067014601f402f801301ce006c0ad80450d0a16cc2d586ab108a1b0477c850700621fbc71789790cce01bc3bf8153007d00c6051801b008a1a1442280670d561c5c146826700fa114c03a80310cce069c77388130fa600747c784208063019c051805f0026039c00d901700ea3f441f2913f1e59006603380a300fa114c02f801301ce01d400d8045003200c405380331fa2117c89f814d0c0a341c01e853d009d029e03e845302b6199c0d38ee700161f4c2ca800b014e426a018c0190026006c0ad80450906123424781bf0cce3b9c3e9909b10b9006601883410146017c00980e700ce006c0ad8045076e066c0578483091a123c0df80190efd02be00980a301ce019c1db819b1c5e017c018834100ea006c0ad804512f2199c037801900161dfc053c1731032176200cc0a300be004c03387ef07ca01f400d9017003214c47ed841119b1028e00d90170062004c01d805d13b6245c48d8eeb020e023c04bc48d1f91024e298850a811b00ec02e827f13b501d601880670036004c1f1880b04ae0c94169834b125a394446180970da64374073805f20bd015e79d87b90f7614e42c3403180ae006c35781fd008a1a140098019011a0f8c4058093002200c401680af0e861f4c724866b014601d414380a70a9a083c17b90ee8147006c0468093015e011440583e300ae20540518f930ff60fda051c6af00c63b64016868500221d0c7249025049e1f4c00580a30a161bf418c8dda815f00cc333880b0036004c05740a38d0a1d0c347850b1e763e3c2a64093811a202c1f1805700c6011400d86850026405c16983070e861f4c7a582c7118624b41a6834b02ce05a4841408d80ae006c3578013008a405480b808d060e1f4c049836506ba1082049c7d30d5e4054199825f1bd2002c031815b01120ed42478330811b006c35790150666018c12f8ed91bd2015c005801302b601143428011006600b4333806f0e861f4c724902505b6108440c909b0b2901be00d80130161015e00d86af00c60114342808d1b9a097c80a8ed900ae01bc04983df06b20d541ad80a30e56021c008802d090606fc3a18e49204a1f5421040a38026034c07a817d0c0a054c0eb409380c6023400d8dcd04be015c33386af1db2011401d80670d0a004c0158531014603d40b7872b010e00440168483037e10b43a1894d1c9223048128fdb08ae2abc0498d408147019c00d808d1b9a018c12f805700de14c4015866700760f940be860502a6028c0b381d701a6021c241842d129a23040498d0280df01bc48540a383a6052408b4057803610c401d8013091a00cc7e88089010a015c0be860502ce034c683815303aa241c48588d711de028c0018116811b006c03380450026023407390e4811b202c00d80450026006405c80c50c4a023429880bf08160c6418e8315003a208421087c31b4502fe05f808d8172006c02286850026105424680331a0e023472490170e461d0a046c013091a03d4336808d0cdd02fe05c8013018a189440583e30036011429880bf1a25031600980b901ea03140fb801300c602e40628c0f01ea202c1f1801b0d5e07f403380450032102c18e8315045e08c40f780c9014e0602064c0d1003a056c06485c3091e11c428d40d1909217d439240c98b5e1d2c0d4854f21dd031605c880b07c6006c35781fd00ce004c0ad8045003205c40b580c50816077418e8315003a03242e1874b21de029c2a740c98d5e07f442485fd014e154200ec6850e920072062c80b07c603146908b1f0ae6344a062c0b902e20f8c00d8045017f20747c987430d0a0c8c1698a2b19121dc472440b990160f8c00c817d0c0a103c0b480b91a422dd45df85d721ad02e60b48019081e02e40a58f3d0bde02fa05cd0430ba216d431940978d4e095c42740678172) (q (ReplayFast.packedGroup 6 0x64352812b173a26c209bc01905d623d472c8bfc825709c4091c49f0dd9043e22b87e881d314d433482d70e7e1d8a070c28f0956039c06540b58cd205dc02e803b0a6a00ac02088c111e22534703842b001600fc0bc83f305ae394c08e409f8cd219ec1b386a91ff2236a046c00b100a201c41f906a80eb203416a873f00160e043ae403f88a600fc2a680b480b30b5c39f866900561d844e088c100b60174051902e808f3a5c228403f88b2115c2299046806b191c2bc4019802600d43e7803f087a00d4009803f12b2006402382eb00b204ca023c035002600fc4ac8019022e011c03a802b16fe14c44a688c3011a0b4c163811b05d204aa046c01700261f3c40b80d1011a046a03ac019006a004c01f812312b1011e00c8035002600fc4ac8117002e0c8c06881210d4a199c0158b7f0a62253415f811a807f006429c804700ea0ba401f83290a0601a400b8059026638bc09b813d013e115c7678486813f38bc491405992b6258c4a5890116fe37b4091403f80ea0ba40098059102e00d43e7803f124e0b1c046c2d1084100fe02380350026016440b87cf0e8613645bf803e80eb011c00980350f9e1d0c087800f05d637b4753813280b3011c29c8019006a004c19182d300b201d4081895b1cae0b1c7eb82e9001d01d61698323008e006401a87430026001401e800f05d21eb4163892709b23b845bf84150cde048c75b8e651c9101661698323008e006400980350f9e1d0c320867b059a043c75b89271252230c1748ee11caa24b43698ded03f238bc09e805f01c63de2023c539003200d42a6803d008e01f424a805921ba249c70f844b08da19ec25b80a680b3016400c804700fa125401a854d007a14e4009881712a201d4225846d08aa19ec2554075892a0bac00c8013006a1f3c4ad89631d1e252c72b890113620f341678f810956190c320802c80b30064023807d092a00d42a6803d05d614e400987cf0a060c8c35280170cf6040c4b18e8f120226c47c0802c808f00d400987cf0e86011c19083290646205c70d86492029011e2198453006a153401e82eb0a72006400987cf0e86011c40b804b0842386c4a882d10c920b1c49384d91c3e0f34227867b1fed011e17590dd124e24a47708e1f1caa113c7c081310cf605dc75b86d301c6033200cc035002600ec00c895b12c638d44808c13008e14e484e854d001e04dc09f894b16fe248a023c01912b63a3c4d8896311c2258401a80130f9e256435280170cf6127c13886e701c21bb438c88270e4a1ecc174804708a610cc71a8c131cae252c00980631b8e026431e80ef001618b44d1850f0109011e01a801312b2006400b895b1296450c5bf80468033006433d803b093e114429c884708a6005c02384572285011e0098035207d006600c80470d5d006600980350e861f3c08782e912b214e4342803b202e011c0fe8019107619047398451201a12547fb4047a02e004c01a87430f9e043c17489590a7200ec4f6808d0c8200ac2278453096e450a00cc5390076153409b813f216240f400c8922806b004c01a80471cb61abc02c809f12b603fc03a8262813f395c869407580b2011c33e80ff12ce450a02cc04700b214ec5bf8457129a3ab4074405980261f7c005802b008e00ec01a8e5b0d5e0bb43a090171b8e249c7828e5709b2387c2ad89d912760f3471880750a72051c2298f31013e027402c83ae80eb00ec33e82ed0e82004c2288799013e027402cc82708320f7c45e4047802600d4281911b124e387c26c8059079a01d4219866f1e0a276449485751dc20bb43a0867d0a1a421402381530a761e640818141104e00040028797102e373488c804b1c36091432c82670e2d011e0a5854b006a140c88d892709b2387c02c83cd00261f7c7178075086619bc02388c3125a00cc2f08ed7210a240c0a4414b802604e20a4ce1b102e3adc0fc407580fa125403a8fe90a7214ec0a3c00b136501d622c826280b3004c71884ab014e114c02c8667005610a42158de10a62002a02cc50d024100d617687410d4a005c4178679028e01643cc89d5028a04843a08679105e0bb402c879913aa264424f803480b320bc35280130a7214ec00587df0292016403a4149802614ec3ef800b0a7216640a38e2f0a76002c33c80170d4a1d04229843308be199c015805f01ce231c78180cb135e25341338f4d08521c646f041478cf220bc2a082ed0e821e644ea89d71c3e39545e8850c828b199c322414387be07c209dc225084104e60058fa4826b39542ba8697025d04ce33d853d007a11b424f81028257054c7f2411791e213645bf81228217114c24a84330cca390a07bc4ab014e0a3c42580cd0a2a1c4a03bc32104860caa01fc66f1c3500b640b862d1e42100c38c89971171003e3a187cf021e04cc00784570256211a008c0170911003e09980f70e861f3c087854f0aa214e408b800f1c5e115c33d8539005614c4082894d1d5a39442278449000a125424b907d210a042c2118153026a281c816400f88ae19ec012800f002200b403b8531020a25347568e51089e11240028495092e41f403e803f0912123c21184710b861ac47e7411780be38bc3a187cf021e19ec08b8025001e00440168139092a125c83e807d0216039c23881930196087c34e8fcf052603bc35886b30c46170a09cc53108ae) (ReplayFast.packedGroup 6 0x2a60c880a9003219f41c640a98032064417688f51186270449388cd1c3e136433e82d700c619940fe800b0342004c32286a30d4a06ac307815d04be37340d78ed91e461264231819f0fce0a040548539060641ba0aec01903220bb447a892709b2004c0d0800b05ae230c4e086650cfa19140d5860f0d4a24b470f806303fa06cc717912f1d163adc0ae81f900f628320d9c0ff033e14e403a41af8032064417688f5124e136400981a100160b5c46189c10cca19f432281ab0c1e1a9470f8dcd01fe419c0cf41ab8d4a1a8c33280491c6203b43b0876304be40543dd88050d761ad445f835517fd06a616a8160834f14a416b85331ec1069629e849c83471f3c00c899883431cfc00c419f80761264228419d908615f20cdce7911210656188853d1d39064e24a849b215d06462a68013097210f209ac1351251063e33e82f10a821e544ea89d71c3e39544df850c830700640d741818cca3faa0bec00b1c19015e0008056818718ec061417b9242179a04ac095204105ce299856c814b02940cc40ed8cca03b20b8c0390cb905b601d8e9081a3053c06840bb850602ea0b5c4c30015059601c830882c7058c45a4161937a006201bc531006d003e007854c812714d4049415f84ba0a3a021c8170085057620a84a4811f023c00c415b834e00620acd1110031055e880801882ab047c7c6415185de38720a5c6651e1d052622984b680a7014c03e406980d207620a3c0010d1d05060598430827f0e5c00c413d8a62341a091c5310795047e1918c10822b1a9488c40fd80021ee2048c0011d7101fe0008f3a80db000479b4035800200d2026c0010e49007e00087b2802b0b8411182e4800b0fcc0fb40018002004c4258017000a0004009884b0036005428484f70359006e27a85070359005600d80910002004c42581ad08a61c6c352884d104e19ec02680150dca01444d840158002004c00d801f002a212c002871b091e0944008884d0f6e099c0668197031a0efc1e485c300fe01b456a407f80fe3474036c60500d901fe00983e7039a070c8898ce7171208e403f8c24809b1c6c02640918002004c42581ad08a61c6c426882720fa013609e829a80370004009884b000a0494333871b0d4a120c41384950036017c33d89eb136226bc47782a11e861b3c402880b04aa01340cc82fd1c5e3de41e383bd06f60dfc168816702de00ac87d8114809b0004009884b000a120c41384950cf627ac4d782a11312013200dc4950002004c4258005024a199c38d848f09061edc413803b01fa2554083800300ba10b404886e9135e0a844c48f43100a202c00d86490529024638d8013068e0244405882115ad03f638d8013135226dc7a186e910160d1a077c5230f92147a065c67b024503160b48e5c80db1d2c82a401f80be032c1e89004801b1a8c3548294800b0004009884b003e1c6c41380050536003422b800b08a6127c33d86a50dca26c4747803b08a214e44e8800d0cce0004009884b003e1c6c413867b0d4a047c372400d8002004c4258005003e1c6c413829b08a619ec35286e51362005c5ce9142800b0004009884b0cf61a94413871b003e1b944d782a113623a3c00b80e7000a10d412a80c5024204cc03640058002004c425867b0d4a209c38d801f0dca26bc15089b11d1e1dbc3338b7f001600340628f350fa6444c8758005020614e404287c90b310216005801701ce03bc00981ad028e119c13c8730801b0004009884b0cf61a94413871b003e1b944d8876f16fe005c073805f11de3a3c12a8085010e0024006813f01fa032c1e88486827f153447340fd8f9212540b3802b08da14e401b8e8d1cba095c07e4037801614d44e8401f8002004c425867b002e21344138267027a017c073801f04aa10d4042802b00123de406581990792125401e824b13d608ec834401f8002004c4258017104e213409e80e704ce1c6c352801f006e26840629143024201b4219803d026614f40668963120236f201bc67b1d5a3864371849520fa06b4099845e803f209c00080131096213409e82670cf61c6c3528667027e050436780c50002004c4258017104e213409e80e700be099c33d8147092a1f244f589b10ede3a3c4778b7f00161f4c01b8f79003e066201bc02b00be002401b8e2f0106113420e8e8c828f199c00b80e700be19ec009907d035a032c75e84670012002c4f080ef056a1cc20a0c01701ce017c33d871b0d4a004c4d089a51c321dbc3718b7f092a002c0d680cb1bbe119c00486710e6104fe333802b0002004c425801701ce1c6c35288271e6a26844d28e1911de1b8c24a907d019a3da40c6413d84ce19ec38d86a5002e004c24f834704de27ac4058063136226bc74782a1108e114c0d684bb08fa3b6412a80c50da21b3420f91428257002c7e38130800320fc0008018808b002c25e4001800220f433d8045107d028633d80458d4a199439f82eb1bd50006095883d0cf620fc41380190e7e0b5c0508001000a005c3528665118e238c06f891d12b626bc475894d1e0a23d471983950dda1254220844700fa011429591231bf1028641e86a50141045e08185390879028641f812b107a009425c80a0804b0064299873f0cf6005c3328117118e238c06f895b129a2704782810316fe15b47198415004a0ca41a1902c825720f433d883f104e)))) (q (q (ReplayFast.packedGroup 6 0x126403a844b0a72013407e87bb1196270478d88d7014901d602d8067093200bc299873f001e000c010876900760bf4000895b12c6395c4a788e10a52300c0528f5e80cf00bc299805b05ae00fc39f807700660084007800100ea1234040808900f2019c718808b1cd5019e3e1806680f3199439f800f000613e4767895b129e01e2044c077091a00cc001805b05fa14e401a8e6a810301dc823402f80ee00cc20a800f00b61a1400182fd0e86024433785e101fa380429c85510102116424c87210c0201940b5802f1aae350c37886608103025c03bc00f000600843b4803b00d700ac2f18b7e8043003c02d868500060bf4490802121fe15342ab83e7009a051c07e880b0f761cfc33282d50cb21d744e089cb1ca224dc492834b050a018c7e24021801e248401085330e4500860358021082a003c02d868500060bf43a1866f01fa00c429c89251c2a42c2035c0210066105402d803b001e1a1400182fd091a04f479587430cde450c07e803108a614e449289171dd63a3c0648fac8043016c01d800f0d0a000c17e85310cce00ac22b802116fe1d0c4a680fd1d5a092429c90af216235c2033c605180628142bf405b8e82003c00180670cfa016c01980770ed2020424c808901aa02a422980ff12b6258c75688e112d601ac133872f13863e1c33184331cd642fc73440a98e82019c33e805b00ee020404480d5001e1264001876900761af489381d105ae029403582670e5e1a9c80989c11e0e02e4174884307ea0f6a044c00b0006062405e4081801e002c001833503d2199416b80490c920a5480989c100f322443dd818080ef016c033867d001e1d047d689271186387c4e080ff0d7a449c79581b30091016e007803b0006199c02d8769020e0ce435186a70529016e0158667001e019c33e803b0e82000c16989211f5a249c49488c309b23b8402086450aea24b44e083cd124a016c35180ed0306095403b8169023a0d241a883e7100a38c4744819c80ef003c490800b000603d40c4830b1016009a033c00300f201dc06980d50312019c04084ea80ef01e43a0800f0006019c04087690112114c33e853b093203fc7ae816d12b63ab413381771c6a25ac39786a71386042c85f84e909da1b1c301860100ee0fcc7934089801e000c03380810ed200cc03c8741024600ec33e853b08b212647ae844f02da099c4ad8ead02ee395c4be8e130202210c06d8f8a81031d040078fad124e387c07f800f0066048c795912680f3003c00180670066123429d813d010201d40a9808908a637fc756897d0b02161430287bb0f7e01e2044c033091a04f433e87410006450c7f087bf0cca19244488767052902063a0800f1e563eb48a190a9124d019e007800300562dfc4a68e51118626543b4806680f3210c718881707ea22da03ac00301ea2eca017c601025a01e2013c3510696059c0a1402588a6029a007c003004a066400781b10e82005c352800f001619ec0128e2f0006066402f802701ce3de41338283005e01d416b84cd0cca01247d989af1c0a1c6438d86ed13820fd44138e2d0ec501d600180251c5e017c0cc801701ce3de414187410d4a099c0178027001e19ec09086670abe422c38c8042804f0094001870c801f005c012805f0cf638bc001819920fa039c7bc826705061aa4013807500020bf4007873f0cca00bc32283f5124e11cc1eb407580be0444333874c805f0b4c12b83271dbe08fa013c003004a38bc02f819901ce3de414186a904ce41f424a867b0e361b9c4d8876f16fe0482007c00305fa003a012c017004a114c001802708be211c4ad8961129614ac352866706720bf403a4027804a114c352867b093e211c4ad894b16fe00bc0138096805f0094229884712b6252c5bf8033091a1a9424f8f2f1c8500a601d8840804b000c0d684b50049003e00781a2804b000c0d684950cf600ec35280810e8200a401286bd0672381406f80c712c2270478289b108a214e401780b30dce032c38c878d11ea010a012c003035a125433d86a5010200ec29d802508a203ac8a140818076000c17e80272286199c4fb80758a9a1f4c026402f80ea04e2012c0290d4a19e43a08003035a125433385310056051406388c911e2245c4d88955085a009416882d307ea02cc37386c5005e097c195837b05ae205a012c003023604740a9816703120fec01240298cf2000c0d684950abe450c16b80e4804f00ec01f873f0cca277a012c62d03e100862978f2a800700940c880a900421abc0fe80190a66018c08f8f2b1b9a023c12f8f23124e24a446184d91c3e23342ba89c11c0e00cc0148089004e12340018173216100a60b3816f02a6069a013c03301020224069806b0919008600c80a90a660b5c01281910342004c194819f0a523d043e287bf0f8e249c49484d91dc225c42ba8e070d4e1c8c60986450cfe017c01980d10006009c0148715048a090c13382690d861b24067821508b2239406b811902ce0204069802101c5035e0a9857b01ae13ba068c0130652006405485330a52249c7708c130e4624a42ba82d72246061c2018e3a804b0064054853305ae19ec0c881a100261a9405180171ff2191447589c11362249c0a588f50a520e641ca80cb01a21a5c01241ab8d4a19120cdc533033623d20cfc2d70a66379c29441918cca00620aec4530899) (ReplayFast.packedGroup 6 0x2c00b805b0906006c08280411f461dbc4d28f4880b7001c16980550fa600ac33380110016005c030849500fa021422986df00b500460088029802e015419a80490cca00a2008c01100db14d433380298d4a1cfc0a588e31381004600380550fa600ac3338029090600440c58453035a12ec2a485968053000c00382d300aa127c33d87d30e8600ac333800b0d4a005c014806d108e256c7478e5711da0a844d882c71ed20ba407a807f01de19440258719100a1b9c0e086cd04aa3d6a036c00700aa1f4c229820a80c3000c169867b0056199c02a803d0016005c7b584530b2e14e4228895b11da0a84062811d00b603d40b388591e6900a6003800300aa127c33d87d30056199c01e800b0d4a005c0308453108e277c01489631d1e0b1448089b11daa04ac07a809b0b8e03ba030c00700de0156001814f002e0b4c030805500be019c019848d027a223409989ad0231019e00186671c9614c422b802b0dbd018639f85330cca052c05189c080ab000c169814f002e0154019848d0cde3f8409e8453108e256c4b18e3511da240449981191eaa018c0b38c0e80ab000c72588eb1d5a04ca017c007000601fc03682e9015d00560038529016e0b1a007c67b1d2e04ca000c001000f000c003800f05e200f42a0850d12b6258c72b8901027e04c2007c003000e19f4286895b1cae003c00b80151f0e015200ac0030a8200f40078007002e0a3c00a850d12c624046de8433019a128c071400f8006001c2a0803d0a1a258c4808dbd12c20054007845f01ce1f2433380cd05061a9c19c40158006003c00a802f0e7a02c40c7402f80060054003850d1c3e2754007817c802b000c003867d005e00f42a0850d201a256c8938f870029015e0b7861a80ab1abc05d402f8006001c28680a70d4a258435e8338800f000c0178453000e43cc017800700ee0062023c00302fe00e486f402f8006001c178800f00320b74001817f007201840984007805e005c00380550ed100fe00b86af0e321c840ce403b8016201440587df108603c445c4007800600e4003803b0d1a256c72b82ef11e900ee00180070cca1cf40178039002a1a9c2a084990cfa011a00ac0030cca005c48a828500c61abc03c82d706563b647c28535101a005412a892715de08f401989a700f642cc36a8c9509c22a5a003c003005e00e402b86a7000e114c21986d90cde00cc3468541093239ac4ad806502e2120c72b8e35054204ec402803b04aa095c0b783f321e900ee00b803e800f000c02b86a7005e00e400791270d7a451c0158107000e24a44d488db007601d4033849902c9019e0b783f300cd01d638c87210085019e00190f70d9d00ee01d912680af000c017801700722454357832b1f0a00ec49391271c3e1a32017c0030072003c00580570e7a019c03b804900f201742a0867d0d4e3e1c03a895b11f212347be8f57005d01e648a8f2b065501de001800f08a6150407c845e80cf015c03380030cca003416b864c80cf019c02b40758cd2041c46440678cf21cf433286a50a6e03b202dc003023a03140b380f51421015e0018039001e002c19a802b0a82015c02d876910b623e47ab800581ea05bc002405b80ae003c19a803b00ab000c33e85410072017446289271252387c72a8451013a015202bc0030cfa150400783350cce00e4352849f08a2258419c4041800600ac21686b7018900ee001802b160900be07a851a80431a74237400f8006003c0a782f2801f000c0a78137005e000c010801700761da429f800f08a600e40a782ef025e23e47688e5712fa3e24020811310b50106001853f029e16142c08e391c2617fc40b8f908077000c0108017007200ea01fc15f217e1b4201dc0030a7e053c17787411cea3eb2007c02f001d00d616b813511e9003e0018021007214fc0a78035025e23f4768890711f2395c4d39147002e1d047c482cf05a20b4c1908769001e043401d817901aa3b7201dc017122a1a9c1f9816f06f20df412a88051d3e205a007c0030a7e053c00740218006008422980390a7e053c01a812f11fa136470f8dff0a62036201ac2ef00050086001814f026e0084017c66500061efc177819a8043450c3338021000600e429f814f05de1d0409788fd00821da433c81aa8043000c8a1802b0a62053c00182ef0e820b4c2bb400f825e156c47e4003800600840cc802f03620084007800300be0f1433e8741092a327407180d31c5e03840cc803508a610cc332844305ae201c3de86070e421d742768973139100d6010800f0006017c1e2867d0e82125464e80e301a638bc0708199047a00d4893844305ae02e430387210bca271a01ac0211c5e003c001805f01c208f435e8741078a12541e68455129a16844618fad022900be0078003004238bc02f80e1193a038c3018459078a1254069828f0332054c017803500020bf434283dd064200ec2738483090a25e201dc96b12de230c4c085290e86015a01ac021001e000c717805f01c2116429d8094805f0084001800f00be32740718e2f01c2180c22c83c5092a034c4ad8ead129625ac05584e7090625e2010c05b0006008400786850a9a051c01f86650e7e0bf402687bb0aae201c01a90ff05ae02fc3ae81e9138e126406a86070e4225c42764021801e000c010876900b600ec34282fd005e199401f853300ce)) (q (ReplayFast.packedGroup 6 0x4cc073895b12c6252c4808b7f1bda36f4019848d05d210d4041836106da0f5a006c0050022015a002c0030022007c00e80050282003c24c800d02fe1cfc4b4808f08c63f8a00fc017001d0076001800f000a11540ad400f800e000c006800f000a004c25c82d70e7e0bac16583ef0061003600c80058022001c0018039001e0014006801f0932005c52b86a7011a1994019802905ae1cfc021801d00aa1eec25c80650eba1c844e089c71186235c4d3852911ea1b3411c81270159015600380110002114c39f80170d0a023433282d7001601344d089c10ec6042401f864b1cd6120c36587190e422412026c0071d5a230c32f88f505d2013200ec011000e003439f800f003e005c52b86a7011a199416b801d0f7612e43ae8721138e269c11e86ca803b000c0038043003e00e4002800d002e1a14019801d021210e4325803e803b000c0088001000e003439f801f001e001424c8017011a1994019802905ae002c7a081810642270446188d711ea0594174815107e6013400e864b0e960f5c2a48437030a3152021c011000e000c006873f003e00e400780050932005c52b808d0cca00a416b824921da216c4e0892712b61d7447a87bb05d201340a8865f0c96114c7ac401f800a003c123400d802200040038003000a003c005874312a21f4c0608819102e204c1ba836b001a1264014801700ea1a147e981470a7205c48938dd501e607da006c00f066a001600180390056001400f8249001a2534307401f8006001c00880050a6a19a4015803914ae0a5433d849f0ca219643598f6b08a606b425d8c150f760162006c011000e000c002802b001e00e405a8249013e2704074880720e50016001802b007200140a480290db100160018011000e003c3e98039000a216c3b4805d0cf6127c0068295136203ec00f4005800e000c008800f001626bc47c800d016e3b54002400d8022003c00680b30cf6127c37387190e36010a014c011002e1da200ad07f0ec5003e00180070022053c01c8137002a199416b85330e7e00a429e800f0d0a01543dd87c3007e0fd432c804100b6114c24c803b12b63ab44a7897d20ca060202dc00700021a1471886c1117901560088003000214f400a873f0a6619940a78137033e22440cd832113820ba47688a2f1e723f02007c6a5001d01063258f58807f001c03f802f05d20b72014c003021e00560038003029e00e43a180150d0a00a40198041024604f4246853d093200ec032803f12c501060038003005200543428743029e00e404b84990292010401d4047800e1eec3e786010b1100b6008820280530044001814f026e00543b4803900d500560018011029e005c3528015093e00cc0929143016604f422984330cf604cc29e819512c63ab474787bb120225f44d88f551e7216043738e270059009e000800307aa0f6417481770251005600186671819004600380030022004c01484b9007a002c0138015203e3adc86e801905d60b540ab89291186203472a892d02560d441a5817702ce0f7c07181f2804301f43898053004101060ca89630f7600fe480802e8053004400c85330051005600380030022004c01f84b902fe00e400a403f800600440a781368077423c0014031925239540234015a1ba0bac00a89288053000c00882eb0351009e01382d9002e0124001801105d60582013c0190021003e0078002802b39540954011802a203416b801112423cac7f685331186002c49680271d6e05ec1a883df02ce05a430940278006001c00a80111fda249c4d38e1f1dc23cac01e8049101a1994342892500c61abc1428193007e3b6412a86d50d9a08f431f815c802b001c0018029082a00443a1866f0062095c2f0803312420b4c01d805500b6002c01e87d3002a254402088c3100a0534496818d004d016e00180070e8619bc0a7803d0a7a01040328f5880ab001c02f80290066004425580e701ee12347fe8083032e05d2020c00700061a140a8802f1cb20b1a01dc00705a610543a1866f00621a144928e47122e39441748eeb134202443eb81b51d9900a600880290a6a3caa014c003000e0044342892105a600a4033803d028e005429c89271252136472a83cd1b7a03da014c00705a6004403380b71c8e000c00382d3002224840338015124e13641e688c3125a269c70f8685028e14e4005803912be42bc03186af050a12543e48ed904aa114401d8e6f01850046014806d000e000c02a87d3002219ec01e804100c2256c08b40418006001c020805b064e095c16980550fa6199c008867b002e039c01e800b0d4a03bc38c807105d20bd41638201124e024c4d384d480e3001c3a1807f009a012c29c8805020626d4366405b8006001c02a87d3002219ec01e80170506016c00d807100c2256c0818539028e165c026801f0d1211a417a85c880c3000c00080170036120c015866700aa002c47682a11ed23d247d1405b8006001c0208011050601543e9867b002e039c02f803d00161a94077871900b605545138ed904aa018403b895b089a040c24a8539010a03341e181a480ef000c00082d30056199c0088e5711da0a841638f691e6a0ba40c6843e80c3000c333803d08a610742cb86cf0a722684756810280b7001c02a87d30e86005c00880e70ca2192403f877905ea0802020c007000201543e9802b0cce) (q (ReplayFast.packedGroup 5 0x100c49388bd117213644d387191c622014034860f00be00cc3b940158cca003a003c015000e003425c400b801600560078003029e14cc29e8009001e000c17580348027003c00180a10011003e00c8008801b004c004c0050006001c0088015051e003c005800d007a0534004801705ae0234332801b08be1cfc00e87bb09721d743038b51161227041b5835f1da2009a00ec003002200140038017001e005400d800908a619940468033001600340a6828f0d0a045401e803f0cb2192c34c8e4d0e32125402689a107f1006e0088005000e005c332800f011a0b5c00a8115014e006c3dd84b90e42007436589a5138a1cfc3ae401d800a005411e80a68037000c0038015002e003c004800b001a0534342803d008200fa00bc003000e00440008009001e002c006814d0e8625443e98335003e03041b58607169e2d4c4358b1a8013000c002800f001600340a6801500120b5c3e68023004900260018007000a0004007800b001a053400a828f0d0a017c01e87430fa601fc01782f505f623f426c83cd0956029c06e80e100a6401c2338009005a08d200ac015002e003c0929096802b00440018007001e002c006814d002e00ac333801b05ae0124046873f0029006e003800500060044333800f001600340a6801701ce19ec01e87430fa6007c00d8279003a114c3e48467010a1cc4241809900a225344d28ed1217a012c017401d8006004400280070036099c00f871b0cce00ac33d8115007a01f424a86e713621dbc7478103089a14e400e80370859006e003800500060044000801f0e36003c3e986670056005c073867b22260454005802108a61f240428483003610a4028894d134a214c85e86cf0d96058c11d886318d10086003800f00dd007600f8483083a007200fc0070022000400787d300161c0200ec007000a000c008802b00fa125400b80e7001e371400e86670cf600f402287d30e86002c006814d022a007c47589a11d1a046c366807305a22014398866b0ee9007e00280070006003c3e9867b007a3ab48338102803b00140088003002e039c33d9113022a09540438e8d11d63864429823b0dcd003e0038003000a000402f803d0a7a003c342828f003a00cc00f84590042125401d895b12c6395c4808ded1b7a00a4174847307b900a60038003092a00f40a787430866048c0ca87bb005d008600080050041007e00280070022000c00e8033001e0a3c29e803d00be053c05380f7019e12347e8845302ee181409e804e803b000c0038005001e053c22b86670a622dfc3e687db088a252c3a1817712fe054402380f6801f000c0028011000214f401e805f002e) (ReplayFast.packedGroup 0 0x900060004003800b001a004c008800f000a0054175815911ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529709 : (runProg 6 (evenMask 217) (s529709,get4 s529709 0) p529709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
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
  have Z5880 := (m.poolC false [29] [] 0 0 (by decide))
  have Z5881 := (m.poolC false [30] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [33] [] 0 0 (by decide))
  have Z5884 := (m.poolC false [39] [] 0 0 (by decide))
  have Z5885 := (m.poolC false [43] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [54] [] 0 0 (by decide))
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h6 h10 h25 h35 h54 h76 h106
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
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
  have u118 := (R u54 Z2734 54)
  have u70 := (R Z5873 u6 6)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s529709 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 Z3150 109),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z923 84),(R Z4066 u76 76),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1647,Z5338,Z1647,Z1647⟩,Z2452⟩,⟨⟨(R u70 Z294 70),Z3283,(R u70 Z294 70),(R u70 Z294 70)⟩,⟨Z1168,Z4784,Z1168,Z1168⟩,⟨Z1920,Z5517,Z1920,Z1920⟩,(R u113 Z2602 113)⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3430,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R Z1388 u89 89),(R Z4966 u76 76),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2065,Z5724,Z2065,Z2065⟩,Z2827⟩,⟨⟨Z751,Z3727,Z751,Z751⟩,⟨Z1552,Z5161,Z1552,Z1552⟩,⟨Z2264,Z5823,Z2264,Z2264⟩,Z3002⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3208 u118 118),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1012 84),Z4350,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1729,Z5393,Z1729,Z1729⟩,Z2474⟩,⟨⟨Z320,Z3301,Z320,Z320⟩,⟨(R u20 Z1188 20),Z4843,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z2001,Z5573,Z2001,Z2001⟩,Z2675⟩,⟨⟨Z518,Z3553,Z518,Z518⟩,⟨Z1447,(R Z5011 u76 76),Z1447,Z1447⟩,⟨Z2081,Z5745,Z2081,Z2081⟩,(R u54 Z2854 54)⟩,⟨⟨Z772,Z3810,Z772,Z772⟩,⟨Z1572,Z5217,Z1572,Z1572⟩,⟨(R u45 Z2300 45),(R Z5849 u106 106),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3032⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3245,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1046 u17 17),Z4572,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u35 Z1772 35),Z5459,(R u35 Z1772 35),(R u35 Z1772 35)⟩,(R u49 Z2496 49)⟩,⟨⟨Z343,Z3317,Z343,Z343⟩,⟨(R u25 Z1239 25),Z4879,(R u25 Z1239 25),(R u25 Z1239 25)⟩,⟨Z2032,Z5619,Z2032,Z2032⟩,(R u54 Z2748 54)⟩,⟨⟨(R Z559 u76 76),Z3612,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1499 u89 89),(R (R Z5039 u76 76) u106 106),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R u35 Z2209 35),(R Z5761 u106 106),(R u35 Z2209 35),(R u35 Z2209 35)⟩,(R u49 (R u25 Z2908 25) 49)⟩,⟨⟨Z790,Z3842,Z790,Z790⟩,⟨Z1590,Z5264,Z1590,Z1590⟩,⟨(R u109 Z2327 109),Z5872,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3058⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3266,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u70 Z1116 70),(R Z4745 u76 76),(R u70 Z1116 70),(R u70 Z1116 70)⟩,⟨Z1856,(R Z5488 u106 106),Z1856,Z1856⟩,(R u113 Z2521 113)⟩,⟨⟨(R u70 Z380 70),Z3390,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R (R Z1337 u74 74) u89 89),(R Z4913 u76 76),(R (R Z1337 u74 74) u89 89),(R (R Z1337 u74 74) u89 89)⟩,⟨Z2049,Z5661,Z2049,Z2049⟩,Z2802⟩,⟨⟨(R u109 Z660 109),Z3649,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1534,Z5090,Z1534,Z1534⟩,⟨Z2243,Z5785,Z2243,Z2243⟩,Z2970⟩,⟨⟨Z811,Z3863,Z811,Z811⟩,⟨Z1609,Z5301,Z1609,Z1609⟩,(R u45 Z2393 45),Z3091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3171,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z968 84),(R Z4102 u76 76),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1653,Z5361,Z1653,Z1653⟩,Z2456⟩,⟨⟨(R u70 Z298 70),Z3287,(R u70 Z298 70),(R u70 Z298 70)⟩,⟨Z1172,Z4808,Z1172,Z1172⟩,⟨(R u70 Z1954 70),Z5521,(R u70 Z1954 70),(R u70 Z1954 70)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u10 Z474 10),Z3470,(R u10 Z474 10),(R u10 Z474 10)⟩,⟨(R Z1393 u89 89),(R Z4974 u76 76),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2069,Z5728,Z2069,Z2069⟩,Z2832⟩,⟨⟨Z756,Z3759,Z756,Z756⟩,⟨Z1558,Z5183,Z1558,Z1558⟩,⟨Z2268,Z5828,Z2268,Z2268⟩,Z3009⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3216,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u84 Z1016 84),Z4450,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1735 u33 33),Z5413,(R Z1735 u33 33),(R Z1735 u33 33)⟩,Z2479⟩,⟨⟨Z324,Z3305,Z324,Z324⟩,⟨(R u84 Z1209 84),Z4857,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2012,Z5583,Z2012,Z2012⟩,(R u49 Z2694 49)⟩,⟨⟨(R Z533 u9 9),Z3560,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u25 Z1458 25),(R Z5016 u76 76),(R u25 Z1458 25),(R u25 Z1458 25)⟩,⟨(R u109 Z2122 109),Z5749,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2876⟩,⟨⟨Z776,Z3816,Z776,Z776⟩,⟨Z1576,Z5221,Z1576,Z1576⟩,⟨(R u109 Z2315 109),Z5856,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3038⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3254,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1063,Z4630,Z1063,Z1063⟩,⟨(R u35 (R Z1786 u33 33) 35),Z5463,(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,(R u113 Z2507 113)⟩,⟨⟨Z348,Z3321,Z348,Z348⟩,⟨(R u25 (R Z1257 u17 17) 25),(R Z4883 u106 106),(R u25 (R Z1257 u17 17) 25),(R u25 (R Z1257 u17 17) 25)⟩,⟨Z2036,Z5628,Z2036,Z2036⟩,(R u54 Z2754 54)⟩,⟨⟨(R Z563 u76 76),Z3618,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1521,(R Z5045 u76 76),Z1521,Z1521⟩,⟨Z2221,Z5766,Z2221,Z2221⟩,(R u113 Z2930 113)⟩,⟨⟨Z795,Z3848,Z795,Z795⟩,⟨Z1595,Z5268,Z1595,Z1595⟩,⟨(R u45 Z2332 45),Z5878,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3076⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3270,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1131,Z4760,Z1131,Z1131⟩,⟨Z1862,Z5499,Z1862,Z1862⟩,(R u49 Z2530 49)⟩,⟨⟨Z384,Z3399,Z384,Z384⟩,⟨Z1341,(R Z4931 u76 76),Z1341,Z1341⟩,⟨Z2053,Z5699,Z2053,Z2053⟩,Z2811⟩,⟨⟨(R u10 Z683 10),Z3680,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1538,Z5101,Z1538,Z1538⟩,⟨Z2249,(R Z5798 u106 106),Z2249,Z2249⟩,Z2976⟩,⟨⟨Z818,Z3880,Z818,Z818⟩,⟨Z1629,Z5307,Z1629,Z1629⟩,(R u109 Z2409 109),Z3099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3188,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1000 20),Z4272,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1657,(R Z5366 u106 106),Z1657,Z1657⟩,Z2460⟩,⟨⟨Z303,Z3292,Z303,Z303⟩,⟨Z1176,Z4812,Z1176,Z1176⟩,⟨(R u70 Z1968 70),Z5540,(R u70 Z1968 70),(R u70 Z1968 70)⟩,(R u84 Z2661 84)⟩,⟨⟨(R u10 Z478 10),Z3510,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u20 Z1414 20),(R Z4987 u76 76),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2073,(R Z5734 u106 106),Z2073,Z2073⟩,Z2836⟩,⟨⟨Z760,Z3763,Z760,Z760⟩,⟨Z1562,Z5203,Z1562,Z1562⟩,⟨Z2285,Z5834,Z2285,Z2285⟩,Z3021⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3233,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z1020 84),Z4518,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1751,Z5435,Z1751,Z1751⟩,Z2483⟩,⟨⟨Z330,Z3309,Z330,Z330⟩,⟨(R u84 Z1219 84),Z4862,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2024 u99 99),Z5600,(R Z2024 u99 99),(R Z2024 u99 99)⟩,(R u113 Z2725 113)⟩,⟨⟨(R Z538 u9 9),Z3601,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1481,(R Z5023 u76 76),Z1481,Z1481⟩,⟨(R u10 Z2151 10),Z5753,(R u10 Z2151 10),(R u10 Z2151 10)⟩,(R Z2888 u118 118)⟩,⟨⟨Z782,Z3821,Z782,Z782⟩,⟨Z1581,Z5246,Z1581,Z1581⟩,⟨(R u109 Z2319 109),Z5863,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3047⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3258,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1074,Z4674,Z1074,Z1074⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5472,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,(R u113 Z2511 113)⟩,⟨⟨Z352,Z3326,Z352,Z352⟩,⟨Z1288,Z4892,Z1288,Z1288⟩,⟨Z2040,Z5643,Z2040,Z2040⟩,(R u54 Z2758 54)⟩,⟨⟨Z572,Z3635,Z572,Z572⟩,⟨Z1525,(R Z5049 u76 76),Z1525,Z1525⟩,⟨Z2234,Z5774,Z2234,Z2234⟩,Z2958⟩,⟨⟨Z799,Z3853,Z799,Z799⟩,⟨Z1599,Z5281,Z1599,Z1599⟩,⟨(R u109 Z2359 109),Z5884,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3080⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3274,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1149,Z4773,Z1149,Z1149⟩,⟨(R Z1868 u99 99),Z5504,(R Z1868 u99 99),(R Z1868 u99 99)⟩,(R u113 Z2557 113)⟩,⟨⟨(R u70 Z392 70),Z3417,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1360,(R Z4941 u76 76),Z1360,Z1360⟩,⟨Z2057,(R Z5710 u106 106),Z2057,Z2057⟩,Z2816⟩,⟨⟨(R u70 Z712 70),Z3692,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1542,Z5116,Z1542,Z1542⟩,⟨Z2254,Z5808,Z2254,Z2254⟩,Z2990⟩,⟨⟨(R Z826 u76 76),Z3888,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1634,Z5316,Z1634,Z1634⟩,(R u109 Z2419 109),Z3103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3203,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1008 84),Z4330,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5370,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2468⟩,⟨⟨Z310,Z3297,Z310,Z310⟩,⟨Z1180,(R Z4831 u106 106),Z1180,Z1180⟩,⟨(R u35 Z1984 35),Z5564,(R u35 Z1984 35),(R u35 Z1984 35)⟩,(R u84 Z2670 84)⟩,⟨⟨(R u10 (R Z482 u9 9) 10),Z3522,(R u10 (R Z482 u9 9) 10),(R u10 (R Z482 u9 9) 10)⟩,⟨(R u84 Z1431 84),(R Z5006 u76 76),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2077,Z5739,Z2077,Z2077⟩,Z2840⟩,⟨⟨Z767,Z3769,Z767,Z767⟩,⟨Z1566,Z5213,Z1566,Z1566⟩,⟨(R Z2293 u76 76),(R Z5842 u106 106),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3025⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3239,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1025,Z4546,Z1025,Z1025⟩,⟨(R Z1762 u106 106),Z5449,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2487⟩,⟨⟨Z335,Z3313,Z335,Z335⟩,⟨(R u84 Z1226 84),Z4872,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2028 u99 99),Z5606,(R Z2028 u99 99),(R Z2028 u99 99)⟩,(R u54 Z2742 54)⟩,⟨⟨Z555,Z3606,Z555,Z555⟩,⟨(R Z1495 u89 89),(R Z5031 u76 76),(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨Z2189,Z5757,Z2189,Z2189⟩,(R Z2892 u118 118)⟩,⟨⟨Z786,Z3825,Z786,Z786⟩,⟨Z1586,Z5260,Z1586,Z1586⟩,⟨(R u109 Z2323 109),Z5867,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3051⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3262,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1104,Z4696,Z1104,Z1104⟩,⟨(R u35 Z1823 35),Z5484,(R u35 Z1823 35),(R u35 Z1823 35)⟩,(R u113 Z2515 113)⟩,⟨⟨(R Z375 u6 6),Z3384,(R Z375 u6 6),(R Z375 u6 6)⟩,⟨(R u10 Z1307 10),Z4900,(R u10 Z1307 10),(R u10 Z1307 10)⟩,⟨Z2044,(R Z5656 u106 106),Z2044,Z2044⟩,Z2795⟩,⟨⟨(R u109 Z648 109),Z3642,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1529,(R Z5053 u76 76),Z1529,Z1529⟩,⟨(R Z2239 u99 99),Z5780,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z2965⟩,⟨⟨Z803,Z3857,Z803,Z803⟩,⟨Z1603,Z5288,Z1603,Z1603⟩,⟨(R Z2381 u106 106),Z5889,(R Z2381 u106 106),(R Z2381 u106 106)⟩,Z3085⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3278,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1163,Z4778,Z1163,Z1163⟩,⟨(R u109 Z1899 109),Z5509,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u49 Z2586 49)⟩,⟨⟨Z399,Z3424,Z399,Z399⟩,⟨Z1384,(R (R Z4959 u76 76) u106 106),Z1384,Z1384⟩,⟨Z2061,Z5716,Z2061,Z2061⟩,Z2820⟩,⟨⟨Z729,Z3716,Z729,Z729⟩,⟨Z1547,Z5145,Z1547,Z1547⟩,⟨Z2260,Z5814,Z2260,Z2260⟩,(R Z2996 u106 106)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3990,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1640,Z5323,Z1640,Z1640⟩,(R u109 Z2423 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3153,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z934,(R Z4070 u76 76),Z934,Z934⟩,⟨Z1648,Z5341,Z1648,Z1648⟩,Z2453⟩,⟨⟨(R u70 Z295 70),Z3284,(R u70 Z295 70),(R u70 Z295 70)⟩,⟨Z1169,Z4788,Z1169,Z1169⟩,⟨Z1924,Z5518,Z1924,Z1924⟩,(R u113 Z2603 113)⟩,⟨⟨(R u10 Z471 10),Z3436,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1389 u89 89),(R Z4967 u76 76),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2066,(R Z5725 u106 106),Z2066,Z2066⟩,Z2828⟩,⟨⟨Z752,Z3729,Z752,Z752⟩,⟨Z1553,Z5166,Z1553,Z1553⟩,⟨Z2265,Z5824,Z2265,Z2265⟩,Z3005⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3209 u118 118),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1013 84),Z4352,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1730,Z5403,Z1730,Z1730⟩,Z2475⟩,⟨⟨Z321,Z3302,Z321,Z321⟩,⟨(R u20 Z1199 20),Z4851,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2006,Z5576,Z2006,Z2006⟩,Z2681⟩,⟨⟨Z519,Z3555,Z519,Z519⟩,⟨(R u25 Z1448 25),(R Z5012 u76 76),(R u25 Z1448 25),(R u25 Z1448 25)⟩,⟨Z2082,Z5746,Z2082,Z2082⟩,Z2865⟩,⟨⟨Z773,Z3811,Z773,Z773⟩,⟨Z1573,Z5218,Z1573,Z1573⟩,⟨(R u45 Z2304 45),(R Z5850 u106 106),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3033⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3246,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1048 u17 17),Z4606,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u35 Z1773 35),Z5460,(R u35 Z1773 35),(R u35 Z1773 35)⟩,(R u49 Z2499 49)⟩,⟨⟨Z344,Z3318,Z344,Z344⟩,⟨(R u25 Z1242 25),Z4880,(R u25 Z1242 25),(R u25 Z1242 25)⟩,⟨Z2033,Z5621,Z2033,Z2033⟩,(R u54 Z2749 54)⟩,⟨⟨(R Z560 u76 76),Z3613,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1500,(R Z5042 u76 76),Z1500,Z1500⟩,⟨Z2212,Z5763,Z2212,Z2212⟩,(R u113 Z2921 113)⟩,⟨⟨Z791,Z3843,Z791,Z791⟩,⟨Z1591,Z5265,Z1591,Z1591⟩,⟨(R u109 Z2328 109),Z5874,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3064⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3267,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u70 Z1119 70),(R Z4746 u76 76),(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z1858,(R Z5493 u106 106),Z1858,Z1858⟩,Z2522⟩,⟨⟨(R u70 Z381 70),Z3392,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R (R Z1338 u74 74) u89 89),(R Z4917 u76 76),(R (R Z1338 u74 74) u89 89),(R (R Z1338 u74 74) u89 89)⟩,⟨Z2050,Z5676,Z2050,Z2050⟩,Z2808⟩,⟨⟨(R u109 Z663 109),Z3651,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1535,Z5097,Z1535,Z1535⟩,⟨Z2245,Z5787,Z2245,Z2245⟩,Z2971⟩,⟨⟨Z812,Z3866,Z812,Z812⟩,⟨Z1610,Z5302,Z1610,Z1610⟩,(R u45 Z2394 45),Z3094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u54 Z3173 54),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z969 84),(R Z4106 u76 76),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1654,Z5363,Z1654,Z1654⟩,Z2457⟩,⟨⟨(R u70 Z299 70),Z3288,(R u70 Z299 70),(R u70 Z299 70)⟩,⟨Z1173,Z4809,Z1173,Z1173⟩,⟨(R u70 Z1957 70),(R Z5525 u106 106),(R u70 Z1957 70),(R u70 Z1957 70)⟩,(R u20 Z2646 20)⟩,⟨⟨(R u10 Z475 10),Z3471,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u20 Z1399 20),(R Z4975 u76 76),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2070,Z5729,Z2070,Z2070⟩,Z2833⟩,⟨⟨Z757,Z3760,Z757,Z757⟩,⟨Z1559,Z5188,Z1559,Z1559⟩,⟨Z2273,Z5829,Z2273,Z2273⟩,Z3015⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3218,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u84 Z1017 84),Z4472,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1736 u33 33),Z5415,(R Z1736 u33 33),(R Z1736 u33 33)⟩,Z2480⟩,⟨⟨Z325,Z3306,Z325,Z325⟩,⟨(R u84 Z1213 84),Z4858,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2013,Z5586,Z2013,Z2013⟩,(R u113 Z2718 113)⟩,⟨⟨(R Z534 u9 9),Z3561,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1475,(R Z5017 u76 76),Z1475,Z1475⟩,⟨(R u109 Z2128 109),Z5750,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2883⟩,⟨⟨Z777,Z3817,Z777,Z777⟩,⟨Z1577,(R Z5228 u106 106),Z1577,Z1577⟩,⟨(R u109 Z2316 109),Z5858,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3044⟩⟩,⟨⟨⟨Z141,Z3255,Z141,Z141⟩,⟨Z1070,Z4634,Z1070,Z1070⟩,⟨(R u35 (R Z1787 u33 33) 35),Z5464,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,(R u113 Z2508 113)⟩,⟨⟨Z349,Z3323,Z349,Z349⟩,⟨(R u25 (R (R Z1259 u9 9) u17 17) 25),(R Z4885 u106 106),(R u25 (R (R Z1259 u9 9) u17 17) 25),(R u25 (R (R Z1259 u9 9) u17 17) 25)⟩,⟨Z2037,Z5631,Z2037,Z2037⟩,(R u54 Z2755 54)⟩,⟨⟨Z564,Z3620,Z564,Z564⟩,⟨Z1522,(R Z5046 u76 76),Z1522,Z1522⟩,⟨Z2222,Z5767,Z2222,Z2222⟩,(R u113 Z2933 113)⟩,⟨⟨Z796,Z3849,Z796,Z796⟩,⟨Z1596,Z5272,Z1596,Z1596⟩,⟨(R u45 Z2335 45),Z5880,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3077⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3271,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1143,Z4762,Z1143,Z1143⟩,⟨(R Z1865 u99 99),Z5500,(R Z1865 u99 99),(R Z1865 u99 99)⟩,(R u113 Z2550 113)⟩,⟨⟨Z387,Z3412,Z387,Z387⟩,⟨(R u25 Z1353 25),(R Z4932 u76 76),(R u25 Z1353 25),(R u25 Z1353 25)⟩,⟨Z2054,Z5704,Z2054,Z2054⟩,Z2812⟩,⟨⟨(R u70 Z699 70),Z3689,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨Z1539,Z5102,Z1539,Z1539⟩,⟨Z2251,Z5802,Z2251,Z2251⟩,Z2983⟩,⟨⟨Z819,Z3881,Z819,Z819⟩,⟨Z1630,Z5308,Z1630,Z1630⟩,(R u109 Z2410 109),Z3100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3191,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1002 20),Z4322,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1658,Z5367,Z1658,Z1658⟩,Z2461⟩,⟨⟨Z304,Z3293,Z304,Z304⟩,⟨Z1177,Z4813,Z1177,Z1177⟩,⟨(R Z1971 u118 118),Z5543,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u84 Z2664 84)⟩,⟨⟨(R u10 Z479 10),Z3517,(R u10 Z479 10),(R u10 Z479 10)⟩,⟨(R u84 Z1422 84),(R Z4989 u76 76),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2074,(R Z5736 u106 106),Z2074,Z2074⟩,Z2837⟩,⟨⟨Z761,Z3764,Z761,Z761⟩,⟨Z1563,Z5209,Z1563,Z1563⟩,⟨(R (R Z2290 u76 76) u106 106),Z5835,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3022⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3235,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z1021 84),Z4520,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1759 u106 106),(R Z5436 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2484⟩,⟨⟨Z331,Z3310,Z331,Z331⟩,⟨(R u84 Z1220 84),Z4863,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2025 u99 99),Z5603,(R Z2025 u99 99),(R Z2025 u99 99)⟩,(R u113 Z2726 113)⟩,⟨⟨Z550,Z3602,Z550,Z550⟩,⟨Z1482,(R Z5025 u76 76),Z1482,Z1482⟩,⟨(R u10 Z2152 10),(R Z5754 u106 106),(R u10 Z2152 10),(R u10 Z2152 10)⟩,(R Z2889 u118 118)⟩,⟨⟨Z783,Z3822,Z783,Z783⟩,⟨Z1582,Z5248,Z1582,Z1582⟩,⟨(R u109 Z2320 109),Z5864,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3048⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3259,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1075,Z4676,Z1075,Z1075⟩,⟨Z1818,Z5475,Z1818,Z1818⟩,(R u113 Z2512 113)⟩,⟨⟨Z353,Z3327,Z353,Z353⟩,⟨(R u25 (R u10 Z1294 10) 25),Z4893,(R u25 (R u10 Z1294 10) 25),(R u25 (R u10 Z1294 10) 25)⟩,⟨Z2041,Z5644,Z2041,Z2041⟩,(R u54 Z2759 54)⟩,⟨⟨(R u10 Z578 10),Z3637,(R u10 Z578 10),(R u10 Z578 10)⟩,⟨Z1526,(R Z5050 u76 76),Z1526,Z1526⟩,⟨(R Z2236 u99 99),Z5775,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z2959⟩,⟨⟨Z800,Z3854,Z800,Z800⟩,⟨Z1600,Z5284,Z1600,Z1600⟩,⟨(R u109 Z2363 109),Z5885,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3081⟩⟩,⟨⟨⟨(R u70 Z284 70),Z3275,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1151,Z4774,Z1151,Z1151⟩,⟨(R Z1869 u99 99),Z5505,(R Z1869 u99 99),(R Z1869 u99 99)⟩,(R u113 Z2558 113)⟩,⟨⟨(R u70 Z393 70),Z3418,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨Z1373,(R Z4948 u76 76),Z1373,Z1373⟩,⟨Z2058,Z5712,Z2058,Z2058⟩,Z2817⟩,⟨⟨(R u70 Z717 70),Z3694,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1544,Z5142,Z1544,Z1544⟩,⟨Z2255,Z5811,Z2255,Z2255⟩,(R Z2993 u106 106)⟩,⟨⟨Z827,Z3889,Z827,Z827⟩,⟨Z1635,Z5318,Z1635,Z1635⟩,(R u109 Z2420 109),Z3104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3205 u118 118),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1009 84),Z4332,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1712,Z5371,Z1712,Z1712⟩,Z2469⟩,⟨⟨Z314,Z3298,Z314,Z314⟩,⟨Z1181,Z4832,Z1181,Z1181⟩,⟨Z1987,(R Z5567 u106 106),Z1987,Z1987⟩,(R u84 Z2672 84)⟩,⟨⟨(R u10 (R Z483 u9 9) 10),Z3524,(R u10 (R Z483 u9 9) 10),(R u10 (R Z483 u9 9) 10)⟩,⟨(R u84 Z1435 84),(R Z5007 u76 76),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2078,Z5741,Z2078,Z2078⟩,(R u54 Z2842 54)⟩,⟨⟨Z768,Z3771,Z768,Z768⟩,⟨Z1568,Z5214,Z1568,Z1568⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5843 u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3026⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3241,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨Z1026,Z4548,Z1026,Z1026⟩,⟨(R Z1763 u106 106),Z5450,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u49 Z2490 49)⟩,⟨⟨Z336,Z3314,Z336,Z336⟩,⟨(R u84 Z1227 84),(R Z4876 u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2029 u99 99),Z5607,(R Z2029 u99 99),(R Z2029 u99 99)⟩,(R u54 Z2743 54)⟩,⟨⟨Z556,Z3608,Z556,Z556⟩,⟨(R Z1496 u89 89),(R Z5032 u76 76),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u35 Z2197 35),Z5758,(R u35 Z2197 35),(R u35 Z2197 35)⟩,Z2893⟩,⟨⟨Z787,Z3826,Z787,Z787⟩,⟨Z1587,(R Z5261 u106 106),Z1587,Z1587⟩,⟨(R u109 Z2324 109),Z5869,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3052⟩⟩,⟨⟨⟨Z194,Z3263,Z194,Z194⟩,⟨(R u70 Z1105 70),Z4706,(R u70 Z1105 70),(R u70 Z1105 70)⟩,⟨Z1829,Z5485,Z1829,Z1829⟩,(R u113 Z2517 113)⟩,⟨⟨(R Z377 u6 6),Z3385,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨Z1327,Z4901,Z1327,Z1327⟩,⟨Z2045,Z5658,Z2045,Z2045⟩,Z2796⟩,⟨⟨(R u109 Z653 109),Z3644,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1530,Z5061,Z1530,Z1530⟩,⟨(R Z2240 u99 99),Z5781,(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z2967⟩,⟨⟨Z805,Z3858,Z805,Z805⟩,⟨Z1604,Z5290,Z1604,Z1604⟩,⟨(R u45 Z2383 45),Z5890,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3086⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3280,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1164,Z4779,Z1164,Z1164⟩,⟨(R u109 Z1905 109),Z5513,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u49 (R u35 Z2587 35) 49)⟩,⟨⟨Z404,Z3425,Z404,Z404⟩,⟨Z1385,(R Z4961 u76 76),Z1385,Z1385⟩,⟨Z2062,Z5720,Z2062,Z2062⟩,Z2821⟩,⟨⟨Z730,Z3722,Z730,Z730⟩,⟨Z1548,Z5146,Z1548,Z1548⟩,⟨Z2261,Z5815,Z2261,Z2261⟩,(R Z2997 u106 106)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3992,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1642,Z5325,Z1642,Z1642⟩,(R u109 Z2424 109),(R u109 Z3141 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3158,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z936,(R Z4074 u76 76),Z936,Z936⟩,⟨Z1651,Z5352,Z1651,Z1651⟩,Z2454⟩,⟨⟨(R u70 Z296 70),Z3285,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1170,Z4801,Z1170,Z1170⟩,⟨(R u54 Z1936 54),Z5519,(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R u113 Z2612 113)⟩,⟨⟨(R u10 Z472 10),Z3439,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1390 u89 89),(R Z4970 u76 76),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2067,Z5726,Z2067,Z2067⟩,Z2829⟩,⟨⟨Z753,Z3730,Z753,Z753⟩,⟨Z1554,Z5168,Z1554,Z1554⟩,⟨Z2266,Z5826,Z2266,Z2266⟩,Z3006⟩⟩,⟨⟨⟨Z35,(R Z3210 u118 118),Z35,Z35⟩,⟨(R u84 Z1014 84),Z4354,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1733 u33 33),Z5408,(R Z1733 u33 33),(R Z1733 u33 33)⟩,Z2476⟩,⟨⟨Z322,Z3303,Z322,Z322⟩,⟨(R u20 Z1200 20),Z4853,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2007,Z5577,Z2007,Z2007⟩,(R u54 (R u49 Z2682 49) 54)⟩,⟨⟨Z522,Z3557,Z522,Z522⟩,⟨Z1449,(R Z5013 u76 76),Z1449,Z1449⟩,⟨(R u45 Z2084 45),Z5747,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2874⟩,⟨⟨Z774,Z3813,Z774,Z774⟩,⟨Z1574,Z5219,Z1574,Z1574⟩,⟨(R u109 Z2313 109),Z5853,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3035⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3248,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1049 u17 17),Z4608,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R u35 Z1782 35),Z5461,(R u35 Z1782 35),(R u35 Z1782 35)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨⟨Z346,Z3319,Z346,Z346⟩,⟨(R u25 Z1248 25),Z4881,(R u25 Z1248 25),(R u25 Z1248 25)⟩,⟨Z2034,(R Z5625 u106 106),Z2034,Z2034⟩,(R u54 Z2750 54)⟩,⟨⟨(R Z561 u76 76),Z3614,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1508,(R Z5043 u76 76),Z1508,Z1508⟩,⟨Z2218,Z5764,Z2218,Z2218⟩,(R u113 Z2924 113)⟩,⟨⟨Z792,Z3845,Z792,Z792⟩,⟨Z1593,Z5266,Z1593,Z1593⟩,⟨(R u45 Z2330 45),Z5876,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3066⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3268,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1124 u118 118),(R Z4747 u76 76),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1859,Z5494,Z1859,Z1859⟩,(R u54 (R u49 Z2527 49) 54)⟩,⟨⟨(R u70 Z382 70),Z3394,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R (R Z1339 u74 74) u89 89),(R Z4924 u76 76),(R (R Z1339 u74 74) u89 89),(R (R Z1339 u74 74) u89 89)⟩,⟨Z2051,Z5683,Z2051,Z2051⟩,Z2809⟩,⟨⟨Z665,Z3654,Z665,Z665⟩,⟨Z1536,Z5098,Z1536,Z1536⟩,⟨Z2246,Z5792,Z2246,Z2246⟩,Z2972⟩,⟨⟨Z813,Z3868,Z813,Z813⟩,⟨Z1616,Z5303,Z1616,Z1616⟩,(R u45 Z2396 45),Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u54 Z3176 54),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z970 84),Z4126,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1655,Z5364,Z1655,Z1655⟩,Z2458⟩,⟨⟨Z300,Z3290,Z300,Z300⟩,⟨Z1174,Z4810,Z1174,Z1174⟩,⟨(R u70 Z1963 70),Z5527,(R u70 Z1963 70),(R u70 Z1963 70)⟩,(R u20 Z2647 20)⟩,⟨⟨(R u10 Z476 10),Z3473,(R u10 Z476 10),(R u10 Z476 10)⟩,⟨(R u20 Z1402 20),(R Z4977 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2071,Z5730,Z2071,Z2071⟩,Z2834⟩,⟨⟨Z758,Z3761,Z758,Z758⟩,⟨Z1560,Z5189,Z1560,Z1560⟩,⟨Z2274,Z5832,Z2274,Z2274⟩,Z3018⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3220,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z1018 84),Z4494,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1737 u33 33),Z5416,(R Z1737 u33 33),(R Z1737 u33 33)⟩,Z2481⟩,⟨⟨Z326,Z3307,Z326,Z326⟩,⟨(R u84 Z1214 84),Z4860,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z2019,Z5596,Z2019,Z2019⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z535 u9 9),Z3598,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1476,(R Z5021 u76 76),Z1476,Z1476⟩,⟨(R Z2133 u106 106),Z5751,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z2886⟩,⟨⟨Z778,Z3818,Z778,Z778⟩,⟨Z1578,Z5239,Z1578,Z1578⟩,⟨(R u109 Z2317 109),Z5859,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3045⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3256,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1071,Z4638,Z1071,Z1071⟩,⟨(R u35 (R Z1788 u33 33) 35),Z5465,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,(R u113 Z2509 113)⟩,⟨⟨Z350,Z3324,Z350,Z350⟩,⟨(R u25 (R (R Z1260 u9 9) u17 17) 25),Z4889,(R u25 (R (R Z1260 u9 9) u17 17) 25),(R u25 (R (R Z1260 u9 9) u17 17) 25)⟩,⟨Z2038,(R Z5634 u106 106),Z2038,Z2038⟩,(R u54 Z2756 54)⟩,⟨⟨(R u10 Z566 10),Z3632,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1523,(R Z5047 u76 76),Z1523,Z1523⟩,⟨Z2225,(R Z5771 u106 106),Z2225,Z2225⟩,Z2946⟩,⟨⟨Z797,Z3850,Z797,Z797⟩,⟨Z1597,Z5273,Z1597,Z1597⟩,⟨(R u109 Z2357 109),Z5881,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3078⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3272,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1144,Z4769,Z1144,Z1144⟩,⟨(R Z1866 u99 99),Z5501,(R Z1866 u99 99),(R Z1866 u99 99)⟩,(R u113 Z2551 113)⟩,⟨⟨Z388,Z3413,Z388,Z388⟩,⟨(R u25 Z1354 25),(R Z4933 u76 76),(R u25 Z1354 25),(R u25 Z1354 25)⟩,⟨Z2055,Z5708,Z2055,Z2055⟩,Z2813⟩,⟨⟨(R u70 Z705 70),Z3690,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1540,Z5109,Z1540,Z1540⟩,⟨Z2252,Z5803,Z2252,Z2252⟩,Z2985⟩,⟨⟨(R Z824 u76 76),Z3885,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1631,Z5309,Z1631,Z1631⟩,(R u109 Z2411 109),Z3101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3196,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1006 20),Z4326,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5368,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2466⟩,⟨⟨Z308,Z3295,Z308,Z308⟩,⟨Z1178,Z4820,Z1178,Z1178⟩,⟨Z1977,Z5549,Z1977,Z1977⟩,(R u84 Z2667 84)⟩,⟨⟨(R u10 (R Z480 u9 9) 10),Z3519,(R u10 (R Z480 u9 9) 10),(R u10 (R Z480 u9 9) 10)⟩,⟨(R u84 Z1425 84),(R Z4990 u76 76),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2075,(R Z5737 u106 106),Z2075,Z2075⟩,Z2838⟩,⟨⟨Z762,Z3765,Z762,Z762⟩,⟨Z1564,Z5210,Z1564,Z1564⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5838 u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3023⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3236,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1022 84),Z4534,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1760 u106 106),Z5441,(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2485⟩,⟨⟨Z333,Z3311,Z333,Z333⟩,⟨(R u84 Z1221 84),Z4864,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2026 u99 99),Z5604,(R Z2026 u99 99),(R Z2026 u99 99)⟩,(R u54 Z2736 54)⟩,⟨⟨Z551,Z3603,Z551,Z551⟩,⟨Z1487,(R (R Z5029 u76 76) u106 106),Z1487,Z1487⟩,⟨(R u10 Z2156 10),Z5755,(R u10 Z2156 10),(R u10 Z2156 10)⟩,(R Z2890 u118 118)⟩,⟨⟨Z784,Z3823,Z784,Z784⟩,⟨Z1584,Z5254,Z1584,Z1584⟩,⟨(R u109 Z2321 109),Z5865,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3049⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3260,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1076,Z4678,Z1076,Z1076⟩,⟨(R u35 Z1819 35),(R Z5481 u106 106),(R u35 Z1819 35),(R u35 Z1819 35)⟩,(R u113 Z2513 113)⟩,⟨⟨Z362,Z3328,Z362,Z362⟩,⟨(R u25 Z1295 25),Z4894,(R u25 Z1295 25),(R u25 Z1295 25)⟩,⟨Z2042,Z5647,Z2042,Z2042⟩,(R u54 Z2760 54)⟩,⟨⟨(R u10 Z581 10),Z3639,(R u10 Z581 10),(R u10 Z581 10)⟩,⟨Z1527,(R Z5051 u76 76),Z1527,Z1527⟩,⟨(R Z2237 u99 99),Z5778,(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z2962⟩,⟨⟨Z801,Z3855,Z801,Z801⟩,⟨Z1601,(R Z5285 u106 106),Z1601,Z1601⟩,⟨(R u109 Z2364 109),Z5887,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3082⟩⟩,⟨⟨⟨(R u70 Z285 70),Z3276,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1158,Z4775,Z1158,Z1158⟩,⟨Z1870,Z5506,Z1870,Z1870⟩,(R Z2574 u118 118)⟩,⟨⟨(R u70 Z394 70),Z3420,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1374,(R Z4956 u76 76),Z1374,Z1374⟩,⟨Z2059,Z5713,Z2059,Z2059⟩,Z2818⟩,⟨⟨(R Z720 u74 74),Z3696,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1545,Z5143,Z1545,Z1545⟩,⟨Z2257,Z5812,Z2257,Z2257⟩,Z2994⟩,⟨⟨(R Z828 u76 76),Z3890,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1636,Z5319,Z1636,Z1636⟩,(R u109 Z2421 109),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3206 u118 118),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1010 84),Z4338,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1723,Z5372,Z1723,Z1723⟩,Z2472⟩,⟨⟨Z315,Z3299,Z315,Z315⟩,⟨Z1182,Z4834,Z1182,Z1182⟩,⟨(R u35 Z1989 35),(R Z5569 u106 106),(R u35 Z1989 35),(R u35 Z1989 35)⟩,(R u84 Z2673 84)⟩,⟨⟨(R u10 (R Z484 u9 9) 10),Z3525,(R u10 (R Z484 u9 9) 10),(R u10 (R Z484 u9 9) 10)⟩,⟨(R u84 Z1438 84),(R Z5008 u76 76),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2079,Z5743,Z2079,Z2079⟩,(R u54 Z2843 54)⟩,⟨⟨Z770,Z3773,Z770,Z770⟩,⟨Z1570,(R Z5215 u106 106),Z1570,Z1570⟩,⟨(R u45 Z2297 45),(R Z5847 u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3029⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3242,(R u35 (R u1 Z103 1) 35),(R u35 (R u1 Z103 1) 35)⟩,⟨Z1038,Z4560,Z1038,Z1038⟩,⟨(R u35 Z1770 35),Z5452,(R u35 Z1770 35),(R u35 Z1770 35)⟩,(R u49 Z2492 49)⟩,⟨⟨Z340,Z3315,Z340,Z340⟩,⟨Z1232,Z4877,Z1232,Z1232⟩,⟨Z2030,Z5612,Z2030,Z2030⟩,(R u54 Z2745 54)⟩,⟨⟨Z557,Z3609,Z557,Z557⟩,⟨Z1497,(R (R Z5037 u76 76) u106 106),Z1497,Z1497⟩,⟨(R u35 Z2198 35),Z5759,(R u35 Z2198 35),(R u35 Z2198 35)⟩,(R u49 Z2895 49)⟩,⟨⟨Z788,Z3829,Z788,Z788⟩,⟨Z1588,Z5262,Z1588,Z1588⟩,⟨(R u109 Z2325 109),Z5870,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3053⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3264,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u70 Z1108 70),(R Z4743 u76 76),(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z1844,Z5486,Z1844,Z1844⟩,(R u113 Z2518 113)⟩,⟨⟨Z378,Z3386,Z378,Z378⟩,⟨Z1332,(R Z4907 u76 76),Z1332,Z1332⟩,⟨Z2046,Z5659,Z2046,Z2046⟩,Z2797⟩,⟨⟨(R u109 Z654 109),Z3645,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1532,Z5062,Z1532,Z1532⟩,⟨(R Z2241 u99 99),Z5782,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z2968⟩,⟨⟨Z806,Z3860,Z806,Z806⟩,⟨Z1605,Z5298,Z1605,Z1605⟩,(R u45 Z2384 45),Z3088⟩⟩,⟨⟨⟨(R u70 Z291 70),Z3281,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1165,Z4780,Z1165,Z1165⟩,⟨(R u109 Z1911 109),(R Z5514 u106 106),(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u49 (R u35 Z2589 35) 49)⟩,⟨⟨(R u65 Z443 65),Z3427,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1386,(R Z4962 u76 76),Z1386,Z1386⟩,⟨Z2063,Z5721,Z2063,Z2063⟩,Z2822⟩,⟨⟨Z732,Z3725,Z732,Z732⟩,⟨Z1549,Z5147,Z1549,Z1549⟩,⟨Z2262,(R Z5817 u106 106),Z2262,Z2262⟩,(R Z2998 u106 106)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4006,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1644,Z5329,Z1644,Z1644⟩,Z2433,(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u54 Z3169 54),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u84 Z967 84),(R (R Z4096 u76 76) u106 106),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1652,Z5359,Z1652,Z1652⟩,Z2455⟩,⟨⟨(R u70 Z297 70),Z3286,(R u70 Z297 70),(R u70 Z297 70)⟩,⟨Z1171,Z4802,Z1171,Z1171⟩,⟨(R Z1946 u6 6),Z5520,(R Z1946 u6 6),(R Z1946 u6 6)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u10 Z473 10),Z3469,(R u10 Z473 10),(R u10 Z473 10)⟩,⟨Z1392,(R Z4971 u76 76),Z1392,Z1392⟩,⟨Z2068,Z5727,Z2068,Z2068⟩,Z2830⟩,⟨⟨Z755,Z3756,Z755,Z755⟩,⟨Z1555,Z5178,Z1555,Z1555⟩,⟨Z2267,Z5827,Z2267,Z2267⟩,Z3007⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3211,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u84 Z1015 84),Z4366,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1734 u33 33),Z5409,(R Z1734 u33 33),(R Z1734 u33 33)⟩,Z2478⟩,⟨⟨Z323,Z3304,Z323,Z323⟩,⟨(R u20 Z1201 20),Z4855,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2011,Z5582,Z2011,Z2011⟩,(R u54 (R u49 Z2688 49) 54)⟩,⟨⟨Z531,Z3559,Z531,Z531⟩,⟨(R u25 Z1452 25),(R (R Z5014 u76 76) u106 106),(R u25 Z1452 25),(R u25 Z1452 25)⟩,⟨(R u109 Z2121 109),Z5748,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2875⟩,⟨⟨Z775,Z3814,Z775,Z775⟩,⟨Z1575,Z5220,Z1575,Z1575⟩,⟨(R u109 Z2314 109),Z5855,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3037⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3250,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1051,Z4626,Z1051,Z1051⟩,⟨(R u35 Z1783 35),Z5462,(R u35 Z1783 35),(R u35 Z1783 35)⟩,(R u113 Z2506 113)⟩,⟨⟨Z347,Z3320,Z347,Z347⟩,⟨(R u25 (R (R Z1256 u9 9) u17 17) 25),Z4882,(R u25 (R (R Z1256 u9 9) u17 17) 25),(R u25 (R (R Z1256 u9 9) u17 17) 25)⟩,⟨Z2035,Z5626,Z2035,Z2035⟩,(R u54 Z2753 54)⟩,⟨⟨(R Z562 u76 76),Z3617,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1520,(R Z5044 u76 76),Z1520,Z1520⟩,⟨Z2219,Z5765,Z2219,Z2219⟩,(R u113 Z2927 113)⟩,⟨⟨Z794,Z3847,Z794,Z794⟩,⟨Z1594,Z5267,Z1594,Z1594⟩,⟨(R u45 Z2331 45),Z5877,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3068⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3269,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1129,(R Z4750 u76 76),Z1129,Z1129⟩,⟨Z1861,Z5495,Z1861,Z1861⟩,(R u54 (R u49 Z2528 49) 54)⟩,⟨⟨(R u70 Z383 70),Z3395,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R Z1340 u74 74),(R Z4926 u76 76),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2052,Z5698,Z2052,Z2052⟩,Z2810⟩,⟨⟨Z671,Z3672,Z671,Z671⟩,⟨Z1537,Z5100,Z1537,Z1537⟩,⟨Z2248,(R Z5796 u106 106),Z2248,Z2248⟩,Z2973⟩,⟨⟨Z817,Z3875,Z817,Z817⟩,⟨Z1622,Z5304,Z1622,Z1622⟩,(R u45 Z2398 45),Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3185,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z988,Z4270,Z988,Z988⟩,⟨Z1656,Z5365,Z1656,Z1656⟩,Z2459⟩,⟨⟨Z302,Z3291,Z302,Z302⟩,⟨Z1175,Z4811,Z1175,Z1175⟩,⟨(R u70 Z1965 70),Z5539,(R u70 Z1965 70),(R u70 Z1965 70)⟩,(R u20 Z2648 20)⟩,⟨⟨(R u10 Z477 10),Z3475,(R u10 Z477 10),(R u10 Z477 10)⟩,⟨(R u20 Z1411 20),(R Z4986 u76 76),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2072,(R Z5732 u106 106),Z2072,Z2072⟩,Z2835⟩,⟨⟨Z759,Z3762,Z759,Z759⟩,⟨Z1561,Z5197,Z1561,Z1561⟩,⟨Z2276,Z5833,Z2276,Z2276⟩,Z3020⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3229,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1019 84),Z4498,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1750,Z5434,Z1750,Z1750⟩,Z2482⟩,⟨⟨Z328,Z3308,Z328,Z328⟩,⟨(R u84 Z1215 84),(R Z4861 u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2023,Z5597,Z2023,Z2023⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z536 u9 9),Z3599,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1477,(R (R Z5022 u76 76) u106 106),Z1477,Z1477⟩,⟨Z2150,Z5752,Z2150,Z2150⟩,(R Z2887 u118 118)⟩,⟨⟨Z781,Z3820,Z781,Z781⟩,⟨Z1579,Z5243,Z1579,Z1579⟩,⟨(R u109 Z2318 109),Z5862,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3046⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3257,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1072,Z4640,Z1072,Z1072⟩,⟨(R u35 (R Z1789 u33 33) 35),Z5468,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,(R u113 Z2510 113)⟩,⟨⟨Z351,Z3325,Z351,Z351⟩,⟨(R u25 (R (R Z1261 u9 9) u17 17) 25),Z4890,(R u25 (R (R Z1261 u9 9) u17 17) 25),(R u25 (R (R Z1261 u9 9) u17 17) 25)⟩,⟨Z2039,Z5639,Z2039,Z2039⟩,(R u54 Z2757 54)⟩,⟨⟨(R u10 Z569 10),Z3633,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨Z1524,(R Z5048 u76 76),Z1524,Z1524⟩,⟨Z2231,(R Z5772 u106 106),Z2231,Z2231⟩,Z2949⟩,⟨⟨Z798,Z3852,Z798,Z798⟩,⟨Z1598,Z5280,Z1598,Z1598⟩,⟨(R u109 Z2358 109),Z5882,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3079⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3273,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1145,Z4771,Z1145,Z1145⟩,⟨(R Z1867 u99 99),Z5503,(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R u113 Z2556 113)⟩,⟨⟨Z389,Z3415,Z389,Z389⟩,⟨(R u25 Z1357 25),(R Z4940 u76 76),(R u25 Z1357 25),(R u25 Z1357 25)⟩,⟨Z2056,Z5709,Z2056,Z2056⟩,Z2815⟩,⟨⟨(R u70 Z711 70),Z3691,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1541,Z5113,Z1541,Z1541⟩,⟨Z2253,Z5807,Z2253,Z2253⟩,Z2987⟩,⟨⟨(R Z825 u76 76),Z3887,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1633,Z5315,Z1633,Z1633⟩,(R u109 Z2412 109),Z3102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3197,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1007 84),Z4328,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5369,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2467⟩,⟨⟨Z309,Z3296,Z309,Z309⟩,⟨Z1179,Z4824,Z1179,Z1179⟩,⟨(R u35 Z1983 35),Z5562,(R u35 Z1983 35),(R u35 Z1983 35)⟩,(R u84 Z2669 84)⟩,⟨⟨(R u10 (R Z481 u9 9) 10),Z3521,(R u10 (R Z481 u9 9) 10),(R u10 (R Z481 u9 9) 10)⟩,⟨(R u84 Z1429 84),(R Z4998 u76 76),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2076,Z5738,Z2076,Z2076⟩,Z2839⟩,⟨⟨Z764,Z3767,Z764,Z764⟩,⟨Z1565,Z5211,Z1565,Z1565⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5839 u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3024⟩⟩,⟨⟨⟨Z88,Z3238,Z88,Z88⟩,⟨Z1023,Z4536,Z1023,Z1023⟩,⟨Z1761,Z5443,Z1761,Z1761⟩,Z2486⟩,⟨⟨Z334,Z3312,Z334,Z334⟩,⟨(R u84 Z1225 84),Z4870,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2027,Z5605,Z2027,Z2027⟩,(R u54 Z2737 54)⟩,⟨⟨Z554,Z3604,Z554,Z554⟩,⟨Z1488,(R Z5030 u76 76),Z1488,Z1488⟩,⟨Z2157,Z5756,Z2157,Z2157⟩,Z2891⟩,⟨⟨Z785,Z3824,Z785,Z785⟩,⟨Z1585,Z5256,Z1585,Z1585⟩,⟨(R u109 Z2322 109),Z5866,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3050⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3261,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u54 Z1085 54),Z4694,(R u54 Z1085 54),(R u54 Z1085 54)⟩,⟨(R u35 Z1820 35),Z5483,(R u35 Z1820 35),(R u35 Z1820 35)⟩,(R u113 Z2514 113)⟩,⟨⟨(R Z374 u6 6),Z3382,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨(R u25 (R u10 Z1298 10) 25),Z4899,(R u25 (R u10 Z1298 10) 25),(R u25 (R u10 Z1298 10) 25)⟩,⟨Z2043,Z5648,Z2043,Z2043⟩,Z2787⟩,⟨⟨Z590,Z3641,Z590,Z590⟩,⟨Z1528,(R Z5052 u76 76),Z1528,Z1528⟩,⟨Z2238,Z5779,Z2238,Z2238⟩,Z2963⟩,⟨⟨Z802,Z3856,Z802,Z802⟩,⟨Z1602,Z5286,Z1602,Z1602⟩,⟨(R u109 Z2365 109),Z5888,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3084⟩⟩,⟨⟨⟨(R u70 Z286 70),Z3277,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1159,Z4776,Z1159,Z1159⟩,⟨(R u45 Z1873 45),Z5508,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2575⟩,⟨⟨(R u70 Z395 70),Z3422,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1377,(R Z4957 u76 76),Z1377,Z1377⟩,⟨Z2060,Z5715,Z2060,Z2060⟩,Z2819⟩,⟨⟨Z724,Z3713,Z724,Z724⟩,⟨Z1546,Z5144,Z1546,Z1546⟩,⟨Z2258,Z5813,Z2258,Z2258⟩,(R Z2995 u106 106)⟩,⟨⟨(R Z829 u76 76),Z3891,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1638,Z5322,Z1638,Z1638⟩,(R u109 Z2422 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3207,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1011 84),Z4340,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1724,Z5373,Z1724,Z1724⟩,Z2473⟩,⟨⟨Z316,Z3300,Z316,Z316⟩,⟨(R u20 Z1187 20),Z4841,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u35 Z1996 35),(R Z5571 u106 106),(R u35 Z1996 35),(R u35 Z1996 35)⟩,(R u84 Z2674 84)⟩,⟨⟨Z512,Z3540,Z512,Z512⟩,⟨(R Z1443 u76 76),(R Z5010 u76 76),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2080,Z5744,Z2080,Z2080⟩,Z2848⟩,⟨⟨Z771,Z3774,Z771,Z771⟩,⟨Z1571,Z5216,Z1571,Z1571⟩,⟨(R u45 Z2299 45),(R Z5848 u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3031⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3244,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1045 u17 17),Z4570,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R u35 Z1771 35),Z5456,(R u35 Z1771 35),(R u35 Z1771 35)⟩,(R u49 Z2495 49)⟩,⟨⟨Z341,Z3316,Z341,Z341⟩,⟨(R u25 Z1236 25),Z4878,(R u25 Z1236 25),(R u25 Z1236 25)⟩,⟨Z2031,(R Z5618 u106 106),Z2031,Z2031⟩,(R u54 Z2747 54)⟩,⟨⟨Z558,Z3610,Z558,Z558⟩,⟨(R Z1498 u89 89),(R (R Z5038 u76 76) u106 106),(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨Z2199,Z5760,Z2199,Z2199⟩,(R u49 (R u25 Z2902 25) 49)⟩,⟨⟨Z789,Z3830,Z789,Z789⟩,⟨Z1589,Z5263,Z1589,Z1589⟩,⟨(R u109 Z2326 109),Z5871,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3055⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3265,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u70 Z1110 70),(R (R Z4744 u76 76) u106 106),(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨Z1855,Z5487,Z1855,Z1855⟩,(R u113 Z2519 113)⟩,⟨⟨(R Z379 u6 6),Z3388,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R (R Z1335 u74 74) u89 89),(R Z4909 u76 76),(R (R Z1335 u74 74) u89 89),(R (R Z1335 u74 74) u89 89)⟩,⟨Z2048,Z5660,Z2048,Z2048⟩,Z2801⟩,⟨⟨(R u109 Z659 109),Z3647,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1533,Z5077,Z1533,Z1533⟩,⟨Z2242,Z5784,Z2242,Z2242⟩,Z2969⟩,⟨⟨Z807,Z3861,Z807,Z807⟩,⟨Z1606,Z5299,Z1606,Z1606⟩,(R u45 Z2385 45),Z3090⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3282,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨Z1167,Z4782,Z1167,Z1167⟩,⟨(R u109 Z1912 109),Z5516,(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u49 (R u35 Z2591 35) 49)⟩,⟨⟨(R u65 Z447 65),Z3428,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1387,(R Z4965 u76 76),Z1387,Z1387⟩,⟨Z2064,Z5722,Z2064,Z2064⟩,Z2823⟩,⟨⟨Z741,Z3726,Z741,Z741⟩,⟨Z1550,Z5149,Z1550,Z1550⟩,⟨Z2263,(R Z5819 u106 106),Z2263,Z2263⟩,Z2999⟩,⟨⟨(R u84 Z920 84),Z4034,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1646,Z5336,Z1646,Z1646⟩,Z2435,(R u109 Z3147 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529709 ok529709)
