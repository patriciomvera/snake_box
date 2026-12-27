import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s529628 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139104664576181) (lf 57349) (lf 57349)) (node (lf 8117414157133615939732) (lf 3260743) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16845889723) (lf 7896134291938117009438) (lf 16845889723) (lf 16845889723)) (node (lf 1728659) (lf 1310752) (lf 1728659) (lf 1728659))) (node (node (lf 1269899) (lf 16980598971) (lf 1269899) (lf 1269899)) (node (lf 12148121765) (lf 3211649) (lf 12148121765) (lf 12148121765)) (node (lf 69823216672815) (lf 6715425586424339398702) (lf 69823216672815) (lf 69823216672815)) (lf 8389369885)) (node (node (lf 44531361898509) (lf 70927023743041) (lf 44531361898509) (lf 44531361898509)) (node (lf 1433647) (lf 8264925050528321617936) (lf 1433647) (lf 1433647)) (node (lf 15369609349) (lf 7896125297933001785398) (lf 15369609349) (lf 15369609349)) (lf 1990887)) (node (node (lf 10671546515) (lf 3260687) (lf 10671546515) (lf 10671546515)) (node (lf 103915996881045) (lf 7084324429206577840156) (lf 103915996881045) (lf 103915996881045)) (node (lf 14966989007) (lf 8265069196502723313736) (lf 14966989007) (lf 14966989007)) (lf 1135039063399366860))) (node (node (node (lf 1089541) (lf 113039213253971786519593046) (lf 1089541) (lf 1089541)) (node (lf 105014166282395) (lf 3293529) (lf 105014166282395) (lf 105014166282395)) (node (lf 33538661785629) (lf 9372080983420424912926) (lf 33538661785629) (lf 33538661785629)) (lf 7986667543)) (node (node (lf 95117487743115) (lf 141304224768237) (lf 95117487743115) (lf 95117487743115)) (node (lf 860217) (lf 963870381587324982) (lf 860217) (lf 860217)) (node (lf 140200686117039) (lf 9298059828740921819182) (lf 140200686117039) (lf 140200686117039)) (lf 6375989279)) (node (node (lf 114910844559501) (lf 141304359002337) (lf 114910844559501) (lf 114910844559501)) (node (lf 7583834161) (lf 9150404794865009737744) (lf 7583834161) (lf 7583834161)) (node (lf 118211393151111) (lf 9298239977124063477814) (lf 118211393151111) (lf 118211393151111)) (lf 7986798631)) (node (node (lf 10805764245) (lf 3440925) (lf 10805764245) (lf 10805764245)) (node (lf 135802102669491) (lf 7896107269240841109532) (lf 135802102669491) (lf 135802102669491)) (node (lf 53331750412361) (lf 8855365009061525962828) (lf 53331750412361) (lf 53331750412361)) (lf 139654084739246))) (node (node (node (lf 4764917767) (lf 135805995245751) (lf 4764917767) (lf 4764917767)) (node (lf 53328528793617) (lf 3309933) (lf 53328528793617) (lf 53328528793617)) (node (lf 139100906021037) (lf 7896026213243641315372) (lf 139100906021037) (lf 139100906021037)) (lf 8120967255)) (node (node (lf 25840603766799) (lf 9445872513899808129212) (lf 25840603766799) (lf 25840603766799)) (node (lf 1908873) (lf 6346391609265000529936) (lf 1908873) (lf 1908873)) (node (lf 1581121) (lf 8264961099116549947444) (lf 1581121) (lf 1581121)) (lf 6510223393)) (node (node (lf 14161191059) (lf 141303419248833) (lf 14161191059) (lf 14161191059)) (node (lf 32439284424723) (lf 8265042144118633463824) (lf 32439284424723) (lf 32439284424723)) (node (lf 13893214411) (lf 7527172407557188288576) (lf 13893214411) (lf 13893214411)) (lf 16712016101)) (node (node (lf 10671595675) (lf 3457325) (lf 10671595675) (lf 10671595675)) (node (lf 9076653869361651925142) (lf 9297942726354516951070) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 101553901350691461298487368) (lf 9371909873022863589454) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 17248952553))) (node (node (node (lf 13490004103) (lf 113643749955258445950943288) (lf 13490004103) (lf 13490004103)) (node (lf 106113677910161) (lf 3228023) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738356244527) (lf 9298059827641410191404) (lf 35738356244527) (lf 35738356244527)) (lf 1810635)) (node (node (lf 96217938927759) (lf 141304358756543) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879686285) (lf 6641602564839673528336) (lf 11879686285) (lf 11879686285)) (node (lf 141300197728417) (lf 8855401024664405458996) (lf 141300197728417) (lf 141300197728417)) (lf 876645)) (node (node (lf 1220755) (lf 3318163) (lf 1220755) (lf 1220755)) (node (lf 64325255864371) (lf 9150548910053085855760) (lf 64325255864371) (lf 64325255864371)) (node (lf 130306155323533) (lf 9298122889031309770816) (lf 130306155323533) (lf 130306155323533)) (lf 62129722466349)) (node (node (lf 85837127663781805736230924) (lf 3326269) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1531963) (lf 7600923336363444011038) (lf 1531963) (lf 1531963)) (node (lf 123709085556937) (lf 9298276023513268551766) (lf 123709085556937) (lf 123709085556937)) (lf 16577880275)))) (node (node (node (node (lf 548869) (lf 139104933028021) (lf 548869) (lf 548869)) (node (lf 1302559) (lf 3359055) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 9298086841542593069086) (lf 1548349) (lf 1548349)) (node (lf 1728661) (lf 1622086) (lf 1728661) (lf 1728661))) (node (node (lf 24740152582149) (lf 1144052860663513274) (lf 24740152582149) (lf 24740152582149)) (node (lf 15369412773) (lf 810727102260609040) (lf 15369412773) (lf 15369412773)) (node (lf 96114251527134608856891438) (lf 8264961095818015064110) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 15101304989)) (node (node (lf 79724190736521) (lf 70926889525345) (lf 79724190736521) (lf 79724190736521)) (node (lf 1450159) (lf 6715425569931664982032) (lf 1450159) (lf 1450159)) (node (lf 56630687899719) (lf 7896134305132256542774) (lf 56630687899719) (lf 56630687899719)) (lf 15906709733)) (node (node (lf 12282224791) (lf 3195157) (lf 12282224791) (lf 12282224791)) (node (lf 9002839869819446395028) (lf 9297969746852769595420) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 113813078204559) (lf 8265105225299742343240) (lf 113813078204559) (lf 113813078204559)) (lf 1135037413527748780))) (node (node (node (lf 9592469058911473827845) (lf 113039213253971785714155574) (lf 9592469058911473827845) (lf 9592469058911473827845)) (node (lf 122606352326799) (lf 3408225) (lf 122606352326799) (lf 122606352326799)) (node (lf 95509714830349899919687724) (lf 7084333445201925619756) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 135804116164759)) (node (node (lf 95117487743109) (lf 141304224719085) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450151) (lf 1135012667535654947) (lf 1450151) (lf 1450151)) (node (lf 105015911243935) (lf 9298077843139431333934) (lf 105015911243935) (lf 105015911243935)) (lf 15101321375)) (node (node (lf 7674566190327676371080) (lf 141304358969537) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11879702673) (lf 7896044212248988041232) (lf 11879702673) (lf 11879702673)) (node (lf 1035941177416278150) (lf 8265006138411358617658) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 15638257863)) (node (node (lf 12416458903) (lf 3408159) (lf 12416458903) (lf 12416458903)) (node (lf 105015642841255) (lf 8855446047466539712540) (lf 105015642841255) (lf 105015642841255)) (node (lf 53331750412305) (lf 9150548943038434689100) (lf 53331750412305) (lf 53331750412305)) (lf 139653413453998))) (node (node (node (lf 10134610055) (lf 9372063017957968363734) (lf 10134610055) (lf 10134610055)) (node (lf 10625612834976808796176) (lf 3441009) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 139101174472885) (lf 7896044227642150830124) (lf 139101174472885) (lf 139101174472885)) (lf 189122443133000)) (node (node (lf 43433863667727) (lf 70927023792191) (lf 43433863667727) (lf 43433863667727)) (node (lf 12550774923) (lf 6862900443329807499280) (lf 12550774923) (lf 12550774923)) (node (lf 70922862567457) (lf 8264979113515059462196) (lf 70922862567457) (lf 70922862567457)) (lf 141302345490641)) (node (node (lf 12013756563) (lf 9482770506746634698944) (lf 12013756563) (lf 12013756563)) (node (lf 92487031319405306755432466) (lf 7896125277042280857616) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1679437) (lf 9298059838636526469184) (lf 1679437) (lf 1679437)) (lf 16712016073)) (node (node (lf 10671579283) (lf 3227955) (lf 10671579283) (lf 10671579283)) (node (lf 4362543157) (lf 8855247890182446678046) (lf 4362543157) (lf 4362543157)) (node (lf 101553901350691461298454544) (lf 9371954909019137376334) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16174948529))) (node (node (node (lf 1187977) (lf 141303956299961) (lf 1187977) (lf 1187977)) (node (lf 15100813469) (lf 3342711) (lf 15100813469) (lf 15100813469)) (node (lf 35738356211743) (lf 9150503889449974857772) (lf 35738356211743) (lf 35738356211743)) (lf 1827019)) (node (node (lf 113811198697611) (lf 17114783935) (lf 113811198697611) (lf 113811198697611)) (node (lf 15906218149) (lf 7379472327789397770256) (lf 15906218149) (lf 15906218149)) (node (lf 9445602264933595545760) (lf 9150593965840568942644) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 876647)) (node (node (lf 1482901) (lf 3424517) (lf 1482901) (lf 1482901)) (node (lf 64324987412501) (lf 9298167898639304491024) (lf 64324987412501) (lf 64324987412501)) (node (lf 130306960629901) (lf 9298167925027583557696) (lf 130306960629901) (lf 130306960629901)) (lf 110016382146554406048989228)) (node (node (lf 103914386186381) (lf 3277119) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819341499) (lf 9150449838557864919070) (lf 12819341499) (lf 12819341499)) (node (lf 132505178579089) (lf 9372026976508780085344) (lf 132505178579089) (lf 132505178579089)) (lf 9224480056519836713138)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139104664461493) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34636696870927) (lf 3211601) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723839311931) (lf 9371909846634584522782) (lf 68723839311931) (lf 68723839311931)) (node (lf 2007189) (lf 2015350) (lf 2007189) (lf 2007189))) (node (node (lf 42333143932933) (lf 70926889558077) (lf 42333143932933) (lf 42333143932933)) (node (lf 15503646887) (lf 819741998096760862) (lf 15503646887) (lf 15503646887)) (node (lf 96114251522628260181950494) (lf 8265006131814288850990) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 16980353229)) (node (node (lf 114908697059465) (lf 70926621089857) (lf 114908697059465) (lf 114908697059465)) (node (lf 1564847) (lf 9150395787665754980368) (lf 1564847) (lf 1564847)) (node (lf 98531217821732469624815622) (lf 8855401025763917086774) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1941733)) (node (node (lf 14429905047) (lf 3326229) (lf 14429905047) (lf 14429905047)) (node (lf 65425170161715) (lf 7600923335263932383260) (lf 65425170161715) (lf 65425170161715)) (node (lf 13893165199) (lf 8855446071655795523656) (lf 13893165199) (lf 13893165199)) (lf 17114734799))) (node (node (node (lf 10000375941) (lf 136905775538359) (lf 10000375941) (lf 10000375941)) (node (lf 7010483411371519295630) (lf 3195235) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 95509714830349899516968988) (lf 8855220876281263800364) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 135804116066455)) (node (node (lf 112711552966797) (lf 141304224653501) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450149) (lf 6420169578360718196752) (lf 1450149) (lf 1450149)) (node (lf 140200551833775) (lf 8855446057362144362542) (lf 140200551833775) (lf 140200551833775)) (lf 17114587343)) (node (node (lf 7674638256168252833928) (lf 141304224751841) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16174686381) (lf 7600923328666862616592) (lf 16174686381) (lf 16174686381)) (node (lf 5436416071) (lf 8265042167208377647162) (lf 5436416071) (lf 5436416071)) (lf 16577781959)) (node (node (lf 87970997764232) (lf 3211553) (lf 87970997764232) (lf 87970997764232)) (node (lf 135801968418983) (lf 6420241643651337650206) (lf 135801968418983) (lf 135801968418983)) (node (lf 44535388905489) (lf 9371954907919625748556) (lf 44535388905489) (lf 44535388905489)) (lf 13577380161132188991568))) (node (node (node (lf 13355901063) (lf 9372063017957162926262) (lf 13355901063) (lf 13355901063)) (node (lf 10625756967207516225552) (lf 3178869) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 7084401006900703232156) (lf 7896071249239915102252) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 189124053827656)) (node (node (lf 81605370723245044590043146) (lf 14093884496544902398014) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 11678351498) (lf 7600770206279531741200) (lf 11678351498) (lf 11678351498)) (node (lf 96718788228421268019740704) (lf 9298023803242437673012) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 141302345474209)) (node (node (lf 29139004465157) (lf 3187075) (lf 29139004465157) (lf 29139004465157)) (node (lf 102816619585683) (lf 9298077826646756917264) (lf 102816619585683) (lf 102816619585683)) (node (lf 130306155323595) (lf 9298077853035035983936) (lf 130306155323595) (lf 130306155323595)) (lf 62129722712141)) (node (node (lf 6862900449933387776138) (lf 3359031) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515703) (lf 7896026205547059920926) (lf 1515703) (lf 1515703)) (node (lf 132505178595533) (lf 9372062995410194464846) (lf 132505178595533) (lf 132505178595533)) (lf 7986913395))) (node (node (node (lf 1006739467) (lf 1121531563521933496) (lf 1006739467) (lf 1006739467)) (node (lf 15100813457) (lf 3219847) (lf 15100813457) (lf 15100813457)) (node (lf 69823350956063) (lf 9371909854331165917228) (lf 69823350956063) (lf 69823350956063)) (lf 2056403)) (node (node (lf 6420178585566483398790) (lf 70927023841401) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915728511117) (lf 8264916043329066860560) (lf 103915728511117) (lf 103915728511117)) (node (lf 581699) (lf 8264979114614571089974) (lf 581699) (lf 581699)) (lf 942187)) (node (node (lf 47830836371475) (lf 3195149) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702591025331) (lf 9298275985030361579536) (lf 134702591025331) (lf 134702591025331)) (node (lf 12322848423588720623686) (lf 9372026958916594040896) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 132507057823949)) (node (node (lf 103914654638221) (lf 3408193) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916399648923) (lf 7896107270340352737310) (lf 103916399648923) (lf 103916399648923)) (node (lf 8855446076609906966728) (lf 9298276037806919712880) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 112434676557187077582389300)))) (node (node (node (node (lf 1138823) (lf 69827109511255) (lf 1138823) (lf 1138823)) (node (lf 86441664369572614550798358) (lf 3178841) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738221977629) (lf 9371954882630858309662) (lf 35738221977629) (lf 35738221977629)) (lf 7986733143)) (node (node (lf 81000834017446539126980612) (lf 114852675792889672658419772) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 466983) (lf 783720897659125804) (lf 466983) (lf 466983)) (node (lf 106115691372719) (lf 9371810776238875213870) (lf 106115691372719) (lf 106115691372719)) (lf 6510338127)) (node (node (lf 88520417976457) (lf 116061638510497148659695680) (lf 88520417976457) (lf 88520417976457)) (node (lf 12819226767) (lf 7527091316375616405520) (lf 12819226767) (lf 12819226767)) (node (lf 113812943986823) (lf 8855446061760190873654) (lf 113812943986823) (lf 113812943986823)) (lf 1876133)) (node (node (lf 118208171532423) (lf 3277079) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424633159703) (lf 9150449837458353291292) (lf 65424633159703) (lf 65424633159703)) (node (lf 44535523156041) (lf 9298276015816687157320) (lf 44535523156041) (lf 44535523156041)) (lf 17114652847))) (node (node (node (lf 1351813) (lf 136905775440087) (lf 1351813) (lf 1351813)) (node (lf 8191210140627843072142) (lf 3178861) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139101174472891) (lf 7527082324569524437036) (lf 139101174472891) (lf 139101174472891)) (lf 1108003719927611542)) (node (node (lf 7527046286980976582794) (lf 139104127525053) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1450121) (lf 7379400270195359711248) (lf 1450121) (lf 1450121)) (node (lf 9371810785588751548574) (lf 7084369478396991160372) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 1843297)) (node (node (lf 3422740499) (lf 141304224555201) (lf 3422740499) (lf 3422740499)) (node (lf 8855301943827497320592) (lf 9298023783451228373008) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15638077641) (lf 8855446063959214129210) (lf 15638077641) (lf 15638077641)) (lf 16175145191)) (node (node (lf 101165808386184) (lf 3326241) (lf 101165808386184) (lf 101165808386184)) (node (lf 135802505322647) (lf 9297933719155262193694) (lf 135802505322647) (lf 135802505322647)) (node (lf 62128917192777) (lf 9372081008709192351820) (lf 62128917192777) (lf 62128917192777)) (lf 16175177961))) (node (node (node (lf 1140924421) (lf 8121147509) (lf 1140924421) (lf 1140924421)) (node (lf 123705863954589) (lf 3309941) (lf 123705863954589) (lf 123705863954589)) (node (lf 9298010295745849426076) (lf 9298023798844391161900) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1007691)) (node (node (lf 113809185431691) (lf 17249067255) (lf 113809185431691) (lf 113809185431691)) (node (lf 59927477723149) (lf 9150296708473952649232) (lf 59927477723149) (lf 59927477723149)) (node (lf 106115691323553) (lf 7600977391653600460852) (lf 106115691323553) (lf 106115691323553)) (lf 1153045214564941984)) (node (node (lf 1243022085866012676) (lf 3252619) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1089973376486105234) (lf 9150512881256066826256) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 14832771277) (lf 9150512907644345892928) (lf 14832771277) (lf 14832771277)) (lf 68727060930661)) (node (node (lf 33537319477261) (lf 3195197) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622837) (lf 9297978755151535980574) (lf 16711622837) (lf 16711622837)) (node (lf 114912858284177) (lf 9298167937122211463254) (lf 114912858284177) (lf 114912858284177)) (lf 16846332147))) (node (node (node (lf 13624254603) (lf 8523849851) (lf 13624254603) (lf 13624254603)) (node (lf 417827) (lf 3359103) (lf 417827) (lf 417827)) (node (lf 34638576082975) (lf 9150666019036560490540) (lf 34638576082975) (lf 34638576082975)) (lf 2056347)) (node (node (lf 7600842271574581174406) (lf 70927023808625) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 130304812884133) (lf 9371720687753653223440) (lf 130304812884133) (lf 130304812884133)) (node (lf 1876169) (lf 9371810780636921724982) (lf 1876169) (lf 1876169)) (lf 942115)) (node (node (lf 10256777044239291965458) (lf 3326221) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 99517816152213) (lf 8264852999531353325596) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912858300559) (lf 7600977402648716738632) (lf 114912858300559) (lf 114912858300559)) (lf 132507057627309)) (node (node (lf 121506572181645) (lf 3547567) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819325107) (lf 8265060166213724373022) (lf 12819325107) (lf 12819325107)) (node (lf 8855446076609906933904) (lf 1146892) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 13724936103172250566708))))) (node (node (node (node (node (lf 90117) (lf 16443662517) (lf 90117) (lf 90117)) (node (lf 8117414157133615939724) (lf 3293511) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12550824091) (lf 8265069173412979130398) (lf 12550824091) (lf 12550824091)) (node (lf 16309215443) (lf 1458226) (lf 16309215443) (lf 16309215443))) (node (node (lf 1663115) (lf 17114816755) (lf 1663115) (lf 1663115)) (node (lf 11611185285) (lf 3244417) (lf 11611185285) (lf 11611185285)) (node (lf 69823216672799) (lf 7527091332868290822190) (lf 69823216672799) (lf 69823216672799)) (lf 1843421)) (node (node (lf 44532435656719) (lf 70927023611969) (lf 44532435656719) (lf 44532435656719)) (node (lf 11142112670088899641358) (lf 8855220860888101011472) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 125358017413252) (lf 8265060179407863906358) (lf 125358017413252) (lf 125358017413252)) (lf 16242229476)) (node (node (lf 12282159251) (lf 3326223) (lf 12282159251) (lf 12282159251)) (node (lf 6936804533563976614036) (lf 7527046286976412385308) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609573945487) (lf 9150512912042392404040) (lf 122609573945487) (lf 122609573945487)) (lf 1135039063399366828))) (node (node (node (lf 872488965) (lf 113039213253971786519593014) (lf 872488965) (lf 872488965)) (node (lf 88521357582479) (lf 3342681) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570810909) (lf 6641611587432091074604) (lf 68723570810909) (lf 68723570810909)) (lf 65426780905495)) (node (node (lf 112709673787531) (lf 141304224768189) (lf 112709673787531) (lf 112709673787531)) (node (lf 860169) (lf 1008906378532012067) (lf 860169) (lf 860169)) (node (lf 140200686117023) (lf 9371846805035894243374) (lf 140200686117023) (lf 140200686117023)) (lf 15101321431)) (node (node (lf 114909770817673) (lf 141304359002305) (lf 114909770817673) (lf 114909770817673)) (node (lf 7583703057) (lf 9297978747454954586128) (lf 7583703057) (lf 7583703057)) (node (lf 127008023044231) (lf 9298276005921082507318) (lf 127008023044231) (lf 127008023044231)) (lf 13208400238713586106406)) (node (node (lf 10134659209) (lf 3473693) (lf 10134659209) (lf 10134659209)) (node (lf 105015777091735) (lf 7896134290838605381660) (lf 105015777091735) (lf 105015777091735)) (node (lf 62127843434569) (lf 9150512914241415659596) (lf 62127843434569) (lf 62127843434569)) (lf 131956832059566))) (node (node (node (lf 9597689991) (lf 140204310323415) (lf 9597689991) (lf 9597689991)) (node (lf 53330676293663) (lf 3342701) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100906021021) (lf 8264961094718503436332) (lf 139100906021021) (lf 139100906021021)) (lf 8120885321)) (node (node (lf 43432789811215) (lf 9335178535360133824700) (lf 43432789811215) (lf 43432789811215)) (node (lf 8560118009300832780424) (lf 6420178585559972954128) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 35738356260897) (lf 9297978767246163886132) (lf 35738356260897) (lf 35738356260897)) (lf 8657838113)) (node (node (lf 10403111059) (lf 9482770506747171700960) (lf 10403111059) (lf 10403111059)) (node (lf 92484965266054652776169490) (lf 9150485859658302554128) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 13758980235) (lf 7600959383852160712768) (lf 13758980235) (lf 13758980235)) (lf 15638241481)) (node (node (lf 10537361555) (lf 3506479) (lf 10537361555) (lf 10537361555)) (node (lf 9076626847213796245654) (lf 7084360459103108497438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 101553310987325458780586000) (lf 8855446074954330406990) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16175145169))) (node (node (node (lf 9731907717) (lf 141303956300021) (lf 9731907717) (lf 9731907717)) (node (lf 123705863954577) (lf 3252619) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738356244511) (lf 7600977387255553949740) (lf 35738356244511) (lf 35738356244511)) (lf 2056413)) (node (node (lf 113810124972175) (lf 17114816759) (lf 113810124972175) (lf 113810124972175)) (node (lf 15906250925) (lf 6715389541134645952528) (lf 15906250925) (lf 15906250925)) (node (lf 141300197630113) (lf 9150548929844295155764) (lf 141300197630113) (lf 141300197630113)) (lf 942181)) (node (node (lf 10537312403) (lf 3350935) (lf 10537312403) (lf 10537312403)) (node (lf 33538661834773) (lf 9371909838938003128336) (lf 33538661834773) (lf 33538661834773)) (node (lf 15906611405) (lf 9371909865326282195008) (lf 15906611405) (lf 15906611405)) (lf 68726792233005)) (node (node (lf 103914654638235) (lf 3162431) (lf 103914654638235) (lf 103914654638235)) (node (lf 34638710399027) (lf 7896071241543333707806) (lf 34638710399027) (lf 34638710399027)) (node (lf 132505178579145) (lf 9372062999808240975958) (lf 132505178579145) (lf 132505178579145)) (lf 16577880243)))) (node (node (node (node (lf 90119) (lf 16712114405) (lf 90119) (lf 90119)) (node (lf 18144022421519) (lf 3490127) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738222026805) (lf 8265105202209998159902) (lf 35738222026805) (lf 35738222026805)) (node (lf 2007261) (lf 1704016) (lf 2007261) (lf 2007261))) (node (node (lf 42332338626565) (lf 2072701) (lf 42332338626565) (lf 42332338626565)) (node (lf 1026919682631049348) (lf 819734301515366416) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 96114251527134608856891422) (lf 8855256906177794457646) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 1810637)) (node (node (lf 88520417992845) (lf 70926889525313) (lf 88520417992845) (lf 88520417992845)) (node (lf 12819226791) (lf 7527082309176361648144) (lf 12819226791) (lf 12819226791)) (node (lf 98531217821735768226848834) (lf 8265069186607118663734) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16443580645)) (node (node (lf 14429708439) (lf 3227925) (lf 14429708439) (lf 14429708439)) (node (lf 9002857885867424645268) (lf 7896026204447548293148) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 13893197967) (lf 9150548940839411433544) (lf 13893197967) (lf 13893197967)) (lf 17114734823))) (node (node (node (lf 9463472261) (lf 113039213249465437307715638) (lf 9463472261) (lf 9463472261)) (node (lf 105014032031895) (lf 3473761) (lf 105014032031895) (lf 105014032031895)) (node (lf 95509714830349899919687708) (lf 7527055302971760164908) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 135804653068487)) (node (node (lf 95118293082253) (lf 141304224719069) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515687) (lf 1008923970718318659) (lf 1515687) (lf 1515687)) (node (lf 140200551866543) (lf 8265069182209072152622) (lf 140200551866543) (lf 140200551866543)) (lf 14967038159)) (node (node (lf 7674638247921714299016) (lf 141304358904033) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 16174686383) (lf 8264979093723850162192) (lf 16174686383) (lf 16174686383)) (node (lf 1035945575462789254) (lf 9298023806540972556346) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 2023655)) (node (node (lf 10805747849) (lf 3490079) (lf 10805747849) (lf 10805747849)) (node (lf 105015642841239) (lf 9150593952646429409308) (lf 105015642841239) (lf 105015642841239)) (node (lf 62127843434513) (lf 9298122895628379537484) (lf 62127843434513) (lf 62127843434513)) (lf 1974385))) (node (node (node (lf 11208351879) (lf 9372063017957968363702) (lf 11208351879) (lf 11208351879)) (node (lf 10625756950164884652048) (lf 3457393) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 139101174472877) (lf 7379562415175108132908) (lf 139101174472877) (lf 139101174472877)) (lf 189124053827670)) (node (node (lf 81604190059559036492267526) (lf 14093889002893577470014) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12550791307) (lf 7084261372214724771856) (lf 12550791307) (lf 12550791307)) (node (lf 96718788228421268288241712) (lf 8855274923874838855732) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 123710025113761)) (node (node (lf 14161436819) (lf 9482770504547611443392) (lf 14161436819) (lf 14161436819)) (node (lf 92487031319406406267060242) (lf 8265060158517142978576) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 59928820162573) (lf 8265060184905422045248) (lf 59928820162573) (lf 59928820162573)) (lf 9150666052579048063176)) (node (node (lf 10671579275) (lf 3277107) (lf 10671579275) (lf 10671579275)) (node (lf 8120705081) (lf 9297969747952281223198) (lf 8120705081) (lf 8120705081)) (node (lf 101553901350691461164236816) (lf 9150666037728258162766) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 141303419347153))) (node (node (node (lf 13490069641) (lf 1153058410315284712) (lf 13490069641) (lf 13490069641)) (node (lf 123705863938193) (lf 3424633) (lf 123705863938193) (lf 123705863938193)) (node (lf 69823350956087) (lf 9298077842039919706156) (lf 69823350956087) (lf 69823350956087)) (lf 2056415)) (node (node (lf 96217938911367) (lf 17114587327) (lf 96217938911367) (lf 96217938911367)) (node (lf 12684992653) (lf 7527046280379342618640) (lf 12684992653) (lf 12684992653)) (node (lf 9445602264933595480224) (lf 9298167918430513791028) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 942183)) (node (node (lf 12147990677) (lf 3449251) (lf 12147990677) (lf 12147990677)) (node (lf 64325524299797) (lf 9371954874934276915216) (lf 64325524299797) (lf 64325524299797)) (node (lf 8707854109071898132620) (lf 9371954901322555981888) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 110016824868412175078228012)) (node (node (lf 88521223348365) (lf 3326271) (lf 88521223348365) (lf 88521223348365)) (node (lf 105016045559963) (lf 9298023791147809767454) (lf 105016045559963) (lf 105016045559963)) (node (lf 132506252353737) (lf 9298276029010826690656) (lf 132506252353737) (lf 132506252353737)) (lf 2007157)))) (node (node (node (node (lf 1106053) (lf 16980549813) (lf 1106053) (lf 1106053)) (node (lf 34636696838159) (lf 3244369) (lf 34636696838159) (lf 34636696838159)) (node (lf 33539064504349) (lf 8855446048566051340318) (lf 33539064504349) (lf 33539064504349)) (node (lf 134155184259220) (lf 2097280) (lf 134155184259220) (lf 134155184259220))) (node (node (lf 42334217805837) (lf 70926889492541) (lf 42334217805837) (lf 42334217805837)) (node (lf 15503515783) (lf 1144001175226703902) (lf 15503515783) (lf 15503515783)) (node (lf 106115691405495) (lf 8855301942174068244526) (lf 106115691405495) (lf 106115691405495)) (lf 14832738461)) (node (node (lf 97317584773263) (lf 70926620958785) (lf 97317584773263) (lf 97317584773263)) (node (lf 1433743) (lf 9297969740255699828752) (lf 1433743) (lf 1433743)) (node (lf 98531217821735768159698950) (lf 9150548930943806783542) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15906676901)) (node (node (lf 100615985488019) (lf 3162391) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424633258023) (lf 7896071240443822080028) (lf 65424633258023) (lf 65424633258023)) (node (lf 14966972559) (lf 9150593976835685220424) (lf 14966972559) (lf 14966972559)) (lf 17114734767))) (node (node (node (lf 1155205) (lf 140204444672231) (lf 1155205) (lf 1155205)) (node (lf 8191075032088930599054) (lf 3228003) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557187765) (lf 9297942734051098345516) (lf 106115557187765) (lf 106115557187765)) (lf 1108007568553951430)) (node (node (lf 6346382602072256233604) (lf 141304224522429) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351817) (lf 6641530507245635469328) (lf 1351817) (lf 1351817)) (node (lf 140200551833759) (lf 9150593962542034059310) (lf 140200551833759) (lf 140200551833759)) (lf 14966972575)) (node (node (lf 1204243) (lf 141304224751809) (lf 1204243) (lf 1204243)) (node (lf 12953460881) (lf 8265006115321614434320) (lf 12953460881) (lf 12953460881)) (node (lf 14027399367) (lf 9298059835337991585850) (lf 14027399367) (lf 14027399367)) (lf 15503777959)) (node (node (lf 101165808402580) (lf 3244321) (lf 101165808402580) (lf 101165808402580)) (node (lf 135801968418967) (lf 6715389548831227346974) (lf 135801968418967) (lf 135801968418967)) (node (lf 62128917192781) (lf 9372026965513663807564) (lf 62128917192781) (lf 62128917192781)) (lf 13577380161132188991536))) (node (node (node (lf 13356032135) (lf 9372058511608756486326) (lf 13356032135) (lf 13356032135)) (node (lf 10625756967207516209168) (lf 3195253) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 9298023808194401697964) (lf 8265006130714777223212) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1007709)) (node (node (lf 81605370723245044590043142) (lf 141304358985975) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12483657866) (lf 7895918111459421437968) (lf 12483657866) (lf 12483657866)) (node (lf 106115691421857) (lf 9371810779537410097204) (lf 106115691421857) (lf 106115691421857)) (lf 141302345375905)) (node (node (lf 10182836931262867980292) (lf 3195139) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 837769598330101906) (lf 9371864802941729341456) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 114912724082829) (lf 7896134310629814681664) (lf 114912724082829) (lf 114912724082829)) (lf 62129722712109)) (node (node (lf 1286173) (lf 3359035) (lf 1286173) (lf 1286173)) (node (lf 16711622839) (lf 8264961087021922041886) (lf 16711622839) (lf 16711622839)) (node (lf 114912858316945) (lf 9372081009808703979598) (lf 114912858316945) (lf 114912858316945)) (lf 7852679219))) (node (node (node (lf 9597722763) (lf 1153058410315186360) (lf 9597722763) (lf 9597722763)) (node (lf 15101075617) (lf 3391869) (lf 15101075617) (lf 15101075617)) (node (lf 34638576148527) (lf 8855446056262632734764) (lf 34638576148527) (lf 34638576148527)) (lf 1728667)) (node (node (lf 7600770206283894702214) (lf 70927023841393) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 130304812916909) (lf 8855211853688846254096) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679561) (lf 7896071254737473241142) (lf 1679561) (lf 1679561)) (lf 876611)) (node (node (lf 47832447049751) (lf 3244301) (lf 47832447049751) (lf 47832447049751)) (node (lf 103915996995749) (lf 9372062961325334003728) (lf 103915996995749) (lf 103915996995749)) (node (lf 12322848423588720623630) (lf 9298276011418640646208) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 132507057823917)) (node (node (lf 121506840682637) (lf 3440961) (lf 121506840682637) (lf 121506840682637)) (node (lf 138001394393267) (lf 8265042151815214858270) (lf 138001394393267) (lf 138001394393267)) (node (lf 8265082710607389065360) (lf 9372063014101892137072) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 13724936103172250681396)))) (node (node (node (node (lf 1204359) (lf 69827109511223) (lf 1204359) (lf 1204359)) (node (lf 86441664369572614550798350) (lf 3211609) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 68723839311925) (lf 9298239963929923944478) (lf 68723839311925) (lf 68723839311925)) (lf 6376054807)) (node (node (lf 81000834017453136398098442) (lf 114852675792889672658288700) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 860199) (lf 864785690750451747) (lf 860199) (lf 860199)) (node (lf 106115691372703) (lf 7600959373956556062766) (lf 106115691372703) (lf 106115691372703)) (lf 8523620447)) (node (node (lf 114908697043081) (lf 116061638510497148659564608) (lf 114908697043081) (lf 114908697043081)) (node (lf 4362477615) (lf 7600878292670588829712) (lf 4362477615) (lf 4362477615)) (node (lf 127008023060679) (lf 9150593966940080570422) (lf 127008023060679) (lf 127008023060679)) (lf 1892455)) (node (node (lf 118209782210711) (lf 3293463) (lf 118209782210711) (lf 118209782210711)) (node (lf 93696104730989123407757334) (lf 9298023790048298139676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53331750412365) (lf 9372062992111659581512) (lf 53331750412365) (lf 53331750412365)) (lf 15503843503))) (node (node (node (lf 1105927) (lf 136905775308983) (lf 1105927) (lf 1105927)) (node (lf 8191210140077751713934) (lf 3195245) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103916399665325) (lf 9297969755648862617644) (lf 103916399665325) (lf 103916399665325)) (lf 1108007568553853078)) (node (node (lf 7527046286980775231620) (lf 9445872513900345131228) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1908913) (lf 7526974222785304559632) (lf 1908913) (lf 1908913)) (node (lf 9371810785588751483038) (lf 7527091336166825705524) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 6510338129)) (node (node (lf 10134659219) (lf 141303956250849) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 9371810759746200797200) (lf 1466419) (lf 1466419)) (node (lf 14027399305) (lf 9150593969139103825978) (lf 14027399305) (lf 14027399305)) (lf 16712016103)) (node (node (lf 2080612379) (lf 3408169) (lf 2080612379) (lf 2080612379)) (node (lf 135801968320663) (lf 7084333437505344225310) (lf 135801968320663) (lf 135801968320663)) (node (lf 53331750363153) (lf 8265105228598277226574) (lf 53331750363153) (lf 53331750363153)) (lf 17248952557))) (node (node (node (lf 4899020805) (lf 8658034807) (lf 4899020805) (lf 4899020805)) (node (lf 10805829777) (lf 3342709) (lf 10805829777) (lf 10805829777)) (node (lf 9298023808193998979228) (lf 9371810775139363586092) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1007643)) (node (node (lf 87420906365063) (lf 141304358953151) (lf 87420906365063) (lf 87420906365063)) (node (lf 11068316686594672459788) (lf 9297870661063897497616) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 141300197744801) (lf 7896134304032744914996) (lf 141300197744801) (lf 141300197744801)) (lf 1153045214564843680)) (node (node (lf 10182836931262867980292) (lf 3260675) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1089973376620322962) (lf 9298086833846011674640) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 15906513101) (lf 9298086860234290741312) (lf 15906513101) (lf 15906513101)) (lf 62129722662989)) (node (node (lf 33537050976269) (lf 3244349) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581241) (lf 9371765731446508404766) (lf 1581241) (lf 1581241)) (node (lf 132506252353743) (lf 9371954913417183887446) (lf 132506252353743) (lf 132506252353743)) (lf 16443662547))) (node (node (node (lf 10403045515) (lf 8523833403) (lf 10403045515) (lf 10403045515)) (node (lf 3557138469) (lf 3383707) (lf 3557138469) (lf 3557138469)) (node (lf 69823216705583) (lf 9298239971626505338924) (lf 69823216705583) (lf 69823216705583)) (lf 9224371956932425629850)) (node (node (lf 7600842271574514024582) (lf 70927023808609) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 130303739076749) (lf 6715398548333900709904) (lf 130303739076749) (lf 130303739076749)) (node (lf 1646725) (lf 7600959378354602573878) (lf 1646725) (lf 1646725)) (lf 106994141370981130044981282)) (node (node (lf 10256777044238822162438) (lf 3162383) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 134702322573477) (lf 9297870667660967264284) (lf 134702322573477) (lf 134702322573477)) (node (lf 122609573945543) (lf 7896125307828606435400) (lf 122609573945543) (lf 122609573945543)) (lf 139104127590605)) (node (node (lf 121508719730829) (lf 3162439) (lf 121508719730829) (lf 121508719730829)) (node (lf 105015911276699) (lf 9150503881753393463326) (lf 105015911276699) (lf 105015911276699)) (node (lf 8855446076609772716176) (lf 1163278) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 139104933028083))))) (node (node (node (node (node (lf 155653) (lf 139104933028069) (lf 155653) (lf 155653)) (node (lf 8117414155484147122316) (lf 3342663) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16845856947) (lf 8855364983772758523934) (lf 16845856947) (lf 16845856947)) (node (lf 14430134419) (lf 1540156) (lf 14430134419) (lf 14430134419))) (node (node (lf 1155085) (lf 17114816699) (lf 1155085) (lf 1155085)) (node (lf 15369347237) (lf 774698303698001936) (lf 15369347237) (lf 15369347237)) (node (lf 69823216607263) (lf 7600878309163263246382) (lf 69823216607263) (lf 69823216607263)) (lf 15101305037)) (node (node (lf 44532435656717) (lf 70926889590897) (lf 44532435656717) (lf 44532435656717)) (node (lf 12819243183) (lf 9297942718657935556624) (lf 12819243183) (lf 12819243183)) (node (lf 1630279) (lf 9150503894947532996662) (lf 1630279) (lf 1630279)) (lf 1876069)) (node (node (lf 14429642899) (lf 3457297) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424759972) (lf 7084333436405832597532) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027448463) (lf 9298086864632337252424) (lf 14027448463) (lf 14027448463)) (lf 1080994217999302828))) (node (node (node (lf 1409359877) (lf 113039213253971786519461942) (lf 1409359877) (lf 1409359877)) (node (lf 105014166282391) (lf 3318163) (lf 105014166282391) (lf 105014166282391)) (node (lf 68723570745373) (lf 6715398563727063498796) (lf 68723570745373) (lf 68723570745373)) (lf 135804116164807)) (node (node (lf 95118293049483) (lf 139105067245805) (lf 95118293049483) (lf 95118293049483)) (node (lf 89464347826477860477239304) (lf 1008906378532118582) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 105015911309471) (lf 8855355985369596788782) (lf 105015911309471) (lf 105015911309471)) (lf 15101321423)) (node (node (lf 114910844690577) (lf 141304358969585) (lf 114910844690577) (lf 114910844690577)) (node (lf 11879702701) (lf 7527109330774125920272) (lf 11879702701) (lf 11879702701)) (node (lf 1035945575865450695) (lf 9372062982216054931510) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1908967)) (node (node (lf 12416376981) (lf 3490077) (lf 12416376981) (lf 12416376981)) (node (lf 135802505339063) (lf 8855401011470265925660) (lf 135802505339063) (lf 135802505339063)) (node (lf 44535523123217) (lf 8265105227498765598796) (lf 44535523123217) (lf 44535523123217)) (lf 139654084542638))) (node (node (node (lf 10134560903) (lf 140204310192311) (lf 10134560903) (lf 10134560903)) (node (lf 53328528777233) (lf 3285391) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115557138605) (lf 8855256905078282829868) (lf 106115557138605) (lf 106115557138605)) (lf 8120967241)) (node (node (lf 43433863553039) (lf 9445872510601273245884) (lf 43433863553039) (lf 43433863553039)) (node (lf 12550791341) (lf 6641539514444890226704) (lf 12550791341) (lf 12550791341)) (node (lf 70922862583869) (lf 7084387492795500675124) (lf 70922862583869) (lf 70922862583869)) (lf 70925010214945)) (node (node (lf 12013723795) (lf 9482770506747171700928) (lf 12013723795) (lf 12013723795)) (node (lf 92487031319406406334308386) (lf 9298059812248247402512) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 13893197963) (lf 7896107289032050409536) (lf 13893197963) (lf 13893197963)) (lf 16712081641)) (node (node (lf 10537361547) (lf 3162419) (lf 10537361547) (lf 10537361547)) (node (lf 9076653869361651826838) (lf 7527082316872943042590) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 101553901283135817486237712) (lf 9150593980134220103758) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 17248952529))) (node (node (node (lf 1122437) (lf 136905775554793) (lf 1122437) (lf 1122437)) (node (lf 10805813393) (lf 3277175) (lf 10805813393) (lf 10805813393)) (node (lf 69823350956091) (lf 8265060173910305767468) (lf 69823350956091) (lf 69823350956091)) (lf 1810587)) (node (node (lf 96217938911371) (lf 17114816703) (lf 96217938911371) (lf 96217938911371)) (node (lf 12684992677) (lf 6862963493724590800912) (lf 12684992677) (lf 12684992677)) (node (lf 7121298999747529801888) (lf 9298122882434240004148) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 827459)) (node (node (lf 10537312389) (lf 3375365) (lf 10537312389) (lf 10537312389)) (node (lf 64325524299827) (lf 8855446040869469945872) (lf 64325524299827) (lf 64325524299827)) (node (lf 14832738445) (lf 8855446067257749012544) (lf 14832738445) (lf 14832738445)) (lf 110016824881924623630630988)) (node (node (lf 86322065875085) (lf 3211583) (lf 86322065875085) (lf 86322065875085)) (node (lf 11585104751533025091610) (lf 8265006123018195828766) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 114912724066449) (lf 9150666047623862812768) (lf 114912724066449) (lf 114912724066449)) (lf 16846315699)))) (node (node (node (node (lf 155655) (lf 16712114357) (lf 155655) (lf 155655)) (node (lf 34636831121431) (lf 3539279) (lf 34636831121431) (lf 34636831121431)) (node (lf 35738222026797) (lf 9150548917749667250206) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810581) (lf 1933420) (lf 1810581) (lf 1810581))) (node (node (lf 42333143965709) (lf 70926889607277) (lf 42333143965709) (lf 42333143965709)) (node (lf 12282355879) (lf 918813493921603600) (lf 12282355879) (lf 12282355879)) (node (lf 96114251527134608856825886) (lf 7527136368864564609070) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 2072797)) (node (node (lf 114908697059469) (lf 70926889394241) (lf 114908697059469) (lf 114908697059469)) (node (lf 1433767) (lf 7896017190651223769104) (lf 1433767) (lf 1433767)) (node (lf 98530627489893313900199942) (lf 9150512902146787754038) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1908965)) (node (node (lf 12282159239) (lf 3277077) (lf 12282159239) (lf 12282159239)) (node (lf 1499191) (lf 8264961085922410414108) (lf 1499191) (lf 1499191)) (node (lf 14966972615) (lf 9298122893429356281928) (lf 14966972615) (lf 14966972615)) (lf 16175128783))) (node (node (node (lf 10000343173) (lf 140204444672243) (lf 10000343173) (lf 10000343173)) (node (lf 105014031999119) (lf 3490145) (lf 105014031999119) (lf 105014031999119)) (node (lf 95509714830349899919622172) (lf 7600842279266732589100) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 122609976533143)) (node (node (lf 112710479126669) (lf 141304224719037) (lf 112710479126669) (lf 112710479126669)) (node (lf 1368201) (lf 1117015860944044099) (lf 1368201) (lf 1368201)) (node (lf 140200551866527) (lf 9371873826633658515502) (lf 140200551866527) (lf 140200551866527)) (lf 17114587351)) (node (node (lf 7674638256168252850316) (lf 141304358904001) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12953460909) (lf 7379562399781945344016) (lf 12953460909) (lf 12953460909)) (node (lf 1035945575865442438) (lf 7600959380553625829434) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1892551)) (node (node (lf 12416458901) (lf 3522847) (lf 12416458901) (lf 12416458901)) (node (lf 135802505322675) (lf 9371954881531346681884) (lf 135802505322675) (lf 135802505322675)) (node (lf 53331750395977) (lf 8855446073854818779212) (lf 53331750395977) (lf 53331750395977)) (lf 70926084186193))) (node (node (node (lf 13355835527) (lf 9372063017957968232630) (lf 13355835527) (lf 13355835527)) (node (lf 10625756967207516225564) (lf 3482023) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139101174472861) (lf 7527136367765052981292) (lf 139101174472861) (lf 139101174472861)) (lf 189124053745736)) (node (node (lf 81605370651179753903570950) (lf 14093889002893577273406) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 102266259734666) (lf 7379409277394614468624) (lf 102266259734666) (lf 102266259734666)) (node (lf 96718788228421268288241696) (lf 9297996781644673400884) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 141302345490593)) (node (node (lf 7748434236364146507923) (lf 9482761497348356702400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816619602099) (lf 8855355968876922372112) (lf 102816619602099) (lf 102816619602099)) (node (lf 12249052440094493458444) (lf 8855355995265201438784) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 1941613)) (node (node (lf 12550660251) (lf 3309875) (lf 12550660251) (lf 12550660251)) (node (lf 12416639157) (lf 7527091324072197799966) (lf 12416639157) (lf 12416639157)) (node (lf 114912858317001) (lf 9298239990318203011150) (lf 114912858317001) (lf 114912858317001)) (lf 9445818463007429755056))) (node (node (node (lf 1646729) (lf 9445854497302812360888) (lf 1646729) (lf 1646729)) (node (lf 123708011454621) (lf 3449251) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356146207) (lf 9298086849239174463532) (lf 35738356146207) (lf 35738356146207)) (lf 1826971)) (node (node (lf 113810124955783) (lf 9445881521099733975230) (lf 113810124955783) (lf 113810124955783)) (node (lf 15906349229) (lf 7600833256674315042832) (lf 15906349229) (lf 15906349229)) (node (lf 9445602264933327044768) (lf 9298276004821570879540) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 843843)) (node (node (lf 12147925125) (lf 3383707) (lf 12147925125) (lf 12147925125)) (node (lf 103916265447603) (lf 9298239956233342550032) (lf 103916265447603) (lf 103916265447603)) (node (lf 1695823) (lf 9150666030031676768320) (lf 1695823) (lf 1695823)) (lf 110016824881924623227781164)) (node (node (lf 103914654638229) (lf 3350935) (lf 103914654638229) (lf 103914654638229)) (node (lf 138001528627387) (lf 7527172388865490616350) (lf 138001528627387) (lf 138001528627387)) (node (lf 123709085524113) (lf 9372063005305799114848) (lf 123709085524113) (lf 123709085524113)) (lf 68727597867061)))) (node (node (node (node (lf 1138821) (lf 9298276040563618513076) (lf 1138821) (lf 1138821)) (node (lf 86440483642843358226989070) (lf 3260753) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 68723570860061) (lf 9150593953745941037086) (lf 68723570860061) (lf 68723570860061)) (lf 1761367)) (node (node (lf 80999653353768227677749252) (lf 68727329366109) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1035927981531652230) (lf 1144001175226966046) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 106115691405471) (lf 9150449847353957941294) (lf 106115691405471) (lf 106115691405471)) (lf 16980353181)) (node (node (lf 114909770817679) (lf 70926084087873) (lf 114909770817679) (lf 114909770817679)) (node (lf 105015105872015) (lf 6863008529720864587792) (lf 105015105872015) (lf 105015105872015)) (node (lf 118211393167559) (lf 9298122883533751631926) (lf 118211393167559) (lf 118211393167559)) (lf 2007269)) (node (node (lf 118208171532435) (lf 3211543) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424633258007) (lf 8265006121918684200988) (lf 65424633258007) (lf 65424633258007)) (node (lf 8191291231262545068174) (lf 9298167929425630068808) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16174932143))) (node (node (node (lf 11074183301) (lf 140204444672215) (lf 11074183301) (lf 11074183301)) (node (lf 8191210140627843104918) (lf 3260771) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557187757) (lf 9371729710346070769708) (lf 106115557187757) (lf 106115557187757)) (lf 999917328870719638)) (node (node (lf 7526974222789667537028) (lf 139104664527069) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1908901) (lf 6715317483540607893520) (lf 1908901) (lf 1908901)) (node (lf 7084410014100092207262) (lf 9298239972726016966702) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 17114587295)) (node (node (lf 1543675923) (lf 141304224686305) (lf 1543675923) (lf 1543675923)) (node (lf 16174817457) (lf 8855301925681393827856) (lf 16174817457) (lf 16174817457)) (node (lf 15638012103) (lf 9298077849736501100602) (lf 15638012103) (lf 15638012103)) (lf 8121098345)) (node (node (lf 101165137297544) (lf 3277089) (lf 101165137297544) (lf 101165137297544)) (node (lf 105015642742935) (lf 7084324430306089467934) (lf 105015642742935) (lf 105015642742935)) (node (lf 53331750395921) (lf 9298276018015710412876) (lf 53331750395921) (lf 53331750395921)) (lf 13577380161132188794928))) (node (node (node (lf 7305658333200028598407) (lf 2039929) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10805829789) (lf 3228021) (lf 10805829789) (lf 10805829789)) (node (lf 9298023808194401697948) (lf 8855301941074556616748) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1007711)) (node (node (lf 81605370723245044522893318) (lf 17249067259) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12483674250) (lf 8264852992934283558928) (lf 12483674250) (lf 12483674250)) (node (lf 141300197744829) (lf 7600959377255090946100) (lf 141300197744829) (lf 141300197744829)) (lf 1153045214564942032)) (node (node (lf 1243008891726479364) (lf 3219847) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1089973376620331187) (lf 7896134284241535614992) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 15906480331) (lf 8265069192104676802624) (lf 15906480331) (lf 15906480331)) (lf 68726792478797)) (node (node (lf 18143888187405) (lf 3391803) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526453) (lf 8855256897381701435422) (lf 12953526453) (lf 12953526453)) (node (lf 123709085573321) (lf 8855446079352376918102) (lf 123709085573321) (lf 123709085573321)) (lf 7986896947))) (node (node (node (lf 10403029131) (lf 1153058410180968632) (lf 10403029131) (lf 10403029131)) (node (lf 123708011454609) (lf 3416479) (lf 123708011454609) (lf 123708011454609)) (node (lf 34638576148511) (lf 9150593961442522431532) (lf 34638576148511) (lf 34638576148511)) (lf 2056395)) (node (node (lf 7600842263877932630150) (lf 70927023841377) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 130304007577741) (lf 9150359758868735950864) (lf 130304007577741) (lf 130304007577741)) (node (lf 15369609417) (lf 8265006136212335362102) (lf 15369609417) (lf 15369609417)) (lf 876579)) (node (node (lf 10256632915856606773254) (lf 3260685) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 103915996995733) (lf 6641539521041959993372) (lf 103915996995733) (lf 103915996995733)) (node (lf 12322848423038629232654) (lf 9372062987713613070400) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 139104396091597)) (node (node (lf 121508719763613) (lf 3506497) (lf 121508719763613) (lf 121508719763613)) (node (lf 12685107355) (lf 9150485867354883948574) (lf 12685107355) (lf 12685107355)) (node (lf 8855378520966094717072) (lf 9372081028500401651824) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 13724918087124272316468)))) (node (node (node (node (lf 1204363) (lf 66528440148023) (lf 1204363) (lf 1204363)) (node (lf 86441664369572614550765582) (lf 3227993) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 35738221912093) (lf 9298275992726942973982) (lf 35738221912093) (lf 35738221912093)) (lf 7986667591)) (node (node (lf 81000834017453136196747268) (lf 114852675792889672121417788) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 466993) (lf 864785690951942188) (lf 466993) (lf 466993)) (node (lf 140200686117047) (lf 8265042160611307880494) (lf 140200686117047) (lf 140200686117047)) (lf 6510338079)) (node (node (lf 97317584773261) (lf 116061638501487749844697152) (lf 97317584773261) (lf 97317584773261)) (node (lf 7583703087) (lf 7896026197850478526480) (lf 7583703087) (lf 7583703087)) (node (lf 118210990497927) (lf 9298167919530025418806) (lf 118210990497927) (lf 118210990497927)) (lf 7986815079)) (node (node (lf 118209782145159) (lf 3326231) (lf 118209782145159) (lf 118209782145159)) (node (lf 105015777091763) (lf 9371810766343270563868) (lf 105015777091763) (lf 105015777091763)) (node (lf 62127843434573) (lf 7896134317226884448332) (lf 62127843434573) (lf 62127843434573)) (lf 17114456239))) (node (node (node (lf 1543626759) (lf 140204310421719) (lf 1543626759) (lf 1543626759)) (node (lf 1318945) (lf 3244397) (lf 1318945) (lf 1318945)) (node (lf 139100906021045) (lf 7084369473998944649260) (lf 139100906021045) (lf 139100906021045)) (lf 9076798001593970114710)) (node (node (lf 7527046286980976582788) (lf 9445872513900345131196) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1515657) (lf 9150287701274697891856) (lf 1515657) (lf 1515657)) (node (lf 9371810785588483047582) (lf 7600878312461798129716) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 6510321745)) (node (node (lf 10403094675) (lf 141303956250817) (lf 10403094675) (lf 10403094675)) (node (lf 32439284441139) (lf 7600959357463881646096) (lf 32439284441139) (lf 32439284441139)) (node (lf 1044949476249747592) (lf 9298167921729048674362) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 15638257865)) (node (node (lf 3959660571) (lf 3424553) (lf 3959660571) (lf 3959660571)) (node (lf 7010591510958326464662) (lf 7527055295275178770462) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 62127843385361) (lf 8855401038958056620110) (lf 62127843385361) (lf 62127843385361)) (lf 16175177937))) (node (node (node (lf 9731907719) (lf 8658034805) (lf 9731907719) (lf 9731907719)) (node (lf 12953329823) (lf 3162487) (lf 12953329823) (lf 12953329823)) (node (lf 1564735) (lf 7527172396562072010796) (lf 1564735) (lf 1564735)) (lf 1827037)) (node (node (lf 96216999387271) (lf 17249067231) (lf 96216999387271) (lf 96216999387271)) (node (lf 11068532865973856010252) (lf 9371657637358869921808) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 141300197728441) (lf 8265069185507607035956) (lf 141300197728441) (lf 141300197728441)) (lf 1153045214430625952)) (node (node (lf 1243022086335799300) (lf 3285391) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 1482805) (lf 9371873810140984098832) (lf 1482805) (lf 1482805)) (node (lf 14027432077) (lf 9371873836529263165504) (lf 14027432077) (lf 14027432077)) (lf 68727060930637)) (node (node (lf 85837127663781805736280084) (lf 3277117) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16711688377) (lf 8264979101420431556638) (lf 16711688377) (lf 16711688377)) (node (lf 123709085573265) (lf 9150666042126304673878) (lf 123709085573265) (lf 123709085573265)) (lf 16443662515))) (node (node (node (lf 1171595) (lf 17114833147) (lf 1171595) (lf 1171595)) (node (lf 3020201989) (lf 3506559) (lf 3020201989) (lf 3020201989)) (node (lf 69823216705567) (lf 9298276000423524368428) (lf 69823216705567) (lf 69823216705567)) (lf 6510321741)) (node (node (lf 1187857) (lf 70927023808577) (lf 1187857) (lf 1187857)) (node (lf 130304812884109) (lf 7084333429808762830864) (lf 130304812884109) (lf 130304812884109)) (node (lf 1876173) (lf 8265042165009354391606) (lf 1876173) (lf 1876173)) (lf 1892581)) (node (node (lf 10256777044239291965446) (lf 3211535) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 134702322573461) (lf 6420241642551826022428) (lf 134702322573461) (lf 134702322573461)) (node (lf 14027448519) (lf 8855355999663247949896) (lf 14027448519) (lf 14027448519)) (lf 130307497500845)) (node (node (lf 6936696433977169445004) (lf 3211591) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 138001528610995) (lf 9298077834343338311710) (lf 138001528610995) (lf 138001528610995)) (node (lf 1761491) (lf 1212436) (lf 1761491) (lf 1761491)) (lf 16712114419))))) (node (node (node (node (node (lf 286725) (lf 16980582645) (lf 286725) (lf 286725)) (node (lf 8117414157133615890572) (lf 3490125) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9224227824150620029082) (lf 9150512888952648220702) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2007251) (lf 1556542) (lf 2007251) (lf 2007251))) (node (node (lf 42333143932939) (lf 16846315707) (lf 42333143932939) (lf 42333143932939)) (node (lf 12148056197) (lf 774698305241579536) (lf 12148056197) (lf 12148056197)) (node (lf 96111964126363120197550110) (lf 7896026214343152943150) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 16980386013)) (node (node (lf 82209907429036952849055752) (lf 70926889590881) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11879702671) (lf 9371729694952907980816) (lf 11879702671) (lf 11879702671)) (node (lf 47834058006599) (lf 9371864823832450269238) (lf 47834058006599) (lf 47834058006599)) (lf 7852630117)) (node (node (lf 10671546503) (lf 3178773) (lf 10671546503) (lf 10671546503)) (node (lf 9002857885867424759956) (lf 6715425576528734748700) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 13893198023) (lf 9371873840927309676616) (lf 13893198023) (lf 13893198023)) (lf 1135039063399170220))) (node (node (node (lf 1409392645) (lf 113038991888536552793096246) (lf 1409392645) (lf 1409392645)) (node (lf 105014166282383) (lf 3375457) (lf 105014166282383) (lf 105014166282383)) (node (lf 95507501207548606221221916) (lf 6862972516317008347180) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 118211661586583)) (node (node (lf 112711552835723) (lf 139105067180221) (lf 112711552835723) (lf 112711552835723)) (node (lf 1368229) (lf 1080963973643788342) (lf 1368229) (lf 1368229)) (node (lf 140200551866551) (lf 9150503890549486485550) (lf 140200551866551) (lf 140200551866551)) (lf 17114603743)) (node (node (lf 6493974569610265067656) (lf 141304358969569) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12953460911) (lf 7600896307069098344464) (lf 12953460911) (lf 12953460911)) (node (lf 963883583378350214) (lf 7896071256936496496698) (lf 963883583378350214) (lf 963883583378350214)) (lf 16577798375)) (node (node (lf 10805764233) (lf 3359007) (lf 10805764233) (lf 10805764233)) (node (lf 135802102669463) (lf 9298122869240100470812) (lf 135802102669463) (lf 135802102669463)) (node (lf 62128917192783) (lf 8855401037858544992332) (lf 62128917192783) (lf 62128917192783)) (lf 1144046262184165550))) (node (node (node (lf 13355786375) (lf 135805189939383) (lf 13355786375) (lf 13355786375)) (node (lf 53330676293661) (lf 3375473) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557138589) (lf 7084387488397454164012) (lf 106115557138589) (lf 106115557138589)) (lf 1549304248956272712)) (node (node (lf 25840603750407) (lf 2089087) (lf 25840603750407) (lf 25840603750407)) (node (lf 11745468555) (lf 6715326490739862650896) (lf 11745468555) (lf 11745468555)) (node (lf 70922862583841) (lf 7527109350565335220276) (lf 70922862583841) (lf 70922862583841)) (lf 106390194929471084095471648)) (node (node (lf 14161207443) (lf 9482770506747171569856) (lf 14161207443) (lf 14161207443)) (node (lf 92487031301390908245950482) (lf 7600977371862391160848) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 113263389532298) (lf 8265042170506912530496) (lf 113263389532298) (lf 113263389532298)) (lf 16175145161)) (node (node (lf 12550643867) (lf 3195187) (lf 12550643867) (lf 12550643867)) (node (lf 9076653868811560468630) (lf 8264952079822667284510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 101553901350691461298487312) (lf 9298167932724164952142) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 17248952497))) (node (node (node (lf 13490004101) (lf 136905775554745) (lf 13490004101) (lf 13490004101)) (node (lf 12953329821) (lf 3309943) (lf 12953329821) (lf 12953329821)) (node (lf 35738356211759) (lf 8855355984270085161004) (lf 35738356211759) (lf 35738356211759)) (lf 1827027)) (node (node (lf 113810124955787) (lf 17114783967) (lf 113810124955787) (lf 113810124955787)) (node (lf 11611185293) (lf 7084324422609508073488) (lf 11611185293) (lf 11611185293)) (node (lf 9445602264933595545776) (lf 8855446060660679245876) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 827427)) (node (node (lf 1286293) (lf 3391749) (lf 1286293) (lf 1286293)) (node (lf 29140480991253) (lf 9150593946049359642640) (lf 29140480991253) (lf 29140480991253)) (node (lf 15906480269) (lf 9150593972437638709312) (lf 15906480269) (lf 15906480269)) (lf 110016824881924623630630956)) (node (node (lf 103914386186389) (lf 3244351) (lf 103914386186389) (lf 103914386186389)) (node (lf 105016045559987) (lf 8855301933377975222302) (lf 105016045559987) (lf 105016045559987)) (node (lf 123709085556881) (lf 9298240000213807661152) (lf 123709085556881) (lf 123709085556881)) (lf 16309182643)))) (node (node (node (node (lf 155659) (lf 16980549861) (lf 155659) (lf 155659)) (node (lf 34636831121423) (lf 3178833) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738222026781) (lf 9298122870339612098590) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443482261) (lf 1998964) (lf 16443482261) (lf 16443482261))) (node (node (lf 24740957888517) (lf 70926889558125) (lf 24740957888517) (lf 24740957888517)) (node (lf 12282290311) (lf 1116971880478695440) (lf 12282290311) (lf 12282290311)) (node (lf 96114251527134608588390430) (lf 7896071250339426730030) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1810589)) (node (node (lf 88520417992841) (lf 70926621089889) (lf 88520417992841) (lf 88520417992841)) (node (lf 12819226767) (lf 8264952072126085890064) (lf 12819226767) (lf 12819226767)) (node (lf 98531217785703672605851654) (lf 8265105215404137693238) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16443613413)) (node (node (lf 14429642887) (lf 3293461) (lf 14429642887) (lf 14429642887)) (node (lf 34638307680279) (lf 7379562406379015110684) (lf 34638307680279) (lf 34638307680279)) (node (lf 122609439662223) (lf 9371909869724328706120) (lf 122609439662223) (lf 122609439662223)) (lf 16175128751))) (node (node (node (lf 1122437) (lf 136905775538391) (lf 1122437) (lf 1122437)) (node (lf 122606218043535) (lf 3514795) (lf 122606218043535) (lf 122606218043535)) (node (lf 95509714816837451367415836) (lf 8264925065921484406828) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 135804653068439)) (node (node (lf 112711552868493) (lf 141304224653533) (lf 112711552868493) (lf 112711552868493)) (node (lf 1908903) (lf 6346382602065745772560) (lf 1908903) (lf 1908903)) (node (lf 105015642808479) (lf 9298122879135705120814) (lf 105015642808479) (lf 105015642808479)) (lf 14967038111)) (node (node (lf 7674638256168252850312) (lf 141304224751857) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11879686289) (lf 7527136352371890192400) (lf 11879686289) (lf 11879686289)) (node (lf 1646665) (lf 7896107285733515526202) (lf 1646665) (lf 1646665)) (lf 1892519)) (node (node (lf 828750302433935496) (lf 3178785) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 100617327796375) (lf 9372062967922403770396) (lf 100617327796375) (lf 100617327796375)) (node (lf 62127843418185) (lf 9150593979034708475980) (lf 62127843418185) (lf 62127843418185)) (lf 62129722499121))) (node (node (node (lf 11208417415) (lf 9150697582724241866934) (lf 11208417415) (lf 11208417415)) (node (lf 87046201075363972919820304) (lf 3506545) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 139100905971869) (lf 7600923344060025405484) (lf 139100905971869) (lf 139100905971869)) (lf 1549304248956272712)) (node (node (lf 81605370723237347941498886) (lf 14093889002893308837950) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12483674284) (lf 7526983229984559317008) (lf 12483674284) (lf 12483674284)) (node (lf 96718788228421268288176160) (lf 8265006135112823734324) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 141302345474257)) (node (node (lf 1220629) (lf 3162371) (lf 1220629) (lf 1220629)) (node (lf 133603213615283) (lf 9150503874056812068880) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027432139) (lf 9150503900445091135552) (lf 14027432139) (lf 14027432139)) (lf 68727060930667)) (node (node (lf 12550627467) (lf 3326259) (lf 12550627467) (lf 12550627467)) (node (lf 12953526455) (lf 7600878300367170224158) (lf 12953526455) (lf 12953526455)) (node (lf 123709085573325) (lf 9298276019115222040654) (lf 123709085573325) (lf 123709085573325)) (lf 1990771))) (node (node (node (lf 1138699) (lf 1153058410315284664) (lf 1138699) (lf 1138699)) (node (lf 12953329809) (lf 3187075) (lf 12953329809) (lf 12953329809)) (node (lf 69823350956079) (lf 9298122878036193493036) (lf 69823350956079) (lf 69823350956079)) (lf 1728715)) (node (node (lf 113811198828687) (lf 2105473) (lf 113811198828687) (lf 113811198828687)) (node (lf 15906218125) (lf 7895981161854204739600) (lf 15906218125) (lf 15906218125)) (node (lf 9445602263833815416992) (lf 7896044233139708969014) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 843811)) (node (node (lf 1237015) (lf 3178765) (lf 1237015) (lf 1237015)) (node (lf 101716973740181) (lf 9372026932528314974224) (lf 101716973740181) (lf 101716973740181)) (node (lf 44535523106831) (lf 9298239982621621616704) (lf 44535523106831) (lf 44535523106831)) (lf 139104396091621)) (node (node (lf 121506840682645) (lf 3375425) (lf 121506840682645) (lf 121506840682645)) (node (lf 12685107379) (lf 7600959365160463040542) (lf 12685107379) (lf 12685107379)) (node (lf 132505178546321) (lf 9372081019704308629600) (lf 132505178546321) (lf 132505178546321)) (lf 13724936103172250681444)))) (node (node (node (node (lf 1204357) (lf 2023543) (lf 1204357) (lf 1204357)) (node (lf 86441664234464075638292494) (lf 3342673) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 35738221977645) (lf 9298167906335885885470) (lf 35738221977645) (lf 35738221977645)) (lf 6376054855)) (node (node (lf 81000833945388945089052676) (lf 68727329366077) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 401447) (lf 783720896249823267) (lf 401447) (lf 401447)) (node (lf 140200686117051) (lf 9298023799943902789678) (lf 140200686117051) (lf 140200686117051)) (lf 6510338135)) (node (node (lf 114910844559503) (lf 116061638510497148659695712) (lf 114910844559503) (lf 114910844559503)) (node (lf 11745419407) (lf 7084369458605781860368) (lf 11745419407) (lf 11745419407)) (node (lf 127007486189767) (lf 9371909859828724056118) (lf 127007486189767) (lf 127007486189767)) (lf 16443547813)) (node (node (lf 100615985488007) (lf 3227927) (lf 100615985488007) (lf 100615985488007)) (node (lf 65425170161687) (lf 8855301932278463594524) (lf 65425170161687) (lf 65425170161687)) (node (lf 1712209) (lf 9371954905720602493000) (lf 1712209) (lf 1712209)) (lf 17114652879))) (node (node (node (lf 1220741) (lf 140204444672183) (lf 1220741) (lf 1220741)) (node (lf 8191210140627843104910) (lf 3359079) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557187741) (lf 7084360466799689891884) (lf 106115557187741) (lf 106115557187741)) (lf 1108007568553951382)) (node (node (lf 7527046280383705464964) (lf 139104664527037) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1515697) (lf 7084252365015470014480) (lf 1515697) (lf 1515697)) (node (lf 9371810785588751548590) (lf 9298276001523035996206) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 9371954918370892693662)) (node (node (lf 3422724115) (lf 141304224686273) (lf 3422724115) (lf 3422724115)) (node (lf 16174686353) (lf 9150449830861283524624) (lf 16174686353) (lf 16174686353)) (node (lf 13490512009) (lf 8265069188806141919290) (lf 13490512009) (lf 13490512009)) (lf 7584161865)) (node (node (lf 101165808402568) (lf 3293473) (lf 101165808402568) (lf 101165808402568)) (node (lf 135802505322663) (lf 8264916051025648255006) (lf 135802505322663) (lf 135802505322663)) (node (lf 62127843418129) (lf 9372062994310682837068) (lf 62127843418129) (lf 62127843418129)) (lf 13577380161131920359472))) (node (node (node (lf 1122313) (lf 70926621139061) (lf 1122313) (lf 1122313)) (node (lf 88521357631633) (lf 3277173) (lf 88521357631633) (lf 88521357631633)) (node (lf 9298023808194401632412) (lf 9150449846254446313516) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 778267)) (node (node (lf 96216999387275) (lf 141304358985919) (lf 96216999387275) (lf 96216999387275)) (node (lf 1417261) (lf 8855148803294062952464) (lf 1417261) (lf 1417261)) (node (lf 106115691389089) (lf 9298059832039456702516) (lf 106115691389089) (lf 106115691389089)) (lf 1013431976714698912)) (node (node (lf 1243022086335799314) (lf 3227907) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 1089971177462849682) (lf 8265069165716397735952) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 13758980237) (lf 8855365002464456196160) (lf 13758980237) (lf 13758980237)) (lf 68726792478765)) (node (node (lf 33537319477269) (lf 3178813) (lf 33537319477269) (lf 33537319477269)) (node (lf 1515701) (lf 9150404802561591132190) (lf 1515701) (lf 1515701)) (node (lf 132505178595529) (lf 9150593984532266614870) (lf 132505178595529) (lf 132505178595529)) (lf 16577896691))) (node (node (node (lf 1155211) (lf 2056315) (lf 1155211) (lf 1155211)) (node (lf 8265006124671624773776) (lf 3539325) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 69823216705591) (lf 9298167914032467279916) (lf 69823216705591) (lf 69823216705591)) (lf 1663131)) (node (node (lf 7600842271574581174410) (lf 70927023841345) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 103915460010125) (lf 9297933711458680799248) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758963845) (lf 9298023804341949300790) (lf 13758963845) (lf 13758963845)) (lf 942147)) (node (node (lf 10256777031044682629126) (lf 3293453) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 134702859460787) (lf 7084261378811794538524) (lf 134702859460787) (lf 134702859460787)) (node (lf 14027448523) (lf 9372081002112122585152) (lf 14027448523) (lf 14027448523)) (lf 139104396091565)) (node (node (lf 103914386137229) (lf 3522881) (lf 103914386137229) (lf 103914386137229)) (node (lf 16845873339) (lf 9298059819944828796958) (lf 16845873339) (lf 16845873339)) (node (lf 8855446076609906966672) (lf 9372081032898448162936) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 13724936101522781798452)))) (node (node (node (node (lf 80273610948740) (lf 69826975031351) (lf 80273610948740) (lf 80273610948740)) (node (lf 88521357615255) (lf 3277145) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723839311901) (lf 9372062969021915398174) (lf 68723839311901) (lf 68723839311901)) (lf 5839052823)) (node (node (lf 81000834017453136398098436) (lf 141304224768245) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 860209) (lf 918834384642531382) (lf 860209) (lf 860209)) (node (lf 106115691307167) (lf 9150485876150976970798) (lf 106115691307167) (lf 106115691307167)) (lf 8523604047)) (node (node (lf 114909770817677) (lf 141304359002361) (lf 114909770817677) (lf 114909770817677)) (node (lf 4362477613) (lf 8264961079325340647440) (lf 4362477613) (lf 4362477613)) (node (lf 127008023109831) (lf 9371954895824997842998) (lf 127008023109831) (lf 127008023109831)) (lf 7986798663)) (node (node (lf 7896026205551422750854) (lf 3391773) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107957911) (lf 7600959364060951412764) (lf 101717107957911) (lf 101717107957911)) (node (lf 44535523155985) (lf 8265069198701746569292) (lf 44535523155985) (lf 44535523155985)) (lf 139654084739278))) (node (node (node (lf 4764852231) (lf 140204310421687) (lf 4764852231) (lf 4764852231)) (node (lf 53328528793629) (lf 3260781) (lf 53328528793629) (lf 53328528793629)) (node (lf 103916399599773) (lf 7379517379178834346028) (lf 103916399599773) (lf 103916399599773)) (lf 6510272585)) (node (node (lf 1171471) (lf 9445872513900345000124) (lf 1171471) (lf 1171471)) (node (lf 1908921) (lf 9297861653864642740240) (lf 1908921) (lf 1908921)) (node (lf 9371806279240076607646) (lf 7896026217641687826484) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 8657838161)) (node (node (lf 12013707411) (lf 141303956119745) (lf 12013707411) (lf 12013707411)) (node (lf 30240126951443) (lf 7896107262643771342864) (lf 30240126951443) (lf 30240126951443)) (node (lf 5302231115) (lf 9371954898024021098554) (lf 5302231115) (lf 5302231115)) (lf 16175145189)) (node (node (lf 3959676955) (lf 3440941) (lf 3959676955) (lf 3959676955)) (node (lf 9076653869361651925158) (lf 7600842271570151194654) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 62128917192721) (lf 9298122896727891165262) (lf 62128917192721) (lf 62128917192721)) (lf 16175177905))) (node (node (node (lf 1122439) (lf 8121131113) (lf 1122439) (lf 1122439)) (node (lf 15100813471) (lf 3211639) (lf 15100813471) (lf 15100813471)) (node (lf 35738356244535) (lf 7600959372857044434988) (lf 35738356244535) (lf 35738356244535)) (lf 1810643)) (node (node (lf 113809185431687) (lf 17249067199) (lf 113809185431687) (lf 113809185431687)) (node (lf 12685025453) (lf 6420241635954756255760) (lf 12685025453) (lf 12685025453)) (node (lf 106115557105825) (lf 8855364995867386429492) (lf 106115557105825) (lf 106115557105825)) (lf 843877)) (node (node (lf 10537312403) (lf 3293443) (lf 10537312403) (lf 10537312403)) (node (lf 31339638579221) (lf 8265105194513416765456) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510062301325) (lf 8855401031261475225664) (lf 121510062301325) (lf 121510062301325)) (lf 68727060930605)) (node (node (lf 85837127663781805736280076) (lf 3309885) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2039993) (lf 7527136360068471586846) (lf 2039993) (lf 2039993)) (node (lf 132505178595473) (lf 9298239994716249522262) (lf 132505178595473) (lf 132505178595473)) (lf 16846348531))) (node (node (node (lf 13624270987) (lf 16980599027) (lf 13624270987) (lf 13624270987)) (node (lf 3557072901) (lf 3178881) (lf 3557072901) (lf 3557072901)) (node (lf 34638307647519) (lf 9372062976718496792620) (lf 34638307647519) (lf 34638307647519)) (lf 6510321693)) (node (node (lf 18143082831885) (lf 70927023743073) (lf 18143082831885) (lf 18143082831885)) (node (lf 8707709976289488437388) (lf 7527055287578597376016) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679493) (lf 9298059833138968330294) (lf 1679493) (lf 1679493)) (lf 1990885)) (node (node (lf 84023517546408279781031942) (lf 3244303) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103916265447573) (lf 6641602571436743295004) (lf 103916265447573) (lf 103916265447573)) (node (lf 114912858267791) (lf 7896134315027861192776) (lf 114912858267791) (lf 114912858267791)) (lf 139104127393965)) (node (node (lf 8117288054694580748428) (lf 3227975) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819325083) (lf 9371864810638310735902) (lf 12819325083) (lf 12819325083)) (node (lf 1990867) (lf 1228822) (lf 1990867) (lf 1990867)) (lf 16980549875))))))
set_option maxRecDepth 524288 in
private def p529628 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa4c18080251bfa008c6fc80590042001400180011d76381c03b8ef705a20b5c17782eb1c0a3bcc701813f0c22101400f8abf13ae25444bd8993019a05d40bb856d071a0e5c75c86151c220dbc1a7872b1cd61ea4427870d11b221d255fce051c1a383c44b842d0986380430688c316f6096c55f4ef3800e0014779838f12aa271c1a1834b1dc20d94788c7cf1e1f3844707872b1e1b1c543814ebb804637e475d8eac9e170c047824ead80b20014001800102ea265c4cc899b12b225744b0897f1402299c066856d1d593be644b8e0485270c040118df91df20a4a784c7d10fed3c1e445888f08aa13547094ee990ae3aaa76fce031d9b04fc1ba83e706b13ab60128dfd00b63b1470886111c1e3a9c3d48621118e237c41288571c253a9e00480010e361cb470486230a210a4e01080231bf200946fe800500023b7c0ba899312a228e402c8003132e25644bf80cd0ada279c4ca8955138e0c040b780bf00ae01dc16882d705de0bac7068e051d9a381c7538e03027e3ab400f8e010986122c46382930f513a9e00380051dc20d2c7538e110de21cac7744ecd9dfe380c7708ecc9dbf0c0476f8f0580463c0e77c8df89e03177c7054edf871a00946fe8f011c0e0e3c1cb8e031c2204fc3f1835706de3b7a780c301004637e475dcebb1c063bfe1fc8ef69c8f04fc3f18e469dfb15b40664ebb871a0e5475d8e109df71894315867a9deb15242ae85c51c153aee474872b1dea25544e380231bf2016400380050006000477b87a907d215b470280cd12fe25644cb8ebb02ed3be61f08ef780ee0b5277ac059000a000c000897d132a03340bb856d1d8a18847084a318fa21c1c4aa8a310df53bce02c8005000600044be8995019a032c0ba856d06020e541c78ef19c223b147034eef8e361cc42878e089ddb001c00287cf1dd73afc1a44ee7823e157405a4ebb8c2a214c3e787d71d760d22756cead1c2200946fe81ad1dbf0c040118df9004201dc0128dfd027e007c0ae8e0d0fc6016402d80570012001400180010e560b541688e6b07de0fe416b82e705c21c1438687151c0a381c1618e0f051e014c44b83571c120d7430f81771326265c4cc895112b225744eb8a3912fe279c5008429019a1444233856d0dd23ba2756c007000a00047568edf1c053ab618080bf00b2001400180010c4205dc4cb895912fe03342b68005000218840bb899b12c2299c4cc895d1402265c4ac89e71326254451c80231bf2008403b80251bfa04fc00f815d1c1a05bc02d805705aa0b441f783f905ae381470383971d5a3b9c774829385261cb402a4ee98f461ea43d588c70ece107c2454ee78012000437486f10a2220ac70488c71dcb1cb43d44ee390ba1fba770c007000a1f541a54edf872a1f540ba834b1dbb265476dca71138d3b6676781749daf1c442b387850f121eec3068611117e21fc3814ed58c423b4e42c864c9da304fc1ba83e706a53b3e4b0899a9d9b3844762c72b1d893b2e39582330d661ea20b5c16b1bf93b263f1835a9d8f136c7094ec591d21ea2761c0711d830bbc6fc4ebf86ca0d8c720ce411c1d389609a8e24868b0f8c1a24ebd826a187c0bd4ebb86ca383a756c6e30dbe3ab2753c6e70dc60f8c7534eb980360e341cb8eb786ae1f8c7084eb5872e05fa759c36506913ac6197812a9d5f29c44be4ead904e2164755c6111c1d3aa642c88269d4f04e47394ea58a6215bc2874ea380320b42750ce0900a237fa74fc38f02f53a367468dfe9d3b1afc42d86469d37006400985670175057600c82ef05a1055e0ae800502ad3a6609a81569d2f0f8416a4e9589b63802749c9511d23261c0aa4e8f8f761e0a746c0491bf53a2e1b481589d1327ec537896e9d0b3a144fd4e87866e04aa742ca6f141d35667428d591b8a24446aa4d59921e24546ac4e859b96370c4898d569d070d4c7014e81905639fe5328e7d948a280273dc4bd1c0d39e63dd87a49cef013c6ff4e758652017406e812a9ce70e3c1a54e7194e227f2737ce0307de3812736c101019d39ae3958e549cd3159c6fc4e6786e20dec1614e65804e0042731c4c5112210a2730c52f0ada18542838e09009a149a4bcc96312f1397e39585850f7a1e8a72ec07d061e0fe416a4e5b87d20b3272cc1d502a9395e09f801e8f971f2c7064e558fc61c0a729c7d70e1e1c0a728c00b001e05fa727c57f00fa38e439683131c2e17bc3d14e4d83b204e40138e4b86c6054a724c5330a51391e1fc835a82fb12444f38959132e05e60bc800d02f9209641286eb1051391644587ef0fe61c1c1b58e439c1a22c47024e418c2237f271fc71f0ade00fc2874037806e37f271ec52f0a663824278871f007e38ee30e85109c7301342c8872d0a5138de38d871f1c12164402685289c6b1b7c374876a9c671b8c378876a9c630e341ca8e030fba38be1be813f06ad38b6278850a9c570eac0a2819e9c531f4409981450276380c6fe827906d20e441a34e278fa2216431088249c471f8c1ad83b11c45389630f81769c471f8c1ad835907420dcc1614e2185a2387e03e8dfa9c3b0d941b58e031bfa04fc018801e9c37140c01b86129c330fd404082d28a1f13c42874e17809a15fc07a4e158092045411180f281a70f841f18e03076605141ad409f85b2076c04dc09b0006027a068c0d10016034a086c10d1bf1) (ReplayFast.packedGroup 6 0x946fe82931bfe068425e44d79c0a0dd470144bd897a381c700820f00b2000c00084d7019a25ec4a889af1e4223647624f2180b6000426b82931bfe12f47038e01041e00840128dfd0276008c6fc8077003e01447048059000603344bf895913fe143c37586e90dbe3d1c4be8955138e25ec4a88a5114721cac05f80571e9a0c240c6885310a23c843eb88551c06383c79d82d307c22afc70281f7017602cc2ae812e9e9b01dc0ae87a105a238343d582d705d61d9c7028611112e383a26bc2931bfe12f47038e01041e00840128dfd0276008c6fc8077003e0144704872b00b2015c00180010ada15bc7058f4d11b2384c2638f510602032c4bd8951135e135a7a8c04f00ee1e8c16887c90f860b9c7a7c1a505853d361498dff00a238242b78e0b0ada083c02c800300021ea43cf8301019625ec4a887c5135e3b1670984c709af1b0c12844bd804a37f41498dff03420a4c6ff8021004a37f409d80231bf201dc00f83b900ae0c444748ec5041212f40c784d68c6318c47044f4b92a228643244f4980ea07940e84f478012000430a86310a1a382275dc7df0fc23aea7a2c55700f2151a7a1c8550c993d062ef812e9deb1d1c2eb853c9d8b38041498dff00b2016c004800300023d0447482931bfe0ee40118df900b2016c010800300023b142b680cd12f625445078a191de93d0630a86311c123b142b680cd0a1a3cfe4bf8f2b94c627fa75dc60d0cf5135e395885310a21bfc3d083351e56013c14a4293804a37f402c800300020a4c26b8e070426032c75d8981071a0e3c1cb895d1c0638444f4813f0fc63b241ab83e106ea381479f88c7091a131446c8e129e7f135c7038213000a000402c80030526032c4bf8959132e05dc30a8ebb072e38441c78e030fc60e3439588529e7b08240bb4f3b85de0bac7068e050e0e225c79cc3650fe13cde3f18e029e6b1c1c7984f338f8a382a798c7690eca0b5c445845a9e5f222c3f74f2b8e8a0f7449e84ef05860bdc1c0828a9e4f216479544d78622135a764c13f1d913c863f18eef10a53c7e1f08abf1cb6381278ec3ad10a53c163e787d31e193aee1498059000a000c00080cb1d5b05d4753c97f195f298c4cb44d7852605bc0128dfd1d5a0e3426b88df11d223944758e131c220e547188e031c1e3b4470288911e0a082c0b98e011d4e183479388bf0e5a18ec6574ea79c26383c70288911c22215c386871110d622f465b44d79d5a0e340128dfd004637e402d80571d4e3c747018f1f07c23aec104817309ad3c7e25b825d097d3c7675683951c223b142b68f2104123c167828eba9d4f3ab41c68293017e008c6fc805900b6015c010800500060004700820b019625ec4bf895112b2283c50c899713fe05dc30a8ef51c22207c7538b0719461e842f78337025d3bd63958ec510a21e84429856d10aa1eac37f8ef50a06175c7058f198d821942776ca6902f63ba64b1899c9d5b3ba4756820b1c0208241498059000600047978e031e320f8478f8e110e563b1478e856d1c0a033c4be8955138e2afc7768f0d9e1a383a792c8531c210a4e1498213041603247924abf800e001455f4f25804a37f40118df91c02381c104830102de016c02b8f25071a05cc7908e030c223b447078e0509ae237c47488e511d6384c708885b11223cc43068f27117e1c943cb886b1b9d3cc67078e051c262244708885b0e1a1c4443588bd1b9e36646f085150c753c9e3088e0f1c0a384c4488e1110b6183438188bf0fce18dc6f081ad10dd135e09f86111c1e3b4425f84bd1e4e0ff426b84d909b6384443788591e621c04397872506ae0de41614f319c1e381470988910f521e8479888bd0eee3b5a798cd991bc21d1c2eb85150a793c861c683951c221cac4748ec51e421e8425f84bd07c2130426984d909b63cc437f870d0e2a21d44254f319c2638143d5872b004a37f40118df900b2016c0108007000a1c0c3e787d71c1e0d944488349138a25444eb8a0f08523bd416b85031dae1d1c2eb87cc9e4b380470383011e4a380c7748f2f804a37f43088e0f00b600140008f271c222164310817b1e5b264c795c9511e5328643264f278fc60eb43958f210e06212c25e870d09b621d2792ce070602001c00280011dd23c641f08f1f1c221cac78e8e051e4a1bfc38287110e2a383470788970fa60d941a589c5138e25444aa8a51132a1fc40bd88550c2a2122792c0231bf238141f08301000e001438187cf0fae01dc168834b1c1e0bbc4e283651c1a254438388971e4729443fb4f21874a135c25e4f1f800a000477089c712aa2654310817a9e3b0fa478c4eb39d66187c304867b1e37161c7044f1980463c5e77b8df89e2b1c3438c82c29dd3231c46f88e91c26384431080251bfa0014000817b133625845338ee910493c4e26084289e17163433d4ef394de294272dc07705d6396a765c9cd1d9e05ea759c58d0c3e382255fc7d31d650d3e0b38dfc85270a4c180816f017e00946fe80231bf201641a781f703d607947028e01157e381c11884c300ee0b4417080ab15960f6c2724abf9c0205bc02c805b000a000c0008ead071a2afc708862102ee264c4cb899912a225644ae89af12fe280412480cd1d4e13242b687a911be384a55fce01017e0164001800111d23b14765856d097a03342608981049225744da434f9e16)) (q (ReplayFast.packedGroup 6 0x3e840bd8fa71c1d3ede09f837506b20fc41f9867a9f6b0eb476483fb07fa19ea7d0ce0f1c163e6c5288fa11c061f8c2978e391bf61cc400280010c2a214c1d68e0704263e9c0ba4fa18ace38342b2800500023e844aa899502f61f4c2978e391bf61c1c39880050002185432185250fea05d43f7835d06ca084c7028e0703ee3c1c1f683eb1d653ec6039804d1cad3e6e7078f9b1f613ece4c9817a9f633e9c7c1410b80e6042c026859101e53ebe14985210f3d3e6e7078731000a000430a8e3b1bf63e6c4a889931f3e3ebc7014f9f938a3e7a7cdc7310c2a38ec6fd8e0f000a00047d38f9b1f5f1f8c7d6c853075a381c7d5c21302e93be677c87f89f37383c2a485671c1a3e6c70086151f4e294450c8a0f0e6238ec6fd81eb0aca155c0108e030fa63ea4279852b0a4a006400d856d0b1a17042e187ab01fa02cc002800102ea1944104821310aa381c42484db0fbe3aec4a28f490882230a7d4c707000a000435c86410fde05d43fa888b112e08241ae8e0509c209dc057845a9f4f1cc44ca89551f423e9670187e31f4713f43814fa1938e3e7e00380050fa60d1c1a5836507c201dc1698f9d85d638127cdc00500021b0407c861502f63d2e7a5899281f31cc400280011c7637ec10580f902ea283c7ccca6f132538ee02685910a5903e600280030002082c08181750b86172c4cb856d0f56256407c897f1c753e5e0858dfa9f2b1a1436a4f938f5217443d04f918d86193a7c7ceab1f1b1f4442c88209f171c1c52887f106ba0fe41a94f89800a00047548a6712c2266c7c3c17f04263e161888e069d531f447544f83800a3e06000817a9eff074c0f6809b05b238127bec2d700fa0b427bdc5850f8a03e2458c8b105da1e0a739c007000a39ca3d3c77905a103e639587a681ef03dc00c80f89ef329047bbca2512ed3dd600280011ee708340bb4f7187c62afa7b7c5410f513db6002800102ed3dae18982d705b237e403982d09ed314c435f85c29ecf0c043d14f65800a000c0008177009f3a9c06a40259d4e0332011c6bf0f5a1702004c04f1bf600240128dfd004637e4010804d00e6058400f4a2192c228827b1c1b7074a0f7c4254f5d933628945334f519292384a763c4f31c7127fe4a58e1280b701cc08581eb0169016653789fa801338240118df9009e37ec03980251bfa016402d805700423d440248dff13fe384400488e911b2239c7038e131d8e380408581eb1dce02d470585670aca1afc70686d516821eb47ae8b649d8f08342638059000a000430f86c302ee2c1e128899314de26ba0b3ca4514290026704804f1bf63d440248dff13fe384439580231bf2016402d8009000a00040b3810b0c3e3b1c7038f630f5215b42868a0112ba26640bd8177090611fc5834f63809e3d861898dfa9d8f008c6fc804f1bf6042c0398021004a37f40f580b50a923b9c705805900b600240008319044e03dc2b6850d13f6254450785c30d721afc763827693ff00946fe805b00120014000871f0c461444500895d133205ec7188e0f10b227fa0b3c04f1bf63d440118df900e600946fe80210e563d847b187a901be059a7b1c07301ba059a7b0c04f1bf63d440248dff1c0238240118df90a9215747058f63009e37ec1898f609ec715b402c805b0012000430f86c10a1a3a142e14f618e561ea20b3c16701693d7e1c6834a9ebb1d1c29e4141828204f433d4f5b862603d27acc48b132e298c4f34f51804a37f40b08f509eaf3d540bd47bd8f7a38327aace7d13313d4e1f083131ded3d460118df900420a4a7a7ca0f1e4f29bc4bd429380ee007a027c0251bfa0a4c6ff81a1009d3b1642c87d10c9a286450d895112aa297452988210dbe1fd271dc301019527fe02d800900021c7c30e85110bbf193425ec9fb00a329bc50c404f897a38441498dff004a37f40118df900b60084028855d0c22383c71d8ec5097a38440128dfd0c22383c3e885df118e013c700805900b6000c000871f0a1e27fc500895912ba25fc53280cd041e381c46f8e1310ae18744104eeb91be381a2efc4bd1c220a4c6ff80251bfa008c6fc805b004201442ae86111c1e38ec2ef8ec59c1215f472445df8042016c25e8e1100a2008c6fc855d004a37f43088e0f1c76013c70080590006000438f850f13fe25644bf80cf06023b143d085d70bb61f142ef8b410d86384a028c04f1c0212f470880251bfa0a4c6ff813b004637e402c805b0042001c00280030002382c03b801f00a2382471f89fd13fe25544ac89c712fe033c0668301041e3bdc70383e107f20fa47018e050faa3baa772c7111c19057630e86c110b2193a027ce01004a37f41498dff0276008c6fc8021009e083c0648e071dca237c4728e130c2201dc188801f1cb6057477b8e05117a383424b88930992325a724c0511c913b96700804f041e381c25e80251bfa008c6fc805900420c447724e3b8dfa1cb42818e091c7a27ec30e8f26809f15b425e8e11004a37f41498dff0276008c6fc805900b6015c01080090006000403b801f00a2382438f856f1c1638ec09d8077003e013c16882e705c23d443928f4e9e9b25447a3ca510fdd38ee18080cb12fe25644ff8e3a9e431b043244ee58ada3b14705856f1dca3822762ce110aba184470787a90dfa1c9428187a50bd617bc3e2886b1c2621643618b66897b) (q (ReplayFast.packedGroup 6 0x3bea802cf6f1d993fe6398807d1c26383430a8f1d1c064014308807d07d21cc430a8f1d1c06383c3e98e131c1a223c42e87070a92401c3ef90091c0207b42698ff90d2222ea7fcc7d3000e001422b845505ae0d747fc8347201725444e250098e62185471d8dfb1f723fae4ce8feb0fdd401e398884910a60f4c43a870d0e053c763f18f1c9d9b01f47018ecd1c26383470190059c0a3aac801c8930e0e3b1c1b2885d0fa640064e787f11fd7258c52d4ecd80fa384c7058e0d0f5a1afc2a481f71d561c1c1f48f9f10ba223c3e989511472294453f876d0fe2247416b835d0982114203ec07d1c223b3470383971fd53b3603e8ecd1fff0c447fd4221844238027f5c6211fd63ff600280011dd93fee39687bb0f41272653189c89fd73aa47554f8983ee37e2766ce111c1a3b3470383971f1238147f58eaa9fef260452289e89fd718843e888591d521c1c44b8fd19e9a29727c4ce111c0e0e5c3108f891c0604fc1ba8f83133625845338ea91c1e1f747e84f899c22381c75583970c4200140008ea914be299c4aa8961138e266c7708f7502fe3804109847908fa118c2708dfb06263262766c16f1d9a38147f58e031f120e341fc872d062239743d484b7097e0b542c684db039608ca7c5c8971f153e263108f891c1a37e416c85490e5a3aac7548707112e29947f88a3f92ba28fa7c4c0211f6237ec7fb8f891c1d3fde09f837d0fba3fb61fc83589f1318847c48efe9fd73b347028621072a3aac7548ec71ebb3b6c52f4ecd8c42001400084d51fd6380c76883e71d9a0e343ee8e0f1eba3aa27f5c4d51d560e54310800500023aa41f48f5d94ce25844cd817f04120c4425d4ef982f63d74754431987d2115203ec7311df20c641c68fbd1c1e3fac03e8fe38e223fb4703838f1fc53fb639887bb1fd901f6702838d1bf21cc470585491c1a0b6444b8ff71c0e0e3c701813f0fc60d5c425835d10aa3fe44a8897b1c0e1cc4010807c9ff31c1c51c8a511c661fc27fbc5491c1a1c1c6fc82d9112e3fc451e895914aa3fcc7ebcfd71c053fd642a87ee9fe7225c38387d31f813fc63b68fef8f563fb618887a09fd73f9418c4fe98fbe22227f3cfdf1bf53f961c68fcb1c060e3c703831109aa0e341f484b69fc7395470143199c163be46fc83191faa38327f0c7e31f6d3f7e02687310c56163c2964fdd800e00141a5834707c20d747df8455020a3f6e0f68e009fab184470787110e62000c00087bb0f421e7c72a83010ada16447018dfb0202033c4be8955138e3f547638e049fab1eec38888b08b0f13847ea820d1c010c66755831912a225ec2c3407d9f8a37ec026807d1cad3f1600180011f893b1e00380050fa60d941a345879bf21cc470585871d8e381a7e9cfd31c053b1e00180011d8e37ec7e2c10104263f227b7c3ad1da1161e3a683111ede1a2c2b543198e0e1d346fc873102de15244b789af1472294418c8e071f8a380c3f18fd31c0a0b6444b876d0f561c0c3d0879f0e320c242c685870b220bfc2b58dfb0cca1a44109823b17713f4e3f1813f06ea3f461f783589f8b1c1c3e98fc50fa61c1c3a68df9000e001470585491d8e37ec08082131fa60d1c1a5835d07c23f547df888b0d2215ac2a085430f3e3f441694fbf9f7e11527eac4c109c2380436082509fa7000c00089c712aa25f47e4c0cd019615b418087a8863329443838df90e62382c2a483191bf604047eb8e030fa63f4c7e284d507d2294451c896f0e0e3f541ae8fc89fab1f4c003800500020d1c3fa89c70c863f527ebc3ad1c8d3f4e5288a390e0e1d346fc87310a921f4c7e98e0505b2225c1b28f1f0eda1fc42b587ab10aa1a1434889429fa713543e98e0b1bf2152438383191bf604047eb835d1fa53f663d5879e9faf294450787f50fee21544458945128e1eac35c85ca86331cc42c883190f513f4e1f484d5147225bc6fc87311c1615240808fc99f923f4a7eac955132a05ea7e9c70706220b3c3d08fd185ae3f3e3d5876c9f93222c7838fbf88a6074c16b809a9f5b0f8403b8fac9df71f8c39883ad1d92214c1fd83fd1df53eb617782d29f3701dc1684f1f86223dba77cc731000a000470585670aae15947068f9b071a3ef47078fad0a5e38e46fd8ef912a2264c4e28f1f1c061f8c42986150c5618947da8fc89e3f0e3c78f8e069df314bc398838d1f7a383c3838a511f7e380c09f87e306ae212c1ae837510aa3be27dfcfcf0c5618947df4fcf8e620e3442985250fc216347df4fcd9c063f2e09f87e306ea0d5a7dec7d710c6212a7d6c5671c1a15942ab8021000a00047078fbd0c2a18ac3128fad12a2264c7df8e031f623ed46fd8fc99c0e3f1e10981769f7f0e3c70383111dee0ffc200867a9f5b3ef430a838d0e6228645288fbf1c023eb470187e3109621547944fad8c561c1c1c68731071e1f4c7038fad0fbe3aec0a08f491f8b38147e1c8971f830d943fb4fad8fa6212c42a8fac9e9308841f58f489f7f18547904fbd871a1cc442988510f9e1f8c42a8e03071e381c7de8951138a3c7e1888f1f1ded3ef65288fad80ee3cec18882d09f3718447cd4fa1800a00047dc817b1bf61854026852a9f37382c7cd852f1c1e1cc400280011c7237ec7d0895113263e7c701817b0fc6001400086151f593eee1098e069f7300140008fa7841605d27d0c0050002) (ReplayFast.packedGroup 6 0x1fd2437ceed104901f6308807d1df2401c7058e130d7e05bc707885d1fda3e7c4378e1110d618846eb86ad0c6e19c4476486f9c0e217435f88c70e6221bc7028891098a246c53f8951138a3dc47d8486f9c0e21bc1c6838f1f9921be398885d0d7e400c4374f9f9c26383c42e90071c161afc46385491c1a3e7c3d68707111e245c540895514761db416b807705a215941698793110a22ec6f34fed9df2384c707885d00fa401c70586bf118e05bc7f690051c2221ac3108dd70d5a18dc301872d10dd401e3538f94a00b23a403e5003905a20fc68d4fed9c26383c42e8e0b0d7e15247068f9f0f5a1c1c44789171502255451d876d05ae3e6e1888f9a9fbf04fc1be8fec9df3184403e8ef91c223f7c7fcc3971dd53f7e7078ef91c221f4403e88c70c4221647fe88209f63380c3888e549df3236403e4ef79f62380a437c7110e0501f6308807c881b1cb438141e583ca37e203ece0b00fa384c35f816f1c1e21742068e110c4221ac4378ddf0cba197c34286371bad377e7078e131c0a2244435885d1c161afc6ef8ef70cd61a8c45f8dea9def383c7098e05112221ac42e8e0b0d7e3e5431b8deb0ce222fa6efce0f1c263814448885d1c161afc6eb8de10daa19ac45f486f881a38444378d3d871a0e5c1ca8abf9c0e3b44701486f881a38443108e0f000a000477c486b90d60afc437440d80fa384c707885d081a382c35f8731157e0e342b188290c121c443158f9507da38144489003109637ac3ef88be87db384c707885d0e22159c6fc838d1f96380c1c78e0707da400c77b48299c16384c35f8e0f0ac60e34398885310a21f8c3ef8e031052381445f889106ca330c6758ce50daa1aa40b98bca99870f641c282b510e920a61c6873110a61f8c70187e10fbe1bfc428882907be21d43a4858d0a4920a61c78e071c16384c35f85630aaa3e5433d81e707d6377c414877f1c3120a670988291bde34f46618901067a1e0c6b4844519d5377e1c78e071c261afc4458cc30f06377c479890b1bb635ac3d08173093e30626efcde91a7223dc19e8d65088a339a661c7790e8a402422c4abf8e6201f47098e0f10ba103470586bf157e18ac7ca87111bbe401255fce0f00fa384c8038e0511221cc42068e0b0d7e159c3888563157e214c42887e30fbe380c45f83651a3a330c36a86a507b23fe42924abf9bf2383c7098e0511221cc442e8e0b0d7e2afc42487e30fbe380c45f83651bd633b436a83cd070a3f7c15882b31bf604ac0808b70a00f1cc403e8e131c1e21742068e0b0d7e159c3888b8d0c563e547f490059a36400e41787029fd31c446efc8410e052e367f48e071bf21c4430487311c26383c42e8e0b0d7e400c55f88530fbe023c7ef8ddf1bf62e3410987ab17a61acc3cf50039bf2182439888490fbe400a55fc831157d3fa66fc86091c26383c42e90050c560fb4047883b1ded0fb61f688a71fd140166fc86090e62401c42988510fbe023c7ef8ddf200a2e367058df91bf6040470986bf163e34643a28e87057a21d2047c5630aaa382c70986bf1f2a19ec68f81e7171a023c621877f0ef234744798d18a00f383c6fc87110c121cc4709885d157e1f7c41890039dee3f7c80190058f5616343cf50039c16384c35f8ddf1c1637e46fd810116ce3794743804700d614aa77bc5630aaa382c70986bf1f2a19ec6f681e71756023c63a877f0ef237ac4798de4957f1cc4381440d8c22103220bc0f31bf5103620b838d00fa384c7058e0d0f5a1afc010816f1f3e10347038397071e384470187310fc63ec47648853109637ec315900504263e5460981cd0475103603e8f9f082e103470883951c060fe41888ef6881b384c7068e0f111e21741c68e0b0f5a1afc2a48731200638142068e030fc63c74764884b0c560ff48028f95117a379a206c88f0e0e1f4c1b287f114a2294c52a895112aa25644e28a81147a2afc48e840d1fe1400e7cf8f6f2006380a7cfce131c1a383c447885d1c161eb435f90071f3e37ac8028de6a0071cc47098e0d1c1e223c42e8e0b0d7e1594801862b1f2a40343ef882f117637aa806ce131c1a383c447838d1c161eb435f884b200a379c45d88811a721c0c19e874119ce40261bf8874a00b1d143e682b710e9400e3988e131c1a383c447838d1c161eb435f885310a21f7c45d88290daa377e35284f30a4920a66f3874507be21d220bc07d1c26105c7038ddf1c22188442d88c91ffa20a27e9c13f1c05377e3088dde9d57402c51c4ddf8e6201f47098e0b1c1a1eb435f8e0f111e3f4c6ef8e050aca400c4628e031d561f8c36a86a50dba18ac2928849035a3fe629a88749fa7384c7068e0f111e382c3d686bf200e3aac7cfc6850daa19a42b54eab9c26383c42e8deb1bce34741e990049bbf21747068fd3111e1c1c7cf87d31e99105e03e8ddf0a92384c70586bf1c1a1eb47088621082e3aaa766ce131c22216c6c48d0f1baa375c3a383d310e501460288992882f216c3e88ea90e0e223c52e89511472294453f876d0fe2247416b84171c0a0fa418882ce9bbf01f47fc8ecd0c22384c7058e0d0f5a1afc707885d111e401c6ef862b1f2a347441d8deaa00f1a442b586751175377e7098e0f10ba34546f08ddf074a40163a288749d9b383403e8e13200a38148038e0f0fae3b341d68e2ea00f400c70185570aca)))) (q (q (ReplayFast.packedGroup 6 0x216437586e90dbe053c0048ff11f6609fc1b087af00520a944b38a751375001e44580071c060dd41f38f06800f135470888590dd61b7c00380051d6504fe26a8e110c42383c7c18ff511160c644a4894706fe1f0443840899c1202242a48e0b1c1e3834709888f00fa1bac36f885d0dd21eb47d940899c1e3834704807d0e360084705816f01120e3416d8e05112e0c7c342813f0cd219d433b85410a86230c26d8e07071e380c3f18e571096214c026851d127637ec11d821317ee30242d18c1a89b7225c2a4872309b63f5a09fc6851c1a0e3403e871b004215242b5885f1c0e0e3c701813f0fc6212c429893b1f5d217e44b8efb1c06136c391c71b0dd21b7c7f7876489b70d9437586df147a256452a87f6863f383c7068e05112e0e3403e871b0042382c0b7831f0cc219a433a86770a82150c4618f1f1c0e0e3c70187e31cae214c026851d1bf608ec1098bf7182e1684604431f9c1e38347028897071a01f438d86eb0dd21b7c2a4831f1c0e0e3c701813f0fc60d5c1ad884b10a60d7442a862b0c4a1fc452a8959147a1dac16c8405080637e42b2867a863f383403e8e0b0a92136c3488e47063d136e7078e0d1c0a225c03e871b0dd61ba436f8e0b0a9215ac77d8e0306ca0c7c46187df1102212c42a87f114aa256451e876b05ae01dc169431f9c1e38147018365112e1bac37486df063e136c4a489470f5621543b287f1147a161e5318a54863f383c7028e0306ca05bc70086c119d60f5c0db82b307090bae4b1898285b73f94044ce0f1c1a382403e871b0112381444b8fa5052f1bac36f83651d8e07b64e289511e450786109817e81f325744c040899c1201f4785871b0a92161c34280f903da1b3404488a3126a3d343048271004215ac33d80751f5102267858f311c0e138436681ed0d0a205c706871b1c1602243d58f4d0ad618240f0827d87ee0fd433d41e185d6115a044c4e103da08f420486eb0dd21b7c0a78007000a15241f7835d06ea380c1a389c5138e25444aa8a0f147225f43b28769112a09f438d8e0900120224014829712d224ec4b589a1137e078418f8b96811302247e285cb1bf614bc71c429784fa0024014896512d225b44b58a37134226fc0f0897710be1c8c14b82da92ef09f45cc831f863e0b6a1f7c6eb0dd2116c22a8f351472290417583ef12a225846fc8e03138a25dc7ee4f318d9a1a1479888a3126a1c6c3048f491e9b15043cf4f498ad605047a4867a9e633dbc70184d503da383437586df000e001479887ab128a2154759c31906ba3f324a5c5571bf103e67058e010dae18ac35285250a5e03e22c3ce0d00fa008470585491e9a381c8008e73129613842258e011f42264c4a889af0b0e03f408281031bf237ec03980b2929715247058e0d1c0e400473988a30d22222c38d86eb0dbe3fd47d08e011f7203f480787ab12962154759835d06ea3fc47014eb390aa4044701813f0fc63f2c1ac83f11f0620ec2798eb30a49404600380051e8e25444e2834b07c21144057879f0a8215aa807c71b0dd21b7c00280010eca28ec4aa8a110b96171c297856d0a4a401630a817a9feb1bac37486df1326254451c8a510eca1eac7fa894aa003074c0f681f71c0237e41068fa1020a265c1258959136539ce0108e7309c238047d0899312a226bc2c380fd020a040c6fc8dfb00e63ea617580b29ce71bac36f8007000a251c739885506ba0dd47e68e029f4300140008f9b841a05d27a6ce0d00fa1bac37486df000e00142a484d51ede380c7cd888b0d2240047a6885512961eac3b28a3912a227141a3834b06ba0f842288e0d0dd2152436f8765147225444c98e0b1f4238047dc80af1f513ee6002800104ee08240ba4fa1800e1bac00286e90dbe1d9451c8951138a0d2c4c98fa11f7204147a9cdfb1ea637e27a6cf6f1c061c6c37586df1fe20d747a650018d22222c706871b1c1615240f681f71c0237e42b581050a823f647d0c71b0dd21b7c3b28a39147625444aa899314223e8429785ca9e9b3d347f64ff18dd61b7c003800520020d1a779cef313893fb62a4900d1fe13d367b78e03000e001416b845107c20d2c7a689c49f6740343b24f9b9c1a01f47cd869303ee3ea62b58f1f8e363c7a7cdc4d512921eac798cf6f1c061bac37486df000e00142a4831906ba0d1c4e2895114721da416b83e908ad3c2e70686eb0dd21b7c70480050002382c7858e071e62381444b8f9b1472403c4a886411f653e6e44b86c11c02000c00085490eca1dac2df85a705b237e47b581eb1bf6084c066897b12fe25444ac8a51132e3ea47c14f319c161b0470086b91c1a1c6c37586e90dbe382400180010a9207b427090051f3639cc445900f0eca1eac2df879f0f4216441808dfb0fde084c0658f2714a139ce37586e90dbe252422a87ab07c23cc41f78a391c0625444e28e729f370d741ba8fed1c053c2e70586c11c02383437486df0a92136c8028f0b1c0a225c807876b05ae0b647cd8df89e1715247068e0b0d82380426d90050e361ba436f81ed1ede380c7f6835d0632222c34888a30c12403c3b2876b0f560b5c228879f07d61504785500f8dd61b7c806ca3d2013256452a87eea00b1ae437486df000a000442a86411296251c0bd87ab111626743b2896314853fb637586df000e00147e6c3471f6327144a88ef994a2) (q (ReplayFast.packedGroup 6 0x29e0538df88ee31dc470645699bf215a470645519c16154470640b1816237e23bec77d1c191dee3bd8e0c8bcb1794705456b810a1d342cb856a8aa737e42a98e0a8ac338346fc85611c1539a67348e0c8abb382c2ae8df88bc7178c70545e18bc2382a17fc74d010a102417f405582de02fc28280549c33386470242ed9c1a0bb470243f99c060fe47034e5d9c0e380c72e8dfa87d338141f48e06861f0c3c7034f499f3a37e2760cec11c19393e7048dfb1c9e382a38ac7151c1d397e7068dfb1c22397c70540d39c22034c6ff4313802a004c189858501e93c2644b8f089e6b005477d4ddf826a05d46ef81549e6304d47cd4f2f8ada15f4704871f0c46144a1cec3a9073a0b0a078c0f11bf50e861d083b105853c8e09b83691da23c7e730815a9e170da40f68ed09df70c241684ed184f204dc3e98369068d258e4b189909d8f0d1c4a8c9c512a2261c0ac43b39bfe0ecc7014eb7896623b433c8236833f067c6ff4c7591fe23e46d7876118e906460c88dfe9287250c7094eb384f2225c4cd4e7392c62812730d00b130d0ff670183fd1c0d391e09a815502f6377e7cc898686af0d5c7014d25807a04d4675c20b02ed0c4618083111f7603425ccc3a11c052e5e3b887cc971b04d402086231ee528de7de8e10937f005418682d088b7116c70249bb831209da4d0c38d10a503ce6fd8177041203ca4cdc7d3026e0da43fb89979de60d224bbc7d312db04dc1b487f712d700445288a6f129d25a644984c91735212e4258e10892f125c70349679eb637ea4b2c3911a4921264248e10909f213c70849618e3e143a1acc3591c0514b62968e0892bb1bf446487c58f8a384a254c4a91c0d25661cf83af0585116622c8e0492ab074c0aa4949807a0042388c7430e8e1e12177c6b10d5a14920b1c0330e22140a05dc07705de13ec38880bb003e1c0c3c4868f02c618043ff861285fb381417e8df892831cf43a387a091bf0c4c7be412d825a0ae409442078102071c16941fd840e19940fe44cd802e0074059429d899a0a742674895869a0ef2075c0eb01ca007a437c38d071e3f4c42948518c3e21bc7044049809201cc00f435387560d4a426c84d0e0221423e2c7c50f3d21be30a86210a5a1cc63988e1090bf13c42b6850d007e16146fd4853871e0e5c75b8e0290531504358867a8fc706840d284e48f5f198c32e872b11d91c8e3ee88148c23153c2bc85468aaf00cc05a82770aae1b3433d4567838a071c16a44ef875a0d52052c0a5038a081226dc19109ab0f440da44958292071c1ac440d8f1a1c0a1f7c3ef1be6240c6f243ef922623f46f443ed94f6269a1bfc3e105a50dd605d8df886c3271453789d6863f00f47d3430f861e37ea18cc8f511e6364216dc209045a08946fd8e0100e203fc0664297865a13ba13fc4951c0d07867308dfa80fb05240a5867a800f3824003861100f904fe3ee8702811f2864323407d80fa382c0b78e0f011e38443108859027e384c43586bf03c238146ef88910d0a1a446f541e19c1601f4707808f027e384c35f886b1c222164310871b02de1c440f090071bae1ab431b81f78c061c0a0f0c7111c16384c35f886b1c1e384442c81e10b1a1e7c3bc877503ee381c4648ded0d46378a0fbc58d0f5207dc70183751da20f9c24c845283ef19ac333833b0fd210320f0ce0b1c261afc7ca840d1bae180c31b413f9c22216438d85671bf204fc1cb8e0711be3ffa09fce110c420014000813f118e21ba09fc7bb000a000c0008ffb0f3e0c042b685911bf60404067897f12b2265c7c3408f9c1e01f438d8e0b027e384c35f885d011e381444887110ac6395470182970e061f7c45f81e11052401c4168dea83c3382c70986bf0c5620bc7ca8dea811f023c1c68fcb1c060e3c70388e9027e023c304807d0e3620a431583ec811f383c09f8e1310ba382c35f807d0e361c44047900720061c0a047c07d027e159c6fc87110e362e3431586251fd2023c3ef8702827f236403e871b1fc6382c2b38fd51bf1042e4b189ce800f184400340898c2a2154327402994e2286a004c4d51c0d001e7068e0900fa152470780071f3e0024702802911b23fe47084029912e231c37586e90dbe001400088d91c22188442c8e27201a299c46f876b12c2381c7b5899b03c237ea004c8c71c1e0024708862110b234f47fe8824801323647cf40079c1e3834704807d0a920224708862110b2001c70286eb0dbe225c38d86e9201a1c8c3b2876b1c0e1eac16b82d91ed637e46fd807705a2084c3cf83010ada3d92003ce0f1c2221643108e0d00fa1ba436f8e0b0a9234f40038e130d7e1eb444787651476255450d864a800f383c706807d1c1615240038e0700121a1434986911ce50026703807d1c2221643108e0d0e36382c0b7854900121ae480080290cd219bc2a08f4d0c6e1eac4a0893b126a14b41f78d1300a60dd41e340299c0e384442c86210ad600a44c989511432192a014cf751eda38041048213021637ea004c07d1c2221643108e0d0e36382c0b785491f06265c4ac897f001237e42b58fc50cd219bc6fd86371c7500264c9895114a21bac36f81f71e5e39ca003ce0d00fa152478f80070d0a1a4c09f400789aa01f47088e0f10b2383438d86eb0dbe382c2a4856b010a07dc00380091c060dd41f3845105ae3fb2004c71d0e42) (ReplayFast.packedGroup 6 0x22be70688af1c251f063e08e12924b2494709492f925e384a270ce131c02138470248639c2638444318e0e9153384c70688a91c1d22ae70988ab1c1d236e7038e1311b638423ddce130f76383274ace131d2a381a004ce1300123812721ce431c251f2e70987cb1c153cce7998e12896b12d470340fb81f637ea366ce130d9a3802315ce090c56384246ec8dd1c25239e4738e108c5b38243168dfe845f37fc1178dfa8c5f37fc3178e1091d723ac70348e19c0e238470946cb9c021b2c70542299c0208a46fd45818b02382a364ce130d92382a31cc16f102e141431c48c591de1fac204874d11892306477874d08122302309c14f0fd6184a461c74d08121fac461426b84d63802070c0e11bf5036e06d8dfa81bb03746fd426184c2380212dc25b1c0109be1378e0084e309c47004127817e021411e8126825f08f42cb80bf025d04c60428597047a04c2096c23d010a165c05f812c825302fc2cb8085047a04a2095c0bf0b2e02140954e87817e02142cb8e868bbb17747054e75810a165c73a41199c0204646fc410f9c02043c6fd41239c16048c70045d98bb2382a057c0af1bf102860508df88bdf17bc705411f9c02382c08f8df8821b37ec0868e0a823737e408d8e0a8147028c6fc40d981b237ea088ce0b022237ea25cc4b91c0d12fe25f8e0684070214204823d040508160a7808508120812100c409029e08f410047e9902e0cec3f587e8880f1174204833b080d147e28f8e088b17162c6fd45938b2637ea28bc5171c1103be0778dfa8b1b16347044595817e14142cb859481db03b46fd40e381c637ea06fc0df1bf5039e0738dfa8a43148470445158a2a38222bece090afa382a28cc5191c11164670485911bf515e66fd85791c1515fe7048e0b0afe37ea2bdce090af6382a2c7ce090b1e37ea2c1ce0b0b0637ea07ac0f51bf50d6e1ad8e0286ab0d5470144bb8976381a73cce131cf2383207bc0f71bf5201e4038e0e8c0f181c707416182c237f23ffc7ff1c1d203e4078e0e9017202c707460b8c16383a307cdfd0c1e383a0b6c16d1bf918363068dfc8c1318246fe48139026383a426c84d1c2114ae2958e08908b21147084847908e3842420c8411c2120c64188e10906f20dc708483f907e38421d3ce11074e37fa1e0c81702de0cec22e83c0896712cc7034b99973238420cbc1971bfd06760ce8dfe877f205c22e833b077d0f0e40b816f06760f0a1e3c16f08ba205c19d83c6869b0d3470144938926381a253c4a71c0d0e9670883a51c0d0e8e70383a31bfd0eae7038dff0756380a252c4a51c0d0ea670383a91c050ec670883b11c050ede70883b71c0d12be2578e06896312c47034183830637fa24cc4991c0d25164a28e129c8b39147094e399c1238e46fd41099bf604246fc42279c0e38041138dfa8b1338242c48dfa8b0b37ec2c28e0a8097012c6fd4043808637ea026cdfb009a3822293c5271c110f1622e881702de0f120dbc16f047a06da1dec16f08ba0cec1de4383867610240a783828713053c3f5833b071106be11e816f029e06ba0dcc23d029e06e20d9c16f047a053c0d941b582de053c0da4387867610243f5814f070d138e70984e31c01136670084d91c0d137e70284df1c01044e70081131bf50c161828e068f931f24705411d9c0204746fc41259c02049470541179c16045c6fd41219bf204847054307860e37ea74dce0d1d3637e24a3c9471c25205640a8e0e9d1f384c7478e0c88af115c702445588aa3812229c4531c091e0e3c18e0c8f131e2470647778eee38323bfc77f1c191de63bc8e0c9d6302fc2cb80851d6102ae0558df885cb0b9470242e985d23832171c2e31c190bc670282f11bf10b7e16f8e0485f3381417c8e0c85e738341798e0485c30b846fc42f59c1a0bd46fc42f79c0a0bdc6fc42e785ce37e217dcdf905f6383217ec2fd1c19200e4018e0e9003200470743739c060dcc70243799c060de46fe437d9c0637f41be8e0e86ef381470783771c05399e7078e671c050dbe6fe836f1c050e1619d87eb08120e120b4c1691bf920364068e0e887b10f4702444f889e3812223c4471c090e2e204814f0fd60e2a1c0ce05070237f2222c4451c0910ee21d8e04835b37f40d68e0084ab0954700426984d23802133c2671c0108861108e0683d738046fe81eb1bf106866ff8dfd034238027b6ce011f2e37e212bc2571c0109961328e0083e338146fc81f11c013d6e7028fdb1bf91b4e7098e010da6382a08ace011bf604547054e159c0237fc6fd8e151c1521c63f5881710e1388e7088e051c46380a29ec5970a0a14f2292c5251c11386e3f58e1a8bf317e470547278e4e3842395c72b1c211cc63988e088e531ca4704472d8e5a38223ebce0f0fae38421d9c3b31c213cde79b8e1091d338444748e069cd738447358e028c6337fc3188e10877337fc70383b91c210fc670283f11c050db6702836d1c050e7e6ff839f1c050eb67088e07075a380a1f3ce051c060f9c70344d789ae37f27a6cfd31bf90d461a88e029c57381c6ff8e2b1c051e063c08e0c8f0f1e1c70647858f0a38322fbc5f71c1517d62fa8e0a8ba3174470545cf8b9e382a2e9c5d31c1517362e68e0a8bcf179c70545e98bd2382a2b2c5651bf1158e2b18e0c8ab3156470545558aaa38322a7c54f1c15156e705855b1c19))) (q (ReplayFast.packedGroup 6 0x382271dce091c7637ea7bfce111fce38227bece031f16381a7b9c8ef0b2e401a03ec07d1c053dae47785971f293d8e8018e109e3b38447038f1d1c053d066fc8fad1c1909f613e8e0499873ee470047eb9bfa3dfc70040079bfa165c003433b86761fac20488ef19853b0e7618e0c9deb08f405f8f409ddf3bbc70845058a0a3bd27a2cf451bf13b266fe8e031d92384275dce111d7637f272bcdfd1cae380a79dc23d1c22381c0b78f629dcf382c7008ee71bf1016e7008dfd1bf2016c6fd4293852637e2783cf6b1bf53bfe7038e031dfe37e272dce051bf2396c7034ed79bfa38346fc84091dad3b7e7038f071c09394e7028dfd1dbe381a55fce05157e37f2724cf3b1bf138be6ff8e0b1c92382236ec23d11de165c36e425f84be380212cc2591c01098e1318e00844b380470382251bfd08b66ff8e07045a37ea0c9c1931bfd088e7008dff044637ea36ac8ef0b2e1b5236cc8ef047a1b6236dc23d11de165c36d48ed91de205c22e88ec846b08f40b7845d04691b5e11e85970dad08ee0b7845d017e08ea119c23d02de02fc1194239847a05bc22e80bf04711b3e70586cf1c251b4670986d11c0124ae4958e129243248470944ad895a381a115ce07045637fa10fce01043e37fa46bce1311ae381a469ce1111a6384a46ac8d51c25238e4718e1091cb2394703407580ea37e203fc07f1bf501ee03d8dfa80f301e46fc43f39c0a0fcc7014405880a380a201c4031c050fd61fa8e0487f7381c1fd8e028803100470343ff87fe381a1f5ce0707d638121fbc3f71c0912ae2558e0681cb03946fd40e981d237ea06bc0d71bf518a670886291bfd066e0cd8dfe9087210c708483d907a384241ac8351c2118f6282881702de18f2313cdff0c4e38220ccc1991bfd062e0c58dfe8c67141440b86328c6f205c0b786368c6b05bc28286348c7714140b788170c75189670486251c2112de25b8e0690eb1fac477887490db23bc40b87eb10d921ce477881710e5249e4938e12926324c4709493b9276384a41cc8391c2120ee41d8e10906720cc708486b8fd6205c477886a905f20bc708482d905a3842714ce031bfa38bc70747d98fb2383a3edc7db1c1d20264048e0e8ffb1ff470748699c2221a470943719c1e0dc470148679c22219c707437b9c060dec7074035806a37f20f7cdfd03de38020f2c1e51bf9079e6fe81e71c0907e66fe81f91bf1078e70281e31c0110fe21f8e0483eb38140fa8e0083e738040f98df883f738140fd8df883d338140f48df882cb05946fe491f923e384a49ac9351c25228e70288a31c25228670988a11c1922fe47787eb081222fa44fce13113e383a452ce0f114a383245ace0d116a383a3fdc7fb1c1d110e2218e04915b381470988ad1c1d22e670288b91c1922de7028e0d116e383a453ce05114e3832220c4411c0902f605e8df8817302e46fc40b3816637e205bc0b71bf1052e0a58e0282930524701413d827a37f20c2c1851bfd06060c08dfe832b06546ff44519c5237fa0a3c1471bfd050e0a18dfe827737fc09d8dfc828b37fc0a28e02846f11447024231847a02fc22e823683ff08f40b780bf08ba08c2042c14f010a08f40ff41fd829e0214204823d03f906260c48dfe835337fc0d48e00834b37f40d28dfe831b06346ff418f831e37fa0c3c1871bfd057e0af8dfc836305bc0a7823d03610ebe6ff83af1c050ed670383b51bfd0eee70883bb1bfd0c5e18b8dfa90cb383c4328e10835737f40d58e00834f38040d38dfe805700ac6fc41a39bfa068c6ff4045808a37fa016c02d1bf914d629a8e088bab175470545ed8bda382a2f5c5eb1c1514ee29d8e0a9c7b38f470547e79c1a383c7298e108fc31f8470847df8fbe38423f2c7e51c051f763f38e028f9b383c3ee8e028f731ee470647758eea38323a6c8ef0b2e1d343e645d78bae382a2edc5db1c151f0e3e18e0a900b201470748119022383a3b7c76f1c191c2e3858e0e8e2f1c5c707470f9c1e1c3c70647738ee63832384c7091c191c4e3898e0c816b02d46fc4f6f9bfa3e2470240ad815a37e22afce0b0abe37e270ece1d1bf100c66fe80311bf102a60548df880ef01dc6fc4033806637e2039cdfb00e637e23e3c7c71c251efe3df8e0c9dd73bac70945778aee382a3dec7bd1c15146e28d8e088a3b147470445238a463822399c7331c1114de29b8e0880a7014c7044047808e3822294c5291c1138de71b8dfa86170c2c70343159c0e0c546fd4eb99d72380a718cdfd1c62383a0a6c16f0676053c0a645398a72382a70bce091bf6385c70548bb91de1d343f588ba917b23bc20487eb0e9a22f2299ce0b0a66382224dc49b1c0d112e2258e04886b10d470244ed91de08f422e84ec927b24f4709493f927e384a224c4491c0910ce2198e048947128c70344e791de117420484e684bb0974700449d893a381a494c9291c2510e621c8e0489cb08f422e840909c913a6477823d08ba102427444eb91de1174204823d09d511362268e0484e709cc700426d84da3802269ce051c02134c703427584ea380226ece1309ba381221bc4371c0924b64968e12893f127c70349239246384a49cc9391c2524ce4998e1289431284703427784ee38022fdc5fb1c1517c62f88e0a8be717cc7054937926e384a4a6c94d1c25236670988d91c2122ce70988b31c09) (q (ReplayFast.packedGroup 6 0x1b046298e111f3a19743528c4f0b32167c6258ae700da1d1c19b88ef0a7a04bc7bf48958cce19b40a64253912a31441298c570c863e8279dc97114e226c22d2c6910ad5037e06f80d9003d094e2d282530d223cec629889518a218fc7d04f3b84e21b74498425384a63cec6ff42538b4a03f42a481d304ca02b404d897114e226c436082529e770f7c44a8c510b4a01a42798c4b0c7e314c13881b902d122562d28f3b189e225462985a11f4137fe62c8dff1701225634286a30dae09c22d2cae7112a3cec62785a51f412256573889518a616ec7d04fa78d22251a44acae7112a313c2d285ab1896315403687470a7a148c396852c9f4b00c4149489595ce1a1444a8c550b7a3e827cfc7db1de922760198048912b1a943c688948b6f004c00c80b2881b31342068c550b6616dc6298ae71c2209c2206cc4d0e8e10343528c530d8216d4573806904ca14f42c784fb1d0e01dc1ba440d8e8e313479d8c5100da14f428b8f9f18a61afc35e86bb0d8216d43208ae718ae099412d892f124a2e045da8c5918b621e444e840d101a37fe6ff8c36881b0f7c3a384f909f6096c132853d0a3237e4438801f01b215147438fa500ea10340da8eba913b06ec1ef874709f213ec12d833704ca14f428c860d0c1606d44388fa50256152c0ed8217113a26b44fc8a769f4b0dd400e819f106210327cfc683112b314436a8895126a24ec4958c5918ae21242ff87d70c261fb40b48c369e771aac79d8ae71f3e3e9462685b70b6a02342a58c5518a62e0434486d50f753e962798fa51e762b9c7cf81010d56312c2dd85bd0a6216c46298c550a42147c2c48c4d0d0a3dac2b5893b1dca315c38185fd1f4e007c03d867b0fb221643ef4fa78bfa37e40c286370fcd3e9679d8ae71f4a312c2d884ff18993e960178f3b15ce145427b8505189a16dc62a4f9f80663cec57386ab1f3e313405b85b100e6151462585950a293e7e7cf8fa189e6312a7cfc6ab1e763e7c57385bb0b7a314c62a825f04d22ed4059807301821e546144f9f95ce040c08280730d82314c36b86850d1202e279dc6ab1e761b046298f9d8d061b5a7cdcbb5047e2e0279dcf9b189614c4290851f04e2314c79d85ad0c8a313462b868b09fe13f47cf80d91f393e7e34580691d0e028c7cec01f0e0637e43fe4f9b80d6145413885051e77315462985b90b66312c2798c4c8b2f1cfc2cb4f2f9896313c40b8c509deb1f6433d47b58d1a184c40347b18c7218d446786af04262ed214fc7b1053e1ed275bc5fd0c6539c6746804b0789384e47a8c589c2331546268dfd0b3a1a1c6278e0f8d4a1b5a706c9530021382e79985f89c0f381c0084a6b94da29aa703ce7112a5380e3578635033137f662a8c4d18b2267e3ae87868a47267c0268ea1008e37f462b852318a21884321873118961a0c7018519189e38241058e070d522ed2291c99f009a3a8402385210a461a8c62786830bfa18dc7018e071c13097c1388bb501862b9a703c20b036e1b645da83d107ae08e41198c3711b63cec0e68a371e6e0d9411b4e0384d206c41a74dfd933e013475080470032004c1ef81b704be09c41348bb515ce02cc5c080c30202023462785cf1899267e750804718a6267c628863f0c82312c62b874907be06d41a78169170230dc6fe8875100e31646ffc42308b537f6629899f18a23a84023864118ae0f7c0da834f0c4237fa4cfcc531bfa313c34c8ea1008e148c28e8c4b0b42191462b83df0bfa06dc0da834f02d22e0461b867f1c0618dc32e866b05de1abc62d8bb50376381c3638a2914ea267c0ee842318b224bc40385f11186156a703c8f510d6201c62c4e0398a61474625864518ae0f7c41a8c5b1c0623d447f8c5918aa201c3a288749c07314c75080470c8a315c1ef81b5069e37fa700c92f08b537fe3988c531bfa313c46c8dff18a2147462585a10f8937fe43187310c2a14940b48dff125e1eec62c889708b537fe6278c5318aa169c2994dfd8a4214646fdcc510c7e312a6fcc1610c02184a5cbc01112b60564522898c9377191462b49598ade1cb2477c6d70dba1a943518c4f18a2167462a8895925624ec62d881918ad21be19b8ef4902f141c29243139bf60c4c70543a19c220e8470147af9c0226ec6ff47119e5e382a1cece07073a380a11ece0312b237fa05fc8ef047a205c05f8eb6892b125470143539c0e37fc1a98e0288bb21bc6fe416f82de117444a44ef9c22381c2778e028c23382c3088dfa89ab23bc22e87ae85df0bbc70444098e22383216dcdff05b6381a0a7c16f029e135214bc8ef047a102414b41639bf2058c70647e39bfe102422e87e31bf9165e4778597172d25764ae8e0a8aaf384c70085571bf103ae0758dfa809337fc6fd80491bf1217e42f8e0a8e47383c3918e02814b053c20480a4899b13346fc48df91be37ea26dc14f09b502ee6fc80bb1c191f163e28e0a9f1f3e3c6fe4e059f7e381209fce03027e383a72ace031caa38420a0c1411bf93b3647788171d9928de7078a371c2534f67028d3d1bf93e5e6fe8e031c223ed47034f959bfa38147db8e029f2737f47088e031fc238127c5cdfd1c0638447e58e049f1338247068ffb1c253e1e7c98e0a9ef7384c7088e0b1ef637ea3d3c7a71c1922c67098e05116238327c1ce031bfa381c7ef8e0e9def37ec6fe8df91dee) (ReplayFast.packedGroup 6 0x10c0db44fd89fa094c35c8f331299147e70f841689fb09044928dfd1f4209040458c4f09fa141c62886ad1d6e20d227ec52f0a45090627e8c5318b6090447f865918a909062a68c4b09fa314c4dd85710a9a13f4629808b04a60f7c12085f900d215fc0dc81b7069e062c7cd42418a9a312c0458c4f125e147c1ef857109fa314c1208fb315ce01a40dc45718a9a13f404582530ae2096c2fc8f330cb3153462584fd18a6316c47d87b48ae3153462584fd18a6316c32c85708f6b384c62b47b1976a022c62782531852032433fc11501ed15c62a68571101e13f404582530cfe27fc41c87c48cff094c7994571976a153427e8c5b04a619fc2b88485090630a42bf8f33187a27fc1e9828d078a06422b8c67f0a9a13f404582530afe3ccc2fc8f510be2047c13285710d222e040d081db0cfa22b233fc54d189613f46298c5b0cb3094c47f88fb18aa315c3e18e108ae313f46298265170219fc12981150a9a022c6278c5b0d3e1b1c5138a7b141229e42bf88cd0cb215c43d8863b8cce18ea3adce1f1c2919f62fe86128a9b13f46298c5b0a9a23fc47a88fb18aa316462b874707be21d443987fb100a16c639587028a9b13cc27e82531e66022c4ff87490bee01ac2a685b104b6313404582531e6613f42fb811f1702024462a8c53189e316c34f867d0d8e28ac5268a4b053e1d6c08a853f144e29ec5048571007e29e44d380711ea2222c4ff8a9d15362ed40dd83df0f6a06d40ed8219115a120c4bb8871076630f23dac3df034239041098871119d16c6129808b1e6613f42fb82650a9b022c1298f3309fa17dc03587a5065227fc62d85b1170215340e081c7176a311c23e830f07be049c0dc81e48b6313f41298f3313fe314c62d808b047e2ed41ef81b70312062c61e8c51103e0e6a2a6c08b04a63ccc27e85f700d61e9419489ff0e920a6c2a68bb507be06e40b5816505160b0c185820f062d153604582531e6613f42fb806b0f4a0ca462689ff1ea231546298c4f18b60384093854d145e293c53e829f0b6208c4333866b0d2a201c3da88c31edd16c60458c4f0d3e12a4466887b188d153629f867d140e153227ec08b189e316c34f825309fa1b4c36488430bc217ac2f68c4d1bfa315457380bd0a7e24c41918c570f4a1cd43db8a4714f6282453c857301862ed40e08231095e16c4467484384a613f4364808b1e6615fc29185fd0c660e6a075c1430116094c2f3855d09fe2b9c07f80eb1d1a01ec20b480f9896022c6278c511e5e141c39840bd95ce02f462644fd84a613f462a85eb0f8615fc29186a3101e315c42d885d0fae1cac2fe884b0c6a0642407c57f0d461ff44038683101a1b641348dfe8ffb0f7c43a45238116148c34bc72d0a5115fe625808b189e147e6288f2f0a0e1cb227ecc5b11e6316447c8c57100e022c3d58c5b11f2315c435839b8e561e7a14dc6fd0f3d041e3cb87028117022c4778c55020e315c14d8c53121223fc1ef8c5918b6201c4358875106a1d246fd429b8116094c2e785dd0d4a1a0c36c8c4d15ce09a405ecb81011a02e605c80150179041e04588ef18aa24147d488f910b6217462c8c5118b61f5c40788430e05022e129808b020e312c14d8c570c8621643228c5118a61aac2fe85cf0da617743198ae70e2a15fc28180ff00650a6e0838c4b01160a6c4988c530c7e314435585fd0f6a18dc151c34f03163e6c0d0429b820e312c04588ef04a637f47d985cf0d16314c7a8863f0d62314475b85fd0a3e184c27e87fd0e05041e47782530b9a37f4045810718ae0f7c3a48871100d041e12985d518a6022c47788550c8227fc62886b11d6e1452045c8ef04a6041c04585d511b227fa045c10718ae0a6c04585fd11de094c625864518a6173c36986cf1bfa184c456880f03ae140c5c081fd00650a6e129834f006e2e041518c4b0c8a314c2e785dd05350a8e5c082530b9a176414dcc4d15ce023405e41078116218c417883b10723e8c35588ef04a637f42fe868d0c2637e41a78169186e0d5c75f82370aee09f2045c8ef04a631447d48c570116312c31f8a28811731447d48c5710c60f7c4778c5504a617542e685d900da314c6268dfd15ce1a5c33e891f0646316c7da86c7144e28ac53d8a4d13a22614525808b187a1edc12982a105360a8c083808d170209541a78bb5036a120c1cd408b98a6313433e82530d2e01b45738fb50d8e28ac526898506460e347d682a3020e02340458b81069e06d479183b29f6b09140dc834f17013eb633e86970d8e28ac5268a4b0f6d3ea612986430c82314c2ea8c4a9453314c2e789311bf923be4778fa9124a316c4978c5910f2094c2ed8c530d361744626867d0bae312c7808ae707be18fc62882410d8e28a453a8a731f661aac7d64fb3869e05a46ff4fad95ce314c1ef8c4b0c7e314412085fd189a19f47d682770d1e184c40588630ffa203444d85030c6e30dc00b81911f5f0d8c1ab4fad989a2b9c12a818b170206d4046802b01790906122824117022ed41a781b303153ea612985d70bb623bc6258c531c271d14708c63f18a20f7c4398875106a201c7098c5a91df094c2eb8c4b18ae176c3228c528b63206c61e440d8082144a129c2531f52313c2d8840d189516c64778253189a16b42d88e109f5323bc1298c4d0b36167c708cc5304e22b9a477c253189a))))) (q (q (q (ReplayFast.packedGroup 6 0x1454427874911b2041c43a871482db05c428c851502da3e2c515838f0276067c0d08c3d806e007c54fc6b301ce072c1184a2b8a2e14545158f25109e236c3a48a9e945723a45154aa3947629c45084a2b8a2a213428b8aa3145530de2c6867a945730dc28c8037145530de0b685450b1a30dc0e58eba986f00242a284b907d63aea5c0caa3109905b628a851702da3cdc792884f0e9238a47a6835707b221d446c42a19d820b420b6c51502e205b41c782a1154f23a44264aa387be2742150c74905422a7e3fe8e40953b21d47204a298e1e1c0a477c4cf0ba905b615081710a2e146428a813b033e06840d286b30d86132447789d1095a128c5048d29067a333c0b5816d172a07641494a098db617524e8c84d1e4a1d2443a87d691df132435983e309d223bc118859091df1b0c33281cd0db234a2150c5150a2e0a8447781711412215443489d1071e236c79287e114512a6e06880d501fa040c080806f1d8607ac0594a8b85ce0b0a525c6ff058a3a3a514c13906ca1f4c13c85190a5e01b40db8e9514520f841a489c7139e29c44f68a1b14b619443fa87f30d721c1c44587bb1ea128a625c86b3044200dc5148a2b82c2007a514c545144f183433d49d18a2a145c15085190276067c4e8822d034204ec1b2816900da146401b834f0526076407f8ab3025217624e8c5150a3204ec0d0819f141221a428b82a106ca23bc1f18a070986289c4948933127a24fc3f18f2513a20ac419686ff0d820e143c185cd199633343ae8cc6944f05a46624a098a2a145c150836511de05c428c884d0d62236c1c783e30276067c0d08a070a661b047ce89d0940f073420349d182d233224ddcf850f41269e37f8f248f673a5425c41718a2e14543d981710541241e70f801e83db07b41a3480b8062007a151c6830c250a863eb8863109d05c640582a302e21ecc15085170a2a190446c890692a30da4768802712a126160ac8977944a263a483cf250dfe1f3c79b8369026e3b444e689cf144a27b44c78a5b02b239143fa80270e0e210e2b28ec10f11202e30682a385421ecc0b889070f9e3cdc3f0861304f201b428a851711de14cc28c80370d8219040d081391bf213cc0b4834f003e0a8c46c880b10863afc1a38b871976273c2da89ed1612296c13787f3083e32e2421c03d00de04e413c86b909c225dc4c28011134e222c72187070fde29445378993138a330c0ba834b04b6210a4d3c45b059211524c2ca9f0b6a16cc5458aa71d0e02847004977807a04e413c895312b629c45228995139605d41a582091087084c421492b92b600420b8c1710f66145429789071e6e3b444e38a711436194442a82a2920f1ecc28b851511b23c92477c8d30fbe3c9241cc9c9068d05c601b860900da1ecc29982a10a2e146428a852f02d205841a784f909e6183400f85450546215443486511432286c5378a71138a294c46c8f250f9e1f7c79b880b02e224ec49f89310d4a1e0433d8707039e1fbc44b845482e32a8c6608d0306ca20e43598bd3033e084c0b881b71d2a0d2c421c3e1097120e62a2867b00ea152c3dd880f9c861e02405c5450b1e01ec33d47b38a2e14543d987b58f6a3c923ffc80b0e051ed627c81068f6714cc35f87b30fae217468d87490ff91ece35284cf0a651ec60f880b88d9f0bf43c446bb82d20d5a32cc0770169179e17687868aff1c3c3c042a18afa0a8428a86bf1a1e15c635284cf8d061b52150c51505420a8e46c884c85432364150416582ca057c00f42a190d2218c28b85151e4a345c37f87df1e6e1f8429982a1099e1a9449f8931127633cc151846508e215043428cef17a2073433d44cf9a2e343c36084cf0ae224f4679846f0f2a321a2b8cd151ea213841b28897197e1e0c2a6c2810709133e499892f19e6344423284710b6633bc5e88d010d6607342a086910cf50a8628b85150b1a23a44268f1d1e4a345c3a487d70a9a21a41508d0f0d761b044678e9514f233cc53d89ef053a0d9465f8385070e0a04620841d02d62e2a150c7d711d2345c426893f126224ec6798d151a2221e419088cb14f229ec4f78a4705461a1436b84cf09a2225c15087b28547344468a86ff054634022a6c6bf10ea343c1ee86d519e61a1c47b8d148a4704ac73444fd94f629e2151c75d0f01078646d884c838b3a5473d418f89e2187c020850c81d70f4c3a48874817b03ac62880bd18a60214120808b189e094c320863f0d86315c62581a90e9221cc43a8837101a201c6ff826504aa2b9c5da80c31d1a385400e819e817b0214120808b189e094c35386830db209c41348e09017a07842f08c4a81d703ac04282410d061a3c3468c5318b237fc4838c57106a21ac40640eb831e062c2fe82410d5a02140458c4f04a603ac62986d904e209a470480bd082e17842a7807b0cf6148c31988e281d7062c12086ad010a022c12986c303521ec40758c57106a21cc319873b1c5d03ae0428241121e1e4c62a408584820214490891f18a6315c3208c510d1a17f40758191030a071430988ad0ffe204c7d78c36838b0904042892118a6247c62b864118a20a8c075c241010a2484629891f18ae190462885fd0d5a191462582530c6a14ca042c2410116094c27e8c5312561b4c3678dfd0bce2b9c7d9855d01fe07545c081fd010a07040e381c501ee114c20b80eb07ae) (ReplayFast.packedGroup 6 0x3c2048c0bb02721f4c13c8ccf0a6e05b41c68951029e1964080854b01223d6c3f5836503bb20e44b9409189e625440b685370176333c4c0814f0cb2152c1d2813901223ac409582b109b207741b282d9070a30e20eec7070fa609e41c683e9046e115c1ae888b03d902464a8816d0a6e02ec4c0814f0cb2152c08083a50fa60e340ee836505b202442a68aea83bb14bc2b6816d0a6e02ec667898112a2053c32c81010a962a3428a851718a6186c09c87d304f20e342698a8b0696152c55d81bd09a62cbc2c688e916a621ec4688a7d14f228bc53d89a513de077414e86bd11de2d2a545c101027209e44e389cb14e229144ca8a1112b6170c3da86b9198519664a8816d13020e941db80bb0272333c29a8537071a13cc0f580330e0e1f4c13c8659023a3c54161886706ca225c0f6465980661962544c867197d254605d813902da0e344c28951069e261405d816d13020e941db8ccf09e6040477285350a6e05a45448e871d621e12544c7d3071a02441b284d305e608dc22d8e43094a2a2c13b4091827209e41a38ab316162a244e58091148a256c3da49858a2e14644c24c538a9604045a48e8702560ca447487a0930302ec29b816d029e15b40b6838d0176333c4c08519006e0584483498182721f4c13c852f007a084c0ba8999132a29145388a151302271c7688347069600dc1ae836507c23d6c629898f80e2263a629c0771e923314629823699d30aa415b83bc82833b9430681410fbe1c0a667c0bb0a6e05b4665c3d1036d0c7e01e8071004a0c7a664c56d0b86040c2c84cc780e602da662c3750166152407e85c2997f0bc41614cbb9c863a3a65cc68f0c2532660138c9885f303f408081f109990bce17982f9058532660ed8f22990f22044614c5b80660a4a4c7c1010199060e3528f9c817705b41d983b90a6e0e3428c8183031202ec4c780370342241c107829302061b042a5812915aa2b3c3528c578d0a1b5a05dc16d03060ecc1c68519017606844c7c1371da20da44e68a25131e05640108027052502ee0b6818903060ee41d385370a3206e43608037017639a42b18105120e083c0948e0f15a902ee0b683a70a6e06e401b81830a32241c0b683a70a6e06e401b860d0c121b040c481830772083c0818ee50a6e145c28c80bb003e04a4381854501022b543ef86a50cf52e0646d894495171a944774a4b87a621d2414c031105128ae03b8f1705a60c9417383a093ef00c472b499787a20ef24a4ceaf138d219e1c082f70515214e03b82d105c22a2a17dcf851e2d0bd617a82fb058520a67b782fd06e91ed6038894886ff39bc1ac416d89f605b20b8c7d306d21fd20b6c37f02da145c28a853702e21f5c4278867036905c60b6853706fe05c428b85150f6a20a41c788531e6e213c1ec81b4905305b41bf85370a2a23a44268829132d27464fc89f69053145428b8b808f6b05b41bf88290a2a145c3da499790d206d2414cf370fc2163e0a685898cca184a1bfc16d02e2145c28a8a2b026605141bf884d1e4a1f3c3ef87d71052000400180270b12310479287d706d21f3c426885504f208941ef89d11d2a12e473d83e10692273c4f68a5b0fea39143838a4a8b1321540a283690286051c00e81330a2e14642b68c41132e16242c78c570d1e19ea4cbc27918b6321c3fa8475132d315e2c4858f1eda315c33d4c8784f2316c3fa8a5114de27144bd834908e6035262dc707130b39a405d48298a2a145c1bf8f250fae05b4297884d10aa1f3c515814506d214cc13c801d026626143fa87f30e0e222c62d8c87178620a2643cf25109a08941ef89d11d2a12e45258e7a98b71b040ac8651005300a44c44bc387c20f8c504c2ed05a526164c28a5886ff28ac0a38145003a04cc0b681710a2e14540c08a0903520dfc42787491786145c7864c558c1619ea5e1c84f10aa09e43e9836910ea236c4948925123e2f0c0e98157130e264453789ed138a296c1a487f501a61c1438388b097870da43e9827918aa2f0c1a489cd139e28944f6898f14b605643fa80270e0e314262ac3690fa609e41c383890502184c62a8457004e0f84414c1591cc20d221bfca09035228ac0c0814504f2050c0a3801d026605b40b887cf0fbe1f5c1b485330c261a3c4148389050231540138159130e29bc4e2837f069131562b2837490530da413c882904e609bc4748c5506922734512898f02b2009c62bc5650169315623a83e3178e314e35f84e090530da413c882902b2261c53789c506922f0c4744829804e20a46288c4707c623a2628ce69189b3b041ba4c478e0e3aca504ca2b030201b40a282790286051c00e813302da05c428b85151882213c3e787df0fae0da450481b907b60f5c5e18349139a28944c7815902ae009c0e981d710533d241ba845b0d2220a25e1c47508be2f0a504c7d706d21ac446d85330d8a310403681b9141221741eb8ce8945705b428c8515033e007c5158a9f154e310603683df037128ae28c8515033e039c104816d02e2145c112825b04be06a412e8a2b1e4a1f3c3eb8f3706d204dc13c806f0ada15f46208c4d069211dc22f8c46989b271c4e68a71144a25f44c780d5189700040ac4c4799322cec6b587950b6a16fc2798db298831204233807702022cea515c17114561f5c416857d11b21e7435f885d1966119c6b34a2b8a2e)) (q (ReplayFast.packedGroup 6 0xf0c2a6828d088a10ec25d48439d5a03323dac3310e990f1e08183a384160332075c5150a2e38ec04880eb0e1e04fc75781371086009c1d1803d072a18840bd89990a6e29144ad87b5029e2a821d1c5370a2a146428b858d1e3603ac75788431c760f1c4ce838d01221c3c09f856d0a5e2c7c1d183b50a6a182c0dc802700e2040409b87d504f21c3c5d58ef50f0615fc179854906c63adc1a34ef582021eec7438efe975722a445b885b0d7e1b544398eff03b609945d54b1f8a2a146428b858d1e3603ac75788431c7604041e3899d0e1e04fc0488703142a2c7c1e883bf055204ac77a88b50ac615fc3c887bb10b623244398b729deb3e7c77a8eff0f7615fc27b8081003d3bfe42d86bf0daa21cc5b34ef5915222dc40086bf0daa0d8c5874b1f8e1e2ad250ac2af057e0efa4cec70f11a32ad40cf43c78a2e03ac387813f0a5e15b428a8e3b1d5e210c1e3818913390f1e104802700e2040409b8225078e1b040ea8549049626cc4da8a63148a262c50a897502a6172404a83630f560b5c468499d80da024407585170e1e04fc1c885151c76210c0808eaf1e361634094821f13392ad63058146933b1c3c12a825b04be2ad458f81db0e061afc45b8f9f0f76158c2bf484381d6145c387813f1d5e04dc04887d504f2145471d852f108600f41ca862102f626744ca89ed14e2288c4e3834706960d741b183e1116e0bf422c8e8f03e2216c7c84ee3916e15fa421c0eb0a2e3c6c2c6851910853b5e15f81b89087210c62d4eb7938e272c5388a45142225d42e280990f560b5c3c143c780e20404104822503aa025c4b7897114de29c44bd8a1101a217142e183010f561b1477587a08253040409481d50462070455a43c187820aac1e341478286051c77a870290871c3c0a181470e061f6433d88b510853ace45b88149d5f03ac7204e2b9f3e1c0a709c8b70f0537f61f082ce8bff0f8417d458983ca07e433d40eb8a2a145c71d80910a3215b429b8ee50b1203ac2ff87030fba37f4709814f0755384e0138071020221642978e11007a04d4310864d1432286c5378a71132625ec4c48d2502ee033c0ac820906020dac1f384d3096938460808e2b028a08946818129037231041eb8b109bfb21647728e690c261a0c34687890f020bf43dd86bf10d622446f54d15987a344a2ffcee51a2a17fc3814dfb87ae06e268ac6130cc61fa43814c3d87be21c2075c5890122216477285350a6e3c6c2c685150a2e38ec28c803701d6395c38187e50fba26140808c3d075633cc3108b611d0e3ac42798784987b3b9401b8e57130a040442c82f50c4230f45b08e871d621e142b18c53810219ea61ec86b18a5261630680750cf503ae2c4809110b214d429b858d0a2a145c71d851901d604044118cf3130a18845b0812b05520adc1e14985876a0e8c0d081010d8204a45b38e110dad208e080885905ea0e543108d13163a21c415b812a85eb040442c813b033e08940d286c1025221c45b08b671642207c36d8eeb16e503ae2c4809110b23b9429a85371e36163428b85190a2a39a4306860910460bd431080eb130a1c0a17ace69006e3b941da83a305ea1e143df82c31dae219a411c85910460e543108d130e0621ac4c2c7e910fe37f2411c8590276067c68a82250456069436086d70cf621c46eb88e5103e37b22c4c09110b23b9429a85371e36163428a85171c7614642b68985187a208c38187e50fba37ec0a7839f075e162433d8e118ac63b94346878905d20b8c1614dfb820237ec1098397026a188418f8bd104b62c726fdc859104604040a2819f157a087c12f81a904b619ec4388b670d161a3435f8dfc957b04040948c4103aa08c40e08abc90471f441c8836919323b4417689c7139e29c44f68a5f14b605c43f986df1116208c4648e8e987b261404888590a6e163428a85171c76146401b8dfb1e9a395c7048cf3187a068410986211c02303261ec101041e04a461e8ad89c1337fc10983970c422f44700c1cb047537fe0cf8a9f034137ee28a85171c76261403881010122216429a85370b1a14642b683911b66345c6798dfb034137f63dd87809bf70404107812903122b626d9c391027200f41098621019a3a9c0bf4d178276067c68a81a10cca08c268ac8590342069436086d710e2346a687cf851dfd340e1ae836b07ce3a0a680cf85059d0ff61fe87e506b533ce3a483d310e133be180807705a1333e73782ce998b138c4a64cc383aa025a259c4b3095e1e82075c0eb197f1afc477c8ef1bad314e7758c399f0a3e22559c3d310d92a2e0e3840694fb13ec4834a798d1615aa52ac3050f4128ae7a482d0934b3d2416949838d4a3daa048c517012226063eb8f0c92a31f5c43188d91091234645b87868123024429944d9806213623dac27902721ed21a2c7d304f20d941a2465985da1e1c4458ee31c8505b610780ff01a102ee01e8faa812305b404883ad199e02ec29a85370a2e146428a852f0cb223440a780371e9a241a468cf370ada00f41098071020203344bf898314c627b452a8a1714861fac383854b0046170c2e286b90f56163478d88d910922154468889705b238cc3f748d191b213847a888b3114601f47378e2310730c243d047eb9dca395232cc0910a6a14dc0b68519006601dc00f8351145513667a68292812302442c841ed861e) (q (ReplayFast.packedGroup 6 0x13c42b6852f04f21f547a98e41026e009c4c8854b12ea273c1c88e1f1ec20b541f08fe4939f273c2a587d504f21c7c278822d061e187428589fb13fa29bc5388a0f138e008c7758009097639ec1f08f5e939f09e438f84f10082273c2878e7387c227f45388953002201bc7eb49919f6614bc2b680911ea63904013813706c6076c38f84f102b618744c88e730a153ece70f8f6101d525d6013813704f20d8c0ed8e1f1ec20b4416a82d707c20d244e389cb14e229144fe89751f653fb64e58fe9948a25d27f3c10501353f5e7b082d49ea71f5413c80910e3e13c42b6852f1c8204dc7eb83911ea63f961a589c714e227f430e850a9fc73d845154fd78a5e15b40488e411fae01cc2c281ed00d63b5c7b64fe18e023f7e0a389be9fbb1cbc14a4ed79dae14f27edc0411d7907b6746822d03d93f5e09b871f072a01043118f570a1d273e3ea82790e3e04e41ca8041139e0d2a75ac2131d693f5610581789fa722b440a4f2f91b63cba7e6c2d700ee02da725c1371c953f2e76087849ccb01c47324fc58faa188c1ca882a9f7f17f431a4fbd86ae0d6c1ae83e1085d3eee74689069f732804522899913f629bc4c38041026a3af47da81529f6f2804522899913f629bc4c38041026a3af40ac8fb5871a0d741ab4fb38a1e002c04e4faf828a0dfa51dca7114750fee1d683fb06b5116622c86fa9f5b262c53189da9f5707a405a4fa98d86068202dc03100b53e9e76088229f47088c276822c9f430a041c14f9f806216262c480b49f37088c13b46e384f21b8c1a48e979c3e0c3c74b4f7d84f20f8c1c783429c97075c7254f2f877221324e7c9cf1ce6143a3edc1370fb51d0e3a187278e4e1c0a78cc7491dff01b429e4ef5941e17224b8c02712e1024604885329d9b39bc7414ec787be06d2710c3f91d0519663fa83650cb138460a283ab1c130fe41ad4db3841212e26d3c4f31b4d345e194812a9a2b387c18382e305a13386019860b00fa007a52eca6f14b9333e15f81b4884310846704cc99e9202ca662c2ed059d0c7e105831e9467387c5e149e38d82193a4e2c2791d8d25c61b181db02a5208e1878e208ff729bc4f147db84f20d8c0eb8f1f068d146604a81db05d9145e42d86bf1bc9145674a89fe88b3298c51943c39392279a17ac8a90afd07760968b4a81d70bb416840918a2e208c09482f501d604d404886210a2a145c71d803d10463c6c2c682790faa0e540bd8537132a29c44e3834b068e0f841ae8363029e1c5431081b503620f6c1ef8d1310b622b440a84550fb21f6c30581e30cf503ae411851701d604a63e68f0c81d7208c17a80eb1e36163428a85171c76024428c856d0a5e1f54094838d0e2a25c44e2854b020201c41e182251f0a1c0c66281dd1992116445586870d221fea664c0230b8a3bac3d587a0998b1c0c7c281471f3e0ffc0408ab58ace07424e2c5190a2e208c78d858d11dd26fe7cf8075003d25c638a8f1b0b1a1c0c477860b028e26fc7cf4459804e04dc13c8a0f142229bc53889c512e20d2c1a38099013e0f841ae82d708b11fee42d87fa83bb009c09b827903a607d404b836303b91fee3fd88ab0d7e36ba4dfc081003e0f4401c83bf05520a344df82d505fe0fd2468c071012d04a641182f501d63c6c2c685150a2e38ec04885190a5e14dc38a88ef020201c409483c3044a23424c9c85510b63bac74a89468787009c2a581d50786025c508821f94e225c2094c71507221c0c0948ab5033e087c3058f9e825304040968129041e2b1a477c60b0e2a051c62d482385ea03ac28a85171c76024429787d10e0e216441188ef007a188409a864d1432286c5378a711326294c0bd81771a4a1fd43f7838d072e08241b5888f07ce134c4bdceeb097123be297851501220bd407587071046216428b8e3b12f633cc29b88ef0a9604042798b4f1d6204ac6348329157b0b64667497b8a5e145428c809105ea03ac3838823028a21642c685171c76067c03688ef0a9604047088535157a096c0d4887109e62d3a477c52f0a32024417a80eb0e0e208c0a28c5a904721643e88279026e0da40b88a5114a629bc53889c514360d2476883e1071a0e541c88f19044a136432886bf1d29136625a879d09710f0e3608cc885eb39040758f1b0b1a145428b8e3b012214bc42c85370786152c08082f5071a33cc41181a10c423b346d48b610ad61a14743812b0d22331217ac5190ada145428b8e3b01d602443e88859006e136472b8f4d078601c408085350a6e16347048abf05ea3df401e862114de25ec06780cd060208241058ce30d7e21ac4774ce39dd6071226cc0eb0786152c297856d0a2a145c71d809110b214d429b8f1b0b1a146426c838d19e6208c671862107823b346d48eeb1d2a15ac3428fa699c7145428b8e3b0b1a024442c83c301d6152c2b685190a6e14d426c8cf30342208e08086c1025a2d9c62b8b4e89b301c40808823072236cc68b43c38a321364297851501d6024442c85350b1a146462d8077027618841ca8d1519e60f047668f8505f63bac72d82d1094a0d941e18ce29a2b0e5431088591a293b3642c87ad0d7e223c7668de11d6f1a1c36a4eaf89c23d2422d4e29847605240e6835a975707341184b1f80ee04dc13c834706960d8c1f089a4933b075c124495b8f9a38a20f5c1eb03ca08ca1e1c3c1079a) (ReplayFast.packedGroup 6 0x40a63e98365204f3d7c1a449918e562642661c1051985409670f90239cde2822520c06f1481408638f8e2ca03f0ecc35d501d89ae0dfa4a9c07101fe254a1d1c07101fe0e8a80dc3f9203a0b3c3c283050e26406a80ec2e305d2406e7a683f920330e74741835b06de1c04161830b05aa405e00c8294a02b03fc118820f159d401e00c82d49f871cac1618e65077639dc14a4fb991b21e82531c7d306ca298a7a1c2d705a13ad670f8e8b861e0b52706c139072a0d1a5d2d00b13ae109a53dc03f0c3e33aa53ac7d31f8529ce3f7888b1ea129c609b8e8a92ab04d44aa4a6f86020a82536c3ad1d91298e44887f094c31cac3ef88e31091293637d89ca94833d8473782d492a7083c06648b5807e188c75a48ab94062902452c7850f020b5c445842e8f5f0e441a2406792a61f34787889f0122019c01f89530f9a14bc2b6871f0a1e28147748a4d0bb216042bb85cd0bae175438a853b0a72390408388a50f5e0ddc737835906aa05141c68fda8f5f390401387150c3a27f44ec8989043e01c43e682d903b6025404e80ff116a3ee452987af1ea213042718703148a1cbc3ae8e670c0e182c1ac8633080608145d247af83b61f3444588ab1f7a291426089ff0f5e202424a820494a7224c5298fbc916b39047fa8144914b009c4fe89d90f9a0bd477187850f02076c16b888b116a229403e8fbd1f72294e52284c5075529362b6852f0122019c01f871f0a1e2814175889f00e2040406783010e2a254c3e6810712823bfa512c095144a025a522c42d08620f841ae8358946b1be44154a2585ae15243c2489f92a61f34787809100ce00fc4a987cd0a5e15b430e850d00b2286438a80330c16041c51285d90aba16042bb85d70baa181c3198f430f9a28d44a18813113e01f433d8359038e073c05a4a3590b6191c6ee88ff1bc528be2708e6f08a92896048895302521cf477f49ed842638924f5c9ed13d527864f689e0937327b44dc4011944a00424dbca25136d280e5128a028df7291437d492b948a24aa4a7ca63129d28765318a1c9317298c4c54a2d94c62982505ca711c1927e65388a5293b329c44ec498994e2262230dca6f0c3526b64fc89ac93ab28bc50549ab945e26aa4e9ca2f1459270652689c0854b29b415249bd94ea29ca4afca7513a9255e53d89d28df728d437d42a5937a0a92008c95f0021253e4ab80108c37253c00842a180ee0a8230ccea10a55185e30b861b1d42185430c8ffd8e6214ae29580910a593f8637f8fe08cb31f4c32c4a8980622a2218fc0ff063d271609b89c4930b01e44c24f8f8c423e3a7fac13502a90576298815c929b3ff44a6431186223d8205fc6b5017d266e13c899a9dbf225c76f4e498fa639227e6c041200d1b3e38786ce9f8b0b647e64fab8e3e3f127bec0751f553dee09c8f7c90cf00d44334d0386d2340a17cc10305f131460198c5086a705141a94ee780663b9a206c4f108190f3646c8f7a82df0f340b7495d918e2572712c0411c490d2613c83488a2713c4289451189e21442752c03f1d491436278850c868709e41a1434784f20d1a1a5c27906950fee79b8ff4829305241fd49518e56254277bc0311ded141628280908c2301fc3084eb9871e3ae2627c08b189d40463968e3a9feb1cac1d68ff4a00322144764e65861a0c2416149c78bae3f2a4a9c09100ce00fc278856d0a5e1c544e38e411cca254c53889fd0a1a143c30e871b0fae1c0a500c8e91e4927ee048900d0b99271e38a809100ce40442ea85d70b02390430390130a5e1c7c3ea861d1c7a18cc4fd89fd140229bc5388a451432271c5329001202a22b480b88c71dd60e4441550178faa3d444a1800910aa0e44413501590b6191c41086c31206232447f84d31abd404638a901120271f5c2d8501189e614bc03380911c7e27f453889c713f629bc50c861d1c82400479081f100ee00cc807cf4906e940362a085950cba15aa803c139072a400e311817a85eb1eec17a46cf916e1b3a732c279026e3992800c13706c63d4e3ea82791ea60d1a7ffc08105a93ff66b78d69121e35ca7cfc67b00ea3e7a7fdc72b11d226ea7fcc72b071a0e3c7fac8e910953fc63a3874c9fdf3e1472d4fe58e9221ca7d7c8c712020fba7afc3e30bfd3d4e1a483910bfd3cf607f80949d7b01dc1694e9391261db2033c067197f1cac4c049cf910223024c8c8e9061e1e824bac6911181142e39587e680cf25d43e6806706ee3ebc4ba87cd00ce0ddc048871f0ada14bc020850f140229144cc8e411d7a0e341cb83e706a9019e03380910e3e1614278856d0a5e3c1c4c8854b139e3a3430e850b13f629bc4b78e41004e076c04f809d01fa041403782231ec203c24e7c0670b0a26442a580910e3e15b429780410a1e27ec5008a6f148a25bc50789990046390404f8ebd1c4a04141c6839704120c3c671499192ea00cc4c88145009126464ba87cd0e2a041c048871f0b0a15b429780410c46143c5008a451332390475e8397008201cc720830f1322273c4a0853c80cf25d403388b709e604a43c6857e80cf25d4048858502521cf465f81451d1a14f40338906997f14bc2b680910e3e390465f81db004e010409a850f1d2627ea65fc9750b0a164c04881291cd21e342bf86071152201c30e863310b632fa4e7c06100d603c24c8c1351e7925d6048871f0b0a)))) (q (q (ReplayFast.packedGroup 6 0xccc2fc5081849205dc07e800f0be641fe2a4809ca0fb080c5bb507b8426032a83cc8e90f7a1e7a83bc72b11d20c3c3d44297852e390224ac495040541d619684e49ce30e340d68179078a0824109828d0096387c07d4297852e39c40d04c5f90b214c42b78c5f1b060af416088709ce340fc73890730e0e225c38f88590fa23d340b487ef14a22974754838d072e388262fc1010a6215bc59e8eb118bd41ce01b903f20ce14c42b786090c7235fa838c5111cfe3aa2738c0411e9a0a5c81f803710b21c7c0d69071120e41cc08a889710b2397470583971ce221ac4278d22a0e7010481f871f0a62144472e8e7d072e29947545071a0ce14c42ef8510a0df231c4104e7990ae231c73c506d87f241a67c282d4885b27e452f42978fa21c7c02d8f4d03b20a5c81f8859006e3eec038803f01fe41a4261820f20b615bc833889705b21c1c8368549013625bc7f48a5d13ba3aa47c68477085941b628186ff0fde2914835c9e114b541a67a680371f76016c1d58e1107f21bfc741850302d615245cf9067112e0b6438387ef0136415e4bc8a5a973f14c42b78b9e9eef10b47bb89de86df23b4799429780b6076438f8f4d0082188c42c803720824194833889705b241a403880ff20ae0e347c283f920a23a0c435884f06de0a5a834c71f0c46419472e50679dca156c2815065872e08348298ea8a0c7231c3d587a4a0831c7c298904102b9418607e8094a0bf3d843d1505d9e9a1c04392872f207a0d5a82dc5131e7e033282cc21f0129415e105804102f226647cc8e7d01f226bc28980cb049215bc18084c920a14156463848aa0a7299c7678178a0a33bac79987a4a09f1c0c3d487170e163992826cf5502f1412e33888c2a0930ecc7925047823e02e2822c8970fdd410e1c68ea8a083286402c8510a07f187426e42399d423e920ffc2390cda07fa03cc0790a8d40f61b78379058540ee73789a580ee26923a5c7090f721d2a81cc7790efa1d2a81bc3ad07f23b2281ac32d09cd40c62738d48a05b3cdc7a6836f17320d5a7cfc397041a05fa705c6d31c153e5e08687bd0ac217d27a8c72b0f7623643cf4ccb87f20b4a643ca5113f23c9c54080cb12360c0446387a897df1eec775879e968b23142894a83923228b45414a03861e03da4fbc511118b280c52c484f918a198c45e4297899231f414b8d728f830c3c2abceeb1cf1016e02d803b13ee01cc01f86968a4f0f441e244dd8c2a1884750852683d7084c600405b80b6058c72080310aae1cb4292852900323a8426e855d0a06183430486ff0e1a3d143e08fb50c563e4c42e888f205e3e5c4628213183a08e40f58ee68f831cb42948ea10a4a216431b866b05de1a8c35787c50be621ac44788bb023e082c60e44dd8e5a14a402980470a4a39040b184dd1e6e1824315860d0e063cdc7a6870d0e323d147ca87c106560e848168f148f83225c47188d9106a230c42e86bf0ecb1b546f544dd8e5a14a47508053008e149430a81631c8200c442c860d0c1218dc33582ef0d46213c281854917de3dbc26b87651116223c26e81b709c23d4422d87c11511137626e83df128d1d9642c87d10e0e1fbc5288a5714b2297451f8a21168a192c32685b90ec92fbe3e88707112e1fbc5288a5714ba28fc5a28fd90ec92d163748827072e343a427cf4d0dfe1c3414d832b0e9a3c541b7835706b20f3c1e98e6f1186251a2abc05b02c639040188f4d0aae2d142ae85030c1a182437e86ff0e1a3d145f78fb507662174447902f1f160d5c1fd884f109623141b784c50c5e238c6b98f9f09d2047a5f7c0310aba140c38686ff0dfa1824306855702c639047a6861d10b21c7c5f78c8709ae394c0d281a106ae083c43881891819321e42c87d10e0e225c3f78a5114ba3e344ae8d0e97df2164319866b0d461ab42f987c5023e21ac44788bb0d8637aa5a2c05b0aae058c72085310ade18343048b4507663e2c7648897190e36125a2c56f0a621f4430e88590e3e38fc6bf8e7d0c6629943578d0f1f1a209c2418bee8aaf058c72080310c3e155c2ae85030c1a182437e86ff0e1a2d146658fb510ba223c8178de114c222ea817cf4d10ea0f4c816c36f06ad3ed646c87c499970fc431a88e70d461abc3e285f3111e22ec08f820b0d86305a5a2c6ff0c3e1c1c7a687d110b21c7c5a28a5f13f21fd43f7835d112e0dfa5a2c8590fa21bfc7a68827071a1aea2abc61f1e9a14c42b78d7f0c1218e431a8f370d5e2fbc10983ad0d750fc633586710c6908a63e888271f6a1fc202dcef71e9a22740398e410062187c02d871f20621444298810d0aba0d3c05a405b9e9a227477b861f00e627dc02181631c8200c479b902d0a622d147b78f8b09ae332c1ac860d0c123db402d83f107e602cc4a5867b088210d411482770aae1a8c4478d8c968b3bdc81685310e563d3444e861f205e058c72088970c1a18245a28d8d118a230c46c8a61125e1e7a5a2c8970a6218d433586a31186365436085a91eda2d12195c7a906561e7a819c7ab0f5a236414d502f9dee3d3444e8e410c3e40bc38f8513206339f45328d0f072e3aa2817cf4d113a3bdc0b18f37205a14c4817901c82c739a40b1502f8c3e35fc72088971b0a183430488c30cd618d2816cf3700e627dc02180311e9a04342ae80b50a0617d40b5870d0e321f24815c3a106ad) (q (ReplayFast.packedGroup 6 0x4e484c4f4790ba3d1a843c3011cb541c616d90709d3f04e474f507187d2002425c4d8f8e0e363c51e4eeda07e016c09c803d072a3bb4624433b8676058a742c3d509cd33567c29050973f09e409c90868677016c742836520e2426c3e98d2f0a6215bc66a816b173e42847a8885d0676360a850c53110b238fc62f89fd084a427e4fc87f29d0b3a140b1509d808a41ce09781a09d0b3a1402d9071213634bc29881010ade2cf409681a09d0b0bb4680907100b6426c01f87d302720e3c1098e85006201dc4148cef178615841a5856f12922a6a7b4c72b1ecd34061f48d009d0b016c838909b006e3b94697850320e614c4080856f0a923d440c78e851ed1426e70f8f6105a20b5416b82ed07c241d473cc3650fa604e41a4900b1db6275c52f909b0e3e188c1ca8fab1cf2209a84dcf511cc63bc2838c05b0fa638e439685290a4a1854750907100263b9428187030ef218243cf82ef0c6e20f2838c1390076006475182d31f0a0f8483850658426419211cc13b04714266109838f02fd425e7fb848ca12b3a3470f9093861e08b407d50918082187c28850879c1a00444e650838fa640fc42c8e0d072a3b6c52f8826a0f314c40c75075827600dc7dd507184260e3c832c17f20a73b741a5503587d20b3a817c037003d407e75d8702a03b29e428141d1844207427dec55d0a05366608f8d99041625fc65781769eeb0c3c07d4e718dfa1ea26cdceeb0f49366607e811f0416032a6c7c58714e936360d182c29ac7294453a4d458d7219226a0c20f019534be01b90669a4f1cac83c4ce5939639f42884647940a0bac06745279ea21afc42e864689bb030c04c405b80b639020f3c04d120d016e26e81e700b61cb471c85250a52185400c804700a63a8483682131a4e0e5c42c852720a6209446388c90f520cac69787c519ca1c0a697c8c705b21c3438c895d053604047438e6505fe2bd41e98ae28a4f3d3426b8e6f0a4e3a0a693c1e70e5a14a400c8053008e40b472a870d0e323c5473287a306620b4267fcf4d2039339639685291d42004c29286ff0fba18dc32e86690ad6140a26ec4dd1c812ee6387872d027d248e3988a2889bb079c491860909ba2ee2650c7f50fde108c04b44dd89ba1cb4292852900323a8483683970c6e2a0c177879e98bb0eac1ad4bb99dca079c3988e54885b21643e8835906b60d741c687f5085a3aa2541c7ab0f76215c44888c9098a2a0c412492383ce3d3426b8e6f05da0d641698701003214a20f7c20b01fe032a0f3c1ef1e9a135c0f387cd06fd079e0f784d71e9a248c3838c5d14a200dc5dc871f0fa240fc42c8e6f1d060d641c687010dfe1f743f28ea90a0629943068e7d0fde223c6508fbb03ce3a943e2854f11ba19ea0f3c08103ce06240e84ca19e9a135c7378e83071a3aa45338ecf1942397476f8fd51eb532867a684d71cde3a0c1c68ea914ce3b3c8328e70991f0e347414c778c1a15aa375c6eb18e31c1c42e8c61911e1fba62eca5d1cde3a0c1ac838d1e6e1c7c624d03f1d512ee60f78abf89ae3d3455f492383de135c7a68923157f3cdc1bf49b78f3e1e8c46383010921248e0f784d71e9a00dc77290670a62182481f88591246211c4db8e431cde0bb47dd88b108a615bc49e8d82936f216443588c91b16366c356863292471c7c69e804120e1234e3e588b0908f0eac55f41ef83de3902365c4c30462083c5f5907517711aee298856f1b090a5e42e87f883df3d3414b8f37203e0a5c816805b206e187c844889705b207bc262884f0d7631bc81a8d608d770a5c02d80410c3e42240f7884f206e36647a688970e0e26dc35d86cb1f7d1aee81b84c500b60b648169083108e31620f7cd991e9a016c14b8041206e187c84488970e0e26dc36981ef0d7631744699081069e05a45d3841919c9234e02d82d9206e3cdc7a6840511a60d641bc8c4912460bfa624cc4908ca31c262ec6d3112e31846ec8d610c8a31746f04c6180b640dc79b8f4d21021014469835906f231844998a6098c30b640428d271ac60bfc23d8325191d1aee0f78f4d00b60a5c02090370c3e422444b8707136e366436982d91e6e0fc4423908118ee191463e883b0d753176369826f127a17e2423c05b108e248e198832f0bf107be7a6805b052e010481b861f2112225c38389b71b321b4c16c8f371eea07bc62e8d8d124635142078d2f080a363c6a049239266248c395884898bb0a5c02d80410c3e422416c8f4d206e225c38389b71b321b4c7ba81ef07e235042a4855918ba230c260840f18c2421c6998cff058a119c6504d418da640ba62ec2d9112e3504271884718c2363c62e48479e6e3d3417f871906f20d5c42387029a83225c6a48d411b1f156446141ef912e187c81b8f371e9a29147de84c1210e2e846c681ef118610144698d2f08ca363a7bacf750a9240be79985f09b330a5c02d9089112e3cdc298854b2122423c395870310ba213c386902f1b31424644b861f1afe35e46c283f10d22230a847c56f0e56423646c908b9ec21ea2843c3f1108a20ec4a390818d1a230a7bac9d713ba016451f8e350a2126de16c8f3703b2130c1069087148a152c4eb89dd13be3e647f489b71eea093435c9080a1133b94735508783b20b6479b84c3148a27747f48a3f01361db407f87ab210b1cac82f45518aa2151a841c4e7066a) (ReplayFast.packedGroup 6 0x3b9471c8a33148239aa820c7250e95290602d81d5004e40fc820815d001a42c450d4a3380b6335471c8a4102c604140ea81370fa60da47918f51098e1b1486d8209049e26bc8058a330691436e74690ad9c3e3d8407d4f2382c607540138f229483058c09a80411e622904856801520453cc61c78f311dbb3b7476850c7a18e26ca86ac3b31e6e051486a4e6182b639841a450d98c3a144a791c3911e450dfe3e6837ea1af1a2436b4fbd80663ef286ace6f06b5434e1c68391043943462a4854b0066140a867c20901f50656039889d032a105a1bfc37706fd195e09b87d5072205544158a5d130d08760a2837706ad085610a86570439043e01c8113021e06a416150cd9dca140c34585550cf531761f38c5ca1973fa404a50c9804e42d404b50b3804e140c2a4815521660272856c1d5004e419c85a90aca18f262c0aa50c58026005407d50a9875a0f9c85450c387ce0d6a860c3e7217f0ddc85ec7cd06b142ee3a687a2a1733e6471250b7804e140c2a4809b216b0554859c98b12e542c64c48154a15f004c00a8416a15b009c8398cc2a1533cdc1ad50a787ce3cdc1aa508387ce0eac25a50739dca41be2a48502a0cb215c3e88820a0c71f547d58f5d1c193fb62788135008224aa7d4c02703aa054a7cfc3e706ee0d5262ec14518b93cf60398f6d082d3bee510864a9407089c5014eed8d0e2302274c4e9056e13aa770c139007a4192745c7bb0f3d3a06750869699cb0e546724ab58d820682115c08104560ffc55a4d798a2639fc4104d639d02144a6a0c3910faa38e409c80410c460d2c4e68edb1d9e297c7cf8fab022a23247054ce58faa04e4020862319ca0d2a696cfed013531e63ea8c789a471a9c36c4d119f0a155c3d2885b20dd2e7e3ea803d173d33ee03881d91e79335670f83e91d15016e02d8e4098f320ac59eca6514be39f476d8b3c98ef0bb43c44c49898e068259ec34b001a14423d7c00908a91bee39885248d7700f409c909919d6134a2f4c731009a14a2215c89706ca387c7b090951d1a3c1c16a83e301f6088c50384c3110a10a43d489d70e56402c3d7433b8692402c6b142e59fd2025a02dc0371a460cec02d82e506ca225c37d90750bd21cac84d83e30d763ed463b84c514b62784731842b05ae0b640e980770aba0dd235dc8970a6215bc35d8d2d122f220484045e9807e225c1b287070fa61c7c81f88590fe2294402c8a5d20161d5c28988210f5e33544638f85109e21ac3d287a9196e1bf406285030bd22dc237dc3650082187c37d909b07c63dec85389cb20163c1c73e89d71cc642aa37dc71f21050b9601b8eed027641d417280771e923dbc62d84dd01660dd402290730ab90b9669182e50c3a1cac776833b122e3bb483a80711a460b9430e909b0e561bea172ceed20ea04ec01b8d2305ca1cac59e80771e8a3d247b78c5b09ba38640d283751cee011478a855d0e0614c42b78ebb0c5e35fa59ec2e50e563bb419d8b3d122f31247da888f10ba31dc52889f91e4e2a0463c87a30f521eac4638fa9122d321e1dd8fdc98f3426c6919075007e0c044db81a098ef1cac7da833b00b6317e3e98c709893020c77690751a460cec298856f0a9631dc6bc4b3d9dda41d403882e521361cac69186fb807e04ec01b833b0e0e016c3e9801f008a137437d888f10ba1fbc0d080ff041e1b0c2638c86936f01c407f8d408eaf00fc298856f0a191bee3958fb5211e14c4080812b1679137616f8efa85cb3bb483a813b006e348c02d82e500ee3d247b78c5b214a06941ba8e7707220efc2ae85310ade33ea172c8591a461c7c7769075006e13c419d870700b61f4c13c82e509ba0e446248a6514be39f437d89f91d4a31c47998c5f0f460c3416387ef0e9e1d5c4db4c5f9e66020c040803706761c1c02d87d30dfa1cbc28185590c121fbc3a78757136e0b1c3d288dd11aa19ea4dbc391188a31e41e983be89bb216438f8f851a020b5c62f8cd509ba1bf43d488c71042297c3aac9f918e1137644787070a0615246388a5114ae297451f8f8d20c61db2172ceed20ea01c442c8d230e3e00fc09d803709e20cec383805b0fa609e4852801f072201146248a6514be29a473e8fe90df63b6c4fc89eb1d4a144c8548c711e661f1446a87ef0eaa1d3c68882e50eae0f8477084dd136d34461c8870d142a1c0c68886030fd142a677690751a461c7c02d90a5072231245328e7d1d4a297c4fc8edb09e20cec38387d304f21bec7f480370276007c022807110b21bf439285030a9215642a7860918e21fbc799875705ca0f8413e8ee10d92026407e85f885cb0b4c16a82e5034a3992776cd230082187c02d87d321523bb484d9099133239f48558f9921420cea855c72b1f6a423c298850ca1431c1c8504eed9a461c7c77650a98272387c7b090a505aa0e3c851c3e11d960d2a691c72d0a523a8401d80190a4a185471c833b00b6428c1b28897214e3e14834909b0f52100442c83951dd6129c840886b1a45429e7bd8edd2131428e02d872d0a523a8409c803b0032149430a8e390fa642941c79099214626547a48edb05a60f841a550a587d241a2851ce3900e2016c39685291d4204e401d80190a4a185419d87070fa60e3c1099099133226547cc80f91db60d2c1f082d50602032c0f780fd0202382c850c88f1e8d426e7c28ef0a133))) (q (ReplayFast.packedGroup 6 0x1e8c44282e90e021cbc392819304ae3a3485680f5140e044487481451cce0d5a12bc05b010e10ac00581930f7a3d847eb87a5118e397c1f08e391cf20e5c261820d1eb22e320c9c1932129092609b83e32119064e0138e4f1cba3ad4187882307c2064c113867e83270d8c725898713163e644ed8fcd084e10bc26084c911161f2c4318b808017021c02d800b0326076c0eb8f3c8327002c74687c10856021c02d8e1f1a2a3d8464082d1049242b407a82e91f6e07f4098850b028a064c15e836307220e0c5c342499ec20a82005c7c108561c3c043805b02c6009c46f82491c3e3d8428580f51c6e0e5c009800b06c61f544e24249810e058c46f805b03b638e402081350f8210ac38780fd1ec2092428583970c4626c4862820904ae05fc262899905ea3fa42a4809a936304d485b47c1a12a38e402d813520ee1f04043816303b6208c72e8eb521660d8c1f0906311ee26c421750b3810e058c411805b03b604d472e8eb506c60f844d884269f6f04c40318906971f1a2c102425784ae09841318b8f172216845ca40f38c0e3152005c05b026a387c04381db004e10ac7db8ff5003621444c390b721663e6407e800b01e5092602d8135010e058c0ed8027020a130c10690c7049140ce0a28356947328e44b94fb78f9a079c2988fb721212a0e7678fda9473262c7fa442b810e2a0c44b842b00b60dac51c811521e2280c86e8e0b098a398c4ec8a8121da15742fa85f30f561ae442e891c9c670dac0ab4a3980b610ac8768f6d1e7a38e47b080f7041238cc85c8a389c6710ac8768f6d0066016c043836b1506225c3838f3d026a43bc86e80731e0e40cc21781d3016a15247318f6101ee082471c80411c661db43fb87ab14a21e947cc88d90c3a05da819c08715063c1c383889700b60dac4ed89dd0b0e28fc3fb8e338e0e1bc43e88e330ece40cc86850f3885e118421850ef9eda280a876ca83010e225c215805b06d6009c0ed82d921ba10bc64089db026a262c0ad50af92c6296a7d6cfad02b539e608a855b20ce17cc12f90ae9a5b04d40ac4a839a5a10ac043805b02c6009c0ed8e3921ba237c7b08c811cf2422471b861d0fa20dac09a839702b62a0c4c387a514ba231c4154f23804e276c4ee898b1fd2056c0078094840f081c1024e9987aa0e2a696c163010e208c02d81db0856089c1b59095061e397475a813501ee43143e983e101fa41cc6968348971343bc4b949b193b6262c043805b03b62e22411c2d710451f6e34482008857021c4d884c30fb6016c0eb836b1d3243b444b90f10862275c8058f231d1a387c7b0842b01ea0b440a2811705fe00e400f50f185b200cc086855d1f8943b674c89b1010e3b942ad9067002a016c1b590ed05ae43c444588910f961e02878c05b0986075c21889db21df262c0ab50ed8f120b4c3c288810d1a22fc3e54e99810e26c426187db00b6075c1b58e99112e3c1c21889d713ba402c7f48fe71e47350409b90289d331f6c74681631d32051470f8d151ec2241c07a802f02613a66043805b13621f6c7468f230e563f5c84590ad110a281a4d8d0950fb71f6c02d808703ae0dac4d888971e0e397426184311d32276a6cdc7ab0f5a366a798c2091c493a664c58e989363016c09a808703ae058c72e8027098608340a989891362092412680fd020a1ae42ad85f28fb738e402d808706d61f4c79887db21350e1e1eb83868fb7188c3ed4f818aca19f23edc1351c1a0e544e687db1d9e3e02875c1350082186a874c111022e08f2873c67111d9154603f85509fc701cc7f150e58412083474684169f371b4c7cd50e39ec20b42043c0870cad437e71b839721223d547ed50b191923ea642d88248c2326647ed42978e0e223c14b40878c22021c039803303e23db46644f3d9d1a088c79e4087810e1c548098cd500b6184471c8c8121ba04dc84689cd1d9e0e447ed408799aa016c3088e39010e3206746822321592e26013815a810f1f4c86e813706d20d244e68ecf139628fc01382791fda387c7b08fd705a210ec16b82ed087e11043838c810e56422c3d188d90f56223c3b68087171132061c780410c460f04831817f090a3202308c6110cad3d2e36085310c3e3d2c7124d41828a227232bce6f1fad184632b8e3919aa016c09b90dd1f521c543088fbd0c161b042988d412162437c3d684c70dba351c6c8833521c30f6c27650df8fae1cac43188d912a2064442550b1808208341c7861f1e9605d26a0c05b026e423481f89cd14421922308cfa90e2a335402d86572162404c66a90dd1a823a3470f8f6101f60b54308822f0c0e182c13e50b18e2a437409b8fe712de402c809908d8faa0e441a54fa999aa016c71c8f311d1a42347d48073021a259a7d4c05b06d21f4c09b90dd069227344bb8fa8a11b016c86e865721621cac8468707111e266a798c0411e613f9e0ea88df0a963f9a86ec3e11faf387c7eb50b18cae38e466a805b07223b444e589cd1fd23b3c5c68e1f1ec23a3407a82d101fa0b5c7a481d51467152c04d46579dca195c2ad87bd05da1e1232bc05b02c607540138ee51c7228cc45b86571cd60ddc71b872310aa40fc36085310c96286450d80591312144400681548caf28cc2858ee519aa195c520c7bb1161195e71b81631192195a1e1c3c30695195e02d81d5004e40fc32b4a3382c6) (q (ReplayFast.packedGroup 6 0x14444fe8edb163d26e6035812f057614f2125c1610276163c03580fd0a5e07cc00d8033021a3db43608bed0c2a32e4125865117ee06044dc4bf790b22fda65cc16102763db40a281f3003a04cc0198209137219141b4889f06ea27344bb815703ae3d224dcc9b90b1d313630e905897ef3b5c7fe4851a11a09244284bed821a3db43608161027605142c780fd0a5e07cc09980331e422864805824b0412227c4dcc067003642b244fced10fa60da423a83488497288c4dc813b003a181412581d3201d05862c7852f03e6007400d803311d605840868f6d041a1b043248a191f3205e41c781b11cad058600d88eb026607cc2c7889f11ca266473e87570e5a265476d84f90e061f3c0b08e550fae0e3c4cec34510a20d2a0b0c01b03e604cc47588e51332163c27c889f1cfa1d5c39687030f9e41644ca8edb0c020e5c31b865d02c22c7c33e813e91d71854310861f1ff92396109803d02ed227e01e852f0a66176408f861f14f626647cc8e7d143238f432486c3215519163008cb902bd163e01985030e2a058c00e81330036191472b815f0b1d191647280330c02140c38a816303e60074309865d0cca1a3c341868d06ea02d44758213047606c47738119113e2fb45fc8645036a0f7c5fd489f933a227c60b499d8b5a227c5fb48eb8016161471c8f6d041a3d2a472c0330c02140c38a8163003a04cc0a2813b0c261a3c2c7485187c22692302c4c31339163e53a900e83e700cc0f988e511d218143958c4d0036163c4758e410e2a1f5c2818f25109214bc033838d10aa21447968fda91cb18140f9858f0082188c38f88e519c214bc28889fd140a01647748a191f5639040338e251fb6082432686491eea215442d881b0d7234946e085150ade3cca7d5cedb003a04cc852902920d9338662680330a061c54475c01d0266429453a906c91cb163c38f81f30c46313401988c71dd623944758ce10a061c1438a87d1111e215c7e8906499c31c7c3118041003a006c29785111cfa29947d5906519c2019c7a246058c0a163c0f986390c6a1aac84d489591d223ac31b458f8b1e07cc01987150a06024400d905921363904302801d0c6e22548364f75803a006c7ba45178f5a1d3428b458f83e6007485e858f20d942f6626801d0266006c0198e57214a29d63838a751de640a2626c1f3003a00cc04f814d189942e67c287a8a16f39f471e414d8c02070c0a6815ea167390c00484528b1f18042c75093872a1f5441341e19fb619341c6885510b221740f0489f912e3d220d9c89f0be906c60d882bd0365418e12a825b01693f4e35f8dc29ea70d747e941f3a1263d4c0a2818503e61f54297813b003a04cc00d90590c3a418c4fe80591db628647db864d0c92215442d86b91dd600244568946a12704ec0a28369030a07cc3ea8f53003a04cc00d885920b2187483189fd1db627e41a481710e0e3d02831c52f204e217c71e8b7ea0b31cb429550278e3e38fc716856d16fd400e3fb8a751116223c0048eeb128d3fd60f88ee6915f1eec17a8781115e184a7dbc363204d3d4e0c280330a061c5438281f3027605141b48163003a04cc7a98a5114ea42927a9d00b1ea507ce1dc803303e6140c6fcc6fd0dfe28020f9c01b1ffa04ec00e83b900da2a9c3a48c410a7a3b9c0f98df8954f0ee45534df98e5623a47928df90fad3e5e2b2894b0cf53d663988e3a92471f5c4914f318e6218c4750852c9cdb01c47364cc59cde331273ccbc31dc1027e760809e9c971f347084e378d1e081270ad05913f911663e984589c1b09e409b8a0a9bf70adc0dc4ccb9d823af2664c2fd0f61052679b8148971b076c0138ff48df7185481f86fa83a3078c0e84b8183f602d2504c38d072a38224b3c3e914111b9e1eb838a8cff0d741b590bc885707c4088c0771991042637286e70c35027e03b8cca810f033c4a7897e8017016c043842b0016076c117808700b6002c0ed81d71eda280c79e842b0cfe38e2005c09f02223cf404380731d1a002c783842b00b604244b34b7f9d1a424a088c09f085608bc215805b1c72044433fc7150a62437c809410982121c540198d410a060d8c05780ad1bf62dfa2fac71521a113fe0e08200845f1c547de4111813e044411742578d5e18da117c07300b60c3c5c0411180b6027c08481b11ed9027e005842b010e016c33f811104ae3a3404f85490e2a140c00a80390c16385427f84170bea17cc11786d91e65027e7468e1f1ec2320404f80f484af387c7b082d11c72016c013800b0856021c12b8b8d132a26247fa42578e2a0b6407e825713610446088909489ff130c16c8117136213fc05e4b83891e12341c683e106b513fe1ed84e4813f07f426182d901fa027c7f489dd174205147dd8039136213fc5c14ba186c60f8c2134b8d80b63cc407b4b8780820e5c8014b8181ea03dc02181b1044d044602d830f022203dc1138e1f01ea010c0d841118cfe016c08a8111036119fe043800b0cfe3a3470f8f61190203d4168832f05fe0acc09849b1865e0bfa3e0c13706c60f8c1a4467f8016021c02d842b1c72387c7b08fd705a219fc07a80f7039a181c3058e03040a14c430f8ba08cff0b6407e832f05fe0a1412bc2831361064e3ea8e0c8017021c02d800b03b6064a005c00b1f2d064e00587bd0856021c02d8e1f1a2a3d847eb87a505a2) (ReplayFast.packedGroup 6 0x1a3e3e9851f86d2147a31dc4f10e3e28c22cdc7d308a2147e09b83488a371bf437f884889ef3d3481e8358883b0c0403b8a2a862b219c09741eb9dca3a3a0c2c2d7112e10a2087c6030c661f5a03fc06d027a3b1c03f40fb827a01fc0358ec680ff04f4620874903d624bc2cd806d07be062c0c881850a7a146c5e2862d0c4e21c47f2841d04e209bc27b851f00fe035c18a810f003d01fe07d8e7b00f601fc46b8c548a3f147c1948ce28a3f04ac019863a89ef1d2429e8bc51fca21c453e84f70a3e04ac31dcb750146007a28fc329066e3d9c28f83910f9a2034819451f991232142d38c8a89ef13dc0198e8702563ac47b383290f4a247c3c3854b191a320c2348bbc883b1d240f5818b125e166c28f83df0e9201b429e8bc51fca21c40f5862d0a3606140c8818b125e166c20e863b19c60a54438892504ee1a3c019803902020b0c53b87c71ecd29de57e8ac308d22bea492c929127a1e92347c7150d1d18ee38a863b124a1a3c13b492592522a7231dc3df00da1d2431d468f8d1e20ee00f8081010638aa31dc0391cc918e601381db0202025a318c35d03260df22dac6690cde18da1c0c63b0c710a4e2b785b4827b390409e83df00da1d2443881eb0a7a21d449d8835105e146c492413d87be01b43a4887103d614f431881b7106a20ec417862b0a3621d401b892f0b360e0412d82931ea2422c84d81010a9638a411d838f0cca04f466c8b1887030e04149c3df00da1d2443881eb0a7a166c497862b0a3600dc7a28293027a29dc80f4a9d927a1e7a1c0c3df00da1d2443881eb0a7a18c40db8835107620bc43a859b0702138c4338a9d04ee057c0b58b4913420c1473d4867866e0ca43d2438187be01b43a4887103d614f431881b7106a20ec417851b10ea00dc497838110ce09bc0958b551e9a395c1ab80d7052a40f25aac38f061e39ea433ca9d10ce09dc0af816b134212e473d82cb003d219e74a893308ba0e3c433438187be01b43a4887103d614f431881b7107620bc28d8875125e166c1c08a9d169209dc74a893316aa3d341ab886786f2219c3814b558fa60f8c770851e9693057c0b5835706ca330465e85a916112a762708f5b04ed0e061ef806d15390bce16182f307020a2a54ec12b0e9221c441d882f0a7a146c4978a9d1e2a1c0a54ec31705292a26383904494ef13d40a643f791460fdc44445478106151a4e8c7050fe924be28e80610a7924962cd829b0e05226e772878090cf13d4772854b112e0b6417f8c6a8d7b0c0406a45b58d82040c5ab459b8e92166a2d9c071004e38320f5c74903d6166e77f809083d707ac3a4806d0a7a0f7c82c872d1d4206d454e841d924e24ec3cf42f78a963d420f5c7491dfe0bdc35e86bf0d821d24048841d07be07ac43888671aa616cc492892f1b8236fc44d8b550b6a166a44dc87904b609946008ba308e2107c44d829d13a229da2d9c0910b6636f2433c26f127a3cc20f5c41d01220bdc35f86c1178a3d64433825d03d63a52433cffd00a60f7c0368bc5036a3d6417b841d0122354c3a4806d07be1afc0b4834f0b6613cc27c8cdb174636f46ce8419125e16d422d8b551d622a222d9c5b30b3713cc6ce441d85ee166c2d487491baa3c6482c805316920bdc360874900da0f7c2cd85a70d7e09bc1328da7066e24bc3dd8e871e2a0b0c4338e41112e357c6d58ba7083a02bc6374f1987be3d646ecc8711c812d262798b4885ef0bdc78c8dd580da0f7c0da8da59d42416217bc749006e0d3c03683df0a7a024472084f31b7621d44388da51ffa3d642ce859f0032014c6ea8b5f1ea20cdc4978e87058637641ba889705ed3d2e1c783449e6336f42df8b549e5b1c7c02083970a2239fc4124dfb9f0a37ea6afcd5f0f7624bc44b8d609daf20b43814e99840a00da52ac7bf0e5623a452a4dfb87f212da66fcee50e053366149801f1973150c2b54c4d8e361c0a5fbc615189912f632484bd1c7d2f263188ffc8c8f1d5c2b7803f0c8d2f1e5108a5896eb053462d4b1f8a6a0b0a4cec71f1ac5239626290548c8b1f4c4ce460189863db2228c3e107c62692125c34903e727344bb815683870a0474c41618cee16520a6c58f09f214bc0f9801d0266006c0198161016a02dc322824b11d605343e681c311ca266473e870304031c6c848872c838700740198161016a057c2c780b700361914033868f0386105c7a4820104a9092e3228067003a006c1258181082d092e322815f09f2404c0a287d50496272c3e08f488497019c2978e7d1c7a38fc5fb41618b1e13e430081f3003a00cc0b081450276092c58f86450c260dd432e86610d061a345ba845110b2402c5288e4896eb050c09d81450b1e01ac0f98bc519722dd25e2c0911e612dd603585ef023e08c40dc820f06d20f5c5e38bcb17922f145ba86c30eba075c4694cb986d216542b7853d056a0afc3a3838919ba337c2d98cd8963f092c0b0858f00d613e40f98067163e047c65c87d71e621d0c29e4cb980d632e25fbc60b1e8a2fda670c7d50722187438f803f0ade38fc6b189fd08fa3b6c8464cb9828a1f541c880670c163d145fb861d0e3e00fc2b7853d1ac61cf43a388c70f3d2fde00d872d028e2fb63169058963f092c0b0813b0b1e01ac27c9013163e14cc6fd812e963f05840a287d503e60e44125813b0b1e14bc30e871f007e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1152318c6311e9a07dc02d81a10c4207440d68e41006e2164306860902d2193c28186ff0e1a0d5c438838d104e1c7c78d858d0c6e3e546d48d8b112e16bc2d68de11bba24d46eb464f83ee016c7208859034218c40b486090c1a0d3c0e887070a9215042b5864f0fde2a244458eae8c9f2164383856d0c42294452b8a591e4e28fc510864d0c9614c42dd85b90b1a18dc82c80190c9e225c81d464f8eda0c447a146318342188442d86bf0c063bec52c460383a231c472041f7834218840e8852f03ee216c35f864f143627e47208707111e1f443f741f7834218840fb8a67144214bc7698e408a3b27e476d835d0c62064c38388590fa2135c44b87f083ef05a40fb44219cca1ea20fbc1a11c821f4442c86210a5e07dc1ca8f2902723e648058421069507de0d08e41161a07dc048872d21723d340d08e41161a21640fb80910e5a188409e8397123a343468983570a3a180c3d486370d5e1a8c01b8bd71a36007c10985a901ae2c8248ec1a11c822c340fb80910e5a06b41e2828d0f51108609c817b007a43720fbc52f03421c7c1798a051f1e3ba44638fcd1c821884754838d072e3a546fd41d1834239040e888590c4210840fb85df05e507de21081a11c82074448e862110b21cb476a8a1914ba3c9c0fb8a9b132215b40488b0906023e24586c8c71dd60e5c7134b09807a39b40b14a9b94322974396862110b21afc4358a9b161202442c68d931b161b5432f86369613295485c4a9b9432297452a886b143627e431087d110b2231c71388211a7a1b7c80741f78e5a188442c859120223b944c88a55061e1ea40fb889494ab18841cb90b093232fbc7458397118e2092210c1a11c82074448e862110b214bc298805b1c723b9401b81630b1a140c837810100e2001c30481690c6e26444b78a19012e026432582d70b721afc3dd8421197526460d08e4103a22474298852f00b6163477280370c1218dc82c8503000e38e40b18071020241bc01e856d0c4221647938e6d019a0c041098991013225cc50e864b0d7e3bac7c4499185ae3a8a48ec5270c4221643268a1900b20bcc28ac57d0a66016a179c0411745074672081a10e56074430f82f30f7a149c28a8a1900b2217c69387a320aa422228ac0410c3e1cac324864d0d72215442e8fb511b215b442f85850f421454502830104260bac77480d5001e05da293c52f1a5d0bce0d081d10082187c720853105e6422452a8a1914fe24744cc8e7d031e15b4293491d827205ec0bb838d071e0824474830f132239ec67187ab0982134c42e86bf1122247252ac1390082187c02c8f99031e05ec2b6838f20ed0bce0e881a10c3e39043ab89fd1db60bcc07e8101211239a409c902919911d2e01882131d8233bc54d42f383a2068430f8757140a0bac2b7804105e6084c51842f383a214c472081ad0356426c7fd82718a0a09c20e8c72b1c8206b40d581a1168614bc02d8e390ada15f478d858d007a3b9401b81630a064224304884302821c0c0808071000e158c09c816914aa1f7c33d812b03a21d2c1798ac590ba2a3e3dd8ffa85e709e45478b11010e0d9418082f300a60edc14a41d1844220bc4188ffd003207441b28b0d161205cc5624b439c8206b4822909b012216442be8ffb04e31eec3ca87b910ba1afc43a8d93193e09c412f8b4301822fd2822d0a7208a39043e99088a14f068402d8e390ada210c2be5073803223aa421c213007a058c844810100e204e41c78842a08b1cac72081ad034202447a8885d208a1ea43cf87bd0e8e1afc43a908920aa2864327861511d6213402983bca0ab0e3c09c8f9901763d82822c1a1211204e41c7904500320134829cbc320a602ea822c72b20b220f466f501f8a5e14c4697500f91221fbc53187d107f53ffe01e818f0eae2e8c2b68d269f6f018403580f49f5b04dc7d5cbc321193e2e27880411b7d3e0e07e81011e921ec27bac7850f0e22fc3874f319256263278cc6ff0f021e1443f88bf08953c0e01f80ce9d8f0ffc7ff45dd8bda17740054e878bd6176c0054e7386ba0dac1b490a6913f04dc44f45e7911622442f34e2b8082188c6bc4dd59ec2387c07a4cc18c46010438f8ba3198210326dfc027026a282a089c2231d1a1c943cd823d022603c26dec6850ad536763d688df1b3936ae013813506d6076c7d68e629b4f1c7c311840d1cfe424a6cec54b0e0e223c3b64d5f8e3e09e42788041027233947398ba29aa71c7c0208623072a2e8c66dce7f104d0e9647483a510993306297856d001532f61b28e62991b223c2cdc7070fed154e1b4859a80f3154c2bb80789917131c0eb84e916ed32262ae814c990b266c1f08ebc990704dc7db4c6f8bda177402d43fd87560ff2635c139072a05fa62ac1cd04752f16396857d0a492ef62a59072974f0e541a5448f891e122c1808f0297471c7c311851096ab01bc8524b49871a0e3c7c54afb864e13b2551c5d50bd61e7a3dacf6719de1d1c3da4a9d88a2266a18ac06b062929f6352805a94ef3e1415041d187d60742518c0cd01a201c47618cee94573d54206492f826e0d1c1a5836307c2002425d49258dfa1e82468c56d0ade1cb4292450183aa009c468407d80fa1c0c280801e91471f347c143f391aa228c3f283f31111247e21a878291af1cac3d041e9807a426203ac07503d2403a433caa30b8d) (ReplayFast.packedGroup 6 0x236407487a0832b2fbc17b8194826300640988bc91c821b0442c8c3d16cd04c6053853500b5029e0538130914304145a0812d01bd04c65fa8ea1179230f472040a7806e3a845e48bf51c82303c43580910d820b0438687450e52140c0538c1d0262028a053cea10a561aac01b80910a061a2c30485410276029c2b5801f0e0607ac6298883058e1e820f5c1eb1142314a053cea10a561aac01b80910a06182409d81630092040c5b2801f0e062614053887f15e21d7c5b44c1d82763a848174c0f856e0aec4384bf582763a8481786c11d4204ec00a8bf5181e040c5b3812d1f49303e02480df020a2d9a5facea10c062f225f7c9b905252f5e2a2859500e52e8e107820d00912d0e05985e506e92c8639287090e05241e3f2835889ef04546ea42cb859e0bfc78b40438086241a02acf61061a0c2479b902d1e9a399427b903d006a0b2c1ab801f00aa0eca584c68d117d29b639587bb1f711d563a387a283a30054018803505fe0b420d6c85d10ea35cc1968c7c804706ac0d6836f0e56008c35e81d11e9a3cdc764864f14da0d641d884d70eaa247415d8309131e214c167885d098a21d40808eb1065a2cda4c7c72b11b21f1c3d041d180463f5c58481a10d7a008c0e888eb003241a401e8139071e084c05d82d51332265418080f91db619140388101019507460d0803d16121f4c35e802306de1cac0e8898f071e084c0f48ee11332114407c807102020334065856d06023d9c02d82cf0f521d1c1988b118e9a23624c7c1a106de008c35e803d16121f4c09c88e915360e340bd8999132a03e476d834706ca134c7c284bb04123bc47f7856d131d2a6e7c28a9a88bb437422e4b0986de32fa54dc4b704ba12fa3aac0231fad1af61b78cbf00460dbc0e881ad035606847eb86bd206e3cdc764821319fe0ec444b8a9b0eaa236441b885d109e131460e825d1ae52a6e3e187c909ed1d5639587a10612247235ec1a100463f5c01e836f0e5607440d681ab02721d547fd838f042602ec4cc899501f23b6c322807115361e7c3d0856d0d792a6e0d081ad06de008c0d581d10eaa3fec1c78fd7027202ec4ca89f90fa631c446c47558f861f24799887515361d5484d90691f0a0edc28285d1002a0b3c16182850a051d561c68f330fa604e47eb80bb0eaa265254dcf3310ba3f5c54d88e711d21e4c1c7821305aa38045eb4a9b9e661f4c395884b109a1f8454d909b0f5241548504a9b8afa160431a44f79e6e3b241d884f6944f0d942a68ccc86770fc484040239c82289c01183e106de07440d08707206e04e43e983650675289e01183e89323016c3a3879e830b22cc4a3402387c20dbc0d080231692061409c845d1c821f4c1a589cd1d9e02ec808804d0b221854472c179041242b222ec1390c3e01040bd89951db60d2c3e98e40830b008c737413d8a5e14c42c2805a80470f841b781ad0342008c30a861f11d6404401d8053042604f420284031cd6289c27c805a827b1cac09c838f077a05d44ca8caf1db6279c1a287d712a22394792402387c20dbc39581d10342008c09e89910426101420181850afa160411d845c93b30b64677445d9c82225c8408fbf181d06162b683e1030a1d5c54d4185842600f44fe8a0513b20bac774817702f2003c1c6845d019a03544ad835d020233bc23381849537100c2028a278b1a3c6c318c609144d04f60d0802304260f841b7872b03a206b40d5805b0c6204f44c88f37080639543a181290e32399421087a311b2239c262874d10ba08ec19a8be88c63068401183e106de1cac0e881ad035618c44c8c38f1e0a3b82318c40508061cac3188309061a247678a8e548c631cac7da84c51126084c3d487a311ce1f2411d84e71c8222f45f5402386de1cac0e881ad03563d8470f82d10046016c84587a311b2238c3a383310e9a045407b80f5140e18c2011c1a10ada16142c88531008214345028ee91d3e16442b681a100821614298850d00b2283c4fe8a3b03a23c1c7b0836f035a06ac7a68023123a03b462d40238e56152c011812911b2395438388971f9e249248ecf611c3e0b447b682e101e218c60258f151cd50dbe0e881ad0356068431081f70c6224744c88a9b0e5a15f45888e6f1612256c1e2828d00a614b43e6904f080a1e8c356836e962318c41fc891c961321643e8864d178e2a2254dc1a103a207dc318891d1322188438f82f31cfa299454d81a103a207dc318891d161226441798a051dd21884718806702f208241fc8213022a3d8407b4b0993220bcc73e8a65140a3ba438f862100b616145848e3102f2084c1fc4b098c422a6e754839707f12646310852f00b615f42c085851c820e0473783f9080a100c44b821304764204607491d8c623d340fb81a10c420744327891d0a5e016c2be84f100821c7c38889fd1cfa147453290431d052476318864f0fa221647a681f7034218840e8851505e624744fe838d0a3a3a0a48ec71f19b60bca327cf4d0f9a0df41ac463183ee0684318805b0a5e14cc3ea8e4110b2354a318c56d0afa369c301c8591c8107de0d08631072a1f5409c81f700b615b431081d11c8221646d38e39007a05ec4ca8edb13f214740c9834b06ca0f847ad81d11c821c1c30187ef09c2193a318c1a103a2390438388590fa218c452f89f90a3a180c1a78a890fde1384737864f9116)) (q (ReplayFast.packedGroup 6 0x19a609c8213007a1cbc15582a7055e0ab415484210f421654355874d12a21f4c1a58ed9139912ce39782ab054e0abc15684b2876f0ea418e85450e5e0aac15382af055a0aa416583b7039a12ce11d86b30d6a10821dbc4b304260abc1548669076e1eb43a684c517cd19a6109856f071a0ec438f8623209a1032259c56f05560aa427384e5076e0ec438f8623081a281477488b5026a008a1dbc72f05560a9c15782ad0782236421085950cd619b420343a9863a15bc01e838d07520edc09c871f0c463d5c206431d807a0a3c1c682a70552416430a831d07520edc09c87d50d3215b4259866921460b2a334ceeb007a429472d83e9001201bc08084bb041200960128c6a89670c7414790590e5e0abc15682a90f5a1d3425987a1094e0bec080812b0cd22b5a34cc72f05560a9c15782ad055210843d1874d1dd519a610584db00450c7618e8669051e0a9c15482d105aa39bc1a882ff18b50c76334828f20b218541c6872f05560a9c15782ad03d20f044cc8841108a28fc381842105a21e8416a870501220b5c3d583e1063a3b8437887688cd3084c14790590c2a00f439782ab054e0abc156806f0cd207a41e08999108a03e403b842102023bf2334c3b100de084c14790590c2a00f41c6872f05560a9c15782ad055201dc2a5810102521a640bf80050d7a02644b78a5d1e4e19a235ec2d715791a66109803d0e5e0aac15382af055a0aa44cc8ee901f229a4334c0cd019615b47b384210e9a2c3231dc54b02c915163378669051e1cbc15782ad11d618ec2b7853d0a6218d46bf85410a8a0c746bd463b8cde19a482c8f1b0c6e21143d446178582333a0c1c183014d17b61ae8e048bcb3a845e4458f86d634b227cc6b10d6612ea256c10301fa0404019842a8953387c16a8e5d07c21f5409c8ba6864700cc663431d8a92152c019858f003d0a7e3498cd8848b00cc00f84f3029906ae70f82cc82cb00cc0a6801e82bf1c54456872281c7013472787311c3e3d8471c85910f461ea407a8747066e2c4206dc70f06ee3aca06bc135198228147748b871f9a3972050cbeb01c6036c0548b39014235a435486830db205a401b834f19a22e6c27c81cd02be17842ea8d511ab6023405a8073018a08c406b415f839a2e6c35480a91672352402d85cf0bb635446b7808d06461cdc05a807300322a7c11984ad031635dc6b08bf70c2e1edc46784fd148d028612280a081c72fac12d8b390d7a097c0d58d690b5216fc2dd8d5b1ade14146a440db8d8235a43548f9c81af12a464b40a981ba024c6a48c6f129a35a40548beb00d20f7c0db863f03163582054c23f01430d3c5cd409398de03744a68d6900d61764049811501ae02845f590c5047e2e6c1ef815f036e3eea050c0930bb2356c2f28d510a7e31bc6b4869901ba35bc06b8c970ae6275452787a5118e0c7408a8aa901b61ad4071829f11b21edc3a88bf70e3a14cc7208f8d0c76297a049c0dd0bca0594197806b18de25346b48093024e028405480ab173608fc5f583df036e04ec132c187003d024e0498265173505966a88d6f18b21d843c340938bb2356c0498c97019217b45f5409380b617946a8811f0126316463780dd129a1d2403582c509f2334414083d91cc9037678085ef00b5035e6378d69022a038406e80d717d608fc0b28b9a8bdb356c64b80c504b62ce227cc35d03a634ac2098454852726640bb40e381c6002c3618d690db617b20c0cc41030240ba061c0c3110a0a4c3018833082e20b427c870289eb425c06544179ab6358440b8d488187180c41b8cf70d621e7464b847f17d60734118825b1672180c41b8cf7110a105c27a847f0186325c3ce8d5a89eb22143018417167220b441982931ac2231c1f0885517d6073435a823b0c3220d46ad8507018a15bc6a48c97091a1e4c3fd870314fe246c35c84f50bed20d6416810709f220d412f8d68906b352431f8d60882f20dc1498d611eb2105c5f5861f0445105e67b8d61041211fc0b98c971d1a067c00e879d082d180e44282931ac223b435886b51ab62fac3018b39018620d2301c885052623b435886b50d4e35a43618beb1ab635843018d6f0f26325c06488358c3a4042301c88511da1ac46ad86a71ad2169c35a8beb0526358408a82130192325c3cc82f78c3a1862149c6ad11da20d20cac19516662cd44848b38832b065448a890d16d906565b2890b16d104c603681310e9214f475081a50e9214f46ec8bc8826304c40248f9d17da012434186dd1f3a1a8c35486a50ade39045688b5910b2083c797413180da01247ce86a50d461a9c7508e8d031a14f42b78103137239043a48b5910b22132024c049026204b483a4131809241d44dc8238809300dc09d80e90206041402440e982761b04098803701d2007c0308ea11d1a14f414982bb056a0afc3a3874900ce2d9c42e885911b2250c4ff819509e602dc05a844b02d613945878ebf07f50656149806710b2217436084f31696152c8448e43070a3afc58741318d82016c5a08531014d03a6360813101d22d9c3a481a30a7903a6098801500321b0409d885501d22d7c30e806d02d214f42798e41161e1d1c5a5885d0fda2d947978b690b3a2d5c6ff8a9f07662b5475f8ba30a96390a074c6031c8204c4360885d01d213cc5a540e98c5e00640ca854517ae16542a587bb0e56) (q (ReplayFast.packedGroup 6 0x1d441718309059e081c44282d10102101c68a87bf0ac63b94844878311da22fc35386b1177215bc15d82b70d7e21cc42d8dc48ea30b8c3df8750902f17ec199812503b2083c1188b76902318841e2839704262f42103c2e306120b3c20d87bf0f421e94492872b0f0a1e0c4648811040e260c2ad48118f7e0c243d0872b11920b8c15d82b705521fec662886d10ae0efc4b2420791021a4445f855b1c82076c10386bf17591fee3878e128f6b156c3a8cee50f0909f63c287830e0615043488881117e1f8413e473997c2300c48a8c048e3b3b943c146558d6a1acc3d244e391da1792069c0d31a51106e15482b70572106a230c7ad09ce0afc1e7874d1a31106e15d830910a501563958e550e1a3d3462d902d1cee011402a885286a30d8c09b8f0506910c762b78f02859300f483d429f863a0aac14f8333065e0b241da808509860d4408e856f0a9630b48068c2a876b0aec15c82b707690d46164829f065e0c7415b82ab098604742a582d918560d442f2825b176211a42388463184a30d461383bf069a2354611841908362df46198693038e230c1028e4086a32a5c54c8c2b00e200f410980cb12fa087c6df800701310b2614f832f06660c743e382bb05720adc15586f110a60b444c782d9025a00640418081189e11b423382c90e5a41643d08f670d5a23540488351078a08ec5d943518c4e19ec3688191188a30fc2dc8c42859301c439c429f863a1f1c15b82ab053e0ce432a84c309c611b4233846f08c20b842a5898f0de21c745a38b2516a62c6456782c9110a281c1e2834d06a207340cb819b1616007c82c8419076e3a6455d471d8de201c438e8739807e1c7c391c61d20b51c7639687a11ece23742a0856b1b7a199434982770476062c30c46f18ada15bc3968f6689c70c743e3829f0caa130c19c82e10a96263c57f81f703b62ac42b38b8e853f0c7415584e3065a0aec15c82b710a63cd4168854b05b2076400c801d15d60a7c557465595fa2cd419c82e10a962cbc32a854113f636f459685b9166519567b3895916610c76262831d0caa0cdc198833515ce276457e46558f5a131418e8655166a2c0c19689d915e5195615d82b9056e0aac199832f04a60ed616c8852863b224c3d6831d076a1954378874d0e7e1ce415a8703110e0b2a32ac88110fa105c3a682b50595105e33a866b0f4a1e842ca872c876b0ed434688c0876b195420b872b11261eb4378874d0f221cfc1da883d0e051bc62628cb51ade139c27583cf04c2348423f8c1a8cab105c39587ad0caa10ec34c874d0f411a6639584c511260ad415f84e71ade325c39f848505962fac5038e548cab105c262884f11821a1c34888d70e9a1d1c3a282bf0caa17d42738d4b11f6353a20bc8c9082e10ec46086558876213c305443b898a224c3d68d77087637d220bc8930f5a23b432e86b50d621ab44608417076a1d3220bcc1b1b9a032465a43b5898a224c16082bf0e4a04ac27384170f6a325a18ec655063a23241da866990fa2304330c65d11d90ed626287ad167610ec5b7431d8e561954427831d0bca0ea446083b50251195626288930f5a2db459c843b8e9a0afc27343b587c615bc33283b7080e2c9a1d4c72b0cd619d447185950f510c7626288930556084c18e838f07c60ea45638b23162a220450343a98f5a0ef415f83cf0e9a2cd218ec72b098a224c3d6831d1732139c59c8b35109e3954385874c863b3cdc109872b07522b1c561831d0902238c56e43a99c521acc35a87a8863b1cac44987ad15ae2b6c72a874d117a1c2a155c2a9055a0aac18e8fdd003239dc1d48103041604bc1da81ff158e2b0c1cb838f0902119c16a8add159639bc27388d8876b0aa415683a9025e0c747ee8e770416040c029856f0076006439782ab054e0abc1da88e90d320b5483690a51ff60edc200874d146e225c1c2836511862c4a1dac43b20d90ea618e8fdd00320ed41d490a48c7b233c32a88ca8877188c38f8a2b18d50ea61d4831d1fba014c73b843b0a8b1acc2ca8677047510ee18e8fdd00a615bc73b872f055e0aa42a243b587520c747ee80530ade39dc39782af05520ed421d85458f521e8c35a874d047623643398623072e18f4684443b8d320ed61d4831d1fba014c00c8013054e0aa435985950a820b4417f906287530c747ee80531cee006415782a907520b541db83b520da429467184010f5a1d3444988c11ff60e5469043b5863a3f7402983a9076e006416a82d11cee006c39782ab054e084c1da85450b2a19ac33686b1080e10ec3308897025119865ec8bc1090230822a2c01905aa006c33a8677080e10ec094889717b23ae41c580228877230c09f87cd10220d5a1dbc65d0cc216521dac2131e9210ec2a5900d13422f321d7c54b03650ea618e8fdd00a615bc73b872f05560a9c15782ad05521a6421087a304261d344968bbf17c2119c5e7431d863a0ea41db8545076a0ebc1dd82af055a008c0c881370a7a14c430e8ce117e1151618e8188876f0c741d4810305520ab409783b5041e0eda259ca9f0d662eac16a43b787760abc156853d0a621874566819b167d0ea618e828f0322416218ec3a904260c742b782ad05520edc78b82d50a960404095808109662b3c8068ad0876f0edc1d4831d0a8a0e3439782af05520f8473783c10cd2239c46c85952175) (ReplayFast.packedGroup 6 0x77604582bb056e0cb419287a10e562324090c873023b216c6ba40d981b2045e16f8309022d03660608581011602343e48207041e1b6433286890d0e08c406c80ff202a11cc3ae8ada81b30bc405c40c181161f2415d82b9056e0ac473287a4811b1f2418385850f49022e06c868301b2135408e841b0182022c04682070242152c7b3833703ba237c080827c83bb318c57585a918c904863e48f6681b3047420d80c10602022c0468207056e0aa416782d11c3e0f844428019003a07ec13684c703ba1f240908f670be20ccc38d872b0e5a14bc06c88ed0d7a1ad43568ce51069077607f86c50a960772136c1fb011a030418082d11c3e047420d808b040e09b43d6854b05c20cdc3788da085c30304180808d011604740fd826d040e0b4470f841b0202152c13ec6bf169509b6092812083f70304180808d059e221404586a70daa23b43e48f6882431f242fb411d88360304180808d040e0474345856b0a860b4208ec7c902420474263841b01820c04045808d040e0adc15482cf05a2387c3d18019003a1cac47686b50d5a20440cf83bf1cde1af427480d882430304180808d03f504760608301011a048408e81fb910a0b3a090c41b01820c04045808d040e0cdc0928f6705a2020c26a856a823b106c0608301011a081c09086911182047465c81168243048420d80c10602023410382b7056207ec19c87c90f163cd416782d1003a387c66c81010cba1a4c14f88ed08b639bc0118389130107ee20d80c101160234103833509be224c16c82e118da2bdc3d680c509ed048600c80c106020234168411d840e1a4446084dc8183106c103808d011603041848121023a07ec08b889305b209f461941fb840e023404580c10612048408e82a90f5a3dcc0fd83b511be137c2568f3505a2006400e8cd909aa1a443d18337160a2bf44868b0083f730b46188c2f066e16a456f411d823a09b43d681fa84db1f2409285f7022e232c44982d91865047608e80b883f7106c1688e1f0202152c652833715fd048618480c1011a081c154841b059e0b4470f826d03f60ed426f844302421d8c3af8ca50f920cdc0808afe8243325c0908ca884db0b4400e8019059e3cd420d869319b21f24419889305b2273c61941fb86120304045808d185a30ac0908c2906660cd41368adf0b3e17da090c207098a1b742a581178f9220ca060c2bb05720adc1588e650181036610780bd03fe2ed2060c4c7011a081c15480c118520ed406c87c90672045c1078e191776195411840d98d8a1b6c64840c181160cd406084d50f4503060608333011a348c3618c2f160203fc46f40c1840e0cd406c83330116023427480c11a4615742fb40c18abe07ec05c408b883602343ce879101160ce426080c10d62081c27a812109be224c16c8c33186221f4465884f11821eb403386650d221a5440b44f591be16143d68c308243083c07f84b31585022e060879d0f220234463820701fa048404588df00e20b3c1f0858b0afa049401f84c7041e13d22c5c7ad0a9632947b986bf1961022e19982071862022c3d684c702490486090811d01b31eb436286db1961030620d8207011a0304199858b0d621e743c882cf05a2221406c8083010223b4737880510a6221c09285d3041e08c45ef876117cd221e3d6854b1a9a3dcc35f8d6490a71ac43ce808d059e221447682d10102020c06080d900321e4410384c708ce11b409287ad0b2a41642f2884504762f52402c333040e022c2638467024a1eb42ca8c4519d217922c5c4c505b2022a060c7970d621e743c8808d040e0adc15880c10b0a106c16782d1110a02042c585a51066224c16c8407004604a4427836b071630ea2d2c20f01fe405411884730ec22b022c5c41b00e20ce410385490b1616944198439041e03fc1188ac10ebe2b6a2d2c3e108361304103889305b213a4011802703b63ddc04e458b840e11cc419897505c111ce10780ff04622b5a170c89305b231ea060c791011a081c3d680c10836152c6338b4d0202237a060c2070a8229e420d408d811a030420d427d90fa25d2046c08d10a60c941968331065e081c15d82b71926324413e87ad1212325464b887d05c211cc2fb86911176201a239c581020e23b441642e190ea2012060c0c105bd09663d68b351aae16a46b241958b0a162c2a587ad0b4a3532060c08d10a60c941968331065e081c060887d109e230426a86910f46019c2fd854b0f5a3532060c207112602344298325065a0cc419782bb056e35bc4a681950f5a03043cb8585018634ac23983e319ee20dc436812881831e8c6ad872b018a180c7eb408d90a60c941968331065e081c15d82b90d4e0b7c17088931196325c59c808d0f46356c39580c511da22147eb408d9ade1eb444385cf018203fc6a88beb011a09645cd48cb90fa3bb245ecf4d09ae0d62443c5910b0a162c298854b1b7a1eb429e8d7c90a7131416f46dd898e13140f846db8dba197436d47fb8ff623fc4808b328ff72d944818b348f7f3ebc3df8d6d11fe359a3dfc8fb11f235923a8c6b511d909f613e8c91121e324a13ec913122232c2103c3090ea2331417187bf0ff6081c168801d1d46345415b82a904fa1ad435688e7102220d61df819e84fb0b3c44288ed0e561e8c772827c9067049426f83388ea31d44419855a90230adc15488109067)))) (q (q (ReplayFast.packedGroup 6 0x22c07d419585820af442d88731bd902be05688c90f5a022c03e89830d7e0a84057810116d603ee034812a815f1ac447688831dca041a056c7ad0d7e01f44c185410e5602b42ca86b10d661aac05780fb022f3cdc82440fb80fa260c35f87ad0e5602b41db85410b2a19ac35886b30a1603ec355866d022e0e34241847508d23c9469f8d6b0dfe101c21c891e822f1eb4285807d13061afc39580ad0a82165435886b3015e1aac08b870310923c9438483a710e9045e03e8541015a165435886bf1306045c0ca88f3120a347c4188dec832b34746f7883111f237aa08bc07d13061afc3d6872b015a0edc2a085950cd61ac4359850b01f622fc08b8d1f106221746f64117920223e423e81171062359c21c8d3a822f33c421c8cf481f7306448088f911e62f9460a8c170ef622fc21c870317ba20c423b8bd2815f084c60c88f911e6305460b877b0e063954418838f17a502b639587ad0d7e01f44c1856d0b1a02442f28213007a02b405785bd146225fc6579089071e04e40ba40af8426365c5f9831918aa08ec6ca8d3103961dec5e18e54815b1eb42f2850b10ba028e8448ee5071e3d8c083407d822e065403e87ad01f61cac4718f670f46028c05686bf1a6e077441b80af1a1611d460141dd8fce35646e289051b8e1a4445f877b08921c0c72a8cdd107e0cf468540af8e561f9c69b882d106e1c0c685877d0ef6117c6e38d5511220f7457d826116ae040417c845106b502b635f80ad01f6065408b807d0f5a1cac7b387a30146238c3f380af1aaa356423488371a1502be0578dc7112210d40ee40af8d2222fc21c40ad87c2065408b807d01f61cac7b387a30146231c05685bf122a425c06840ad832a01f43d680fb0e56045c7b387a30146231c47380ad0fce02bc4718c03140e0b140ee84390ef63b5c6ac41dd8f5a1c72057c7ad1caa3cdc1d9877b20661afc6e3890b112210cc6aa40ad87c2084c62a87e718060a7c4848e550ef63022051c8e711c61cac3d688c7011615bc2d385ab0b46179410981dd07c2315456a8bf30fce01ac0958569015e02b40518bb716f20a3c811829f871e04e43e983c309210a3e45f8425182d07762f2821311ce0a3c56a8b2b0476199433b81cb03ba332a147c5e511ce0aa4046827d10ba142a13ec2130e56022c69d8d93182a01ac11d81ff04c204ac0e48d6708a2131472a87091c4503ee03e87ad022e0654045829f051e03ec2b785a70b563a84740885b011a2d9c035852281f70ae4476867910fa03ec118827d121216fc48a8b5b04c2356a13ecdc7121609746aa40fb84fa1eb407d82b684fb3a8435f885b011a371207dc2b911da21f444187ad118e00fc38f827d0c2a144c73e8a6520ca1c3c15d890f121216fc2dc8dcf16b603ec6c242bb9a6e1c0c23c879919550ae6356827d1b490ade01f8c030b7e16e45188f3f12c10a3e1098397056e0ae435a86ad0e722f3c60083cf0c460f1414790588573084c476867910fa08ec604890918050ade10987ad011615bc2d385ab0b461cb43d182b711da19e411d8ad517e601ac0958cca856f084c35a86ad15aa4164154ce7519950a7e03e8117032a221447686b50d5a0a7c10983970552169c158c62118150aa60458c030e722f3c48483cf09ce10e4604429f9b4a15bc13ec6bf0c3a36ea03ec19500fa3f4a103cf37076605141ad41dd8ad62f0c844407d832a15bc35f807d0bca3a8442d808d1bc901f608b81950d7e15bc396808b0426304c35a823b0cf2199433b81cd039607244768d3903ba15ac2288e551e6e01f41ad8b9907621c6438680470585077669c87e71786217479b835b106e379208bc195035a3f4c2b78116835b022c3d6879f0e561cb439288c90ade37244878909122a37446e98d5d07ba21b427388b6832b3dac7b980c18d46030408bc72d0f3d03062b7839b119218746e0408d8e5a4164294861500fd022e20d8207011a1eb404580c1060e387c16884dd06620cb426288930f4a06546b740d9898e008a060c08d0202022c15d82b9056e0ac406c80c10ada15bc396842081b30c2404582bb056e00fc01e872d0bca21cc42d87a111920cdc5b940c180e2023408082070a961eb40458309053e03044a980cd019e137c236848516760cdc6b840c1840e02343d68f27141e1afc2e3408d8116081c3e4808d01b206b4060858103ba09f420d82df0612386408b84b3059e0ce4239820f03aa03fc5608439086e1d7c5bd427d8836022c04680d9035a03042e78023098e1f2413e872b01fe0aa419387a085531fec59d427d81160234060857d007e15b4464871f0c3a216c6bc87d11c810776045808d018215f401f80d90ada15243e4820705521314449830908360ed403887a10e021c6c39581dd04fa07ee50282eb03f509f62be856d21b109b679381fb92a6008a0eec57d09e2009c0ed809d12de3fa402c900b13ba1c441248145148906b63e483290ba61e9206cc08b0f920364194832f0f4a24942ec81fa81b31f24045820705760adc06080d90bf6019c42e8875035a07747d783ef122a37b20eec1dd04da09f46ba832d18fd09f663a832d0f7d09b616b876118ea36da0eecde51ada1b0c26f41ad856e0aec43a885d040e223c262884f035a36d43b08df081b3030406c84c50baa022c3e4820708360b640ee8241064e24940fdcf350a05) (q (ReplayFast.packedGroup 6 0x4040b385ca8233022c015806300421e4c39885970e0620f408c852480c700ac04580210b2e1cb438180630f261e4444188ed0d5a0bbc08cc52d0e8e00643a687a680c71cb40ca87a9061a0084464826100c60e5c46486bf10b6347c08c8dec84c31cb430c862d1d023dac15841958056022c01085970e5a1c0c4648541130616343ca826b1d421afc42d81951bda0984435856500663f7a135c8c904260e5c13d8bdb078204fc42b8c1f0e8a2aca031c21311923dac15c86210d463042010c08b00560084031872d056e179413588eb00324224782838f0272414a137c9cd1d9e02ea135c2b7011600ac137802100c60a3c285885d0bca084c35f8793012214bc03f826b182a37146eb859f0c562d9c62a827c84d70ae436d82130116098c603850b0b3e2b64035812b04ea09ac5f49089098a119423587d305fa3b8474d88ea85731aa436a86650475098e6e88c1f0b3e098c5b942b7805609bc14787930602024401088c910b60ac415b8213007a29541cb862114ca299c03f80f91d9e3744728859f01950ade39686190c5a133a158c85b0d7e02446f6807f011a1884750428f811600ac010806304de1cb404887a90d7e0a3c15582b711da1ab435a8da504260ac215bc88319bd0aae35386d50553198c476428f811600ac137872d0042018c04887a90bca239c26782130d7e022c3d4828f1806167c15081dd15a90a3e473827b847631540e582d484df022c015802100c609ec13788c90b1a1e443ca808b0d7e0a8408081dd099e2daa137c72d04dd09ee147808b0056008403187310bca0aa429485250a1639ac00c861504f50aa62f2808b00560084031856d10850a3e045802b0042018c772426f8a52149402d8e81003200ec30a821304dd018e2a5874d006614d439f8502804300ac045802100c61d343a3805b0c2e3a02031c0210e5a018c294852500b63a0400c803b0c2a084c137850b211209ee1c787d31cf109be09a88c9072e05fc4ca8ee91db629a47d6882510ae2ee2031c02b00421cb429780631dca09bc09f870310ae1f9443588c91b6e368c3c988ed194e1ad40648bfa84df3b9429780630e5a09ec147885b04dd0a3e1c888c900421cb40468ea10e06084c1e087d91a0e1d445e6427b8e5a215c435826f872223246db8d050e060f0444186190c5a23b2031cee500c5077e02383a080c71cb473587030bca0e3c01087d700c64164046885d10823412031c7cf0bca04e41c7802b00421cb403188c70f520c0410987ab00322f0c1a589cb1db6059c4f28487098e13144818f830b95018e2f28213011600ac010872d00c61ea4180807d03be39ac381838f053e341c5e18841003214b20efc08b00560084396806300fa17941098bff0ee61dbc6dc889103be1aa435f8db083bf084c5ff8e190475018e2f2872d0f26239c03186ff0ee61dbc38781df108a3a8c29641df8426077c1c78e2917fa224466241df84262f3462a82ce80c7239c2f2872d1cd60e3c38185e5042620fc41e8bcd0a5a3154803402180c600ac3c880211192215c4358db6804300ac3ca872d00c602442b6808b0bca0084155874d057e1cfc3a28e55071e0ef442e8d0480431794772803d042639ac13c8139054204040388a3103ba140c4bf8a8d0042253a031c02b01161cb43c8879500c606b6464807c80c71cb4015808b00fa06b43a6870f054204040318b52835b1cfc09f8a150722341a03ec7d70a161c0c39f874c805701f435f802a82330f4c1e240c1917e0bb2056c66b0cea165203ec4cf0d4e1a94060402b811601f405681df035a01dc7a4802b023202dc1ba812f03e1046603b801302321eb431d8dac823300c403b8fcb19961b3c811870507c2179c4cd402b81160af401580b706ea017408c806b0dba13b41088d5483bf04040ef812b00ba01ac1088d9f1b8616bc6c042118ade1a5a0d6c0ad00fa022c2628211035a04ac15e806b09ce35546a385991a9506b6056807d04de1eb40d68fcb1d82332c3878787110a2c22137c07d015a0844262808b1aca13ac137421183be04040d987ad1b86167c6d641df96ca2d5c2ce8b4a83673f2c7608ccb0e1e1e1c05c88810d2a22fa057c36b004502b60d980ad0f5a01f405741b3815a1eb403e808b020206cc5a581dd9dca018a0d9c101015a1eb4045807d0b5e3b9444d878500c62d040338091076e06cc2258f19117e041c381879b082d06ce59984c505d902b603e808b1b5a02b42a581011dca2d94031c12b00c601ac28140ad80fa02b4057cee51f9502b603b8dad036600cc4478de7109e3d244d2844306e901f603e854113061afc05680af0f3a1ac42ca81dd1e2e221414784e283bb02b435f807d1306022c08080fb16c902be05686bf00fa260c2b685491bd2232439587a1060202bc08080710b8e283c7938311063a1792057c0ad00fa260c35f8541119202bc68c872b03ba0b14639828f0bca0ecc2ca866b0cda1acc2038c13041e084423881f11aca2ea4219843919ce379c13d88f10d0237940ef883113461c0c4e082dd111e1c52147c21318261acc62a41dd8116332c4d284c508c23592057c48308ee304c69c86b318aa16542f240ad8d7e01f405681dd015d0986080812b16d507763ce88c913060774355858d0c3a376a0eec79d11921eb44c185410b2a02446cb85bd1cd2260c3ce88c916d6) (ReplayFast.packedGroup 6 0x28e01080a300c615b40058f611c3e03d43d1804d0e4a14f2070c0a30042018c2b6800b00e63db47b080f5009a14f439e875481470084031856d00550236031856d00420234640808b00fa0b043a6802100c615b4005806b057a131c36d84ed04b10236045802100c615b403e808d0016038436d80a30a2e14f42f240e18042018c2b68c8081470084031856d00161d1c15f807d0f5a1afc04584c70db613b46b2408d811a002a03ec02100c615b4005807d011b01fc3a486151dfe404203ec0210d7e038403e80a3055603ac7468bf71bae1ab404640eb8c42375c35690e70c6d028e03e80a301c21e4c3c5802100c615b400587471dca422407585e50a7a387c7db40eb80420e3c381883d107e3d6430f8d1281c301f401080630ada002c05187471dfe018c2b680fb0e561ea401080a30d7e40442f28f7f01d6041c0708b670b3e36bc3b890890e060e3c08740e181c2305477284830e06043e4208d1a820f00847bf84ce81d71afc07540fb80c615b435f8021119237b436d80fb0d461b547b5865f0d1236dc3198637175e098c29f81bb0d4215d410b89ad141903ee808861d1bc5028e01080630ada002c051879f0e561cb439288c910b614f46f9806b0b562dca051c0a30d4e133a051c07d00c615b435f8021210a028c35690110c3a375a051c6bf00420236476888521ba34ea03ec85d10b6142a031c07d01f6041c0108063009a164404680a280fb0084031807c81f7018c010885b00fb3dfc267802100c6164401080630e6203ec35f808b001614bc03e810f0fcd041e07d802100c61afc04588c91c723dfc29784cf00fa046207dc02100c6013435f885d01f623242c8808d1efe04aa07dc85d0042018c02686bf01f617947bf88eb020e024403f812b899e3712083c0211c7103ee42e8063004221ac2c880a281d7133c6f640a38d7e37141558dd080c714c407d885d00c6232438f87d10c3a208473f8e2c80c7018c07d885d0d7e14c408380eb1b8a3bfc010808b057e1d1c6f287ad0e86437469d812b1bda1e747b180a3196611fc2338c151f46359a095cde5011623cc3df8deb09ce10e2083c72b10ba1afc010800b1b26041c09588750e821c0c41688311b2e1e8467e80ef09062fca095c3d307ba33f46a3846b08ce365c3ce8c9c820f21746c987450f221e5443a8d97193a0f4c2408cfc81f71afc2988063011603ec08381198a16043e3d6874d1b22019c6e141078a621afc38f861d10b638b4047c059011d03ee03185310d7e008438580fb10ca1d24464861d0016365c6c486b1021e041a07dc5310d7e03ec42d8dc500ce364a07dc70b0fae1c9a03ec7d70e85018e010807d0ae2002c07d853d0e921cf4031885b0fae133c35386a3109103ee0108571005501f603e80eb0ae2002a075c74901f501f642e857100c7002c015853d0e8e1cf46e587ad0f3e3dcc3538eb7113500ae036800a8043022c01580210ade018c03e80eb0e9a217429887fd1b0614f4030806b16b204047348b7481f721d415e853c81d70084298806300561d1c3a2807d004215bc42e8d8280fb018c010856f0056022c075807d0e9a03ec3a381190f2604ac0d68d86825714c401041198ade14c464d407d8e1e00ac010856f00c603ac07d808b00fa008401f856f11921c7c0ca40fb8e561e3c3c588c9195903ae08c8301011600ac075874d01f60a8208cc301011600ac075874d054204043878063004200fc2b7850b11921c7c5ae878b032903ae03180210ade00ac04582c10e4a1cfc0758101025601f409f8391142a2c6a075c02b0e8e0afc03180210ade022c298841d098a139c6a14063804200ac04583b7015a018c15f87470f7203ac08c8531083a131444988c120610466010802b00c61ee43a381190bea0b043c8878d01160404806812b035a2d4a08cc0eb004200ac03187b905821e543c880ad076e1eac045888f1176046420e843b11921a6208cc1010a9640340958b5081d7008401580630f721d143ca80ad076e03ac44788bb10ba32da075c0210056018c3a387950f22022c08c88c90a62328a031c02b0f1a022c3a681cf0fce073c045802b0e9a018c01081610f2a02b413a8209041e09c416a80eb080e4222138c019003a020c2ca862f033e0f440d3853104e10586336816084eb022c015874d00421e5401f856f0f561afc29882a1020228c47a785c884c339dc64341cf804215bc01f802b01161d3446481cf0fa21c7c130426b807e1f4438f88c904c3215c30e8d78839f1e34387871f007e15bc0cac13f07221f5430e8d6280c700ac010878d007e15bc03188c90e3e188c1cb8d630f9e1f445144063804200fc2b7802b0f2a022c08c8063211104663c6807c80c704e41c782130fa60a840808a3112fe27241a2834b05da37f2010c02b011600842cb80630e6204642a081950e9a1de42c687950e061f7c3f08563059e0b440e7867a832b00ac01080630bca1cc40458597055e0afc3a28e55071e0ef403181190042260c398802b01161afc68d885d00f9046603185e50e6204640ca86171321065603185e50e6200ac04580210b2e39541c787030f9e1d340ca85290a4a006430a8e78832b022c015874d00c6179439880210b2e395409c838f0e061f3c03e87ab0d7e21740ca8ffd011a18ac4208f6b1a350656297854900322f0c1a58e691396))) (q (ReplayFast.packedGroup 6 0x9d61f1826b85da1ed2131cbc3007a41cc84c424d80c608ee09b897083f300d414541d78bba2e520e7c7d30faa3c42050c679014106ee13c838f1fda18420d9c391027f216c09f40d383b62e82050c0a10042034a08dc08b1d09034e39588e30b0a422a050c0a10fbe018c39587030e1a1c54069811b004e06ca069c3b30146034c1ec887482371f7c050872b11c6046c3d087030e2a0c043cf856d00c601c407085e509e203dc0d9c72b11c6046c78287df0e061c54772879f0ada03840318c7114a20656793811f92a6068208dc72b00c601c407085e509e21f7c01087bd1e1e1c1c44780eb1e0a046c013827912d9046e39580210fbe1c0c38c87c30116068c0d28fc281ef09e4706813712fa004406a89cd113d03ae2028206815f0b6474940a18142084c335823b00c601c40708021015e03ac29988e30afa14545498a950df6009c09a892b052503ae01085330e62084c07087df00c6022c463857d0a2a1e7c29486fb004e04d43e1801b008e05dc38189950e0a1c544c489f910ba34b40b8836b080a388a061c8ff17cd02be39587df0e061c5438680a1042619ac11d8671015e18d430f885d14963032057c8e30e561f7c1f88f24814300842c2800b0ce219ac010808b0a6614ec31a87df0e56238c53087a91e4a0f4c18b83bd1239024e427864f0c1e273a044c84b01123c9203acf4900623dbc5a1805a80c701dc0318fe320763d2420e80c301c200842ae80331fea0dd405b8195041e1b0c0e98f6f01fa04dc12789af13663c9c4c580cb00060552031c07700ea030c395802100c604341898f611fae422c00580f501ee1e8c0e688e70bc63a3405a823504a9018e03180930142030c39580af1cd61c0c2288c470fad02be010855d023e02bc38a40d38e561f7c0dd40a191261314045820f0d8613ac0eb80a11ad22e545f2869509fd02860eb808b09d6028464589690d5203aa050c7db0d1219b436c409380ea030c39580630042016c01186c3012607e40f280a11a462a8a050c08b09d6083c44984c51ad22f94460866b0461024e0108063018601d4262805b0116008c27580a1041e00c444980770e562d0c05a8c6f0bde024c5f287a3109e07fc16287d701a50286449872b0abe17842f18d690f3e238c460407584c6008411780210142047c03a855d015d028603a84c504c600842c280630116083c36184eb0142075c12689b3131638cc11740a1912602844278e4081d71a1c36c4075804216142c0806301d6083c3618f490366223c2ae803300ea08c40e78111023631bc437826a839f1c1c0e742718766028a131c02100ce17642e685d50066098c21580210bb2173401980670baa098c7be85d70b0a1604031820f0d8608c47a4826b98262fe43b08bb684c7018c447808b098a213c05786c309d635a2057c06300663f142628021015e098c03b8ee684c7223c0e9843113b6161c14b425988a2085e1c78ee0839f2a7481d41bb91c6212a0d9c021036504460188f6f022106ce033822e835b09e422c41958042131c36e90468187030c26284c701d7008403b8ff48187018c04580c310ae1f44447870701d60c0420e8f1700ee213c1f082d105ae06341b5819509d6008a0cac8c91aee180c6b9418d8fe241ac73140eb80c603ac061818d07220654107836f111e215c045886b2076213c1b58d731d0a33b20cac0631192030c42b87d1031a0e341cb8391032a0514383888f091a0f84741835d0fe227e4540891b10d61b0c01180c310ae40ec1f08063111e213c6b981c31d790656383888f2012279a0c6c06301861c1c44787d110ae043e7e8810790ae04fa061c0eb00c6216c08781070f9a2324045838d072e0234819814501f6224c273835b018635d43348d72820f043c42d80eb1192018c045813f14d227ac2478213028a03ec81d84e7020e063462d413f919204fa087c85b01d623241c8810f027f209452a812b8c2a046630e8da4821f11441c88a5f14d23b6c4f5908d091e04dc1078022820f224c4648cf90cd233da061c809018635da07dc7cd06e20e7c81940eba1ba01cc010810d01f63d844f38f2b01d6385a07dc021021a2324083830101f63a341cb848b0412161407b40fb804223240868073020e0c04078820901f6122a083c8c9091203ee1cb83911a8103ae6608e8d0b0a03d203ec6231e59018e03e8f4100c502361c883970f9a434a031c08d00c60e4401085610f7a03ec7e5856d0afa09ac38740638042158403187bd01d606cc81d4063804203f4031808d119229bc24489e901f2047c10780d10f7a15b407580fb811a00842b08ccb1d8240ec2028fcb1eea198414d40eb804203ac66540638042131c08f8062811b332c046802101d71ef42b080771d823f2c3c387050e1e222c4408c85006220a45458374811b01f4010808d023e083c08d856119963b04150903b080a100c3de8f750cba08c479b802101161cac3de830d0e062c843c38f750e260b0c34a8c8b2059038601f803d0bc9028e79b9032811b00842b080771d8200cc05b407d804215840868ec10645018e0108561098e131466440218042022c35f80630ada002c03e87ad1fe2023426386db21c23592046c08b0042018c2b6800b00fa3fc407080a301fa008403e854b011a1eb4031856d001614bc35f85cb141e284402c8a5d1476080452a8d9d1301) (q (ReplayFast.packedGroup 6 0x36427384c503b207fc07f80c3049d024e04580a1014a02fc464902d01b2139c26282131126008c04981ff17d5036605f88c901423cdc0608041014a2d2445e83e1052d02fe03180710182010405280bf042625fc5168a5501f227a405080a51e9a3cdc06c8b82818302940108514817f07bc01140a58232043c05280c10142018c46f90dd017e36ac5dc40bf817e046406b80a48233029408c80c1042600f4031810f03b604d40138ddf02aa0e5c4c38f9913da248a08cc0a500c6043c0ed81350182009c050836b1dca056c4c38a5d020e39aa087c0c10555041e1cb88c91c4d029601080c1014a0312064c38d1d9903163de855b1135029606280c11172229c05f88c9014a032442b886b0cfa04646f140c991da199c06280c1114e222c052810f017d031605280bf00c61314448836b03b6032408380c519a1041e04584e709d606a2062c4c51192031466940c980c6076c0528891098a02fc42b88c9023603246b98d75018b21f406240c987b20e2c15a886c818b131446488bf0cba1a544768b9c817f02840609088814b028406080a50e1e39aa052c0a10252041c08e8fd7014205143e6835906f60d6c04580fb06fe139c03181db098a00843cb84d50f321c9416a82cf047a02945c88b85019203145bb8ab7017e048a08ec0a1028a1f34464808b01f60dfc27384c5018228a4090873b0239041e464808b014203ec0a2837f09ce018c0ed84c50806041c71b8b9c820f02842028403011603ec0a2837f09ce018c0ed84c5018223b45dc865d0d5a081430e8b928183028406087cd00c6009c0108715025216c4626872d1192041c09a8623031a0b74297885b1e5906360208623072e13c403888b513323ba44958a691469041e060871501421f342d88063004e0084045814501f60dfc27384c503b60b6408380bd13ae277417f828300b23fa47dd8e3d00e241fc2814107828a076c52940c1820e03043e887cf01421cac0c683b3014639bc0e7c88f00c6022c26282d9109e046c3818c5905120bfa0c6c18d020f028406087d1040e04d437c86f700c6009c0108fd700e203841098a0b13fa26540e78e2502ee15f437d40c18182041c6388a5100b23e647eb81cf804214cc05089ed1c7a081a0d9c2d705a5041e05083e11cde2174083418d87c20284737806305b236aa060c85d01820f840508e6f020f223c383806306d60632060c0c1026a018c01380a1004231c45288a591f3229744bb8a551a5a3cdc1ae8355071a3f6c05d857d0bd10306447870701420514103885701821fc45288a5d020e0e341ad87e50fba043e43588571192184c32e868d11da37da069c1d502ad0306050820710ae0514447870706ba3a0c1c6810e8143034c050888f0e0e073c06081b31e8e0084135851500b6161401f856d04da018a135c0a101a6073c13c8063004e04dc1b48c8d14a22964805851f1da243741c88071002217920d9c0d30142223c38381cf071e3c2c05080c10042145402d858500b615b4069861f03d226644ca8e7d13f21bac20640c181420084299826b0366187c0f4899513f203020d9c0a101a6008442e8063039e1c1c447826b00e214cc01f81b30a76022c14f82bb0e5603e40d084c701fe26dc4a981270d860c042b687a30bd62ccc5b383dd09d909861868260831b0b640c642bb81a621744478707039e295c3f7429f81a600841c88e3d1cfe041a0d9c3690366295c3fb41bb871e06ea135c0210a6614bc86e858504d60a3e7b087a30f4a1c6c39588c70722187463c426b9ec200843d5858504d6231c464872b0f5109ae01085850142237c069885d0a6614bc44787070182294452b89f900b228fc540876712321ba426390910eb5030662f80d281430284147900b13ae03047d941b384f2009c09b892b09e214ca060d0dd01a6237c65e40a180421ef413a826b021629a40d980210f7a034c39580a10afa17943cf8f670426231c14f40a181c209ac4e5806300e213c405080210f7a034c13c8063057624ac09b80c08577009c060cee50ab61ed43c0860d018106ee30f8ee0827f3d8472f40d381a60e3c01081bb0e5a393c15d8bc50c2a07a4774871514d21c0c09f87d68577008429981bb9c82018c01380d3057614bc0dd80711abe32fa15dc0d300c6008415d82dd8b0a002a15dc02700e206ea069ce4101a632fc09b8063004e01c413c8021072204fc15cca6514ce39f40088e3d056f15f474042b18e5a15f4717424d80e203fc0ec8a2483af1cb42be87a2802313c401f801081a7093483a81d7039e018c26282d90f820d8406941d7a0ea3a3470f8063004216147b08fd709ee0b4407a843f086a131c0ea86c303ad0936010855b1c820adc4e68977049a0ac215bc0210ab6390438a81cf0f8222dc63b42b18f7a3b8a147c26b051e3d840108585001614bc74690dd0f7a1e8c3d28e5f0e361cb4463839117ee31e213ec0ff024e2cda135c0210f7a09f4158826b0722073c1f1834906ca142a158c391067e0d04155850b039e224415882d71cc6276c2c3885d0fe50ac601082af8f7a1ed2155c02105271ef4135427d851e09f409b8292852f0a5c011429b8a5e15b402d429780c6131c10789b71fee121a149c1a1041e018c07f84c70116068c0d2812709da2c5c0c48aca84fb00843de81cf04f90a3e01087bd039e04e41c7827d8696) (ReplayFast.packedGroup 6 0x27f473e89f914ca1fd4413835d191d015681d8e6f0152012408d80210cae051403880270a9604041bf87d110b21c1c0d38055143e286c7f489f919861fd472284e10bd9069e380871b0e5a18742164055828a195c054811b0092009c1bf88590202152c0388e6f00420fcc0ae81cf09c201544b98099012e0b5c35e81b303a6386418080190106115c32388b30c322fb4313867a80ab046c01084e102ba02a40a2865700920dfc38388590fa204042a58e6f00aa0e341f98f2b145a161c06c8ea9104a1fd47228ea10c322fb437488c706ba189c2298e0508aa0b5c4bc81f503c6290c33d87691e363f6202ac14500aa0d7476640558152015438388590fa2046c01080490cae1fd45288a5900b225dc51080d91cde3a84396861917ee073c270818b034e055c32581d30d7209dc0c68f8116e9063668b8eb1059d046e0548657009205141d583e72182340c62e8e830fa2216438387f50e021bfc1b9836d14a229640ae805914ba25dc510818d0eae046c0e784d3044a06a48418e81060a069c58f41cf8d82192a0d4c4d3044a13620c6ce3d1f7a034c26982250972231c7c6871f056d057630a82f6815302a409fcee5148102a605486570092051401083ab2182340c62e886b0fba04fc35f816902ba22e430941698ac6184a0aecee511361e2419882fd03ba04041518b66827f3b942ad8c770ab61f44772888b11721fcc70d8a510263016471e41218ada14bc28385f11c1620842a480fd05ca299208ece430f76250a08bc52f01d714c471c40db8f76226a064c1d303aa138408a8f9a8153215442c87cd01b501563e6821c809303ac26b8145019203ac26b827100aa01242be871f0ada161401f80a90a2639f453281451d520dfa054c0eb00aa01242be80a9108d03ae02a8049022e0eac2be80eb0c2a187479b872b140103ae02480eb00aa15f429381170756256c42f805914323b4c8444117822e41d401080eb00aa15b4024857d018600fc29381fb0a19046e73b830b0529045e07580490ac201546978ee5138d03ae075823901d6350401f8e4100aa15b408b83b302d2028a075c05501d601242be41199c821f44083c8590fdd03ae02a80eb075640dc4ad8e5d007e15b408b40eba0ea01542b680eb020e068208bc7d10e3e216430e8b451511041e38f8071007e03fc107872281d7390444b907505b201540248207205a03ac20190810b021b2c011405580aa0ecc083805b0092187438f838d20ea38f473e8a65021f3aa47204107820e016a02ac05b00aa041e024853280ab01240a2907500aa037e395909b00423ed202ac95b00b61c7c30e88591c7a27f473e89f914ca3e3446380550e0e024c3808229112e33fa049c7c50f5201f60108f8480ab016c29d855b0f7a3b943d287850f3e0c9482e404980aa01f4298814501260eac42381a10092016c2c980370d8205146a080df03b2041445090d71571024e02a807d028a00840618e41020e016c024838d07661c7c7548a67144205740d040499d1a068402480930d521a8c0cf4107806e01540a28d410b26037c01181051f3a03a206cc03f0ade14c471f8eef0a1a185406181170183008447440a98042030a02ac0550206068202ace4100fa02a401080c30eae39f45328a0505d615bc060807d015200840618757140a0bac01f856f0046254c02a40c38c2a187439588d9022d030638f8ea91f1a120c24080d0817b00fc2b78531211238fc38f861d0fa221645028e7d1af20bac5328a3109063aa2054c07d028a0eac42383fd12b60684053c0370a621b04052805b076e383c4508163112e42046ca40a5937204c2050c103026101f60d08ea100fa2fb402d80939f3a0122045c2d705b207aa03ec5e51d422fb40fb8f9d014d00ae16c8a32804302940158c490056029401081a080c71ca430c402181160284015807d04e2232405280630c9e215c01080a880c7018c0508e6e8043022c050802b00fa09c40528021012602f42c08d23034a016c42d86c31fca359a045c02b014a022c0d284ed0341018e01580a501161f8c01580a503420304050802b00fa09c4464806303b22e7442d86c31aea35ac43586890f9a1252060c02b004202f42c086b521b6029401580bd0d6a19b4049806303420764107907c817b0284015807d04e202947a688ed2002241a049c0a1005601f4138865d055101f605080a509ae0de4045806306fa00ac08d84c5012601f442b88c9112202f44358d7310fa2c2205ec857015321ac6ba409385b20bfc05e407d81424222015c0a50142008406080930152437446f802b06ba0df473189d700b2330479b872b039e04fa015c0630152024c46f8021098a0284052808b00fa3cdc816872b09ce00ac09f8891109e3164381828505fd00ae04580a1014a01f47a68f37012600842c280c30e2e1c2c015902a8187404c03ec02101260b7429780c11192216c03e40bf8e260ba40fc40a98126030405080a51e9a33fc1bf8f37020e39fc66040938182010405080a51e9a024c67f837f0f9e3cdc42b88c90c461c7c03e829b1af1024e04983010426029403180210116131405f84eb03b207fc07f8b771596159c63780dd04062f945f38695121202a205fc0a50045024e052802300c601c40608041042602fc464872b118e024c01087bd0f3e15b406a8f27135e022c05080a5205a))))) (q (q (q (ReplayFast.packedGroup 6 0x273473e8ecf0092028c0338145009a2fdc47280551c8204dc86e908d139639f47f4804901460514808872d00ce1c54075862d0c163d140a3889c828b0154720813721ba42344e58e7d1fd2012405180670a5e27345108cc101d63cf430e8f2081d73f9c64040a39c72002c2b680eb0c3a4082024ce4f1982028c02440c98e021bf4720813707221f54010834704923d4a031c57d0f89015601088a90e1e3a3c0318bb9028a05f406489cb00aa39020bec02111521c3c74780631772051406489cb02720e3c84683430fae218c1ae881480c70084454870f1d1e03244cc8e4102fa27b47ed80d700c505f606489cb005601540a2c3e305d9032601088a90e1e032474782f50a9205147204157849a06820a9c72d0b22417a0a2cfe905ae0bb476081db013603f409280271d860272092c04d0b223752091c13705da3b041b1824903b63c7a089c1351d9e25dc625817a81e30f840be40c99cfa008445487bb01f6032407882f30055032601088a901f639f40648f510ada063a07dc531018903c638f861d1cfa38b40fb856d21ba0a3a064c02111521c3c01587d710c620547a88e8f0e56236401c87bb05ea29b40338281207225141dd83a7064a11147d08d8c80ab0084454870f005604dc84687d710c620541ae834906860e3401587d50f9e008402a40a38042028c064802b026e009c748900b21ba4232051c02b03b60d8c09b802702a600ac1f18363026e00844c3900b211a0d0c031c7d710c60e3401c405590c600e2024cc89113900e639588d9109500ae0158d4100c600ac0a28fbb005e028c01c8d150f9a28a4590872f1ccd00e601581451f7600e401780631c3e03ec7468055009206e47b0822305a226c407840a380c61f340a283570e2a03ec01580491c3e3eec017803903723204089870280c700ac46f804900aa0dac0ed8157009201540ed896314b6262c4ed8125130e29741b5802b028a3eec72e8d15005e00e405188590fa21fd436f80631d523e3486e846b084d018e30a861d02ba018c3998701047a0b0c1eb90328147015402483b30146048c1c54125809201541b588970e0e10bc3fc83e110b2081a091c3b307ae028a08dd0cb131900ee010894712860cd4272402b807600ac72540db8a5e058a06cc5310c3a3a72061c52f1c7e38f205ed09f13f902be445889101b500ae01580af00760eac02a804907f2343c7c28353059e0ba417181c3071612dc25a82bd07b23bac1128857099209f2057c03b1e6e3842015c03b00aa02bc70887cd0f9e1bfc1fc8353028a012433f820700b200ac71e8fbd00e2009c0ed81230a06005414382d305aa0c1417f40af80aa012452880af0f9e1f341b588970b3502be01d8e108057030c3d6803b00aa012405e87071a1e076c080854b00563de405740c380760eac02a80491dd602f41fc8f851bf60d4c0e182ce817b392c01dc04900760154061810101b201c409281eb0fa202f41b581db004e046a092c0c30092015406c836b0076076c01380710bca1f44092811b8e0e152c08d412581b2012401d802700aa076c061810106d601c401087bb1dca2e2451240c38562036401d802100aa01240f587d1018603140928e3d10b2080c4fe40c380aa03640f5871f0fa2012401d8229007e00843838055112e01241b580c313ee1fda114c52f0fa2049210ec09d012a152407e85fa824b01c401381db06d6048c0108f33024a1c1438387850f020b5c44581a70bf617c407e856d012a3c8c4b7842f086243cc793846301a10496038812300423ccc10e82d9112e049210ec0710246008479980c50f6a222c16b81258fee069c52b85fb1fd2418208dc2d9112e046a091c5490ab60b6444b87070237027482b87f681b31f3438a81f90e2a012402a803b03b6009c038802101b21eec84488a90afe1c7c06287830a923a9416b8e890139036601080c301f6012402a803b03b6009c038814505b2046c0808e1501b1046e16c803f0e2a1f340ed802700e2008479987030b623134392872f034e046c2a4854f013a25bc7f48059136a38f4289856d0bf203f410e8123024a399c16183590072100c202828b01e60b1446e87a4843b083c30241a780421ae436984c3041e03fc67d8f3b049d046e01f8071023603f404a896f00b238f4289856d0be1046e2fd80670bed00ee01d80fb0f9a051401987150836316c38180451cee1c9408d403b807607ac02a81450fa2216410e8a8914a2016406c81a6843b0124010821d1b4a189c7728e69115d087601087bb03d621643e88049007603644fe8e691136080e4fc8e4483f73b947348fca83df0dac784403b807607ba0fcc72d0e0507de38f803f0a2107be07d8145006608bc38a853b0a72106c62d8e7702370b0c73382e7051500ee0f781eb00420154024814506d61f4444b87070fee294402c8a5d0236316c71e803b1d423ef406185131f1a15b44ae41ef9dca00842b08f331f9507ae010805500923cdc1d980a30e56236451b884b10d20e2c14485b0834f3a8462d405580aa4352090c099012e0b5c0e98236815303fc28040559cde0154054811b8e3e0ac2054c11b0042015402486570152051485f88590e0e069c0ae89a51e66009c03887d1056200fc0f585110a2615b43e28f67118e3e345328a5f01f227e44db8e450fea1384369835d08aa074c09041eb8fa2) (ReplayFast.packedGroup 6 0x27e009809f034f0bb4680417585c60c14167409f813e03720afc3791e9a0fe481e839d06160d6c16a8701202d027e0af8013013e2e34015415f82be004c1fc853320ce0054834415f930e297402c8013013e009c72e8071005600f427882b70dde1be430f87bd1ff61c4417e4013804201543e580130ab63b943da889b1f96234c16b888b01ba0dac0ed802702be00ac020813502b6261c4c58f9913b610c4452845f08c605d20afcee500421f2c2ad8fcb11a6037401381db00aa0dac0af81371e3d057e02a87d30f820372086c2f90219048e38f83970c4601044138a6514ce39f47678cc1012e04d445a40138026393c01087cb0ab63b9410187b50a6606cc0af82d71d86009c0ed8123034e00ac51c821c802708dc7fe80130a66419a11bce4f0bca1cc430a87eb00421f2c02a87d304ea085a0b6c997045103767208ee5006e080c69785390a760374297823700421f2c3da82e905c60bd470f907500960f8c14a816c8097187c7a68e5700960b0c81e82f320590bd672082031a5e14e429d852f1dca037411b80210f961ed417482e305ea0c6401590890fa2187c1cb871f10b2336c71e42f586ba0d940158f4d05ea1884179c2f313421f4438f885919b508de697853b0a72156c720823706ca1ef480d4237846e34bc2978e41060e080c18c802b206e0bc43e8885901790c6672083071a5e080c3e9816d10b202f471e42378c1234bc29782030c1a08dc72e8eb5038641d41f084010cf60a542c180de862f3e142ab4313880222220ebcf8503ad03762b080311d8201dc7e580dd016d0c1e2ad888b11221f2c44d42ff8e0e400a17ecd11213503de07b802e83c3187c0f042f9807a3662044c0c101110bde179902683d70da40f542f59e6e40aa0f7c70703dd0bc630f8ffe85df00fc82d42e5861e12a2170cb0d01810b7e4e8870e85b71c7c71542d380e218e215dc645005d0ade27890ea856b00f467542ab807a0f1a154c9551edd018e3968062815f225c05742a387320e4c015429f8e4a264214dc553005d0a5e1cb8a08852b1c7c672422b841e43920a1c14304550a3e2b6908e851700f41d14289872a3fe2143c72b1f690a167a5802e842315b410842839a7a2d22140c345005d09f603b8c5084e33cdc277426f81823c72136c0c11e4909ae060884a84af3dc4017424f81822122046c0c101190576310815c849b260c2e742498182146a11ecea117d908de2bc855084530304426416d8182407c39580df0f7a15b42c28ffb0f4203840108055060208a44bf816d004508a63e98f2b0b0e143c772855b0dbe234c0578fc0844742241c3850a840f186c4b186e514b605c2101c5331a5d07de39887ea83eb31c48578d2c80531934014815883d71f4c09b87f3215e056a0f1c1db03e61a3a0e1c3ff1d69030606088d8836714cc0b1419f826a00bc1c7826f1da106360708fc682fb01543e98bc30a3d057e3e5880e828f0c3c2c2810d01e904ce7b7803106e903ce1b483ad1ce503ae09981392151028e075807101461794278802b04f203840798145826e009c07dcf31047503ce2f2853101d600ac05183650fa60ee4070852f00b6149c2b68707112e0b643fb8a5114b63c9c4f08f8505b623a425f8e7b07c23c4a075c02b01460d943e983b90bca14bc0b180330e0e225c29887f70aba3ef4528900b11d201e47af8ffb05f6037c03b808d0a3e3c0420086ab0c521622051c5e50a5e14c405186291fde03ac772855b1c3622e407d40eb877223a484d8f8507d23fec68084b703523ccc2ed8f0108961b0c07f888f16d1034e0d288748147028c7f785e50a6213c401583b901c214bc03880d301d6016c01b8df90a0617447fd40eb8fa609e409b8c71004e25aa069c53109e200ac13c852f0a4e419c09b8369004e004c00b861b033e261c06982248147179429884f10772038429788db1e5e215404688d31f7a01c4004802b0fa609e438380a312fa03ac09b8369004e186c77c40eb9f7a016c2b6907081473ef43e989f90b66016c01b85030b9e1744539408d8dfa269a024c021005e00ac079808d0c4203ac42a8e410092193429780a3140a3ba47ed8e38814700bc0158cc11c71012650c8059009201fc05140f38042218c01780eb86ee057a064c02700e2253a04bc5110536144a017ccbf1c8203ac01784f1007e03244fe8096819304dc76d85b310a1025e0a2802f0c3a03ac01f871f1c8204dc1c887d504f200840618ea50a263ccc117856d004e01c400882b9139a20ac41388c710aa03243cf402f8e5a05147508da50c5a00bc03b87150066182c0b2870312963f82017c0eb00e2390401381450e5a015409b80210e2a1c0c158854b020200bc84689cb1fd2330c04c80970c72138416b81d3115a200c22d402f81d60514158810100aa152c38a80711c82009c1c887d500420f841f180f30ada3c6c033901d002a00bc0d982d5031a0264180879d12de3c9c068816d08fa118c2708b3a81e70ac4080854b00e2009c09b80f30152075485a40f385623a04456854b0e5a1c5438187d91b4a18b42708147013225bc805834706ba11540f184f30a8e03ca0a3cda50c5a3a8439682d70366115c00e801503ea20ea0a2c0eb1c820e443ea82790782188401e821303d23b844ca845100e236fc5508a910bfa095a075ce41026e0e4486e908d1396)) (q (ReplayFast.packedGroup 6 0x50201ac005000e00b401a89cb1cfa3304034407d8c423aa2034c7bb02a500d670f81391f560b92016c00710ae0084002807d00520d9401681932016042c5288a6914c61b7c3109092805b0014010807d005200b475a83e1006a402c3479074806b0084411889106ca275c21781db20e900b6010807d005222440028365000e215c3e88013005a1c7c05e8ea4805b2244003800500261cb46d2823d10d61afc3138cdf10ae1fa4331887f0ec900a61769034800b00147c28029000a02fc01a83f902ea00b40918007023a215c72e8013020200ac66282cf1122056c5de806916e21dfc5a7415b80d6188429b838116c102fe0918007023a215c05f800500561f447c290410e4a25043d188c70ada0b6c0484123800e21ac08ec0bf000a0474091873b02833bac4dd41239dd63e144a09040823b00a40028035057a004c72e81010056001c42c862110e23bac7c28f89070214c45b0806b1b1502fe3dd87b9000e215c00283f902ea004c72e8101005200d47c282bd198a0b3c43688910ef21ddc0ee8b70806b0fe40ba8f4d02be3a0c05f839c805b0fe47a6802d006a4062002c02100521eec0028cff0dfe22c2002c02b023a084c01e80710026040401087bb024625fc51680048247032c37880cc800b001c3e8802b10b2048c39680210f76004c310811d010e00140388101072e00a475482e10dbe3e243cf830101223b9401b82c920de25fc4be8587043e328208ec0070fa200ac42c812300523d340b640298056001c0098027026a2164310811d010e40941b581170051021e0808071007a021a08ec02b000e188442c80131cba069c08dc071020204d4013836b03b634b401490c912c616b4511864a81ef0404164408f804e22c40ed8a24810f084c1cb802102fe266407c80cd01961eec3784011826e09e4013807109e200440648087139a25fc180868f1da203341f0811a800f001c0478027028201c40b180e1023a004c0ad817d1cda25fc657858703ae06cc07b41d780561fac4f6873082b7056c54741c3826e09e4103898683671b940b8415b800e023c013802102b6069c0ed88910365056e0108f3707f209c41d6822302b60d6a047c08f02c7070c010822682af3bcc0b8408f99960f847608007023a004c06d808f01a61cc40ab8a1b0ca21afc3f587d30d1e3b94734900b0f1229447224157800e3b6c34787ea81a7063c30f85de811f004c03b8ec10bca39a40b181650812011429e400782ae29dc0ab82270026075c35f8157046e023c398908901a604e40a08071020209e408e81eb1dca00dc297870300b6140c837824d000e171c10e8a0e846f1eac7fd421d81c23c9c30d80cd155a20bc4188aab02e62a920f5c14101a601c484480370026075c35f808f027204040ab827901c204740f58549000e170c5078a131422186c2c3821f0dca026453181f785ae34020f5cee50a06024484d408f81a6075c009814102ae0474298861f05e21afc04740d383ae0504009810102ae03842f280a30ade3fec3d587b903d6143430a80d3154d07ae02c86bf1de9075e0ab8a8e81bb0d741b280dc82af42243e9814101c2004c010817d02ae179409c838f0386075c736897f139232bc131834a83af0e3c09c8013057625243a541c38ada3d420abc02121121f4c0a080c10026055c1508ccb1d8211443958e8b015a05842038cbb0e261c240dd813b034a3e940228e6482af0504009856f02fa0384736897d043e25fc4e48ee5004242240eb87bb1162095c0ab417d80420c04536414183d605020b6c03703cd05060be816d1eb2189431587311d6a070c200803703ce43340a08091043905f60b68e1f03ee0da40f183690bca0e3c0be8217846e27320fbc1f702db05b40f58e1f12ce0d9472e416d82da387c009853120ea07ac4b38e5d0fa6085c4e58e7d031e089e2b6909a82db05b401581eb03c7387c4b381e31f4d05b60b681eb1cb905b670f80c10fa609d41c6838f12ce3e9c4118eb5061e085c0b683e1139a402c4bb89d71c9a109c11384c11cf509d63e98135068e2a0c4e642379eb21854089421d8aaa151a10bc1391ef63a5c1a44203822627320f1ceb507c2078a0f5c0211ec229b20b6c1d303b609f208ec11d1ec207aa08ec8550182004c0b6802b0bca080c665872b158a00843dd8e8b015a05841db8407023a390c70784e11289080e0388013020205b42f2856f0056038442a8ac500421eec53683011cda25fc77289c911620a041c682290c2a191a0b6c85521121f4c0b681d7158907ae42e8a6c83af004c080872b018200843dd8e8b14da15b4188897f1dca272414288b082db0a8453b8451061a085c30a816c82b700744b3411b84120e3425f4115804e076c08d8d2c81bb0bb41f490b2818b075c4b9409f92c6296c3fa4013813e09e4009855b1dca03143e588d30f6a226c7e580dd05ae222c45481db004e0d8c09b87d302b6261c4c6896320163fa452d87f70dca1b8c7618cfb0c361b4c01f853304390316772855b013e004c14980dd06c603147d388231d6a070c0ed83e103d622942138e870982132411381151c6e09da0f5c9db03af262c11d40c5813e0a4c06e813706c609e400982af05ae3b0476181db004e1ef47c281d7018a3fec278801111161f545cf89cd13be10c42178347098213241f0838d044a12d20d9c85d03d5) (q (ReplayFast.packedGroup 6 0x1840338057014a2bd406e886b100d029602b868700c2019c36a86a715f21b6c47e82730481018603080a5014e2bd442d80c104e62be447e8ae6814f018402b8687019e201a052c0610042015c34386d90d461a940d88aef1b4a2bb4283861d15d23104553406180c2015c49a8921126224e43698af315f22bd4573873507960c843db81b1148e292401584fd14d6029431e886108ca130c1b48ae5087a2b82052c81b10322b8c0c88aee80c3015c3438061126a2484498893915e62be457a8ae707960c8405286d7014e13444f784fd0c7a00b440d881915c62bbc02a8190814f015c3438061014a1b5c49c8ae712422be4238825f1581029602b893915ce24c457a892115f21a8c35486cd15de2b0440c847103623cba030c0570d0e008436d86d50d461a945778aed140615bc468872d1b4a41640ae806101ba0e940da406780ce175457685e115d614fc2f58af300ae042457c87a50d3e02941878573004227544988939149e2bd4573873506421eda052c0670bd62bcc02b8687014a1b240538af5019e3902052c0bd0149042602b86871242348c01140bd80ae008449089390da62be4573820f08ca2b045d58ae4814b019c2ea85eb0a66182405280c11f0a1e92033c05b0d4a176c2e782dd1c8215f401b85030c12019c7fd80a58c3a18cc57740678dfe1bf402b802112621b4c0168249041e09ac31a819b1581015e0028057017a019c57b8a87150a042c16e81091e661b4c57980bf0eba06c40158e81026e00fc2ae80a9019225ca02bc0bd00ce2bdc44780a500ae2bd2085c0bd00ce2ba457b85310e5a042c5768e810a4a14a42cc86a3008e2bac0da8c5704d209cc1eb8aaf15ce107c22d410b80ce2ba429880bd15ee1a9408e8aeb075e152c3418f9d021504760338ae90a623c6c352872d017a2bdc3428c571b7a00cc085805715ea190c57782690a42133408e410b912e19f40f885b720b102f6033805b017a04262ed85cf017d02f657b806700b61a94085810880cf2bdc05e800500ce13cc084410b98ae008a084caeb0a9602e472080af1edd019e05e8af70216048c57b80bd0216019c576856f0211048e341872d00ce13cc27d8aeb0a963d1405b814d003214ac351811d937e3c32085c8970d06184c33384f30dae2bac2a587b0821302f42798aeb0a960c8a05fcaf315ee267c575405795d22a1c54283df100e2bdc08481b90362015c160802b005e04dc4068ae106c60d7c1b380bf10c624ec493893f010a1f545798af908a61cdc190887907c2132c4f889f3137a0a9444c872105461d3c3ac8a4d069502fe43980be8213201c57b827304d22b9c557841f101a116a067c86b01822be40678af3120209041ee887505821d2413986d9037229f206ec0bf15ee1a1c0608af900421b6c36a866b100e22fc269825312022bcc067c7450ff902fe0608af911e62bcc3a288f704820f7443a87d70e561ffa052c8f110b6029205ecaf70bc217ac575899f15e5029e42d88f9014b030457c40559c8222b402a87cd014a0e04298886300722ba403684da814b22b402a80a18f9a01a638a81f880ab0d8c5708809100201541448ae280ab136c1e882b3070500b6498885915e900a6310885913fa39f428e8a651d52424c1c68f4d1c41004e7938e350026009c72087070eda00b4014805a805b1eac793805900e214bc848853301221cb408087ad02823d9c1644013807a01c40098135005a1dac3838e40805b01c401e8013027204d471a86e10eda00b402d852f14ba016401e80550186143c2b780de80ab1eac299872d0f5a04a4170879e805b04d479380298ada0a2c011401382121dac37986f50c35001e38f8e811e3630da002c007005a001428580551f0a00a40ed80131cba437409b83630faa092a009c0551f0a00a400280131dca0284167806912de25cc02c898b047600ac3e68bb90c46313405340a180aa3e1401481db004e0f841fc813706c61f547304055800a0152047c7d3005d022e3838004810f00bc3e64069800e009c038801302020b5c28c4035825a0282000c07112e625fc000402d800a3902000c0cf00020262006c135007a0322003c00500aa29da002c00514ee001401087bb03f500160038005005a00d41c88c99001a3eca01ac005005a0da400681e2805b003401a9074801b003401a812b000d00360388013020200d40168005000e021c36f871b0e3e01a430c8ea1047a1eec42c83910c4e029452f897d104a231c7458f890ada3c6c18080cf01a20034000847d211a272c8058fe914a2196477285490ac6023c4588099027600dc045801e814b0014003802d00d20e4405240a7807e15bc2894087805a0014003808707223aa452f80a59db60a0409f4087800e216401687d1010e20844638c39014a001c3e88859010e20844638827071a01c40098101006a00b4002803f0ade191c00882ef060204ec02d8209005202b40538ce2814b001c3e88859010e20844638827071a01c40098101006a00b400280bd007e15bc323801105de0c040528209038902f601680bc810f00b40098a6514be39f47f489f90eae021c05ec091062d021e01a8005005a037400388590fa20b7c03880130202021c3dd808e810f06840c1805a80fb18347074035805a00140038013072a04e401a8621010e037403481931eba01f2034c71b0f76) (ReplayFast.packedGroup 6 0x405462b80e880ab0da47d8868e807700ac045802e805b00bc1c8861d1d510036347836903e5002e006800b15f20304016805f072e2b8c1e883c5055a053c011402d80162be4060800d00560e4457183d103220efc577829102b9002e006802100aa00b4270805f001600ac557802f088e2b841b4834e805b01541ed84c1001a00b402f84e5001600ea016c05507b600b457b800d04ce09745578ac1084610542418ae115ca2b8c1a6802f00c20e1c0d04055805a0034573846b08ca11bc2388ae315ca2b7c560828d0312017c0b7825515c2116c20c8aae805b00340168ae708d61194237847115c62b9456f8ac107a20a340c4805f02de0ef412a8ae1155e1064737402d801a13041ed802d03a6099c226805f09ca00ee0158327014e120456f402d801a0084557800b00761382005c00d005a2bc402f823f1582062c005403b801a2abc01d80b90d220974560847d090a2b9456f8881000a3d84461821300ad00ee0ed81d90045003601d800d15ce099c55784d300aa2b942098ae1082a2bdc74a802303b602e42668f5f0d22019457c849d10fa0d6c45f880080cb00ec0068ae704ce2abc269805515ca104c570841515ee3a540168af111f623fc57a8af31012213c3ba4055807600345738267155e134c74a802d15e2125c57c88ff11ea2bcc57b802303b602e434889cf0ee9003601d800d155e34042078419083e2b945708af707f201b4011400d80ca00ec5438a8503a601540f88f5b07d2003418781aa80ab00ec12a80050982019c572840b08222b8457b869500aa21f4461881280ab015425c406d870e204a033c34f07f201941b18ae107ae0e0c15981b480cb130401d822500ca019c7c28e7a80cf00b4578803b044a2b0434e806709562b940df8219135627d44d4895f005613040328ae3067a2b8413b81a1000a01b41f2844f053a223457b406d88222bdc34a808480cf00ac06087d509820194016803b044a09dc0e981a1026e12d41f083e906c6092a032c055094e12c4167403b805a2bc402f806515ce090c56081890075019602f802b005a2bc40328ae300762b0411f8aaf00ce2be424b84a115ca0cf457082cd088e05ac0fe807680cf00b4578805f00ca00ec560823f155e019c015806d15c20d8c1a7406d805a2bc402f806500762b0411f8aaf00ce0f6c015816b07060acc0dc4055805a2bc4573805500be090c0c48ac080ab015457c8ae700f62b040168af112061a6c011830f14062b7c25d856d0b220c6c03689ef053a134414c83cb07920c0c57a8ae113860d341c389ab10c6369c10a406d89fa0fb4466865b043501560168af915ce01ec13b8ac115e2240c34d802300de27bc4fa84fd07da274c31e88cd0cb6194c43b887910f608643638af715ca18840a786950886071c577806d040a0154574908101b501be011807b158200b45788903053a2a1c5428f8505a20b3c56f806f00ee0fe40638144810b204c825861280f700b45788903094a09545728aaf037a21ec207829d13de255c1f2400d804e0034038897301290186017838f06ca2b8c57080610779019624c8493059d0186153838480bf00b45788085155e08fc1238ac115ce018403283db03fe08d403d81c900be06da042c1b1069d01960168af1047e2b0424f827f00c2019411981aa80cb00b4578823f158209fc24f81cb0599017e02f8065003d019e0168af10012113447a8af680c31abc030403b83162b8c0168af115de019c01d8085103e3bac57c40858d820a1a005c03b00c22bbc0528af9010a2b8c2408477103e2b7c5728229039a08d41188e8d001603940c04085810a0622053c02f05020d941f18ba4810b00ec03080bd0016019c0528af9014e02141e78aef046a02fc33286730cee0734572847b15be0a34193806d077a13940d78f92814f00b4578824708d62abc57181c1046a0622052c061005a2bc406080a515ce091c55781c1046a00ac0c4839115c502960608067019e2bba01dc06700c22bbc05380a5010a00ec06080cf92522bd440e8ae3017a0f3c0c480bf878a188c1488e3a814f019c05f80a7010a128c01d40bf80c200b4578849b094a12bc5738247155e06240e0823301ce0b32053c061014a00b45788247155e07040338aef15c6029c1198eeb15f2207c114886301462ba4620834e814f2bbc11680ed11d502960168af1048e2abc0e08235046206240778ae308ce2b7a01dcaf900ce2bbc052803b126624dc57a8819045202f407788d680772be4052806715de00b457b80a7127a2bd440c8229079e02f401d80ef00922b7c3f6847b15c210cc57240a795de029c05f40bd83fe0622053c02d15e21b0431f85cd15d102960338aef005a2bc424d8ae3103e08a4360863f126624f457485cd017d019e01686c315e101860168af10d86018435886b511c22b041078e1f045501860308aef005a2bc457c8067014a1adc360861d0af5029640c8af5103e2b8c3598cf3207d019e577802d15e2019c43486c10c7e2ba403681b909e60d3c557823f048e2b0404286b3127a17da033caef005a0294578406195de00b4578806100ce218c052c64115e9019e57c8aef005a2bc440f8ae30c7e18743108ae90122062435b40618d6a2384560820d00af00bc015402d80c2390402b80a5124224d403080670d0e00b40538e0f0735029e0308022814b)))) (q (q (ReplayFast.packedGroup 6 0x2fdc7a28035003f2fdc01587d5000a000411284d3003e2164383805f02e201541c68a5907c2288425c8e9d1dd500ee000800716aa003401587d5007600fc38f861d0a6215bc323851105de0c044fe805904123b6c50c8f2101b23bac671838d125d00ee003800d000a00ac750823d0e5a14a45fb8f1b005a00d600f88590e0e05c45e381ce805b00ac3ea80050002007c42c870700be01541c683e10351007e00188ee800f00ac3ea80030002320c4e58e7d05f63e1403b81430802001c0618ea1047a41643138f9702c9001e000802b000a000c3ea8c8313960bec2008f85028639f4019800d026e29d438a860b0a06181c7cb80071d4a08f2006c00d0023000c0008fee801b00ac09b87d50006001453a8c83045e42dc4e540038006000466a801f0006045c00288df00020c3c2a5800d0d8204140ec809b12f2285c00885c2801b0684000800319aa0004001822d061e003406083b9097e0f8473d84c10e56237c015836303b6109c4eb900b06a100360018001001a3352008c5cb0ada366a006c0031d1a2fdc01587d5026e007c08b800106c643741a490951c3e272c2c88e7d05ed000e001801f0202003401a812d01d201f402d400d8342000e00f810100e200040158279026e009c00680c10772179439580e10ade000c00886150fae09b2006c027005604dc00f810100e200142a5802d007602644b7897314ba262c0068e590002134c11283e9214a12ec25a8019118e3bac1c68bf71f5100ee00081f6805b00ac002801f0a960314169401f800200ec016801f034203fc0008e41014600047fd80df0bb63c0479985d70d862d02016c01f000a000401587d505621c7c30e803f012e27f473e89f914ca00340168e4110b21c1c7c68ea9118e0e341f484b718c20022016c01f056200fc30e871f012e27f400289f9043e00ac3ea82d9034203fc0ec809b0a92390405788590e0e3ce200fc001005609e409b802700ae01c401680c10772179407084f1019225cc006801f005609e402b8071026e009c01685e509e2038407d4057800200ee1168e8d0b0a42b2016c2b100e200ac3ea8027026e000413c84f10e3e187401f85b30192186c15c89fd12e6261c289823b0ada0034828885b1042209c463838d003f007c07f81d503ee025200fc001044a134c73d400d80023e12005c6670cde1652001c4f101c2381c3ab4001801a000c0008077003e002c7a484f30265002e00f802b00ae000c01f802d0182000409d8c5b008a002c06f829f0a79002e0008003027600ac0178057000a316c0228897003e114400583b702c202b429e840711860afc5138ebc80170004001813b18b6011400f841b00ee00ac02b803f005a00c401080790b02157429c85d9016e02d417381e51f863aec005401f8002106c03b805700060014018813b00b6007c7a481110266174c1db909d19b1007e001805b000a00ac000845100ae00bc44b801f0a6205840568407210234ca00fc001083600ac02b8003007e00b4130802103463ef437f8f15001721a41d380388003001400181a10002019c2bb85810ada00ac02b8003001a00fc016872b01820084799813b005e002c4a985d912fe161c41c805c8017003407f820f00ca00840008f3300ae00fc001813b007600ac047802f0ada254c4bf8587006e002c4fd85d5003e2a7c132401f95ae2b3c56a875d0c821fba005c02b001a015c01f856d12a600840008f33000600b4060872b0f4225fc01b8f27135e160407f820f00ca04ec01d800b058a0b1c00f818715ba2b34564863f08ca0942005c0ff041e13c4017800b05b238641188473159a1d4c28481ac80cb019401580570006003401f802d0e56030401080011e6604ec01780670ada16042bb885f0a5e407c01b82610f420c240368953041e03fc4bf858700ba068c037800b05b238640d282310b4a3c5456985590e0618a43ef867a80df000c09d82c5058e007c037819703322ca458e847716c501be56e8ad31592067423b8ac680bb00dc09385d300ba140c00f86090c1a1bfc0408ff307ee19ea036c0030341019e01580570006003401f802d0002037a032c02b00ae000c006803f005a0004032856d01bd019650282eb00ae000c006803f023d00b638f861d005a39fc04b4001801a01c402b803f0056023c298856f020200041c8871f0c3a01944ce847d05dd00060158057001a0004010806d0f76390c0be80670a92226a036c72b0182015c001800d020215bc298803f0a96019c18087a10f5617140ca8a0e80cf015c001800d020215bc298803f1cda3c9c5078ab50b8500062b78531005e0f8c032800500ce0b64180800080cf00bc44b854b0e5603041f183a90f520edc0b0900d1186101c69a40018a96040400085871fe5019604783910e3e187459e802c801b41d4001c057007600ac047802f00420014001800d1c3e43747b08fd721c601543478c47086a110442a8859139603041e68167128a251c14785310a961eac35c85c0801b009c0178369026e13c413c803f00e22e5a001c005005e04dc03b845114ea3f8c14d8f4919de272c4e680f912ee0034032800314e100360e9800c80cb00cc059837501fa0c742ae40618c2a0e341364057807600ac01785e50722216402b805f82ae3b4202bc239000a04ec750823d20ea0ac401b854b003e02040d08101025a) (q (ReplayFast.packedGroup 6 0x225c08c8a5114ae28fc00940498002000c02d856d02720e5418f8022808b1c1c44786bf10ce1db2012c001007a009201dc2d705b2340201ac00101e2193a016c0031c8100764f18022802f000c011400b8556008a003c7ab0f5a0502001c0010c42001c00b885900160e5c0018073005a045c326801d1431000e00b88590fa2011400380050006195a016c001000e035c72740178002001c09a800b005a005c5c3402d805a001c039804d048a38e200ecf61003900b6000800b010e001c09a802d022e1c54381872d04023d545c3402d8002002c003804903b6009c1cb86211c8e000400380411c9d007600080591f3233040bc804d0b22433a005c0070016335200bcf551981002e0038e5d000218841ca83630406064a003c0010c4204d401e8017000e0e5c109819f017626644ca8f991dd239f407c89f9143229a43ab800b0fa22164754864d0c961b7c2dd85a10fea03341b580712075002e0438068800f000400b803d0c4204d4003852f00161f4442c80450c9a286450d8f9914ba27e4692817b02ee0e34104805707ce134c25a84b9118e3e3476286df1a061fbc01587930296222c44781691135002e0008621002e001c297803d026a002c00e87cd07ce0ddc1aa838d005a01440bd401d8002005c3108007007a04d41ca817b133239f43ab8537029e0072016c0010c4219343248e9d1e421ae44568992803b000400b8005001600f409a8621072a05ec4cc8fe9132a3b6c0c9835d0faa0d2c1f0801d16aa3e6450c80070a5e00ec79081510c0e00d200ecb550a9600b2005c001000a00f40058d0f0002188409a83950faa3b2c641400b8002005c09a80710a9604040ed90c8800f000400b803d0c4204d400e87d110b20114002870700ae0f9c003800b071a05ec4ca8f9913f228643fa87ef039e0d740f88ede801700041f3803d026a002c1ae87f514a229647cc8a211a4a05dc32584d304121afc4bd400b86aa3a0c3ee800b0299001e0008b550e0e04d4013854b0202001c864835d03a63b7c01690570fdd015e000811b1a1d01160008621072a00fe1b482031da10076000803d026a188400e817b133200fc00b8e7d0eae028201fc001000a005c01e81350c4200740bd8999132a3b6c7f485f50faa064c1a5835d06c60f845aa802d05f500ee00087d5026a18840bd89951db60d2c1f0819306c60d747748a691312383415486ed104e216c45687ae806b00040f88b8b112a2a6a016c027020202a42698120803b00041ca801d1a1d00ae77587b2803b000400283950f9a0e3401e807100563e7a00bc001026a005c01a801d072e00b405d40358002005c297862110b219340988a18803b000400b803d0c4204d400e817b005b42dc4cc401d80020e543e68001003a322414b401d8002005c297803d0a6638f429d84f1070227f450280590b663ba450c83f903c206d40a787cd06e20d5200bc001026a005c0168397033e02ec4ca89f9000a00740f7903a805b000400b803d0c4204d4002801d0fa22164383802d006a0f9c01d838d02f626547cc8ee913f2286453487f518e21fbc3258ea906ba00247228edf0d721c7c22980ab016215f42f9403b803a00143838035002e00b46448fbd0dfe430a01ac00110b20e5402f402d800218841b581ef14a22964805811319123ef40c9838d0dfe382200ec22f002f000401e8621026a009c00b8021072e067c05d8995131227e47238159003a074c0ea81db06ba1f4442c84e11cde391422a401d8002009c01e81351c8e05640e981d503b60d744568a2e802f00040388027007a188409a8005003a1f4442c87070006001c1f4835d002e0e340bd8e47132a074c4fc8edf0fdd005e1b4835d1a060d5400b814b0dfe140c2ac8612803b00ac1f4801d0faa00b200ed0c1003a41b2016c001004e188409a8279072a27140bd8e4706ba266477481d303aa24ac53484d30dda424c22a885b115900ae0008715004e188409a81db05b20554723898d071a0e547f487cd07f202741ad8549002e140a003c001026a027c0ac40038002009c09a81db151242bc0aa4001800e000c0398e8d000204ec4054001800600040038e8d00e6051c0f68f6d0d82045c5bf856d01fa0c3c116802b006a00ec06083b90e5612fc1f0802d141e284c8058a1d0d1e1f5c044403b800e000c0008e8d00e6051c08b8b7f0b222fdc17b40358006001c000807303da3db474681470d82045c5bf856d01fa0164507802d8b8615245ba401180660234136800d8a061f84005c5650c25001e0088007001a04ec005800300023fec84d8c5b008a1412005c005000e00340168e41112e00ac1b285e50a6204ec00180010772030402d83b7015a002c4618cd700ee3e1462d82d10a9a0f641ea8aa71c0639ea016c00d000e000472080a3005a00047fd85d7213500b60018e410bca00041dc80050056016c7de808d0c2a3fcc462885e801b000c0158137000e001453a8cbe800f001c006803f0e3e187404b89fd13f23904001807700023e14168802b003f2164724400d800608e4003c0030002003401a80fd0206089400381f109a609dc35c801f0c3a14c425e401f80063a8411e872d005a3a047a2852f003d00b6750872d047a3c6c0164035801a000c000800716aa00d430e90870c8d00d601d852f000e0034001800500563a8411e872d0122) (ReplayFast.packedGroup 6 0x440068f37026a42a41d6814907ce09bc079801b029609ac30a862b10aa005c4ca8f9913122864696864b004e2dd46448f970d7e0fca00bc001001e004c01e82b502ee134c6d94011801e000c0068f3706ee005c01088ad10c61c5440a400d8002000c007803d033e001401283690fa60074008861f0e56006442a885d003e002400680290a5e15bc01a89fd00b227e450c8d4505fd00a600180130e563ccc55189fe8033003c00080130022187c01287d3000a1c1c0cf805502e2017c1f08a51071a3e6471286bb1b65004600780010006007401280050e0e067c01e873116aa0064008852f012200a442a807f02e2017c0b98a5114b23bc47938a210602035432885a9019500a600780030002004c0028025003a00f40cf87070e622d5400c801101223d1429a8537003e0cac3cf874d0362003c009800900521b440c240298006003c00980090fbe00ac420802907d6088425c402b800600040a782288023000c00087d3026a003400f885500aa05c402f83e114a229641c68f991442004430a864b039e05dc35f82090055003600180330dfe003200cc003002600040078731006604d4299855d1f7a15f45e28e710a521bec33e8301003204345c0401f8002000c09a826b003e0e3476e401d801e000c0008013004a1f4c1b48005033e04d401e8071004e34b400e89c503ea261c42a838d00123e6480582290d1e18541f08db302ed00760008369038634b2007c003000200c40078041027a00bc79b8e411e9a00dc00e80211c3e3d842d88043131e1c64386804a8083000c002800f01c500c600980030002003c0188117005e3cdc09a80050e56422c071856d0082063c0698a0510aa3ba400f40318006007400780211ec20f32007c0030002004c0178f37008e012400e8213007a1cac01184c30d82040c12889af1f323c9c02b800f1f9100be0008005003a0a14018802e808f00040018049003a04d40cf8f3700ae266473e80470ade00d202bc00100061cac00e804d817601840c640478006000400e819f1e6e04d40248213007a001439580210b6204a438287190e1a225c1b5804d083601740bb8995131227e469687f910aa00e412783a10c56011c29b805704220c047b2405d8002000c79b861511d6077c13640578006000400e819f0e5604a41b58005112e3cdc2d88719042609ec16589170dce2f2a026c00106d60124002807105b2040408a40498026000c000801d00423ccc10980050e56037c3d080630ada0c04184861f0092390444b804d205a008c26181ff09ca2f8c19d8bea809b000400e83e30fa606ea024c0030002187c00e82130e5638940cf8f65132a04a44c4858e806b41e4000402d81ee000200ec0030002007401690370272001453a8e408063402c5288ff2805b00746878001000a009409a801d14e900a600186250c5619ea00fc003000209ac127838d20090076001801d206e000c0008029003e001444b870705b200747fd909b0f5615b4016854b0a621db4455818e805b000c0098f851d8e426c7fd80370e563e1c79985770bae1604281884f0c621bfc1894029803a007c00282d90a2a152c00188970e0e1cac0038d8f0ed9007e720801d8006009c002802501e61c1c44b801d07f62154000801f1a5900760018005004a03cc00e4025800632fa00fd0af0ff1007601380011a5a42bc7f9401780060fe413840138182000e000800300260104311871f012e39f45328017072e043a00bc0010006005c00980410c461c7c04b80050052228a00bc0010006004c02086230e3e025c5028ee91f99004e00080170b220134001801f00263bdc01790dd072e1f5409c834b000a402c4eb8025005a273451090110c2a38e42978859003900b67b78073006238e47a48b42804b01cc7838e1d112e3d84214860101e9007e000801f002e1644026801300421cb40928fd7211642b41fa88dd046a096a00fc003003e3d3400b80130042001400181531ec2079c3e381d0803f001402b854b002e237c009802f00921eac0a94017803e00b481d8035003e004c01680030faa0094088841b0c2a4164023812f002d00d6001802d003e15f4032402d8002001402b854b0202004c10980030c42008c09681ff0d822b4c5678ad50b6a36f2012c2590001007e000801f0026084c1cb80030046130c00081030c423f543608b06803f00040098397000a000c0128897003e008a012c001000615f4310801300423ccc3968f6704260e5c0178035118e024a009c01319aa004c2c88e390e5a00140128067000a00b444b87070fa2004c1878591004a366c783854b0eda28f42c38106804b004c727401f8002001438387d10c4221647f58fd48027004c68780010006007c02d852f072a017402b862110b2005c7ea805113c5007e000856d003e2d5400180570c420094011401f800204e402e80132052402c7c2807705a2294400f405d8026017468740679f0a106c3d487a31fe23baa02ec00100061f5409c8e31002601742ff834a804b0004105810300490176000862100060172032c07700e901764e68ecf00b9004e00080050076004c02b854b0c4214dc03f802d10b213cc0808b4f1d6231a202ecfd50045015e0018514809300040028707112e0d943b68eab0325004e0008005005a1c1c001805b0afa152c78d803b006e407437f80491ca6))) (q (ReplayFast.packedGroup 4 0x84008810100e2003401e805b0ada03344bf8caf1e5600d478d801903d200dc80e861511d60924046805310d20ef2003c0032136001c00880710ada024401a8a0505d60004008800d0015001e001800f0026003402d856d0e560044080800507d2001c8528f850a9600ec76380150106407472086ff008a0fdc00484f90c610046007800d0022005c03240118006004401080711e66007406f801b800215b400d8090803b000400880211e6601c4006805b0ada15f400dc61f0006004c000872b0426003401e80190f4207a4180804e8033000c0078abe8023003c008800d00ca004400bc00d001e04447a480770ba604ca008c00300261cac00c856d0f8a003c0018001001a00642b6805b0a5e005c008861f01d621740118a7b00a23e4200cc0030002003c006801101d6008c0008a7b1d4e0a2a00bc00d1c810046001857d21350036007800d2076000400180190c3e00444f689991cfa1d5c4ca803d00e23e2c37780df0ada144a008c00f0006000400880190c3e003409a90a9075a0f9c07980171332265473e89890eae34b40138c888033003400c800f207500660008013000604d40068f370e62006400d899901f2008403180010006004c0388213007a040401680cd060215b473885b080370004001804c8033000c000800f0e62) (q (ReplayFast.packedGroup 3 0x142c8908a80130004002800f0012187c32b8007004a00041c7803e8013000c0028009000238e429b8f590c2a393c03f800d1e6e053c01c400d800e0004012800500060e3c1b482171da1002e001872a80130084003c00f19aa0016000800f00260014004841d0426004400680070206002c068856d02220c5402d400b8002003c0068009050600144bf8caf017604e481d4009801e00147f74007801a008a002c00f0006004c000800500221cac00680070506084c038803d00321ea409c83011d5a00b2002c00100120044002854b000e084c0808071003627ec04885050a8a01ac56740098006000400280070426) (ReplayFast.packedGroup 0 0x7800300122afc007800700020014004800b05061172005c00b0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529628 : (runProg 6 (evenMask 217) (s529628,get4 s529628 0) p529628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z992 := (m.upC 19 0 [18, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 51] (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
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
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [34] [] 0 0 (by decide))
  have Z5884 := (m.poolC false [39] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [53] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [54] [] 0 0 (by decide))
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h21 h34 h44 h55 h76 h106
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := Z989
  have u84 := Z990
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u85 := (R Z5878 u21 21)
  have u98 := (R Z5882 u34 34)
  have u119 := (R Z5887 u55 55)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have good : Claims4 f s529628 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2979,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z720,Z3647,Z720,Z720⟩,⟨(R u85 Z1488 85),Z5286,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5877,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),(R u109 Z3141 109),(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u84 Z920 84),Z3888,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1571,Z5418,Z1571,Z1571⟩,(R u45 Z2339 45)⟩,⟨⟨Z357,Z3273,Z357,Z357⟩,⟨Z1129,Z4808,Z1129,Z1129⟩,⟨(R u98 Z1757 98),Z5619,(R u98 Z1757 98),(R u98 Z1757 98)⟩,(R u113 Z2512 113)⟩,⟨⟨(R u76 Z539 76),Z3386,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1331,Z5077,Z1331,Z1331⟩,⟨(R u119 Z2011 119),Z5763,(R u119 Z2011 119),(R u119 Z2011 119)⟩,(R Z2781 u117 117)⟩⟩,⟨⟨⟨Z35,Z3020,Z35,Z35⟩,⟨Z753,Z3730,Z753,Z753⟩,⟨Z1517,Z5312,Z1517,Z1517⟩,(R u44 Z2199 44)⟩,⟨⟨Z276,Z3186,Z276,Z276⟩,⟨(R u20 Z1004 20),Z4447,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1588,Z5471,Z1588,Z1588⟩,(R u45 Z2397 45)⟩,⟨⟨Z395,Z3293,Z395,Z395⟩,⟨(R u20 Z1200 20),Z4835,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z1809,Z5648,Z1809,Z1809⟩,(R u49 Z2590 49)⟩,⟨⟨(R u76 Z592 76),Z3454,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1371,Z5151,Z1371,Z1371⟩,⟨Z2035,Z5792,Z2035,Z2035⟩,(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3041,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z786,Z3816,Z786,Z786⟩,⟨Z1535,Z5346,Z1535,Z1535⟩,(R u44 Z2248 44)⟩,⟨⟨Z308,Z3208,Z308,Z308⟩,⟨(R u84 Z1021 84),Z4768,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1606,Z5516,Z1606,Z1606⟩,(R u44 Z2453 44)⟩,⟨⟨(R u65 Z441 65),Z3310,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1247,Z4863,Z1247,Z1247⟩,⟨(R u109 Z1899 109),Z5708,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u84 Z2669 84)⟩,⟨⟨(R u109 Z648 109),Z3531,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1390,Z5220,Z1390,Z1390⟩,⟨Z2051,Z5827,Z2051,Z2051⟩,(R u119 Z2871 119)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3074,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z811,Z3853,Z811,Z811⟩,⟨Z1555,Z5380,Z1555,Z1555⟩,(R u109 Z2315 109)⟩,⟨⟨Z334,Z3247,Z334,Z334⟩,⟨(R u85 Z1105 85),Z4785,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1648,Z5573,Z1648,Z1648⟩,(R u49 Z2491 49)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3326,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1292,Z4891,Z1292,Z1292⟩,⟨Z1966,Z5741,Z1966,Z1966⟩,Z2750⟩,⟨⟨Z697,Z3604,Z697,Z697⟩,⟨Z1447,Z5260,Z1447,Z1447⟩,⟨Z2067,Z5860,Z2067,Z2067⟩,(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z2985,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z724,Z3680,Z724,Z724⟩,⟨Z1500,Z5290,Z1500,Z1500⟩,⟨(R u106 (R u98 Z2171 98) 106),Z5883,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩⟩,⟨⟨Z259,(R Z3153 u117 117),Z259,Z259⟩,⟨(R u84 Z924 84),Z3995,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1575,Z5438,Z1575,Z1575⟩,(R u109 Z2359 109)⟩,⟨⟨Z380,Z3278,Z380,Z380⟩,⟨(R u119 (R u85 Z1159 85) 119),Z4813,(R u119 (R u85 Z1159 85) 119),(R u119 (R u85 Z1159 85) 119)⟩,⟨Z1773,Z5626,Z1773,Z1773⟩,(R u113 Z2549 113)⟩,⟨⟨(R u76 Z544 76),Z3413,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1338,Z5113,Z1338,Z1338⟩,⟨Z2016,Z5774,Z2016,Z2016⟩,(R Z2785 u117 117)⟩⟩,⟨⟨⟨(R Z61 u34 34),Z3024,(R Z61 u34 34),(R Z61 u34 34)⟩,⟨Z759,Z3759,Z759,Z759⟩,⟨Z1522,Z5316,Z1522,Z1522⟩,Z2231⟩,⟨⟨Z285,Z3195,Z285,Z285⟩,⟨(R u84 Z1008 84),Z4545,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1593,Z5479,Z1593,Z1593⟩,(R u109 Z2412 109)⟩,⟨⟨Z401,Z3297,Z401,Z401⟩,⟨(R u84 Z1214 84),Z4843,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R Z1814 u97 97),Z5658,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u113 Z2604 113)⟩,⟨⟨(R u76 Z597 76),Z3462,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1378,Z5183,Z1378,Z1378⟩,⟨Z2039,Z5804,Z2039,Z2039⟩,(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3046,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z798 u12 12),Z3828,(R Z798 u12 12),(R Z798 u12 12)⟩,⟨Z1539,Z5357,Z1539,Z1539⟩,(R u44 (R (R Z2264 u12 12) u42 42) 44)⟩,⟨⟨Z320,Z3218,Z320,Z320⟩,⟨(R u85 Z1057 85),Z4772,(R u85 Z1057 85),(R u85 Z1057 85)⟩,⟨Z1622,Z5527,Z1622,Z1622⟩,Z2469⟩,⟨⟨(R u65 Z449 65),Z3314,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1260,Z4870,Z1260,Z1260⟩,⟨Z1924,Z5715,Z1924,Z1924⟩,(R u84 Z2674 84)⟩,⟨⟨(R u109 Z657 109),Z3557,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u20 Z1405 20),Z5231,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2055,Z5831,Z2055,Z2055⟩,(R u119 Z2876 119)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3085,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u76 Z816 76),Z3857,(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1559,Z5387,Z1559,Z1559⟩,(R u109 Z2319 109)⟩,⟨⟨Z342,(R u119 Z3255 119),Z342,Z342⟩,⟨(R u85 Z1109 85),Z4789,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1655,Z5578,Z1655,Z1655⟩,(R u49 Z2495 49)⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z3332,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨Z1298,Z4896,Z1298,Z1298⟩,⟨Z1970,Z5745,Z1970,Z1970⟩,Z2757⟩,⟨⟨Z705,Z3610,Z705,Z705⟩,⟨(R u85 Z1475 85),Z5265,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2072,Z5865,Z2072,Z2072⟩,Z2942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2990,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z738,Z3690,Z738,Z738⟩,⟨Z1504,Z5302,Z1504,Z1504⟩,⟨(R u106 (R u98 Z2182 98) 106),Z5889,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩⟩,⟨⟨Z265,Z3171,Z265,Z265⟩,⟨(R u84 Z971 84),Z4203,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1579,Z5459,Z1579,Z1579⟩,(R u109 Z2363 109)⟩,⟨⟨Z386,Z3282,Z386,Z386⟩,⟨(R u119 (R u85 Z1170 85) 119),Z4823,(R u119 (R u85 Z1170 85) 119),(R u119 (R u85 Z1170 85) 119)⟩,⟨Z1789,Z5639,Z1789,Z1789⟩,(R u113 (R u98 Z2554 98) 113)⟩,⟨⟨(R u76 Z548 76),Z3420,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1354,Z5140,Z1354,Z1354⟩,⟨(R u119 Z2022 119),Z5779,(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R u119 Z2821 119)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3029,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z771,Z3767,Z771,Z771⟩,⟨Z1526,Z5323,Z1526,Z1526⟩,Z2235⟩,⟨⟨Z293,Z3199,Z293,Z293⟩,⟨(R u84 Z1012 84),Z4753,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1597,Z5499,Z1597,Z1597⟩,(R u109 Z2422 109)⟩,⟨⟨Z405,Z3302,Z405,Z405⟩,⟨(R u84 Z1221 84),Z4851,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u44 Z1823 44),Z5667,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u113 Z2615 113)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z3470,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1382,Z5193,Z1382,Z1382⟩,⟨Z2043,Z5810,Z2043,Z2043⟩,(R Z2861 u55 55)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3050,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z802 u12 12),Z3842,(R Z802 u12 12),(R Z802 u12 12)⟩,⟨Z1547,Z5367,Z1547,Z1547⟩,(R u44 (R (R Z2268 u12 12) u42 42) 44)⟩,⟨⟨Z324,(R Z3237 u55 55),Z324,Z324⟩,⟨(R (R u85 (R Z1072 u81 81) 85) u117 117),Z4776,(R (R u85 (R Z1072 u81 81) 85) u117 117),(R (R u85 (R Z1072 u81 81) 85) u117 117)⟩,⟨Z1631,Z5540,Z1631,Z1631⟩,Z2477⟩,⟨⟨Z476,Z3318,Z476,Z476⟩,⟨Z1273,Z4874,Z1273,Z1273⟩,⟨Z1953,Z5723,Z1953,Z1953⟩,Z2737⟩,⟨⟨Z665,Z3572,Z665,Z665⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5241,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2059,Z5836,Z2059,Z2059⟩,(R u49 Z2895 49)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3102 u108 108),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u76 Z821 76),Z3868,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1563,Z5407,Z1563,Z1563⟩,(R u109 Z2323 109)⟩,⟨⟨Z347,Z3265,Z347,Z347⟩,⟨Z1116,Z4794,Z1116,Z1116⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5593,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2499 49)⟩,⟨⟨Z525,Z3373,Z525,Z525⟩,⟨Z1318,Z4901,Z1318,Z1318⟩,⟨(R Z1998 u55 55),Z5749,(R Z1998 u55 55),(R Z1998 u55 55)⟩,Z2772⟩,⟨⟨Z711,Z3615,Z711,Z711⟩,⟨Z1479,Z5271,Z1479,Z1479⟩,⟨Z2077,Z5869,Z2077,Z2077⟩,Z2968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3005,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z747,Z3725,Z747,Z747⟩,⟨Z1512,Z5306,Z1512,Z1512⟩,(R u44 Z2195 44)⟩,⟨⟨Z270,Z3180,Z270,Z270⟩,⟨(R u20 Z993 20),Z4255,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1584,Z5463,Z1584,Z1584⟩,(R u45 Z2384 45)⟩,⟨⟨Z390,Z3286,Z390,Z390⟩,⟨(R u119 Z1175 119),Z4829,(R u119 Z1175 119),(R u119 Z1175 119)⟩,⟨Z1798,Z5643,Z1798,Z1798⟩,(R u113 (R u98 Z2558 98) 113)⟩,⟨⟨Z556,Z3427,Z556,Z556⟩,⟨Z1361,Z5145,Z1361,Z1361⟩,⟨Z2031,Z5786,Z2031,Z2031⟩,(R u119 Z2831 119)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3033,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z775,Z3810,Z775,Z775⟩,⟨Z1530,Z5331,Z1530,Z1530⟩,(R Z2239 u108 108)⟩,⟨⟨Z297,Z3204,Z297,Z297⟩,⟨(R u84 Z1017 84),Z4758,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1602,Z5510,Z1602,Z1602⟩,Z2435⟩,⟨⟨(R u1 Z420 1),Z3306,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1232,Z4857,Z1232,Z1232⟩,⟨(R u98 Z1856 98),Z5698,(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R u84 Z2661 84)⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z3475,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1386,Z5206,Z1386,Z1386⟩,⟨Z2047,Z5816,Z2047,Z2047⟩,(R u119 Z2867 119)⟩⟩,⟨⟨⟨(R u20 Z153 20),(R u44 Z3055 44),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z807,Z3848,Z807,Z807⟩,⟨Z1551,Z5371,Z1551,Z1551⟩,(R u45 Z2309 45)⟩,⟨⟨Z330,(R u119 Z3242 119),Z330,Z330⟩,⟨Z1096,Z4781,Z1096,Z1096⟩,⟨Z1640,Z5551,Z1640,Z1640⟩,(R Z2484 u108 108)⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3322,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R Z1286 u81 81),Z4880,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u98 Z1961 98),Z5729,(R u98 Z1961 98),(R u98 Z1961 98)⟩,Z2745⟩,⟨⟨Z685,Z3599,Z685,Z685⟩,⟨(R u84 Z1435 84),Z5245,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2063,Z5855,Z2063,Z2063⟩,(R u113 Z2924 113)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R u45 Z3108 45),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z3880,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1567,Z5412,Z1567,Z1567⟩,(R u109 Z2327 109)⟩,⟨⟨Z351,Z3269,Z351,Z351⟩,⟨Z1120,Z4798,Z1120,Z1120⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5607,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,(R u49 Z2503 49)⟩,⟨⟨(R Z535 u12 12),Z3380,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1322,Z5068,Z1322,Z1322⟩,⟨Z2007,Z5753,Z2007,Z2007⟩,Z2776⟩,⟨⟨Z715,Z3620,Z715,Z715⟩,⟨(R u85 Z1484 85),Z5280,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z2081,Z5873,Z2081,Z2081⟩,(R Z2972 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u106 Z2982 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z721,Z3649,Z721,Z721⟩,⟨(R u85 Z1490 85),Z5287,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u109 Z2121 109),Z5879,(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),(R u109 Z3143 109),(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u84 Z921 84),Z3889,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1572,Z5434,Z1572,Z1572⟩,(R u109 (R u106 Z2356 106) 109)⟩,⟨⟨Z362,Z3274,Z362,Z362⟩,⟨(R Z1154 u55 55),Z4809,(R Z1154 u55 55),(R Z1154 u55 55)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5620,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨⟨(R u76 Z541 76),Z3390,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1335,Z5079,Z1335,Z1335⟩,⟨Z2012,Z5765,Z2012,Z2012⟩,(R Z2782 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3021,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z755,Z3732,Z755,Z755⟩,⟨Z1519,Z5313,Z1519,Z1519⟩,Z2209⟩,⟨⟨Z277,Z3188,Z277,Z277⟩,⟨(R u20 Z1005 20),Z4449,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1589,Z5472,Z1589,Z1589⟩,(R u109 Z2409 109)⟩,⟨⟨Z397,Z3294,Z397,Z397⟩,⟨(R u20 Z1201 20),Z4836,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z1811,Z5650,Z1811,Z1811⟩,(R Z2600 u55 55)⟩,⟨⟨(R u76 Z593 76),Z3455,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1373,Z5166,Z1373,Z1373⟩,⟨Z2036,Z5793,Z2036,Z2036⟩,(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3042,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z787,Z3817,Z787,Z787⟩,⟨Z1536,Z5347,Z1536,Z1536⟩,(R u44 Z2250 44)⟩,⟨⟨Z309,Z3209,Z309,Z309⟩,⟨(R u84 Z1022 84),Z4769,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1609,Z5519,Z1609,Z1609⟩,(R u44 Z2454 44)⟩,⟨⟨(R u65 Z443 65),Z3311,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1256,Z4865,Z1256,Z1256⟩,⟨(R u109 Z1906 109),Z5709,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u84 Z2670 84)⟩,⟨⟨(R u109 Z651 109),Z3542,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1391,Z5224,Z1391,Z1391⟩,⟨Z2052,Z5828,Z2052,Z2052⟩,(R u119 Z2872 119)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3079,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z812,Z3854,Z812,Z812⟩,⟨Z1556,Z5382,Z1556,Z1556⟩,(R u109 Z2316 109)⟩,⟨⟨Z335,(R u119 Z3248 119),Z335,Z335⟩,⟨(R u85 Z1106 85),Z4786,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1652,Z5574,Z1652,Z1652⟩,(R u49 Z2492 49)⟩,⟨⟨(R u106 Z492 106),Z3328,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1294,Z4893,Z1294,Z1294⟩,⟨(R u98 Z1967 98),Z5742,(R u98 Z1967 98),(R u98 Z1967 98)⟩,Z2754⟩,⟨⟨Z700,Z3606,Z700,Z700⟩,⟨Z1448,Z5262,Z1448,Z1448⟩,⟨Z2068,Z5861,Z2068,Z2068⟩,(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u106 Z2986 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z729,Z3686,Z729,Z729⟩,⟨Z1501,Z5298,Z1501,Z1501⟩,⟨(R u106 (R u98 Z2179 98) 106),Z5884,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩⟩,⟨⟨Z260,Z3158,Z260,Z260⟩,⟨(R Z934 u81 81),Z3999,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1576,Z5439,Z1576,Z1576⟩,(R u109 (R u106 Z2360 106) 109)⟩,⟨⟨Z381,Z3279,Z381,Z381⟩,⟨(R u85 Z1166 85),Z4817,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1786,Z5627,Z1786,Z1786⟩,(R u113 Z2550 113)⟩,⟨⟨(R u76 Z545 76),Z3415,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1340,Z5121,Z1340,Z1340⟩,⟨(R u119 Z2019 119),Z5776,(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R u119 Z2818 119)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3025,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z762,Z3761,Z762,Z762⟩,⟨Z1523,Z5318,Z1523,Z1523⟩,Z2232⟩,⟨⟨Z287,Z3196,Z287,Z287⟩,⟨(R u84 Z1009 84),Z4675,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1594,Z5483,Z1594,Z1594⟩,(R u109 Z2419 109)⟩,⟨⟨Z402,Z3298,Z402,Z402⟩,⟨(R u84 Z1215 84),Z4844,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z1815 u97 97),Z5661,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u119 (R u113 Z2612 113) 119)⟩,⟨⟨(R u76 Z602 76),Z3465,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1379,Z5184,Z1379,Z1379⟩,⟨Z2040,Z5805,Z2040,Z2040⟩,Z2840⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3047,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z799 u12 12),Z3829,(R Z799 u12 12),(R Z799 u12 12)⟩,⟨Z1541,Z5363,Z1541,Z1541⟩,(R u44 (R (R Z2265 u12 12) u42 42) 44)⟩,⟨⟨Z321,(R Z3233 u55 55),Z321,Z321⟩,⟨(R u85 Z1063 85),Z4773,(R u85 Z1063 85),(R u85 Z1063 85)⟩,⟨Z1628,Z5528,Z1628,Z1628⟩,Z2470⟩,⟨⟨(R u65 Z452 65),Z3315,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1261,Z4871,Z1261,Z1261⟩,⟨Z1940,Z5720,Z1940,Z1940⟩,Z2675⟩,⟨⟨(R u109 Z659 109),Z3559,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u20 Z1412 20),Z5233,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2056,Z5832,Z2056,Z2056⟩,Z2880⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z3099 u108 108),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z818,Z3860,Z818,Z818⟩,⟨Z1560,Z5388,Z1560,Z1560⟩,(R u109 Z2320 109)⟩,⟨⟨Z343,(R u119 Z3257 119),Z343,Z343⟩,⟨(R u85 Z1110 85),Z4790,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z1656,Z5579,Z1656,Z1656⟩,(R u49 Z2496 49)⟩,⟨⟨(R u106 Z504 106),Z3333,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1307,Z4897,Z1307,Z1307⟩,⟨Z1974,Z5746,Z1974,Z1974⟩,Z2759⟩,⟨⟨Z708,Z3612,Z708,Z708⟩,⟨Z1476,Z5266,Z1476,Z1476⟩,⟨Z2073,Z5866,Z2073,Z2073⟩,Z2946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u106 Z2991 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z741,Z3691,Z741,Z741⟩,⟨Z1506,Z5303,Z1506,Z1506⟩,⟨(R (R u106 Z2185 106) u108 108),Z5890,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩⟩,⟨⟨Z267,Z3173,Z267,Z267⟩,⟨(R u84 Z972 84),Z4249,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1580,Z5460,Z1580,Z1580⟩,(R u109 Z2364 109)⟩,⟨⟨Z387,Z3283,Z387,Z387⟩,⟨(R u119 (R u85 Z1171 85) 119),Z4824,(R u119 (R u85 Z1171 85) 119),(R u119 (R u85 Z1171 85) 119)⟩,⟨Z1791,Z5640,Z1791,Z1791⟩,(R u113 Z2555 113)⟩,⟨⟨Z550,Z3422,Z550,Z550⟩,⟨Z1356,Z5142,Z1356,Z1356⟩,⟨(R u119 Z2023 119),Z5780,(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R u119 Z2822 119)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3030,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z772,Z3769,Z772,Z772⟩,⟨Z1527,Z5325,Z1527,Z1527⟩,(R Z2236 u108 108)⟩,⟨⟨Z294,Z3200,Z294,Z294⟩,⟨(R u84 Z1014 84),Z4754,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1598,Z5500,Z1598,Z1598⟩,(R u109 Z2423 109)⟩,⟨⟨Z406,Z3303,Z406,Z406⟩,⟨(R u84 Z1225 84),Z4854,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u98 Z1845 98),Z5670,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u113 Z2617 113)⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3471,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1383,Z5195,Z1383,Z1383⟩,⟨Z2044,Z5813,Z2044,Z2044⟩,(R Z2862 u55 55)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3051,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z803 u12 12),Z3843,(R Z803 u12 12),(R Z803 u12 12)⟩,⟨Z1548,Z5368,Z1548,Z1548⟩,(R u45 Z2300 45)⟩,⟨⟨Z325,Z3238,Z325,Z325⟩,⟨(R (R u85 (R Z1074 u81 81) 85) u117 117),Z4778,(R (R u85 (R Z1074 u81 81) 85) u117 117),(R (R u85 (R Z1074 u81 81) 85) u117 117)⟩,⟨Z1635,Z5541,Z1635,Z1635⟩,Z2481⟩,⟨⟨(R Z480 u12 12),Z3319,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1282 u81 81),Z4875,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z1954,Z5726,Z1954,Z1954⟩,Z2738⟩,⟨⟨Z671,Z3589,Z671,Z671⟩,⟨(R u84 Z1429 84),Z5242,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2060,Z5837,Z2060,Z2060⟩,(R u49 Z2902 49)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3103 u108 108),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u76 Z822 76),Z3874,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1564,Z5408,Z1564,Z1564⟩,(R u109 Z2324 109)⟩,⟨⟨Z348,Z3266,Z348,Z348⟩,⟨Z1117,Z4795,Z1117,Z1117⟩,⟨(R u106 (R u98 Z1749 98) 106),Z5602,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,(R u49 Z2500 49)⟩,⟨⟨Z531,Z3375,Z531,Z531⟩,⟨Z1319,Z4902,Z1319,Z1319⟩,⟨(R Z2001 u55 55),Z5750,(R Z2001 u55 55),(R Z2001 u55 55)⟩,Z2773⟩,⟨⟨Z712,Z3616,Z712,Z712⟩,⟨Z1480,Z5272,Z1480,Z1480⟩,⟨Z2078,Z5870,Z2078,Z2078⟩,(R Z2969 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3006,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z748,Z3726,Z748,Z748⟩,⟨Z1513,Z5308,Z1513,Z1513⟩,(R u44 Z2196 44)⟩,⟨⟨Z271,Z3181,Z271,Z271⟩,⟨(R u20 Z995 20),Z4269,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1585,Z5465,Z1585,Z1585⟩,(R u45 Z2385 45)⟩,⟨⟨Z392,Z3287,Z392,Z392⟩,⟨(R u20 Z1187 20),Z4830,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z1799,Z5644,Z1799,Z1799⟩,Z2575⟩,⟨⟨Z557,Z3428,Z557,Z557⟩,⟨Z1366,Z5146,Z1366,Z1366⟩,⟨Z2032,Z5787,Z2032,Z2032⟩,(R u119 Z2832 119)⟩⟩,⟨⟨⟨Z88,Z3035,Z88,Z88⟩,⟨Z776,Z3811,Z776,Z776⟩,⟨Z1531,Z5338,Z1531,Z1531⟩,(R Z2240 u108 108)⟩,⟨⟨Z298,Z3205,Z298,Z298⟩,⟨(R u84 Z1018 84),Z4759,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1603,Z5512,Z1603,Z1603⟩,(R u44 Z2440 44)⟩,⟨⟨(R u65 Z434 65),Z3307,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1235,Z4858,Z1235,Z1235⟩,⟨(R u98 Z1857 98),Z5699,(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u84 Z2663 84)⟩,⟨⟨(R u45 Z622 45),Z3509,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1387,Z5211,Z1387,Z1387⟩,⟨Z2048,Z5823,Z2048,Z2048⟩,(R u119 Z2868 119)⟩⟩,⟨⟨⟨(R u20 Z157 20),(R u44 Z3058 44),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u76 Z808 76),Z3849,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1552,Z5372,Z1552,Z1552⟩,(R u45 Z2311 45)⟩,⟨⟨Z331,Z3244,Z331,Z331⟩,⟨(R Z1097 u21 21),Z4782,(R Z1097 u21 21),(R Z1097 u21 21)⟩,⟨Z1642,Z5560,Z1642,Z1642⟩,(R Z2486 u108 108)⟩,⟨⟨(R Z484 u42 42),Z3323,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1287 u81 81),Z4881,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u98 Z1962 98),Z5730,(R u98 Z1962 98),(R u98 Z1962 98)⟩,Z2746⟩,⟨⟨Z688,Z3601,Z688,Z688⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5246,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2064,Z5856,Z2064,Z2064⟩,(R u113 Z2927 113)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R u45 Z3121 45),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u20 Z894 20),Z3881,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1568,Z5413,Z1568,Z1568⟩,(R u109 Z2328 109)⟩,⟨⟨Z352,Z3270,Z352,Z352⟩,⟨Z1121,Z4800,Z1121,Z1121⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5609,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,(R u49 Z2505 49)⟩,⟨⟨(R Z536 u12 12),Z3382,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1323,Z5071,Z1323,Z1323⟩,⟨Z2008,Z5755,Z2008,Z2008⟩,Z2777⟩,⟨⟨Z717,Z3642,Z717,Z717⟩,⟨Z1485,Z5282,Z1485,Z1485⟩,⟨Z2082,Z5874,Z2082,Z2082⟩,Z2973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2983,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z722,Z3651,Z722,Z722⟩,⟨(R u85 Z1491 85),Z5288,(R u85 Z1491 85),(R u85 Z1491 85)⟩,⟨(R u109 Z2122 109),Z5880,(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨Z247,(R u109 Z3147 109),Z247,Z247⟩,⟨(R u84 Z922 84),Z3985,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1573,Z5435,Z1573,Z1573⟩,(R u109 Z2357 109)⟩,⟨⟨Z368,Z3275,Z368,Z368⟩,⟨(R u85 Z1157 85),Z4811,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1765,Z5622,Z1765,Z1765⟩,Z2522⟩,⟨⟨(R u76 Z542 76),Z3395,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1336,Z5091,Z1336,Z1336⟩,⟨(R u119 Z2013 119),Z5766,(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R Z2783 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3022,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z756,Z3756,Z756,Z756⟩,⟨Z1520,Z5314,Z1520,Z1520⟩,Z2229⟩,⟨⟨Z281,Z3189,Z281,Z281⟩,⟨(R u20 Z1006 20),Z4451,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1591,Z5477,Z1591,Z1591⟩,(R u109 Z2410 109)⟩,⟨⟨Z399,Z3295,Z399,Z399⟩,⟨(R u84 Z1209 84),Z4840,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z1812 u97 97),Z5651,(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u119 (R u113 Z2602 113) 119)⟩,⟨⟨(R u76 Z594 76),Z3456,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1374,Z5179,Z1374,Z1374⟩,⟨Z2037,Z5802,Z2037,Z2037⟩,(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3044,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z792,Z3823,Z792,Z792⟩,⟨Z1537,Z5348,Z1537,Z1537⟩,(R u44 Z2259 44)⟩,⟨⟨Z310,Z3210,Z310,Z310⟩,⟨(R u85 Z1051 85),Z4770,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1610,Z5521,Z1610,Z1610⟩,Z2455⟩,⟨⟨(R u65 Z446 65),Z3312,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1257,Z4866,Z1257,Z1257⟩,⟨(R u109 Z1912 109),Z5711,(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u84 Z2672 84)⟩,⟨⟨(R u109 Z653 109),Z3553,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1392,Z5226,Z1392,Z1392⟩,⟨Z2053,Z5829,Z2053,Z2053⟩,(R u119 Z2874 119)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3080,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u76 Z814 76),Z3855,(R u76 Z814 76),(R u76 Z814 76)⟩,⟨Z1557,Z5385,Z1557,Z1557⟩,(R u109 Z2317 109)⟩,⟨⟨Z340,(R u119 Z3252 119),Z340,Z340⟩,⟨(R u85 Z1107 85),Z4787,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1653,Z5575,Z1653,Z1653⟩,(R u49 Z2493 49)⟩,⟨⟨(R u76 Z496 76),Z3329,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1295,Z4894,Z1295,Z1295⟩,⟨(R u98 Z1968 98),Z5743,(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z2755⟩,⟨⟨Z702,Z3608,Z702,Z702⟩,⟨(R Z1471 u21 21),Z5263,(R Z1471 u21 21),(R Z1471 u21 21)⟩,⟨Z2069,Z5863,Z2069,Z2069⟩,(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u106 Z2988 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z730,Z3688,Z730,Z730⟩,⟨Z1502,Z5300,Z1502,Z1502⟩,⟨(R u106 (R u98 Z2180 98) 106),Z5886,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩⟩,⟨⟨Z262,Z3160,Z262,Z262⟩,⟨(R u84 Z967 84),Z4015,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1577,Z5455,Z1577,Z1577⟩,(R u109 (R u106 Z2361 106) 109)⟩,⟨⟨Z383,Z3280,Z383,Z383⟩,⟨(R u119 (R u85 Z1168 85) 119),Z4820,(R u119 (R u85 Z1168 85) 119),(R u119 (R u85 Z1168 85) 119)⟩,⟨Z1787,Z5629,Z1787,Z1787⟩,(R u113 (R u98 Z2551 98) 113)⟩,⟨⟨(R u76 Z546 76),Z3417,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1341,Z5122,Z1341,Z1341⟩,⟨(R u119 Z2020 119),Z5777,(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R u119 Z2819 119)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3026,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z767,Z3762,Z767,Z767⟩,⟨Z1524,Z5319,Z1524,Z1524⟩,Z2233⟩,⟨⟨Z288,Z3197,Z288,Z288⟩,⟨(R u84 Z1010 84),Z4699,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1595,Z5487,Z1595,Z1595⟩,(R u109 Z2420 109)⟩,⟨⟨Z403,Z3299,Z403,Z403⟩,⟨(R u84 Z1219 84),Z4849,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z1817 u97 97),Z5664,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u119 (R u113 Z2613 113) 119)⟩,⟨⟨(R u76 Z603 76),Z3467,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1380,Z5186,Z1380,Z1380⟩,⟨Z2041,Z5807,Z2041,Z2041⟩,Z2854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3048,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z800 u12 12),Z3830,(R Z800 u12 12),(R Z800 u12 12)⟩,⟨Z1542,Z5364,Z1542,Z1542⟩,(R u44 (R (R Z2266 u12 12) u42 42) 44)⟩,⟨⟨Z322,(R Z3235 u55 55),Z322,Z322⟩,⟨(R u85 (R Z1070 u81 81) 85),Z4774,(R u85 (R Z1070 u81 81) 85),(R u85 (R Z1070 u81 81) 85)⟩,⟨Z1629,Z5530,Z1629,Z1629⟩,Z2471⟩,⟨⟨Z455,Z3316,Z455,Z455⟩,⟨Z1262,Z4872,Z1262,Z1262⟩,⟨(R Z1946 u34 34),Z5721,(R Z1946 u34 34),(R Z1946 u34 34)⟩,Z2734⟩,⟨⟨(R u109 Z660 109),Z3560,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u84 Z1422 84),Z5238,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2057,Z5833,Z2057,Z2057⟩,Z2892⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3100,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z819,Z3861,Z819,Z819⟩,⟨Z1561,Z5395,Z1561,Z1561⟩,(R u109 Z2321 109)⟩,⟨⟨Z344,Z3260,Z344,Z344⟩,⟨(R u85 Z1111 85),Z4791,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1657,Z5584,Z1657,Z1657⟩,(R u49 Z2497 49)⟩,⟨⟨(R u106 Z505 106),Z3341,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1315,Z4899,Z1315,Z1315⟩,⟨Z1977,Z5747,Z1977,Z1977⟩,Z2760⟩,⟨⟨Z709,Z3613,Z709,Z709⟩,⟨Z1477,Z5268,Z1477,Z1477⟩,⟨Z2074,Z5867,Z2074,Z2074⟩,Z2959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2994,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z745,Z3692,Z745,Z745⟩,⟨Z1510,Z5304,Z1510,Z1510⟩,Z2189⟩,⟨⟨Z268,Z3175,Z268,Z268⟩,⟨(R Z988 u81 81),Z4251,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1582,Z5461,Z1582,Z1582⟩,(R u109 Z2365 109)⟩,⟨⟨Z388,Z3284,Z388,Z388⟩,⟨Z1172,Z4826,Z1172,Z1172⟩,⟨Z1796,Z5641,Z1796,Z1796⟩,(R u113 (R u98 Z2556 98) 113)⟩,⟨⟨Z551,Z3424,Z551,Z551⟩,⟨Z1357,Z5143,Z1357,Z1357⟩,⟨Z2025,Z5781,Z2025,Z2025⟩,(R u119 Z2823 119)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3031,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z773,Z3771,Z773,Z773⟩,⟨Z1528,Z5326,Z1528,Z1528⟩,(R Z2237 u108 108)⟩,⟨⟨Z295,Z3201,Z295,Z295⟩,⟨(R u84 Z1015 84),Z4755,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1600,Z5504,Z1600,Z1600⟩,(R u109 Z2424 109)⟩,⟨⟨(R u1 Z408 1),Z3304,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1226 84),Z4855,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u98 Z1847 98),Z5678,(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u20 Z2646 20)⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z3472,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1384,Z5197,Z1384,Z1384⟩,⟨Z2045,Z5814,Z2045,Z2045⟩,(R Z2864 u55 55)⟩⟩,⟨⟨⟨Z139,Z3052,Z139,Z139⟩,⟨(R u76 Z804 76),Z3845,(R u76 Z804 76),(R u76 Z804 76)⟩,⟨Z1549,Z5369,Z1549,Z1549⟩,(R u45 Z2304 45)⟩,⟨⟨Z326,(R u119 Z3239 119),Z326,Z326⟩,⟨(R (R u85 (R Z1075 u81 81) 85) u117 117),Z4779,(R (R u85 (R Z1075 u81 81) 85) u117 117),(R (R u85 (R Z1075 u81 81) 85) u117 117)⟩,⟨Z1636,Z5543,Z1636,Z1636⟩,(R Z2482 u108 108)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3320,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R Z1283 u81 81),Z4877,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u98 Z1956 98),Z5727,(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z2742⟩,⟨⟨Z682,Z3591,Z682,Z682⟩,⟨(R u84 Z1431 84),Z5243,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2061,Z5853,Z2061,Z2061⟩,(R u49 Z2908 49)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3104 u108 108),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z823,Z3875,Z823,Z823⟩,⟨Z1565,Z5409,Z1565,Z1565⟩,(R u109 Z2325 109)⟩,⟨⟨Z349,Z3267,Z349,Z349⟩,⟨Z1118,Z4796,Z1118,Z1118⟩,⟨(R u98 Z1750 98),Z5603,(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u49 Z2501 49)⟩,⟨⟨(R Z533 u12 12),Z3376,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1320,Z5059,Z1320,Z1320⟩,⟨(R Z2003 u55 55),Z5751,(R Z2003 u55 55),(R Z2003 u55 55)⟩,Z2774⟩,⟨⟨Z713,Z3618,Z713,Z713⟩,⟨(R u85 Z1481 85),Z5274,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2079,Z5871,Z2079,Z2079⟩,(R Z2970 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3009,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z749,Z3727,Z749,Z749⟩,⟨Z1514,Z5310,Z1514,Z1514⟩,(R u44 Z2197 44)⟩,⟨⟨Z272,Z3182,Z272,Z272⟩,⟨(R u20 Z1000 20),Z4271,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1586,Z5468,Z1586,Z1586⟩,(R u45 Z2386 45)⟩,⟨⟨Z393,Z3290,Z393,Z393⟩,⟨(R u20 Z1189 20),Z4832,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z1800,Z5645,Z1800,Z1800⟩,(R u49 Z2577 49)⟩,⟨⟨Z558,Z3430,Z558,Z558⟩,⟨Z1368,Z5147,Z1368,Z1368⟩,⟨Z2033,Z5790,Z2033,Z2033⟩,(R u119 Z2833 119)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3037,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z777,Z3813,Z777,Z777⟩,⟨Z1533,Z5341,Z1533,Z1533⟩,Z2241⟩,⟨⟨Z299,Z3206,Z299,Z299⟩,⟨(R u84 Z1019 84),Z4765,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1604,Z5513,Z1604,Z1604⟩,(R u44 Z2446 44)⟩,⟨⟨(R u65 Z437 65),Z3308,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1236,Z4860,Z1236,Z1236⟩,⟨(R Z1869 u108 108),Z5700,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u84 Z2664 84)⟩,⟨⟨(R u45 Z628 45),Z3510,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1388,Z5213,Z1388,Z1388⟩,⟨Z2049,Z5824,Z2049,Z2049⟩,(R u119 Z2869 119)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R u44 Z3064 44),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u76 Z809 76),Z3850,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1553,Z5373,Z1553,Z1553⟩,(R u109 Z2313 109)⟩,⟨⟨Z332,(R u119 Z3245 119),Z332,Z332⟩,⟨(R Z1101 u21 21),Z4783,(R Z1101 u21 21),(R Z1101 u21 21)⟩,⟨Z1645,Z5561,Z1645,Z1645⟩,(R Z2487 u108 108)⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3324,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1288,Z4882,Z1288,Z1288⟩,⟨(R u98 Z1963 98),Z5731,(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z2748⟩,⟨⟨Z694,Z3602,Z694,Z694⟩,⟨(R u84 Z1438 84),Z5253,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2065,Z5857,Z2065,Z2065⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),(R u109 Z3134 109),(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u20 Z895 20),Z3885,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1569,Z5415,Z1569,Z1569⟩,(R u45 Z2331 45)⟩,⟨⟨Z353,Z3271,Z353,Z353⟩,⟨Z1122,Z4802,Z1122,Z1122⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5612,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,(R u113 Z2506 113)⟩,⟨⟨(R Z537 u12 12),Z3384,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1324,Z5073,Z1324,Z1324⟩,⟨(R u119 Z2009 119),Z5757,(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z2779⟩,⟨⟨Z718,Z3644,Z718,Z718⟩,⟨Z1486,Z5283,Z1486,Z1486⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5875,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u106 Z2975 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u106 Z2984 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z723,Z3677,Z723,Z723⟩,⟨Z1496,Z5289,Z1496,Z1496⟩,⟨(R u106 (R u98 Z2170 98) 106),Z5881,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩⟩,⟨⟨Z256,(R u109 Z3150 109),Z256,Z256⟩,⟨(R u84 Z923 84),Z3987,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1574,Z5437,Z1574,Z1574⟩,(R u109 Z2358 109)⟩,⟨⟨Z379,Z3276,Z379,Z379⟩,⟨(R u85 Z1158 85),Z4812,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨Z1770,Z5624,Z1770,Z1770⟩,(R u49 Z2527 49)⟩,⟨⟨(R u76 Z543 76),Z3412,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1337,Z5102,Z1337,Z1337⟩,⟨(R u119 Z2015 119),Z5767,(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R Z2784 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3023,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z758,Z3758,Z758,Z758⟩,⟨Z1521,Z5315,Z1521,Z1521⟩,Z2230⟩,⟨⟨Z283,Z3193,Z283,Z283⟩,⟨(R u84 Z1007 84),Z4455,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1592,Z5478,Z1592,Z1592⟩,(R u109 Z2411 109)⟩,⟨⟨Z400,Z3296,Z400,Z400⟩,⟨(R u84 Z1213 84),Z4841,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z1813 u97 97),Z5657,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u113 Z2603 113)⟩,⟨⟨(R u76 Z596 76),Z3460,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1377,Z5181,Z1377,Z1377⟩,⟨Z2038,Z5803,Z2038,Z2038⟩,(R u119 Z2838 119)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3045,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z793,Z3826,Z793,Z793⟩,⟨Z1538,Z5352,Z1538,Z1538⟩,(R u44 (R Z2263 u42 42) 44)⟩,⟨⟨Z317,Z3211,Z317,Z317⟩,⟨(R u85 Z1052 85),Z4771,(R u85 Z1052 85),(R u85 Z1052 85)⟩,⟨Z1616,Z5523,Z1616,Z1616⟩,Z2459⟩,⟨⟨(R u65 Z447 65),Z3313,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1259,Z4868,Z1259,Z1259⟩,⟨(R (R Z1920 u97 97) u117 117),Z5712,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,(R u84 Z2673 84)⟩,⟨⟨(R u109 Z654 109),Z3555,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1393,Z5230,Z1393,Z1393⟩,⟨Z2054,Z5830,Z2054,Z2054⟩,(R u119 Z2875 119)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3082,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u76 Z815 76),Z3856,(R u76 Z815 76),(R u76 Z815 76)⟩,⟨Z1558,Z5386,Z1558,Z1558⟩,(R u109 Z2318 109)⟩,⟨⟨Z341,(R u119 Z3254 119),Z341,Z341⟩,⟨(R u85 Z1108 85),Z4788,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1654,Z5577,Z1654,Z1654⟩,(R u49 Z2494 49)⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3330,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1296,Z4895,Z1296,Z1296⟩,⟨(R u98 Z1969 98),Z5744,(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z2756⟩,⟨⟨Z703,Z3609,Z703,Z703⟩,⟨Z1474,Z5264,Z1474,Z1474⟩,⟨Z2071,Z5864,Z2071,Z2071⟩,(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u106 Z2989 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z732,Z3689,Z732,Z732⟩,⟨Z1503,Z5301,Z1503,Z1503⟩,⟨(R u106 Z2181 106),Z5888,(R u106 Z2181 106),(R u106 Z2181 106)⟩⟩,⟨⟨Z264,Z3169,Z264,Z264⟩,⟨(R u84 Z970 84),Z4039,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1578,Z5458,Z1578,Z1578⟩,(R u109 (R u106 Z2362 106) 109)⟩,⟨⟨Z384,Z3281,Z384,Z384⟩,⟨(R u85 Z1169 85),Z4821,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨Z1788,Z5638,Z1788,Z1788⟩,(R u113 Z2553 113)⟩,⟨⟨(R u76 Z547 76),Z3418,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1353,Z5138,Z1353,Z1353⟩,⟨Z2021,Z5778,Z2021,Z2021⟩,(R u119 Z2820 119)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3028,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z768,Z3763,Z768,Z768⟩,⟨Z1525,Z5322,Z1525,Z1525⟩,Z2234⟩,⟨⟨Z289,Z3198,Z289,Z289⟩,⟨(R u84 Z1011 84),Z4752,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1596,Z5497,Z1596,Z1596⟩,(R u109 Z2421 109)⟩,⟨⟨Z404,Z3301,Z404,Z404⟩,⟨(R u84 Z1220 84),Z4850,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1818,Z5666,Z1818,Z1818⟩,(R u119 (R u113 Z2614 113) 119)⟩,⟨⟨(R u76 Z612 76),Z3469,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1381,Z5191,Z1381,Z1381⟩,⟨Z2042,Z5808,Z2042,Z2042⟩,Z2856⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3049,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z801,Z3831,Z801,Z801⟩,⟨Z1545,Z5365,Z1545,Z1545⟩,(R u44 (R Z2267 u12 12) 44)⟩,⟨⟨Z323,(R Z3236 u55 55),Z323,Z323⟩,⟨(R (R u85 (R Z1071 u81 81) 85) u117 117),Z4775,(R (R u85 (R Z1071 u81 81) 85) u117 117),(R (R u85 (R Z1071 u81 81) 85) u117 117)⟩,⟨Z1630,Z5537,Z1630,Z1630⟩,Z2475⟩,⟨⟨Z459,Z3317,Z459,Z459⟩,⟨Z1268,Z4873,Z1268,Z1268⟩,⟨(R u98 Z1951 98),Z5722,(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z2736⟩,⟨⟨(R u109 Z664 109),Z3561,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u84 Z1425 84),Z5239,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2058,Z5835,Z2058,Z2058⟩,Z2893⟩⟩,⟨⟨⟨Z194,(R Z3101 u108 108),Z194,Z194⟩,⟨(R u76 Z820 76),Z3866,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1562,Z5406,Z1562,Z1562⟩,(R u109 Z2322 109)⟩,⟨⟨Z346,Z3264,Z346,Z346⟩,⟨(R u85 Z1112 85),Z4793,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1658,Z5592,Z1658,Z1658⟩,(R u49 Z2498 49)⟩,⟨⟨Z512,Z3372,Z512,Z512⟩,⟨Z1317,Z4900,Z1317,Z1317⟩,⟨Z1984,Z5748,Z1984,Z1984⟩,Z2771⟩,⟨⟨Z710,Z3614,Z710,Z710⟩,⟨(R u85 Z1478 85),Z5269,(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨Z2075,Z5868,Z2075,Z2075⟩,(R Z2967 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2999,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z746,Z3696,Z746,Z746⟩,⟨Z1511,Z5305,Z1511,Z1511⟩,(R u44 Z2194 44)⟩,⟨⟨Z269,Z3176,Z269,Z269⟩,⟨(R u20 Z992 20),Z4253,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1583,Z5462,Z1583,Z1583⟩,(R u45 Z2383 45)⟩,⟨⟨Z389,Z3285,Z389,Z389⟩,⟨(R u119 Z1174 119),Z4827,(R u119 Z1174 119),(R u119 Z1174 119)⟩,⟨Z1797,Z5642,Z1797,Z1797⟩,(R u113 Z2557 113)⟩,⟨⟨Z555,Z3425,Z555,Z555⟩,⟨Z1360,Z5144,Z1360,Z1360⟩,⟨Z2030,Z5782,Z2030,Z2030⟩,(R u119 Z2830 119)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3032,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z774,Z3784,Z774,Z774⟩,⟨Z1529,Z5329,Z1529,Z1529⟩,(R Z2238 u108 108)⟩,⟨⟨Z296,Z3202,Z296,Z296⟩,⟨(R u84 Z1016 84),Z4757,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1601,Z5506,Z1601,Z1601⟩,Z2433⟩,⟨⟨(R u1 Z414 1),Z3305,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u84 Z1227 84),Z4856,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u98 Z1848 98),Z5682,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u20 Z2647 20)⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z3473,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1385,Z5203,Z1385,Z1385⟩,⟨Z2046,Z5815,Z2046,Z2046⟩,(R Z2865 u55 55)⟩⟩,⟨⟨⟨Z141,Z3053,Z141,Z141⟩,⟨Z805,Z3847,Z805,Z805⟩,⟨Z1550,Z5370,Z1550,Z1550⟩,(R u45 Z2305 45)⟩,⟨⟨Z329,Z3241,Z329,Z329⟩,⟨Z1076,Z4780,Z1076,Z1076⟩,⟨Z1638,Z5549,Z1638,Z1638⟩,(R Z2483 u108 108)⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3321,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R Z1285 u81 81),Z4878,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u98 Z1957 98),Z5728,(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z2743⟩,⟨⟨Z683,Z3598,Z683,Z683⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5244,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2062,Z5854,Z2062,Z2062⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3105,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨Z827,Z3879,Z827,Z827⟩,⟨Z1566,Z5410,Z1566,Z1566⟩,(R u109 Z2326 109)⟩,⟨⟨Z350,Z3268,Z350,Z350⟩,⟨Z1119,Z4797,Z1119,Z1119⟩,⟨(R u98 Z1751 98),Z5606,(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R u49 Z2502 49)⟩,⟨⟨(R Z534 u12 12),Z3378,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1321,Z5062,Z1321,Z1321⟩,⟨(R u119 Z2006 119),Z5752,(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z2775⟩,⟨⟨Z714,Z3619,Z714,Z714⟩,⟨(R u85 Z1482 85),Z5275,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2080,Z5872,Z2080,Z2080⟩,(R Z2971 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3018,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z751,Z3729,Z751,Z751⟩,⟨Z1516,Z5311,Z1516,Z1516⟩,(R u44 Z2198 44)⟩,⟨⟨Z273,Z3185,Z273,Z273⟩,⟨(R u20 Z1002 20),Z4435,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1587,Z5470,Z1587,Z1587⟩,(R u45 Z2396 45)⟩,⟨⟨Z394,Z3291,Z394,Z394⟩,⟨(R u20 Z1193 20),Z4833,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1808,Z5646,Z1808,Z1808⟩,(R u49 Z2589 49)⟩,⟨⟨Z564,Z3452,Z564,Z564⟩,⟨Z1370,Z5149,Z1370,Z1370⟩,⟨Z2034,Z5791,Z2034,Z2034⟩,(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3038,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z781,Z3814,Z781,Z781⟩,⟨Z1534,Z5342,Z1534,Z1534⟩,(R u44 Z2247 44)⟩,⟨⟨Z300,Z3207,Z300,Z300⟩,⟨(R u84 Z1020 84),Z4766,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1605,Z5515,Z1605,Z1605⟩,(R u44 Z2452 44)⟩,⟨⟨(R u65 Z440 65),Z3309,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1238,Z4862,Z1238,Z1238⟩,⟨(R u45 Z1873 45),Z5701,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u84 Z2667 84)⟩,⟨⟨(R u45 Z634 45),Z3530,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1389,Z5214,Z1389,Z1389⟩,⟨Z2050,Z5826,Z2050,Z2050⟩,(R u119 Z2870 119)⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),(R u44 Z3066 44),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u76 Z810 76),Z3852,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1554,Z5374,Z1554,Z1554⟩,(R u109 Z2314 109)⟩,⟨⟨Z333,(R u119 Z3246 119),Z333,Z333⟩,⟨(R u85 Z1104 85),Z4784,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1646,Z5562,Z1646,Z1646⟩,(R u49 Z2490 49)⟩,⟨⟨(R u76 Z486 76),Z3325,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1291,Z4889,Z1291,Z1291⟩,⟨Z1965,Z5739,Z1965,Z1965⟩,Z2749⟩,⟨⟨Z695,Z3603,Z695,Z695⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5259,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2066,Z5858,Z2066,Z2066⟩,(R u113 Z2930 113)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R u109 Z3137 109),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z897 20),Z3887,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1570,Z5416,Z1570,Z1570⟩,(R u45 Z2333 45)⟩,⟨⟨Z355,Z3272,Z355,Z355⟩,⟨Z1128,Z4804,Z1128,Z1128⟩,⟨(R u106 (R u98 Z1756 98) 106),Z5615,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,(R u113 Z2508 113)⟩,⟨⟨Z538,Z3385,Z538,Z538⟩,⟨Z1326,Z5074,Z1326,Z1326⟩,⟨Z2010,Z5762,Z2010,Z2010⟩,Z2780⟩,⟨⟨Z719,Z3645,Z719,Z719⟩,⟨(R u85 Z1487 85),Z5284,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5876,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u106 Z2978 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529628 ok529628)
