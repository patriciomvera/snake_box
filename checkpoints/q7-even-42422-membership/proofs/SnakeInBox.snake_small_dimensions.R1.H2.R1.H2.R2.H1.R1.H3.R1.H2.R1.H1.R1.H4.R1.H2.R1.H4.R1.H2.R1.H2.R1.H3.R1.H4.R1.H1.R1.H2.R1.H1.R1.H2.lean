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
private def s529055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16846348531) (lf 57349) (lf 57349)) (node (lf 85837127663781805736280084) (lf 3277119) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107379) (lf 8265105201110486532124) (lf 12685107379) (lf 12685107379)) (node (lf 132506252353741) (lf 9372081002112122585152) (lf 132506252353741) (lf 132506252353741))) (node (node (lf 1171595) (lf 141303956300021) (lf 1171595) (lf 1171595)) (node (lf 10625756967207516209168) (lf 3309943) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 35738356211759) (lf 7084360466799689891884) (lf 35738356211759) (lf 35738356211759)) (node (lf 1728667) (lf 9372026976508780085344) (lf 1728667) (lf 1728667))) (node (node (lf 96217938911371) (lf 141304358953183) (lf 96217938911371) (lf 96217938911371)) (node (lf 11879686285) (lf 7895909104260166680592) (lf 11879686285) (lf 11879686285)) (node (lf 9445602264933595480224) (lf 9371846805035894243374) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 876579)) (node (node (lf 1243022086335799300) (lf 3162371) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 64325524299797) (lf 9298122862643030704144) (lf 64325524299797) (lf 64325524299797)) (node (lf 15906611405) (lf 8855355989767643299894) (lf 15906611405) (lf 15906611405)) (lf 110016382146554406048989228))) (node (node (node (lf 1138821) (lf 136905641320629) (lf 1138821) (lf 1138821)) (node (lf 121508719730837) (lf 3260753) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723839311931) (lf 7600842271570151194654) (lf 68723839311931) (lf 68723839311931)) (node (lf 1728659) (lf 9298122893429356281928) (lf 1728659) (lf 1728659))) (node (node (lf 24740957888517) (lf 16980599019) (lf 24740957888517) (lf 24740957888517)) (node (lf 15101075617) (lf 810727102260609040) (lf 15101075617) (lf 15101075617)) (node (lf 96114251527134608856891438) (lf 9371810775139363586092) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 14832738461) (lf 1622086) (lf 14832738461) (lf 14832738461))) (node (node (lf 44531361898505) (lf 70927023808625) (lf 44531361898505) (lf 44531361898505)) (node (lf 1433647) (lf 9371720687753653223440) (lf 1433647) (lf 1433647)) (node (lf 98531217821735768226848834) (lf 9372080992216517935150) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16443613413)) (node (node (lf 10256777031044682629126) (lf 3293453) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9002857885867424759956) (lf 9150296715071022415900) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 113813078204559) (lf 9372062982216054931510) (lf 113813078204559) (lf 113813078204559)) (lf 8855504637150434525356))) (node (node (node (lf 1351813) (lf 113039213253971786519593014) (lf 1351813) (lf 1351813)) (node (lf 105014166282395) (lf 3162467) (lf 105014166282395) (lf 105014166282395)) (node (lf 95509714830349899919687708) (lf 7600923336363444011038) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 135804653068487) (lf 9150548943038434689100) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 112710479093893) (lf 141304224768245) (lf 112710479093893) (lf 112710479093893)) (node (lf 89464347826477860477239304) (lf 1144009971319988270) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 140200551768223) (lf 8855446056262632734764) (lf 140200551768223) (lf 140200551768223)) (lf 9371954918370892693662)) (node (node (lf 114908697043081) (lf 116061638510497148659695712) (lf 114908697043081) (lf 114908697043081)) (node (lf 12953460909) (lf 7896026197850478526480) (lf 12953460909) (lf 12953460909)) (node (lf 1035941177416278150) (lf 8265006135112823734324) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 15503777959)) (node (node (lf 118208171532423) (lf 3162391) (lf 118208171532423) (lf 118208171532423)) (node (lf 105015642841239) (lf 6862999529118679597084) (lf 105015642841239) (lf 105015642841239)) (node (lf 62128917192783) (lf 9298167921729048674362) (lf 62128917192783) (lf 62128917192783)) (lf 13503584177088205799470))) (node (node (node (lf 13490004103) (lf 135805995245751) (lf 13490004103) (lf 13490004103)) (node (lf 8191210140627843104918) (lf 3285391) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139101174472877) (lf 8855364983772758523934) (lf 139101174472877) (lf 139101174472877)) (node (lf 189124053745736) (lf 9150666037728258162766) (lf 189124053745736) (lf 189124053745736))) (node (node (lf 43433863667727) (lf 9445872513900345131228) (lf 43433863667727) (lf 43433863667727)) (node (lf 12550791341) (lf 1080977167783411747) (lf 12550791341) (lf 12550791341)) (node (lf 141300197744829) (lf 8855256906177794457646) (lf 141300197744829) (lf 141300197744829)) (lf 1013431976714698912)) (node (node (lf 10134659219) (lf 141304224751857) (lf 10134659219) (lf 10134659219)) (node (lf 100617462112403) (lf 9371846788543219826704) (lf 100617462112403) (lf 100617462112403)) (node (lf 13758980235) (lf 9150593965840568942644) (lf 13758980235) (lf 13758980235)) (lf 1941739)) (node (node (lf 10671595675) (lf 3457321) (lf 10671595675) (lf 10671595675)) (node (lf 12953526455) (lf 7896071240443822080028) (lf 12953526455) (lf 12953526455)) (node (lf 101553901350691461298487312) (lf 8265069192104676802624) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 141303419314385)))) (node (node (node (node (lf 548869) (lf 16309182643) (lf 548869) (lf 548869)) (node (lf 103914654638235) (lf 3522881) (lf 103914654638235) (lf 103914654638235)) (node (lf 16845873339) (lf 8855446047466539712540) (lf 16845873339) (lf 16845873339)) (node (lf 123709085524113) (lf 8855355999663247949896) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 1155085) (lf 141303956299961) (lf 1155085) (lf 1155085)) (node (lf 10805829777) (lf 3219847) (lf 10805829777) (lf 10805829777)) (node (lf 69823350956079) (lf 8264961094718503436332) (lf 69823350956079) (lf 69823350956079)) (node (lf 9224371956932425629850) (lf 9298276037806919712880) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 113811198697607) (lf 140204310257855) (lf 113811198697607) (lf 113811198697607)) (node (lf 15906218149) (lf 9371648630159615164432) (lf 15906218149) (lf 15906218149)) (node (lf 680003) (lf 8265069182209072152622) (lf 680003) (lf 680003)) (lf 1892581)) (node (node (lf 12147925139) (lf 3227907) (lf 12147925139) (lf 12147925139)) (node (lf 103915996995733) (lf 9298167898639304491024) (lf 103915996995733) (lf 103915996995733)) (node (lf 8707854109071898132620) (lf 8265105215404137693238) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104396091627))) (node (node (node (lf 1204363) (lf 16712114405) (lf 1204363) (lf 1204363)) (node (lf 8117414157133615939724) (lf 3178841) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570860061) (lf 9150368773764572102686) (lf 68723570860061) (lf 68723570860061)) (node (lf 2007261) (lf 9298167929425630068808) (lf 2007261) (lf 2007261))) (node (node (lf 80999653353768227677749252) (lf 17114816699) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 417827) (lf 1080943082922598416) (lf 417827) (lf 417827)) (node (lf 96114251522628260181950494) (lf 8855337969871575646252) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 8523620447) (lf 2015350) (lf 8523620447) (lf 8523620447))) (node (node (lf 82208726765350394861289480) (lf 70927023743041) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 105015240155279) (lf 7600842263873569800208) (lf 105015240155279) (lf 105015240155279)) (node (lf 98531217821735768159698950) (lf 7600878312461798129716) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16443547813)) (node (node (lf 84023517546408279781031942) (lf 3244303) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1499191) (lf 7527046286976412385308) (lf 1499191) (lf 1499191)) (node (lf 936862535504150670) (lf 8855301948771138011194) (lf 936862535504150670) (lf 936862535504150670)) (lf 8523751527))) (node (node (node (lf 4764917767) (lf 113039213249465437307715638) (lf 4764917767) (lf 4764917767)) (node (lf 105014166282383) (lf 3309923) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557187765) (lf 9371810767442782191646) (lf 106115557187765) (lf 106115557187765)) (node (lf 1108007568553951430) (lf 9150666036628746534988) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 7527046280383705464964) (lf 139105067245757) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1368201) (lf 1080963973643788342) (lf 1368201) (lf 1368201)) (node (lf 9371810785588751483038) (lf 9150666019036560490540) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 8657838161)) (node (node (lf 114909770817673) (lf 116061638510494949099438144) (lf 114909770817673) (lf 114909770817673)) (node (lf 16174817457) (lf 7600896307069098344464) (lf 16174817457) (lf 16174817457)) (node (lf 5436416071) (lf 7896107282434980642868) (lf 5436416071) (lf 5436416071)) (lf 15638257865)) (node (node (lf 12416376981) (lf 3293463) (lf 12416376981) (lf 12416376981)) (node (lf 135801968418967) (lf 8855247889082935050268) (lf 135801968418967) (lf 135801968418967)) (node (lf 62127843418185) (lf 9372062984415078187066) (lf 62127843418185) (lf 62127843418185)) (lf 7584194665))) (node (node (node (lf 1187977) (lf 135805189939383) (lf 1187977) (lf 1187977)) (node (lf 1318945) (lf 3482023) (lf 1318945) (lf 1318945)) (node (lf 139100905906333) (lf 8855401012569777553438) (lf 139100905906333) (lf 139100905906333)) (node (lf 104576584825608356753915930) (lf 8855446079352376918102) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 81605370723245044590043146) (lf 9335178535360133824700) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 15772000395) (lf 1008923970718318659) (lf 15772000395) (lf 15772000395)) (node (lf 141300197744817) (lf 7600923345159537033262) (lf 141300197744817) (lf 141300197744817)) (lf 1153045214430625952)) (node (node (lf 10403111059) (lf 141304224686273) (lf 10403111059) (lf 10403111059)) (node (lf 1089973376620331187) (lf 8855355968876922372112) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1679437) (lf 9372026952319524274228) (lf 1679437) (lf 1679437)) (lf 62129722712141)) (node (node (lf 10671579283) (lf 3277107) (lf 10671579283) (lf 10671579283)) (node (lf 1515701) (lf 9371810766343270563868) (lf 1515701) (lf 1515701)) (node (lf 123709085573325) (lf 9371873836529263165504) (lf 123709085573325) (lf 123709085573325)) (lf 1085497268139327664)))) (node (node (node (node (lf 548871) (lf 68727597867061) (lf 548871) (lf 548871)) (node (lf 88521223348365) (lf 3227975) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819325083) (lf 9372026939125384740892) (lf 12819325083) (lf 12819325083)) (node (lf 8265082710607389065360) (lf 8265069196502723313736) (lf 8265082710607389065360) (lf 8265082710607389065360))) (node (node (lf 42333143932939) (lf 9445854497302812360888) (lf 42333143932939) (lf 42333143932939)) (node (lf 123708011454623) (lf 3359103) (lf 123708011454623) (lf 123708011454623)) (node (lf 69823216705591) (lf 7379562415175108132908) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843421) (lf 1146892) (lf 1843421) (lf 1843421))) (node (node (lf 7600842263877932630150) (lf 1153061709118423230) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103915728511117) (lf 7600770206279531741200) (lf 103915728511117) (lf 103915728511117)) (node (lf 1876169) (lf 8855401021365870575662) (lf 1876169) (lf 1876169)) (lf 1990887)) (node (node (lf 1482901) (lf 3293443) (lf 1482901) (lf 1482901)) (node (lf 134702322573461) (lf 9372026932528314974224) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436465167) (lf 9371909859828724056118) (lf 5436465167) (lf 5436465167)) (lf 132507057823949))) (node (node (node (lf 9463472261) (lf 9298276040563618513076) (lf 9463472261) (lf 9463472261)) (node (lf 18144022421519) (lf 3293529) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738221912093) (lf 7527082316872943042590) (lf 35738221912093) (lf 35738221912093)) (node (lf 1761367) (lf 9372026963314640552008) (lf 1761367) (lf 1761367))) (node (node (lf 81000834017453136196747268) (lf 68727732084845) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 88859811120685952352403462) (lf 783713199668355102) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 105015911309471) (lf 9298077842039919706156) (lf 105015911309471) (lf 105015911309471)) (lf 17114603743)) (node (node (lf 97316511015053) (lf 70926889590849) (lf 97316511015053) (lf 97316511015053)) (node (lf 105015105872015) (lf 9371729694952907980816) (lf 105015105872015) (lf 105015105872015)) (node (lf 127008023060679) (lf 9297978767246163886132) (lf 127008023060679) (lf 127008023060679)) (lf 974951)) (node (node (lf 12282224791) (lf 3408145) (lf 12282224791) (lf 12282224791)) (node (lf 65425170161687) (lf 7084333436405832597532) (lf 65425170161687) (lf 65425170161687)) (node (lf 1712209) (lf 7896107285733515526202) (lf 1712209) (lf 1712209)) (lf 8523702351))) (node (node (node (lf 10134610055) (lf 140204444672231) (lf 10134610055) (lf 10134610055)) (node (lf 105014032031895) (lf 3244397) (lf 105014032031895) (lf 105014032031895)) (node (lf 139100906021045) (lf 8265042151815214858270) (lf 139100906021045) (lf 139100906021045)) (node (lf 1108007568553853078) (lf 9372081008709192351820) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 1171471) (lf 141304224719037) (lf 1171471) (lf 1171471)) (node (lf 1908901) (lf 927851479636181027) (lf 1908901) (lf 1908901)) (node (lf 35738356260897) (lf 9372062976718496792620) (lf 35738356260897) (lf 35738356260897)) (lf 106390194929471084095471648)) (node (node (lf 7674638247921714299016) (lf 141304359002337) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 63225610018867) (lf 8855301925681393827856) (lf 63225610018867) (lf 63225610018867)) (node (lf 13490512009) (lf 7896134304032744914996) (lf 13490512009) (lf 13490512009)) (lf 16712081641)) (node (node (lf 12416458901) (lf 3522847) (lf 12416458901) (lf 12416458901)) (node (lf 135801968320663) (lf 8855256896282189807644) (lf 135801968320663) (lf 135801968320663)) (node (lf 62127843418129) (lf 8265042170506912530496) (lf 62127843418129) (lf 62127843418129)) (lf 8657969233))) (node (node (node (lf 1006739467) (lf 9150697582724241866934) (lf 1006739467) (lf 1006739467)) (node (lf 53328528793617) (lf 3277173) (lf 53328528793617) (lf 53328528793617)) (node (lf 9298023808194401632412) (lf 9298167906335885885470) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 2056413) (lf 9150666042126304673878) (lf 2056413) (lf 2056413))) (node (node (lf 96216999387275) (lf 70927023792191) (lf 96216999387275) (lf 96216999387275)) (node (lf 102266259734666) (lf 1117015860944044099) (lf 102266259734666) (lf 102266259734666)) (node (lf 106115557105825) (lf 9298023799943902789678) (lf 106115557105825) (lf 106115557105825)) (lf 827459)) (node (node (lf 14161436819) (lf 141303956119745) (lf 14161436819) (lf 14161436819)) (node (lf 1482805) (lf 8265069165716397735952) (lf 1482805) (lf 1482805)) (node (lf 130306155323595) (lf 7896071254737473241142) (lf 130306155323595) (lf 130306155323595)) (lf 68727060930637)) (node (node (lf 12550627467) (lf 3195197) (lf 12550627467) (lf 12550627467)) (node (lf 2039993) (lf 7896125283639350624284) (lf 2039993) (lf 2039993)) (node (lf 132505178595529) (lf 9371909865326282195008) (lf 132505178595529) (lf 132505178595529)) (lf 1990771)))) (node (node (node (node (lf 286739) (lf 13724918087124272316468) (lf 286739) (lf 286739)) (node (lf 121506840682637) (lf 3375437) (lf 121506840682637) (lf 121506840682637)) (node (lf 9224227824150620029082) (lf 6715398556030482104350) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8855446076609772716176) (lf 9371873840927309676616) (lf 8855446076609772716176) (lf 8855446076609772716176))) (node (node (lf 42332338626565) (lf 1153058410180968632) (lf 42332338626565) (lf 42332338626565)) (node (lf 106113677893777) (lf 3211649) (lf 106113677893777) (lf 106113677893777)) (node (lf 34638307647519) (lf 8265006130714777223212) (lf 34638307647519) (lf 34638307647519)) (node (lf 1810637) (lf 1310752) (lf 1810637) (lf 1810637))) (node (node (lf 1187857) (lf 70927023841401) (lf 1187857) (lf 1187857)) (node (lf 130304812884133) (lf 7084324422609508073488) (lf 130304812884133) (lf 130304812884133)) (node (lf 125358017413252) (lf 9150593962542034059310) (lf 125358017413252) (lf 125358017413252)) (lf 7852630117)) (node (node (lf 47830836371475) (lf 3178765) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702859460773) (lf 6420178592157042720796) (lf 134702859460773) (lf 134702859460773)) (node (lf 114912858300559) (lf 9371954895824997842998) (lf 114912858300559) (lf 114912858300559)) (lf 139104127590605))) (node (node (node (lf 11074117765) (lf 69827109511223) (lf 11074117765) (lf 11074117765)) (node (lf 86441664234464075638292494) (lf 3318163) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 68723570810925) (lf 7600878300367170224158) (lf 68723570810925) (lf 68723570810925)) (node (lf 65426780905495) (lf 8855365009061525962828) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 95117487743109) (lf 68727329366109) (lf 95117487743109) (lf 95117487743109)) (node (lf 15503646887) (lf 864785690951942188) (lf 15503646887) (lf 15503646887)) (node (lf 140200551866527) (lf 8265105209906579554348) (lf 140200551866527) (lf 140200551866527)) (lf 14967038111)) (node (node (lf 97317584773263) (lf 70926621089889) (lf 97317584773263) (lf 97317584773263)) (node (lf 11879702701) (lf 7896017190651223769104) (lf 11879702701) (lf 11879702701)) (node (lf 118211393151111) (lf 7600896326860307644468) (lf 118211393151111) (lf 118211393151111)) (lf 16577798375)) (node (node (lf 14429905047) (lf 3227925) (lf 14429905047) (lf 14429905047)) (node (lf 105015777091735) (lf 8264925057125391384604) (lf 105015777091735) (lf 105015777091735)) (node (lf 44535523155985) (lf 9371864826031473524794) (lf 44535523155985) (lf 44535523155985)) (lf 8523472943))) (node (node (node (lf 13355901063) (lf 136905775440055) (lf 13355901063) (lf 13355901063)) (node (lf 122608365592727) (lf 3162479) (lf 122608365592727) (lf 122608365592727)) (node (lf 106115557138605) (lf 8855355976573503766558) (lf 106115557138605) (lf 106115557138605)) (node (lf 8120967241) (lf 9298122896727891165262) (lf 8120967241) (lf 8120967241))) (node (node (lf 43432789811215) (lf 139104664527069) (lf 43432789811215) (lf 43432789811215)) (node (lf 1515657) (lf 1080976068271767619) (lf 1515657) (lf 1515657)) (node (lf 96718788228421268288241696) (lf 7527091332868290822190) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 123709890896033)) (node (node (lf 1204243) (lf 141304358969537) (lf 1204243) (lf 1204243)) (node (lf 92487031301390908245950482) (lf 7600959357463881646096) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1044949476249747592) (lf 9298086853637220974644) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1925227)) (node (node (lf 101165137297544) (lf 3293473) (lf 101165137297544) (lf 101165137297544)) (node (lf 9076626847213796245654) (lf 7084387479601361141788) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 62128917192721) (lf 8855355995265201438784) (lf 62128917192721) (lf 62128917192721)) (lf 132507057856721))) (node (node (node (lf 10403029131) (lf 70926621139061) (lf 10403029131) (lf 10403029131)) (node (lf 10625756950164884652048) (lf 3211639) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 35738356244535) (lf 7084333445201925619756) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056415) (lf 9372062999808240975958) (lf 2056415) (lf 2056415))) (node (node (lf 113809185431687) (lf 8523604031) (lf 113809185431687) (lf 113809185431687)) (node (lf 128655344124042) (lf 6641530507245635469328) (lf 128655344124042) (lf 128655344124042)) (node (lf 141300197630113) (lf 7896107279136445759534) (lf 141300197630113) (lf 141300197630113)) (lf 843843)) (node (node (lf 1243008891726479364) (lf 9482770506747171569856) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 64324987412517) (lf 9371873810140984098832) (lf 64324987412517) (lf 64324987412517)) (node (lf 15906513101) (lf 7600959378354602573878) (lf 15906513101) (lf 15906513101)) (lf 59930162339885)) (node (node (lf 33537319477269) (lf 3326269) (lf 33537319477269) (lf 33537319477269)) (node (lf 105016045559987) (lf 7896134290838605381660) (lf 105016045559987) (lf 105016045559987)) (node (lf 132505178595473) (lf 9298239982621621616704) (lf 132505178595473) (lf 132505178595473)) (lf 16577896691))))) (node (node (node (node (node (lf 90117) (lf 16577880275) (lf 90117) (lf 90117)) (node (lf 85837127663781805736280076) (lf 3309887) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916399648923) (lf 8855401011470265925660) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709085556881) (lf 7600977402648716738632) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 13624270987) (lf 136905775554793) (lf 13624270987) (lf 13624270987)) (node (lf 10805829789) (lf 3342711) (lf 10805829789) (lf 10805829789)) (node (lf 35738356211743) (lf 7527082324569524437036) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056395) (lf 9298276029010826690656) (lf 2056395) (lf 2056395))) (node (node (lf 113810124955787) (lf 141304358953151) (lf 113810124955787) (lf 113810124955787)) (node (lf 15906250925) (lf 8264843985735028801552) (lf 15906250925) (lf 15906250925)) (node (lf 9445602264933327044768) (lf 8855355985369596788782) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 942147)) (node (node (lf 10537312403) (lf 3187075) (lf 10537312403) (lf 10537312403)) (node (lf 103916265447603) (lf 9371909838938003128336) (lf 103916265447603) (lf 103916265447603)) (node (lf 14832738445) (lf 9150503894947532996662) (lf 14832738445) (lf 14832738445)) (lf 110016824881924623630434348))) (node (node (node (lf 1204357) (lf 16980549875) (lf 1204357) (lf 1204357)) (node (lf 6936696433977169445004) (lf 3293521) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 33539064504349) (lf 7895990176750040891422) (lf 33539064504349) (lf 33539064504349)) (node (lf 14430134419) (lf 9371909869724328706120) (lf 14430134419) (lf 14430134419))) (node (node (lf 42333143932933) (lf 16980598971) (lf 42333143932933) (lf 42333143932933)) (node (lf 123708011454609) (lf 819734301515366416) (lf 123708011454609) (lf 123708011454609)) (node (lf 96114251527134608856891422) (lf 7527172396562072010796) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 16980353181) (lf 1704016) (lf 16980353181) (lf 16980353181))) (node (node (lf 44532435656719) (lf 70927023808609) (lf 44532435656719) (lf 44532435656719)) (node (lf 4228243471) (lf 6715398548333900709904) (lf 4228243471) (lf 4228243471)) (node (lf 98530627489893313900199942) (lf 6863008549512073887796) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1941733)) (node (node (lf 10256777044239291965458) (lf 3326221) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 9002839869819446395028) (lf 9371657643955939688476) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609439662223) (lf 9372080996614564446262) (lf 122609439662223) (lf 122609439662223)) (lf 9298240007368015970476))) (node (node (node (lf 1105927) (lf 113039213253971786519461942) (lf 1105927) (lf 1105927)) (node (lf 88521357582479) (lf 3195235) (lf 88521357582479) (lf 88521357582479)) (node (lf 95509714830349899919622172) (lf 8265006123018195828766) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 122609976533143) (lf 8855446073854818779212) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 112711552966797) (lf 141304224768237) (lf 112711552966797) (lf 112711552966797)) (node (lf 1368229) (lf 918834384642531382) (lf 1368229) (lf 1368229)) (node (lf 7084410014100092207262) (lf 9150593961442522431532) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1843297)) (node (node (lf 97317584773261) (lf 116061638510497148659695680) (lf 97317584773261) (lf 97317584773261)) (node (lf 11879686289) (lf 8264961079325340647440) (lf 11879686289) (lf 11879686289)) (node (lf 1035945575462789254) (lf 9298023803242437673012) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1108013067185733798)) (node (node (lf 7896026205551422750854) (lf 3211543) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505322675) (lf 7379508363183486566428) (lf 135802505322675) (lf 135802505322675)) (node (lf 53331750412305) (lf 9150666026733141884986) (lf 53331750412305) (lf 53331750412305)) (lf 13503584177087937364014))) (node (node (node (lf 9731907717) (lf 140204310323415) (lf 9731907717) (lf 9731907717)) (node (lf 8191210140627843104910) (lf 3309935) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 103915996946589) (lf 9298086841542593069086) (lf 103915996946589) (lf 103915996946589)) (node (lf 1549304248956272712) (lf 9298239990318203011150) (lf 1549304248956272712) (lf 1549304248956272712))) (node (node (lf 81604190059559036492267526) (lf 9445872513900345131196) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 15772016813) (lf 1080977167783411779) (lf 15772016813) (lf 15772016813)) (node (lf 106115691389089) (lf 9371765740242601426990) (lf 106115691389089) (lf 106115691389089)) (lf 1153045214564941984)) (node (node (lf 10403094675) (lf 141304224751841) (lf 10403094675) (lf 10403094675)) (node (lf 102816485367955) (lf 7600977371862391160848) (lf 102816485367955) (lf 102816485367955)) (node (lf 15772278987) (lf 9298167918430513791028) (lf 15772278987) (lf 15772278987)) (lf 2056427)) (node (node (lf 10537361555) (lf 3162419) (lf 10537361555) (lf 10537361555)) (node (lf 1515703) (lf 8265006121918684200988) (lf 1515703) (lf 1515703)) (node (lf 101553901350691461298454544) (lf 8855365002464456196160) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 141303419117745)))) (node (node (node (node (lf 90119) (lf 2007157) (lf 90119) (lf 90119)) (node (lf 86322065875085) (lf 3547567) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325107) (lf 9150593952646429409308) (lf 12819325107) (lf 12819325107)) (node (lf 132505178546321) (lf 9150503904843137646664) (lf 132505178546321) (lf 132505178546321))) (node (node (lf 15944059559947) (lf 141303956283625) (lf 15944059559947) (lf 15944059559947)) (node (lf 12953329823) (lf 3391869) (lf 12953329823) (lf 12953329823)) (node (lf 69823350956063) (lf 9371765739143089799212) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321741) (lf 9372063014101892137072) (lf 6510321741) (lf 6510321741))) (node (node (lf 113811198828687) (lf 1153061709118619870) (lf 113811198828687) (lf 113811198828687)) (node (lf 12684992653) (lf 6420178585559972954128) (lf 12684992653) (lf 12684992653)) (node (lf 1679561) (lf 8855364992568851546158) (lf 1679561) (lf 1679561)) (lf 1925349)) (node (node (lf 10537312389) (lf 3252619) (lf 10537312389) (lf 10537312389)) (node (lf 134702859460787) (lf 9371954874934276915216) (lf 134702859460787) (lf 134702859460787)) (node (lf 1695823) (lf 8855401025763917086774) (lf 1695823) (lf 1695823)) (lf 132507057873101))) (node (node (node (lf 80273610948740) (lf 16712114357) (lf 80273610948740) (lf 80273610948740)) (node (lf 8117414155484147122316) (lf 3211609) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 35738221977645) (lf 9297942726354516951070) (lf 35738221977645) (lf 35738221977645)) (node (lf 1810581) (lf 9371954905720602493000) (lf 1810581) (lf 1810581))) (node (node (lf 81000833945388945089052676) (lf 16846250171) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148121765) (lf 1080943082922860560) (lf 12148121765) (lf 12148121765)) (node (lf 106115691405487) (lf 9298059827641410191404) (lf 106115691405487) (lf 106115691405487)) (node (lf 8523604047) (lf 2097280) (lf 8523604047) (lf 8523604047))) (node (node (lf 82209907429036952849055752) (lf 70927023611969) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819226791) (lf 8264925050528321617936) (lf 12819226791) (lf 12819226791)) (node (lf 118211393167559) (lf 7896026217641687826484) (lf 118211393167559) (lf 118211393167559)) (lf 1876133)) (node (node (lf 10671546515) (lf 3260687) (lf 10671546515) (lf 10671546515)) (node (lf 34638307680279) (lf 7600833263271384809500) (lf 34638307680279) (lf 34638307680279)) (node (lf 999913480378728590) (lf 9298023806540972556346) (lf 999913480378728590) (lf 999913480378728590)) (lf 8523751503))) (node (node (node (lf 9597689991) (lf 140204444672243) (lf 9597689991) (lf 9597689991)) (node (lf 122606352326799) (lf 3342691) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557187741) (lf 7527172388865490616350) (lf 106115557187741) (lf 106115557187741)) (node (lf 999917328870719638) (lf 9298239989218691383372) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 7527046286980976582794) (lf 139105067180221) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1908903) (lf 1080966172666970147) (lf 1908903) (lf 1908903)) (node (lf 9371810785588483047582) (lf 9298239971626505338924) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 6510223393)) (node (node (lf 114910844690577) (lf 116061638501487749844697152) (lf 114910844690577) (lf 114910844690577)) (node (lf 16174686353) (lf 7600923328666862616592) (lf 16174686353) (lf 16174686353)) (node (lf 5436416009) (lf 9298059832039456702516) (lf 5436416009) (lf 5436416009)) (lf 16175145189)) (node (node (lf 10805764233) (lf 3326231) (lf 10805764233) (lf 10805764233)) (node (lf 105015642742935) (lf 9297969746852769595420) (lf 105015642742935) (lf 105015642742935)) (node (lf 44535388905489) (lf 7527172407557188288576) (lf 44535388905489) (lf 44535388905489)) (lf 8657969261))) (node (node (node (lf 13490069641) (lf 9372063017957968363734) (lf 13490069641) (lf 13490069641)) (node (lf 35736342749213) (lf 3178869) (lf 35736342749213) (lf 35736342749213)) (node (lf 7084401006900703232156) (lf 9371909846634584522782) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1827037) (lf 9150593984532266614870) (lf 1827037) (lf 1827037))) (node (node (lf 81605370723245044590043142) (lf 9445872510601273245884) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12550791307) (lf 1080981565829988387) (lf 12550791307) (lf 12550791307)) (node (lf 141300197744801) (lf 7896071250339426730030) (lf 141300197744801) (lf 141300197744801)) (lf 843877)) (node (node (lf 12013723795) (lf 141304224555201) (lf 12013723795) (lf 12013723795)) (node (lf 1089971177462849682) (lf 9150503874056812068880) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 59928820162573) (lf 9298276004821570879540) (lf 59928820162573) (lf 59928820162573)) (lf 68727060930661)) (node (node (lf 10671579275) (lf 3309875) (lf 10671579275) (lf 10671579275)) (node (lf 16711622837) (lf 7600959364060951412764) (lf 16711622837) (lf 16711622837)) (node (lf 132505178595533) (lf 8265105220901695832128) (lf 132505178595533) (lf 132505178595533)) (lf 1153054011597390000)))) (node (node (node (node (lf 155659) (lf 13724936103172250681444) (lf 155659) (lf 155659)) (node (lf 103914654638229) (lf 3260743) (lf 103914654638229) (lf 103914654638229)) (node (lf 16845889723) (lf 9372080982320913285148) (lf 16845889723) (lf 16845889723)) (node (lf 8855378520966094717072) (lf 8855365006862502707272) (lf 8855378520966094717072) (lf 8855378520966094717072))) (node (node (lf 42334217674763) (lf 1153058410315284664) (lf 42334217674763) (lf 42334217674763)) (node (lf 10805813393) (lf 3383707) (lf 10805813393) (lf 10805813393)) (node (lf 34638576082975) (lf 7527136367765052981292) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101305037) (lf 1163278) (lf 15101305037) (lf 15101305037))) (node (node (lf 7600842271574581174410) (lf 1153061708849987774) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 130304812916909) (lf 8264852992934283558928) (lf 130304812916909) (lf 130304812916909)) (node (lf 1646725) (lf 9298122879135705120814) (lf 1646725) (lf 1646725)) (lf 1990891)) (node (node (lf 12147990677) (lf 3318163) (lf 12147990677) (lf 12147990677)) (node (lf 103916265447573) (lf 9298275985030361579536) (lf 103916265447573) (lf 103916265447573)) (node (lf 5302181903) (lf 8855446061760190873654) (lf 5302181903) (lf 5302181903)) (lf 139104396091597))) (node (node (node (lf 10000343173) (lf 2023543) (lf 10000343173) (lf 10000343173)) (node (lf 34636831121431) (lf 3342681) (lf 34636831121431) (lf 34636831121431)) (node (lf 68723839311917) (lf 8264952079822667284510) (lf 68723839311917) (lf 68723839311917)) (node (lf 7986667591) (lf 9372062992111659581512) (lf 7986667591) (lf 7986667591))) (node (node (lf 81000834017453136398098436) (lf 70926889558125) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12282355879) (lf 783713201077731358) (lf 12282355879) (lf 12282355879)) (node (lf 140200551866551) (lf 9371864818334892130348) (lf 140200551866551) (lf 140200551866551)) (lf 15101321375)) (node (node (lf 114908697059469) (lf 70926889525345) (lf 114908697059469) (lf 114908697059469)) (node (lf 855780697969049742) (lf 6715425569931664982032) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 118210990497927) (lf 7084387492795500675124) (lf 118210990497927) (lf 118210990497927)) (lf 843847)) (node (node (lf 14429708439) (lf 3457297) (lf 14429708439) (lf 14429708439)) (node (lf 105015777091763) (lf 7379481341585722294300) (lf 105015777091763) (lf 105015777091763)) (node (lf 44535523156041) (lf 8855337977568157040698) (lf 44535523156041) (lf 44535523156041)) (lf 8523669583))) (node (node (node (lf 11208351879) (lf 140204444672215) (lf 11208351879) (lf 11208351879)) (node (lf 105014032031887) (lf 3260781) (lf 105014032031887) (lf 105014032031887)) (node (lf 103916399599773) (lf 8855337962174994251806) (lf 103916399599773) (lf 103916399599773)) (node (lf 6510272585) (lf 8265105228598277226574) (lf 6510272585) (lf 6510272585))) (node (node (lf 17043571204107) (lf 141304224653533) (lf 17043571204107) (lf 17043571204107)) (node (lf 1515697) (lf 1080973869248479267) (lf 1515697) (lf 1515697)) (node (lf 70922862583869) (lf 9372080991117006307372) (lf 70922862583869) (lf 70922862583869)) (lf 123710025113761)) (node (node (lf 7674638256168252850316) (lf 141304359002305) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 32439284424723) (lf 9298023783451228373008) (lf 32439284424723) (lf 32439284424723)) (node (lf 128107132035271) (lf 8265069185507607035956) (lf 128107132035271) (lf 128107132035271)) (lf 16175145161)) (node (node (lf 828750302433935496) (lf 3178785) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 7010591510958326464662) (lf 9150404801462079504412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 62128917192777) (lf 8855337980866691924032) (lf 62128917192777) (lf 62128917192777)) (lf 70926084186193))) (node (node (node (lf 1812062219) (lf 9372063017957162926262) (lf 1812062219) (lf 1812062219)) (node (lf 53328528777233) (lf 3309941) (lf 53328528777233) (lf 53328528777233)) (node (lf 9298010295745849426076) (lf 9298239963929923944478) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1810587) (lf 9298239994716249522262) (lf 1810587) (lf 1810587))) (node (node (lf 113809185431691) (lf 8658083903) (lf 113809185431691) (lf 113809185431691)) (node (lf 128655344124076) (lf 1144046255204073507) (lf 128655344124076) (lf 128655344124076)) (node (lf 141300197728433) (lf 9371810776238875213870) (lf 141300197728433) (lf 141300197728433)) (lf 827427)) (node (node (lf 7748434236364146507923) (lf 141303419248833) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864371) (lf 8855364976076177129488) (lf 64325255864371) (lf 64325255864371)) (node (lf 15906480331) (lf 8855301946572114755638) (lf 15906480331) (lf 15906480331)) (lf 68727060930605)) (node (node (lf 6862900449933387776138) (lf 3244349) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1531963) (lf 8265060165114212745244) (lf 1531963) (lf 1531963)) (node (lf 114912858284177) (lf 8855446067257749012544) (lf 114912858284177) (lf 114912858284177)) (lf 7986913395)))) (node (node (node (node (lf 548883) (lf 13724936101522781798452) (lf 548883) (lf 548883)) (node (lf 121508719763613) (lf 3178833) (lf 121508719763613) (lf 121508719763613)) (node (lf 1548349) (lf 7084333437505344225310) (lf 1548349) (lf 1548349)) (node (lf 12470512451469747699730) (lf 8265105225299742343240) (lf 12470512451469747699730) (lf 12470512451469747699730))) (node (node (lf 24740957921293) (lf 2056315) (lf 24740957921293) (lf 24740957921293)) (node (lf 123705863938193) (lf 3244417) (lf 123705863938193) (lf 123705863938193)) (node (lf 69823216672815) (lf 8855301941074556616748) (lf 69823216672815) (lf 69823216672815)) (node (lf 2072797) (lf 1458226) (lf 2072797) (lf 2072797))) (node (node (lf 9346855575561) (lf 70927023841393) (lf 9346855575561) (lf 9346855575561)) (node (lf 130303739076749) (lf 7379472327789397770256) (lf 130303739076749) (lf 130303739076749)) (node (lf 1630279) (lf 9371954891426951331886) (lf 1630279) (lf 1630279)) (lf 15906709733)) (node (node (lf 30238650327047) (lf 3195149) (lf 30238650327047) (lf 30238650327047)) (node (lf 134702859460757) (lf 6641539521041959993372) (lf 134702859460757) (lf 134702859460757)) (node (lf 122609573945543) (lf 9150666024534118629430) (lf 122609573945543) (lf 122609573945543)) (lf 139104127393965))) (node (node (node (lf 1155205) (lf 66528440148023) (lf 1155205) (lf 1155205)) (node (lf 86441664369572614550798350) (lf 3375457) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 68723570810909) (lf 7896026205547059920926) (lf 68723570810909) (lf 68723570810909)) (node (lf 135804116164807) (lf 9298086866831360507980) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 95118293082253) (lf 68727329366077) (lf 95118293082253) (lf 95118293082253)) (node (lf 1035927981531652230) (lf 918828887084392492) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 105015642808479) (lf 8855401020266358947884) (lf 105015642808479) (lf 105015642808479)) (lf 17114587343)) (node (node (lf 114909770817679) (lf 70926621089857) (lf 114909770817679) (lf 114909770817679)) (node (lf 12953460911) (lf 8264952072126085890064) (lf 12953460911) (lf 12953460911)) (node (lf 127008023044231) (lf 8264979113515059462196) (lf 127008023044231) (lf 127008023044231)) (lf 15638257863)) (node (node (lf 100615985488019) (lf 3277077) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505339063) (lf 9150368772665060474908) (lf 135802505339063) (lf 135802505339063)) (node (lf 53331750412361) (lf 8855364999165921312826) (lf 53331750412361) (lf 53331750412361)) (lf 13503584177088205996110))) (node (node (node (lf 13356032135) (lf 136905775308983) (lf 13356032135) (lf 13356032135)) (node (lf 122608365592719) (lf 3211631) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557138589) (lf 9150503881753393463326) (lf 106115557138589) (lf 106115557138589)) (node (lf 1549304248956272712) (lf 9371909873022863589454) (lf 1549304248956272712) (lf 1549304248956272712))) (node (node (lf 43433863553039) (lf 139104664527037) (lf 43433863553039) (lf 43433863553039)) (node (lf 1908921) (lf 1117004865827602499) (lf 1908921) (lf 1908921)) (node (lf 96718788228421268288176160) (lf 7600878309163263246382) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 141302345474209)) (node (node (lf 1543675923) (lf 141304358904033) (lf 1543675923) (lf 1543675923)) (node (lf 92487031319405306755432466) (lf 7896107262643771342864) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1663051) (lf 8855401024664405458996) (lf 1663051) (lf 1663051)) (lf 893035)) (node (node (lf 101165808402568) (lf 3326241) (lf 101165808402568) (lf 101165808402568)) (node (lf 9076653869361651826838) (lf 9371783744745506291740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 101553901350691461298487368) (lf 9298077853035035983936) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 141303419347153))) (node (node (node (lf 1155211) (lf 8121147509) (lf 1155211) (lf 1155211)) (node (lf 10625756967207516225564) (lf 3228023) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738356244527) (lf 7527055302971760164908) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826971) (lf 9372081014206750490710) (lf 1826971) (lf 1826971))) (node (node (lf 96217938927759) (lf 115457138711704186634616894) (lf 96217938927759) (lf 96217938927759)) (node (lf 1417261) (lf 7084252365015470014480) (lf 1417261) (lf 1417261)) (node (lf 7121298999747529801888) (lf 8265042160611307880494) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 843811)) (node (node (lf 1243022086335799314) (lf 9482770506746634698944) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 64324987412501) (lf 8265105194513416765456) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027432077) (lf 9298059833138968330294) (lf 14027432077) (lf 14027432077)) (lf 68726792233005)) (node (node (lf 33537319477261) (lf 3162431) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819341499) (lf 8855364982673246896156) (lf 12819341499) (lf 12819341499)) (node (lf 123709085556937) (lf 9372026958916594040896) (lf 123709085556937) (lf 123709085556937)) (lf 16846332147))))) (node (node (node (node (node (lf 155653) (lf 16577880243) (lf 155653) (lf 155653)) (node (lf 88521223397525) (lf 3326271) (lf 88521223397525) (lf 88521223397525)) (node (lf 138001394393267) (lf 9298122869240100470812) (lf 138001394393267) (lf 138001394393267)) (node (lf 132505178579089) (lf 7896125307828606435400) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 1269899) (lf 136905775554745) (lf 1269899) (lf 1269899)) (node (lf 88521357631633) (lf 3449251) (lf 88521357631633) (lf 88521357631633)) (node (lf 69823350956087) (lf 7084369473998944649260) (lf 69823350956087) (lf 69823350956087)) (node (lf 1663131) (lf 9372063005305799114848) (lf 1663131) (lf 1663131))) (node (node (lf 113811198697611) (lf 141304358756543) (lf 113811198697611) (lf 113811198697611)) (node (lf 12684992677) (lf 8855139796094808195088) (lf 12684992677) (lf 12684992677)) (node (lf 581699) (lf 9371864819434403758126) (lf 581699) (lf 581699)) (lf 942115)) (node (node (lf 1220755) (lf 3195139) (lf 1220755) (lf 1220755)) (node (lf 101716973740181) (lf 8855446040869469945872) (lf 101716973740181) (lf 101716973740181)) (node (lf 15906480269) (lf 8855364996966898057270) (lf 15906480269) (lf 15906480269)) (lf 110016824868412175078228012))) (node (node (node (lf 1138823) (lf 139104664576181) (lf 1138823) (lf 1138823)) (node (lf 8117288054694580748428) (lf 3342673) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 33539064438813) (lf 8264925058224903012382) (lf 33539064438813) (lf 33539064438813)) (node (lf 2007251) (lf 8855446071655795523656) (lf 2007251) (lf 2007251))) (node (node (lf 42334217674757) (lf 17114816755) (lf 42334217674757) (lf 42334217674757)) (node (lf 8265006124671624773776) (lf 927820693310300176) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 96114251527134608856825886) (lf 7600959372857044434988) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6510338135) (lf 1933420) (lf 6510338135) (lf 6510338135))) (node (node (lf 44533509398543) (lf 70927023808577) (lf 44533509398543) (lf 44533509398543)) (node (lf 12819243183) (lf 7084333429808762830864) (lf 12819243183) (lf 12819243183)) (node (lf 98531217785703672605851654) (lf 7084369478396991160372) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906676901)) (node (node (lf 10256777044238822162438) (lf 3162383) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9002857884217955877012) (lf 6641602571436743295004) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999913480378728646) (lf 7896071256936496496698) (lf 999913480378728646) (lf 999913480378728646)) (lf 9298226494919463764140))) (node (node (node (lf 1543626759) (lf 113038991888536552793096246) (lf 1543626759) (lf 1543626759)) (node (lf 105014166282391) (lf 3228003) (lf 105014166282391) (lf 105014166282391)) (node (lf 95509714816837451367415836) (lf 8855301933377975222302) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 135804653068439) (lf 9150593979034708475980) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 6346382602072256233604) (lf 141304224768189) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450151) (lf 1008906378532012067) (lf 1450151) (lf 1450151)) (node (lf 9371810785588751548590) (lf 9298167914032467279916) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 6510338129)) (node (node (lf 114909770817677) (lf 116061638510497148659564608) (lf 114909770817677) (lf 114909770817677)) (node (lf 16174686381) (lf 9150404794865009737744) (lf 16174686381) (lf 16174686381)) (node (lf 1035945575865442438) (lf 9371810779537410097204) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16175145191)) (node (node (lf 10805764245) (lf 3227927) (lf 10805764245) (lf 10805764245)) (node (lf 100617327796375) (lf 7600869292068403839004) (lf 100617327796375) (lf 100617327796375)) (node (lf 62127843434513) (lf 9298239979323086733370) (lf 62127843434513) (lf 62127843434513)) (lf 13503584173789402480686))) (node (node (node (lf 1122437) (lf 140204310323383) (lf 1122437) (lf 1122437)) (node (lf 8191210140627843072142) (lf 3342703) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100905971885) (lf 9371873817837565493278) (lf 139100905971885) (lf 139100905971885)) (node (lf 189124053827656) (lf 9372026966613175435342) (lf 189124053827656) (lf 189124053827656))) (node (node (lf 81605370651179753903570950) (lf 9445872513900345000124) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12550774923) (lf 1135020364117164067) (lf 12550774923) (lf 12550774923)) (node (lf 141300197744825) (lf 9371783754641110941742) (lf 141300197744825) (lf 141300197744825)) (lf 9445746397716005126304)) (node (node (lf 12013707411) (lf 141304224751809) (lf 12013707411) (lf 12013707411)) (node (lf 102816619585683) (lf 7896125277042280857616) (lf 102816619585683) (lf 102816619585683)) (node (lf 13893197963) (lf 9150666023434607001652) (lf 13893197963) (lf 13893197963)) (lf 1925323)) (node (node (lf 10537361547) (lf 3195187) (lf 10537361547) (lf 10537361547)) (node (lf 16711622839) (lf 8855301932278463594524) (lf 16711622839) (lf 16711622839)) (node (lf 101553901350691461164236816) (lf 9150512907644345892928) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1153054011597586640)))) (node (node (node (node (lf 155655) (lf 68727597867123) (lf 155655) (lf 155655)) (node (lf 103914386186389) (lf 3162439) (lf 103914386186389) (lf 103914386186389)) (node (lf 105015911276699) (lf 9298167905236374257692) (lf 105015911276699) (lf 105015911276699)) (node (lf 132506252353681) (lf 9371864833728054919240) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 24740152582155) (lf 141303956283577) (lf 24740152582155) (lf 24740152582155)) (node (lf 15100813471) (lf 3416479) (lf 15100813471) (lf 15100813471)) (node (lf 34638576148527) (lf 7084387488397454164012) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321693) (lf 9372081028500401651824) (lf 6510321693) (lf 6510321693))) (node (node (lf 6420178585566483398790) (lf 1153061709118619838) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 15906349229) (lf 7084261372214724771856) (lf 15906349229) (lf 15906349229)) (node (lf 15369609417) (lf 9150512897748741242926) (lf 15369609417) (lf 15369609417)) (lf 1990885)) (node (node (lf 12147990677) (lf 3260675) (lf 12147990677) (lf 12147990677)) (node (lf 99517816152213) (lf 9150666003643397701648) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436465223) (lf 9150548930943806783542) (lf 5436465223) (lf 5436465223)) (lf 139104127639757))) (node (node (node (lf 1089541) (lf 16980549861) (lf 1089541) (lf 1089541)) (node (lf 8117414157133615890572) (lf 3227993) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738221977629) (lf 9371729702649489375262) (lf 35738221977629) (lf 35738221977629)) (node (lf 2007189) (lf 9150666034429723279432) (lf 2007189) (lf 2007189))) (node (node (lf 81000834017446539126980612) (lf 9372081034555501134010) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148056197) (lf 711654505380560924) (lf 12148056197) (lf 12148056197)) (node (lf 140200686117023) (lf 7600977387255553949740) (lf 140200686117023) (lf 140200686117023)) (lf 15101321431)) (node (node (lf 79724190736521) (lf 70926889590897) (lf 79724190736521) (lf 79724190736521)) (node (lf 11745419407) (lf 8855220860888101011472) (lf 11745419407) (lf 11745419407)) (node (lf 127007486189767) (lf 8264961099116549947444) (lf 127007486189767) (lf 127007486189767)) (lf 1892455)) (node (node (lf 12282159251) (lf 3293455) (lf 12282159251) (lf 12282159251)) (node (lf 65425170161715) (lf 9297933718055750565916) (lf 65425170161715) (lf 65425170161715)) (node (lf 999913480378695822) (lf 9371810782835944980538) (lf 999913480378695822) (lf 999913480378695822)) (lf 8523751471))) (node (node (node (lf 10134560903) (lf 136905775538391) (lf 10134560903) (lf 10134560903)) (node (lf 122608365609119) (lf 3178861) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472891) (lf 7600959365160463040542) (lf 139101174472891) (lf 139101174472891)) (node (lf 1108007568553951382) (lf 9372026965513663807564) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 7527046286980775231620) (lf 141304224719085) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1450149) (lf 1080969471201902627) (lf 1450149) (lf 1450149)) (node (lf 9371806279240076607646) (lf 9372026947921477763116) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 8657838113)) (node (node (lf 6493974569610265067656) (lf 141304359002361) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1466419) (lf 7896071233846752313360) (lf 1466419) (lf 1466419)) (node (lf 14027399367) (lf 7600977391653600460852) (lf 14027399367) (lf 14027399367)) (lf 16712016101)) (node (node (lf 12416458903) (lf 3391773) (lf 12416458903) (lf 12416458903)) (node (lf 135802505322663) (lf 9371756723147742019612) (lf 135802505322663) (lf 135802505322663)) (node (lf 62128917192781) (lf 7600959383852160712768) (lf 62128917192781) (lf 62128917192781)) (lf 7584194641))) (node (node (node (lf 1646729) (lf 9372063017957968363702) (lf 1646729) (lf 1646729)) (node (lf 53328528793629) (lf 3195253) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298023808194401697964) (lf 8855446048566051340318) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1810643) (lf 9298167937122211463254) (lf 1810643) (lf 1810643))) (node (node (lf 81605370723245044522893318) (lf 2089087) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 15772115119) (lf 1080981565829988419) (lf 15772115119) (lf 15772115119)) (node (lf 106115557171361) (lf 8265006131814288850990) (lf 106115557171361) (lf 106115557171361)) (lf 876645)) (node (node (lf 14161207443) (lf 141303956250849) (lf 14161207443) (lf 14161207443)) (node (lf 1089973376486105234) (lf 9371864802941729341456) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 12249124504285601153036) (lf 7896044233139708969014) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 62129722662989)) (node (node (lf 12550660251) (lf 3326259) (lf 12550660251) (lf 12550660251)) (node (lf 1581241) (lf 7896107269240841109532) (lf 1581241) (lf 1581241)) (node (lf 114912858316945) (lf 8855401031261475225664) (lf 114912858316945) (lf 114912858316945)) (lf 1153054011328954544)))) (node (node (node (node (lf 286731) (lf 112434676557187077582389300) (lf 286731) (lf 286731)) (node (lf 121506840682645) (lf 3293511) (lf 121506840682645) (lf 121506840682645)) (node (lf 12550824091) (lf 7084324430306089467934) (lf 12550824091) (lf 12550824091)) (node (lf 8855446076609906966672) (lf 9150512912042392404040) (lf 8855446076609906966672) (lf 8855446076609906966672))) (node (node (lf 15944059559941) (lf 1121531563521933496) (lf 15944059559941) (lf 15944059559941)) (node (lf 12953329821) (lf 3408255) (lf 12953329821) (lf 12953329821)) (node (lf 69823216705583) (lf 7600923344060025405484) (lf 69823216705583) (lf 69823216705583)) (node (lf 16980386013) (lf 1212436) (lf 16980386013) (lf 16980386013))) (node (node (lf 7600842271574581174406) (lf 1148555360443547838) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 130304007577741) (lf 8855148803294062952464) (lf 130304007577741) (lf 130304007577741)) (node (lf 1876173) (lf 9371909855430677545006) (lf 1876173) (lf 1876173)) (lf 133056612319460)) (node (node (lf 12147925125) (lf 3326211) (lf 12147925125) (lf 12147925125)) (node (lf 134702859493557) (lf 9372062961325334003728) (lf 134702859493557) (lf 134702859493557)) (node (lf 6375989263) (lf 9150593966940080570422) (lf 6375989263) (lf 6375989263)) (lf 139104396091565))) (node (node (node (lf 1122437) (lf 66528440377399) (lf 1122437) (lf 1122437)) (node (lf 34636831121423) (lf 3440987) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723839311901) (lf 8855247890182446678046) (lf 68723839311901) (lf 68723839311901)) (node (lf 5839052823) (lf 7896134317226884448332) (lf 5839052823) (lf 5839052823))) (node (node (lf 95117487743115) (lf 70926889558077) (lf 95117487743115) (lf 95117487743115)) (node (lf 11745419399) (lf 927828389891694622) (lf 11745419399) (lf 11745419399)) (node (lf 105015911243935) (lf 7896134299634698403884) (lf 105015911243935) (lf 105015911243935)) (lf 14967038159)) (node (node (lf 88520417992841) (lf 70926889525313) (lf 88520417992841) (lf 88520417992841)) (node (lf 4362477585) (lf 7527082309176361648144) (lf 4362477585) (lf 4362477585)) (node (lf 127007083520135) (lf 7379535397975390371892) (lf 127007083520135) (lf 127007083520135)) (lf 843815)) (node (node (lf 12282159239) (lf 3178773) (lf 12282159239) (lf 12282159239)) (node (lf 101717107957911) (lf 7600842270470639566876) (lf 101717107957911) (lf 101717107957911)) (node (lf 53331750412365) (lf 9298059835337991585850) (lf 53331750412365) (lf 53331750412365)) (lf 8523669551))) (node (node (node (lf 13355835527) (lf 140204444672183) (lf 13355835527) (lf 13355835527)) (node (lf 105014031999119) (lf 3309933) (lf 105014031999119) (lf 105014031999119)) (node (lf 139100906021037) (lf 9298059819944828796958) (lf 139100906021037) (lf 139100906021037)) (node (lf 8120967255) (lf 8855401038958056620110) (lf 8120967255) (lf 8120967255))) (node (node (lf 43431850270727) (lf 141304224653501) (lf 43431850270727) (lf 43431850270727)) (node (lf 1450121) (lf 1080973869248479299) (lf 1450121) (lf 1450121)) (node (lf 70922862583841) (lf 7600869301964008489006) (lf 70922862583841) (lf 70922862583841)) (lf 141302345490593)) (node (node (lf 7674638256168252850312) (lf 141304358969585) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 92484965266054652776169490) (lf 9371810759746200797200) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 15638077641) (lf 8855364995867386429492) (lf 15638077641) (lf 15638077641)) (lf 16712016073)) (node (node (lf 87970997764232) (lf 3211553) (lf 87970997764232) (lf 87970997764232)) (node (lf 9076653869361651925158) (lf 9297978754052024352796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53331750363153) (lf 9298059838636526469184) (lf 53331750363153) (lf 53331750363153)) (lf 111225898279994892218925104))) (node (node (node (lf 5033287691) (lf 9372058511608756486326) (lf 5033287691) (lf 5033287691)) (node (lf 53330676293661) (lf 3342709) (lf 53330676293661) (lf 53330676293661)) (node (lf 9298023808193998979228) (lf 9372026940224896368670) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1827027) (lf 9372026971011221946454) (lf 1827027) (lf 1827027))) (node (node (lf 87420906365063) (lf 8523833407) (lf 87420906365063) (lf 87420906365063)) (node (lf 128654538801290) (lf 1144046255204073539) (lf 128654538801290) (lf 128654538801290)) (node (lf 141300197728417) (lf 7527172397661583638574) (lf 141300197728417) (lf 141300197728417)) (lf 876647)) (node (node (lf 1220629) (lf 9482770506747171700960) (lf 1220629) (lf 1220629)) (node (lf 33538661834773) (lf 9150512881256066826256) (lf 33538661834773) (lf 33538661834773)) (node (lf 13758980237) (lf 9298023804341949300790) (lf 13758980237) (lf 13758980237)) (lf 62129722466349)) (node (node (lf 1286173) (lf 3277117) (lf 1286173) (lf 1286173)) (node (lf 34638710399027) (lf 8855355975473992138780) (lf 34638710399027) (lf 34638710399027)) (node (lf 132506252353743) (lf 9298167925027583557696) (lf 132506252353743) (lf 132506252353743)) (lf 7852679219)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13724936103172250566708) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103914386137229) (lf 3211601) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738222026797) (lf 7379481342685233922078) (lf 35738222026797) (lf 35738222026797)) (node (lf 1761491) (lf 8855401035659521736776) (lf 1761491) (lf 1761491))) (node (node (lf 42333143965709) (lf 8523849851) (lf 42333143965709) (lf 42333143965709)) (node (lf 12953329809) (lf 3277185) (lf 12953329809) (lf 12953329809)) (node (lf 69823216672799) (lf 9150449846254446313516) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810589) (lf 1540156) (lf 1810589) (lf 1810589))) (node (node (lf 18143082831885) (lf 70927023841377) (lf 18143082831885) (lf 18143082831885)) (node (lf 130304812884109) (lf 7527046280379342618640) (lf 130304812884109) (lf 130304812884109)) (node (lf 47834058006599) (lf 9372026949020989390894) (lf 47834058006599) (lf 47834058006599)) (lf 16443580645)) (node (node (lf 47832447049751) (lf 3244301) (lf 47832447049751) (lf 47832447049751)) (node (lf 6936804533563976614036) (lf 7084261378811794538524) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 114912858267791) (lf 9298239977124063477814) (lf 114912858267791) (lf 114912858267791)) (lf 9298240007368016167116))) (node (node (node (lf 11074183301) (lf 69826975031351) (lf 11074183301) (lf 11074183301)) (node (lf 88521357615255) (lf 3408225) (lf 88521357615255) (lf 88521357615255)) (node (lf 95507501207548606221221916) (lf 8264961087021922041886) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 118211661586583) (lf 8265105227498765598796) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 112710479126669) (lf 114852675792889672658288700) (lf 112710479126669) (lf 112710479126669)) (node (lf 466993) (lf 819750794189783086) (lf 466993) (lf 466993)) (node (lf 140200551833775) (lf 9298122878036193493036) (lf 140200551833775) (lf 140200551833775)) (lf 14966972575)) (node (node (lf 114910844559503) (lf 70926620958785) (lf 114910844559503) (lf 114910844559503)) (node (lf 11879702673) (lf 9150395787665754980368) (lf 11879702673) (lf 11879702673)) (node (lf 1035945575865450695) (lf 8855274923874838855732) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 16577781959)) (node (node (lf 118208171532435) (lf 3293461) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669463) (lf 9371729701549977747484) (lf 135802102669463) (lf 135802102669463)) (node (lf 62127843434569) (lf 9371873833230728282170) (lf 62127843434569) (lf 62127843434569)) (lf 13503584177088205996078))) (node (node (node (lf 7305658333200028598407) (lf 140204310421719) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7010483411371519295630) (lf 3244399) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472885) (lf 9371864810638310735902) (lf 139101174472885) (lf 139101174472885)) (node (lf 189122443133000) (lf 8855446074954330406990) (lf 189122443133000) (lf 189122443133000))) (node (node (lf 43432789794827) (lf 139104664395965) (lf 43432789794827) (lf 43432789794827)) (node (lf 1908873) (lf 963883575726948387) (lf 1908873) (lf 1908873)) (node (lf 106115691421881) (lf 7896026214343152943150) (lf 106115691421881) (lf 106115691421881)) (lf 141302345375905)) (node (node (lf 3422724115) (lf 141304358904001) (lf 3422724115) (lf 3422724115)) (node (lf 92487031319406406267060242) (lf 8265042144118633463824) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 13893214411) (lf 9298122882434240004148) (lf 13893214411) (lf 13893214411)) (lf 16846266603)) (node (node (lf 101165808386184) (lf 3260711) (lf 101165808386184) (lf 101165808386184)) (node (lf 9076653868811560468630) (lf 7379562406379015110684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 101553310987325458780586000) (lf 9371864829330008408128) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 141303419347121))) (node (node (node (lf 13624254603) (lf 8658034807) (lf 13624254603) (lf 13624254603)) (node (lf 87046201075363972919820304) (lf 3252619) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356244511) (lf 9297942734051098345516) (lf 35738356244511) (lf 35738356244511)) (node (lf 1728715) (lf 9150666047623862812768) (lf 1728715) (lf 1728715))) (node (node (lf 113810124972175) (lf 141304358985975) (lf 113810124972175) (lf 113810124972175)) (node (lf 59927477723149) (lf 7379400270195359711248) (lf 59927477723149) (lf 59927477723149)) (node (lf 9445602264933595545776) (lf 8855337970971087274030) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 942187)) (node (node (lf 1243022085866012676) (lf 9482770504547611443392) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 33538930286613) (lf 8855401004873196158992) (lf 33538930286613) (lf 33538930286613)) (node (lf 130306960662733) (lf 9371846809433940754486) (lf 130306960662733) (lf 130306960662733)) (lf 110016824881924623630630988)) (node (node (lf 33537050976269) (lf 3211583) (lf 33537050976269) (lf 33537050976269)) (node (lf 105016045559963) (lf 9298086840443081441308) (lf 105016045559963) (lf 105016045559963)) (node (lf 132505178579145) (lf 9298276011418640646208) (lf 132505178579145) (lf 132505178579145)) (lf 16443662547))))) (node (node (node (node (node (lf 286725) (lf 16846315699) (lf 286725) (lf 286725)) (node (lf 88521223397517) (lf 3350935) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685107355) (lf 9371909845535072895004) (lf 12685107355) (lf 12685107355)) (node (lf 132506252353737) (lf 8265060189303468556360) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 1663115) (lf 141303956300009) (lf 1663115) (lf 1663115)) (node (lf 123705863954589) (lf 3187075) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738356146207) (lf 7896026213243641315372) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056347) (lf 9372081019704308629600) (lf 2056347) (lf 2056347))) (node (node (lf 96217938911367) (lf 140204578889919) (lf 96217938911367) (lf 96217938911367)) (node (lf 11611185293) (lf 9297861653864642740240) (lf 11611185293) (lf 11611185293)) (node (lf 614467) (lf 7896134300734210031662) (lf 614467) (lf 614467)) (lf 106994141370981130044981282)) (node (node (lf 10537312403) (lf 3219847) (lf 10537312403) (lf 10537312403)) (node (lf 134702591025331) (lf 9150593946049359642640) (lf 134702591025331) (lf 134702591025331)) (node (lf 130306960629901) (lf 9371873831031705026614) (lf 130306960629901) (lf 130306960629901)) (lf 110016824881924623227781164))) (node (node (node (lf 1204359) (lf 16980582645) (lf 1204359) (lf 1204359)) (node (lf 8117414157133615939732) (lf 3195219) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570860077) (lf 8855220868584682405918) (lf 68723570860077) (lf 68723570860077)) (node (lf 1728661) (lf 9150593976835685220424) (lf 1728661) (lf 1728661))) (node (node (lf 42334217805837) (lf 17114816747) (lf 42334217805837) (lf 42334217805837)) (node (lf 319523) (lf 927820693310562320) (lf 319523) (lf 319523)) (node (lf 96114251527134608588390430) (lf 7896107278036934131756) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6510338127) (lf 1998964) (lf 6510338127) (lf 6510338127))) (node (node (lf 44532435656717) (lf 70927023743073) (lf 44532435656717) (lf 44532435656717)) (node (lf 11879702671) (lf 7379481334988652527632) (lf 11879702671) (lf 11879702671)) (node (lf 98531217821732469624815622) (lf 7527091336166825705524) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2007269)) (node (node (lf 10256777044239291965446) (lf 3211535) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9002857885867424645268) (lf 7084324429206577840156) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191291231262545068174) (lf 8265006138411358617658) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9298240007367613317292))) (node (node (node (lf 4764852231) (lf 113039213253971785714155574) (lf 4764852231) (lf 4764852231)) (node (lf 122606352326807) (lf 3260771) (lf 122606352326807) (lf 122606352326807)) (node (lf 95509714830349899516968988) (lf 9298023791147809767454) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 135804116066455) (lf 9371954907919625748556) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 7526974222789667537028) (lf 139105067245805) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1515687) (lf 1008906378532118582) (lf 1515687) (lf 1515687)) (node (lf 9371810785588751548574) (lf 9371954890327439704108) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 6510321745)) (node (node (lf 114910844559501) (lf 116061638510497148122693696) (lf 114910844559501) (lf 114910844559501)) (node (lf 12953460881) (lf 9371765723749927010320) (lf 12953460881) (lf 12953460881)) (node (lf 1646665) (lf 7600959377255090946100) (lf 1646665) (lf 1646665)) (lf 16712016103)) (node (node (lf 10134659209) (lf 3277079) (lf 10134659209) (lf 10134659209)) (node (lf 135801968418983) (lf 8264952078723155656732) (lf 135801968418983) (lf 135801968418983)) (node (lf 53331750395977) (lf 9372026955618059157562) (lf 53331750395977) (lf 53331750395977)) (lf 1974385))) (node (node (node (lf 13490004101) (lf 140204310192311) (lf 13490004101) (lf 13490004101)) (node (lf 8191210140077751713934) (lf 3457393) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100905971869) (lf 8265105202209998159902) (lf 139100905971869) (lf 139100905971869)) (node (lf 1007643) (lf 9372062995410194464846) (lf 1007643) (lf 1007643))) (node (node (lf 81605370723237347941498886) (lf 9445872513899808129212) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 15772115117) (lf 1135020364117164099) (lf 15772115117) (lf 15772115117)) (node (lf 106115691323553) (lf 7527136368864564609070) (lf 106115691323553) (lf 106115691323553)) (lf 1153045214564843680)) (node (node (lf 14161191059) (lf 141304224686305) (lf 14161191059) (lf 14161191059)) (node (lf 837769598330101906) (lf 8265060158517142978576) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1053955576194228362) (lf 9298239976024551850036) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1941613)) (node (node (lf 12550643867) (lf 3227955) (lf 12550643867) (lf 12550643867)) (node (lf 12953526453) (lf 9298023790048298139676) (lf 12953526453) (lf 12953526453)) (node (lf 114912858317001) (lf 9298086860234290741312) (lf 114912858317001) (lf 114912858317001)) (lf 1153054011597586608)))) (node (node (node (node (lf 286727) (lf 66528306159669) (lf 286727) (lf 286727)) (node (lf 103914386186381) (lf 3211591) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001528610995) (lf 9298239962830412316700) (lf 138001528610995) (lf 138001528610995)) (node (lf 8855446076609906966728) (lf 7896134315027861192776) (lf 8855446076609906966728) (lf 8855446076609906966728))) (node (node (lf 24740957888523) (lf 1153058410315284712) (lf 24740957888523) (lf 24740957888523)) (node (lf 106113677910161) (lf 3539325) (lf 106113677910161) (lf 106113677910161)) (node (lf 34638576148511) (lf 7896044227642150830124) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389369885) (lf 9372081032898448162936) (lf 8389369885) (lf 8389369885))) (node (node (lf 7600770206283894702214) (lf 9445881521099733975230) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 15906218125) (lf 7526983229984559317008) (lf 15906218125) (lf 15906218125)) (node (lf 13758963845) (lf 9371873826633658515502) (lf 13758963845) (lf 13758963845)) (lf 1925351)) (node (node (lf 1286293) (lf 3285391) (lf 1286293) (lf 1286293)) (node (lf 134702322573477) (lf 9298239956233342550032) (lf 134702322573477) (lf 134702322573477)) (node (lf 44535523106831) (lf 9298122883533751631926) (lf 44535523106831) (lf 44535523106831)) (lf 130307900154029))) (node (node (node (lf 1409392645) (lf 16980549813) (lf 1409392645) (lf 1409392645)) (node (lf 1302559) (lf 3277145) (lf 1302559) (lf 1302559)) (node (lf 68723839311925) (lf 7084360459103108497438) (lf 68723839311925) (lf 68723839311925)) (node (lf 134155184259220) (lf 9298239987019668127816) (lf 134155184259220) (lf 134155184259220))) (node (node (lf 81000834017453136398098442) (lf 2072701) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1026919682631049348) (lf 927827290380066844) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 105015911309487) (lf 8855355984270085161004) (lf 105015911309487) (lf 105015911309487)) (lf 15101321423)) (node (node (lf 88520417992845) (lf 70926889590881) (lf 88520417992845) (lf 88520417992845)) (node (lf 12819226767) (lf 9150368766067990708240) (lf 12819226767) (lf 12819226767)) (node (lf 113812943986823) (lf 9150404814656219037748) (lf 113812943986823) (lf 113812943986823)) (lf 860263)) (node (node (lf 14429642899) (lf 3326223) (lf 14429642899) (lf 14429642899)) (node (lf 65424633258007) (lf 9371720694350722990108) (lf 65424633258007) (lf 65424633258007)) (node (lf 999912930287337614) (lf 7600959380553625829434) (lf 999912930287337614) (lf 999912930287337614)) (lf 7583948847))) (node (node (node (lf 13355786375) (lf 136905775538359) (lf 13355786375) (lf 13355786375)) (node (lf 87421577519247) (lf 3195245) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399665309) (lf 7896107270340352737310) (lf 103916399665309) (lf 103916399665309)) (node (lf 1108003719927611542) (lf 9372062994310682837068) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 7527046286980976582788) (lf 141304224719069) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1351817) (lf 1080969471201927232) (lf 1351817) (lf 1351817)) (node (lf 1581121) (lf 9298276000423524368428) (lf 1581121) (lf 1581121)) (lf 70925010214945)) (node (node (lf 7674566190327676371080) (lf 141304359002353) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 32439284441139) (lf 8265006115321614434320) (lf 32439284441139) (lf 32439284441139)) (node (lf 15638012103) (lf 8855355988668131672116) (lf 15638012103) (lf 15638012103)) (lf 15638241481)) (node (node (lf 10805747849) (lf 3359007) (lf 10805747849) (lf 10805747849)) (node (lf 135802505322647) (lf 8264961085922410414108) (lf 135802505322647) (lf 135802505322647)) (node (lf 53331750395921) (lf 7896107289032050409536) (lf 53331750395921) (lf 53331750395921)) (lf 7584194609))) (node (node (node (lf 1138699) (lf 9372063017957968232630) (lf 1138699) (lf 1138699)) (node (lf 35736342749201) (lf 3228021) (lf 35736342749201) (lf 35736342749201)) (node (lf 9298023808194401697948) (lf 9150593953745941037086) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1810635) (lf 9371954913417183887446) (lf 1810635) (lf 1810635))) (node (node (lf 87420906365067) (lf 8658083959) (lf 87420906365067) (lf 87420906365067)) (node (lf 15772016779) (lf 1117010363385823299) (lf 15772016779) (lf 15772016779)) (node (lf 141300197728441) (lf 8855301942174068244526) (lf 141300197728441) (lf 141300197728441)) (lf 942181)) (node (node (lf 12013756563) (lf 141303956250817) (lf 12013756563) (lf 12013756563)) (node (lf 1089973376620322962) (lf 7896134284241535614992) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14027432139) (lf 9150422830154240180278) (lf 14027432139) (lf 14027432139)) (lf 62129722662957)) (node (node (lf 12550627475) (lf 3178813) (lf 12550627475) (lf 12550627475)) (node (lf 16711688377) (lf 9298059818845317169180) (lf 16711688377) (lf 16711688377)) (node (lf 123709085573321) (lf 9298122889031309770816) (lf 123709085573321) (lf 123709085573321)) (lf 9445818463007429755056)))) (node (node (node (node (lf 548875) (lf 13724936103172250681396) (lf 548875) (lf 548875)) (node (lf 103914654638221) (lf 3342663) (lf 103914654638221) (lf 103914654638221)) (node (lf 16845856947) (lf 9371720695450234617886) (lf 16845856947) (lf 16845856947)) (node (lf 8855446076609906933904) (lf 9298086864632337252424) (lf 8855446076609906933904) (lf 8855446076609906933904))) (node (node (lf 24740152582149) (lf 1153058410315186360) (lf 24740152582149) (lf 24740152582149)) (node (lf 15100813469) (lf 3178881) (lf 15100813469) (lf 15100813469)) (node (lf 69823216705567) (lf 7896071249239915102252) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101304989) (lf 1228822) (lf 15101304989) (lf 15101304989))) (node (node (lf 7600842271574514024582) (lf 2105473) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103915460010125) (lf 9150296708473952649232) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679493) (lf 8855446057362144362542) (lf 1679493) (lf 1679493)) (lf 1876069)) (node (node (lf 1237015) (lf 3350935) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 9372080975723843518480) (lf 103915996881045) (lf 103915996881045)) (node (lf 114912858300615) (lf 9298167919530025418806) (lf 114912858300615) (lf 114912858300615)) (lf 132507057627309))) (node (node (node (lf 10000375941) (lf 69827109511255) (lf 10000375941) (lf 10000375941)) (node (lf 34636696838159) (lf 3473755) (lf 34636696838159) (lf 34636696838159)) (node (lf 33538661785629) (lf 9297969747952281223198) (lf 33538661785629) (lf 33538661785629)) (node (lf 7986667543) (lf 8265069198701746569292) (lf 7986667543) (lf 7986667543))) (node (node (lf 112709673787531) (lf 70926889492541) (lf 112709673787531) (lf 112709673787531)) (node (lf 15503581351) (lf 864785690750451747) (lf 15503581351) (lf 15503581351)) (node (lf 140200551866543) (lf 8855364991469339918380) (lf 140200551866543) (lf 140200551866543)) (lf 17114587351)) (node (node (lf 114908697059465) (lf 70926889394241) (lf 114908697059465) (lf 114908697059465)) (node (lf 7583703057) (lf 7600869285471334072336) (lf 7583703057) (lf 7583703057)) (node (lf 127008023109831) (lf 7527109350565335220276) (lf 127008023109831) (lf 127008023109831)) (lf 7986798663)) (node (node (lf 14429642887) (lf 3195157) (lf 14429642887) (lf 14429642887)) (node (lf 135802102669491) (lf 7895990175650529263644) (lf 135802102669491) (lf 135802102669491)) (node (lf 62127843434573) (lf 8855355991966666555450) (lf 62127843434573) (lf 62127843434573)) (lf 6912860207))) (node (node (node (lf 11208417415) (lf 136905775440087) (lf 11208417415) (lf 11208417415)) (node (lf 122606218043535) (lf 3342701) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100906021021) (lf 8265060166213724373022) (lf 139100906021021) (lf 139100906021021)) (node (lf 8120885321) (lf 9150548944137946316878) (lf 8120885321) (lf 8120885321))) (node (node (lf 25840603766799) (lf 141304224522429) (lf 25840603766799) (lf 25840603766799)) (node (lf 1908913) (lf 1080976068271767587) (lf 1908913) (lf 1908913)) (node (lf 70922862567457) (lf 9371756733043346669614) (lf 70922862567457) (lf 70922862567457)) (lf 141302345474257)) (node (node (lf 7674638256168252833928) (lf 141304358969569) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 92487031319406406334308386) (lf 7527172381168909221904) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 14027399305) (lf 9150512901047276126260) (lf 14027399305) (lf 14027399305)) (lf 9150666052579048063176)) (node (node (lf 101165808402580) (lf 3244321) (lf 101165808402580) (lf 101165808402580)) (node (lf 9076653869361651925142) (lf 9371765730346996776988) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 62127843385361) (lf 8265060184905422045248) (lf 62127843385361) (lf 62127843385361)) (lf 141303419347177))) (node (node (node (lf 9597722763) (lf 2039929) (lf 9597722763) (lf 9597722763)) (node (lf 10625612834976808796176) (lf 3162487) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1564735) (lf 9372062969021915398174) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 9298276023513268551766) (lf 1827019) (lf 1827019))) (node (node (lf 96216999387271) (lf 8523800639) (lf 96216999387271) (lf 96216999387271)) (node (lf 128655344107658) (lf 1135043453861691459) (lf 128655344107658) (lf 128655344107658)) (node (lf 141300197695649) (lf 7600959373956556062766) (lf 141300197695649) (lf 141300197695649)) (lf 942183)) (node (node (lf 10182836931262867980292) (lf 9482770506747171700928) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 64325524299827) (lf 9298086833846011674640) (lf 64325524299827) (lf 64325524299827)) (node (lf 14832771277) (lf 9371810780636921724982) (lf 14832771277) (lf 14832771277)) (lf 68726792429645)) (node (node (lf 18143888187405) (lf 3309885) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576115739) (lf 9371864809538799108124) (lf 34638576115739) (lf 34638576115739)) (node (lf 123709085573265) (lf 9371954901322555981888) (lf 123709085573265) (lf 123709085573265)) (lf 7986896947)))) (node (node (node (node (lf 1106053) (lf 16712114419) (lf 1106053) (lf 1106053)) (node (lf 121506572181645) (lf 3244369) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738222026781) (lf 7527055295275178770462) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990867) (lf 9150548940839411433544) (lf 1990867) (lf 1990867))) (node (node (lf 42334217707533) (lf 17114833147) (lf 42334217707533) (lf 42334217707533)) (node (lf 15100813457) (lf 3342721) (lf 15100813457) (lf 15100813457)) (node (lf 69823216607263) (lf 9298023798844391161900) (lf 69823216607263) (lf 69823216607263)) (node (lf 16980353229) (lf 1556542) (lf 16980353229) (lf 16980353229))) (node (node (lf 44531361898509) (lf 70927023841345) (lf 44531361898509) (lf 44531361898509)) (node (lf 8707709976289488437388) (lf 7600833256674315042832) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 43435608825863) (lf 9372062977818008420398) (lf 43435608825863) (lf 43435608825863)) (lf 1908965)) (node (node (lf 10256632915856606773254) (lf 3260685) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9002857885867424759972) (lf 7600770212876601507868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609573945487) (lf 9372026953419035902006) (lf 122609573945487) (lf 122609573945487)) (lf 9298240007368016167084))) (node (node (node (lf 1220741) (lf 113039213253971786519593046) (lf 1220741) (lf 1220741)) (node (lf 88521357615247) (lf 3473761) (lf 88521357615247) (lf 88521357615247)) (node (lf 95509714830349899919687724) (lf 8855256897381701435422) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 135804116164759) (lf 8855401037858544992332) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 112711552868493) (lf 114852675792889672121417788) (lf 112711552868493) (lf 112711552868493)) (node (lf 860169) (lf 1144009971319816227) (lf 860169) (lf 860169)) (node (lf 140200551833759) (lf 9371909854331165917228) (lf 140200551833759) (lf 140200551833759)) (lf 17114587295)) (node (node (lf 88520417976457) (lf 70926084087873) (lf 88520417976457) (lf 88520417976457)) (node (lf 16174686383) (lf 7600878292670588829712) (lf 16174686383) (lf 16174686383)) (node (lf 963883583378350214) (lf 9297996781644673400884) (lf 963883583378350214) (lf 963883583378350214)) (lf 16577781927)) (node (node (lf 118209782145171) (lf 3326229) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642841255) (lf 6715425576528734748700) (lf 105015642841255) (lf 105015642841255)) (node (lf 44535523123217) (lf 8855446063959214129210) (lf 44535523123217) (lf 44535523123217)) (lf 13503521123394619293742))) (node (node (node (lf 9731907719) (lf 140204310421687) (lf 9731907719) (lf 9731907719)) (node (lf 8191075032088930599054) (lf 3260783) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557073053) (lf 7896134291938117009438) (lf 106115557073053) (lf 106115557073053)) (node (lf 189124053827670) (lf 9150593980134220103758) (lf 189124053827670) (lf 189124053827670))) (node (node (lf 43432789794823) (lf 139104127525053) (lf 43432789794823) (lf 43432789794823)) (node (lf 8560118009300832780424) (lf 963883575726948419) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 106115691421857) (lf 8264961095818015064110) (lf 106115691421857) (lf 106115691421857)) (lf 1153045214564942032)) (node (node (lf 3422740499) (lf 141304358772929) (lf 3422740499) (lf 3422740499)) (node (lf 102816619602099) (lf 8855337954478412857360) (lf 102816619602099) (lf 102816619602099)) (node (lf 15772262603) (lf 8855446060660679245876) (lf 15772262603) (lf 15772262603)) (lf 15906726091)) (node (node (lf 2080612379) (lf 3424553) (lf 2080612379) (lf 2080612379)) (node (lf 12416639157) (lf 7600923335263932383260) (lf 12416639157) (lf 12416639157)) (node (lf 101553901283135817486237712) (lf 7896134310629814681664) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 132507057660081))) (node (node (node (lf 10403045515) (lf 8658034805) (lf 10403045515) (lf 10403045515)) (node (lf 10625756967207516225552) (lf 3277175) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 69823350956091) (lf 9371729710346070769708) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056403) (lf 9298240000213807661152) (lf 2056403) (lf 2056403))) (node (node (lf 113811198713999) (lf 141304358985919) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685025453) (lf 7600761199080276983824) (lf 12685025453) (lf 12685025453)) (node (lf 9445602264933595545760) (lf 9298059828740921819182) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 876611)) (node (node (lf 10182836931262867980292) (lf 9482761497348356702400) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 33538661720085) (lf 9150548910053085855760) (lf 33538661720085) (lf 33538661720085)) (node (lf 130306155323533) (lf 7896125297933001785398) (lf 130306155323533) (lf 130306155323533)) (lf 110016824881924623630630956)) (node (node (lf 51131384569877) (lf 3244351) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001528627387) (lf 9371873816738053865500) (lf 138001528627387) (lf 138001528627387)) (node (lf 114912724066449) (lf 9372062987713613070400) (lf 114912724066449) (lf 114912724066449)) (lf 16443662515))))))
set_option maxRecDepth 524288 in
private def p529055 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15d403e85668bf317e40aa50098ea617c42ac50079352401653e8a10a0071d6c3e587c0935b26b451c8a62a003131c7ffc22f03413ff636485e29ff7162c2c885931d463c047504ff9861e0c2c7528e9d0e3222ec1bb88149fef201474d4ff58e323fce3c0877d05f622bc23a4f9582ca3e527f8cea30f9a3ec27d5cfab1d213fbe1e188749fdb1fc43fa8fc69f5f162c2c885931f923a8c75087091f5d3fae0cf8fe993523f9e53e89c49fcb1b2c3324fe3950606947f0c99713953f1e7e38ea69fbf21d47544f6f800e00147b74fdd9382260c51486609fb729ac40d4fd98776138c2654fd78e3e1cac16f4fd5950e29aa7e9ca7b1fa329f452e4fcf9d3a3a9475187cd09d63aac47387eb116e0a745c74f1980f60c2c78c4fcd8c4e1a227e5c9eb1f3606927b7c7f51edd063e0c78e949f9316442c98ea31d4215ec2a685189f8f1c9c38a4fc586e20d627e1c7f310353f0645788b308de13847554fbf8e323afa7dece9b1f7705941c483f906d93ee62b4877c9f6f17e47514fb58efe1c647b44efd82ca201477e4fb38c7619043444fb18ad215ec2ef8ea29f5f153429e4fad916e250a7d5c07b05f13ea63f987191f4f261c52187069f4b05142bd80c69f47001c00287f706b93e864e18f9f951227927cec16507120fe41b34f9b932627227ccc1931d293e5e3b08f1a9f2b20141b74f93804a1d8420582f69f23264c4d64f8f80e23e361878e909f170ddc1ba8eef9dde3a9a7c4c6ed0dd623b448187bb0fa23aaa7c3c15f06ea05f23c6c78d0e293e1637686eb1f0723dc19187c49da3056c7684f818dda1bac24c849d0f893dfe4028f7d8ec21c527bdc3f506ad3de60ad863503493dde37786eb0c6621227bac02707520ec47b9c36b100a3aa27b8c3b103513dbe1bb835a9edb0d0c0a84f6b9512269a7b4c62d1d4d3d9e43d88449ecb15242c785249e6700947994f639d42016474b4f61875606927a9cf531d2d3d7e364887d0cb53d761ff88cb08e106060c0800502f53d6e0ad817a9eb30fcc17c4f5789d63a627aac9830b5b26d40bc45a98b5219dc2d64f5380a23a4a7a8c17f1e9f004c0584f4d86f605f24cac99713293d2e54389989e9314942ed8f479e8228327a2c025068a3cca7a1c34b02a13d065438a1a92773d046f28e5f127637826f2c939127e37927a0ce611cba24f46f14f3f86ce3a6a79ec34b068e342c49f8ce89e77212479cca7f1e6f29845094f3589963a7a02bc0571d2d3cce3b082f49e630cf402f80f702a13cbe1d5835c9e5b2a245074f2b9d36100474e4f29823e039a793c025003e16140644f258b0a3a42791c387071e0b7a790c02f0039025626988b5087d022e045809500393c7e2a3858b0c62147475080550a7d268e4cb89a29e3b1c843ed88cd0f3d3c6e040832f08160be277bc0550b3a3bdc754873d1e013c661fd82f09e2f07dc0bc4f1582ca00ac1b5803d070a0b7a789c16500553c463ed8ea49e1f201438a4f0d91e6134c2534f0b8ff21c8438a4f07865e3a7a77dc7151df31d847524ef78b3a015477b854d0a7d3bde77b86b91e0d3bde3988f0b1d2e01542ce86371df63a7c47b80811dee068c4e48993150221243f8810f022e04ec09b832d1df20752783c7311e163a5c31b8efb1d3e23dc0408ef7034627244c98a8110921bf442189c51316297474f88f70e6220cc326868104c204ec1458eb91e0e0c843e387bc9e1720cc2ce805501023a5c1d483af07623a6c74f840b065e045c17c825b0e1e1c4c2a2836f02e21932784c00b002606a2783c83310ee21f475586dd12fa25fc44f89149e0b07ec0af802f1dff0dd40bb4efb865e020475c80550b3a045c117813b1d2e3bfc0d189c3130e2794780870f0e221cb43a082f908160fec77d8e9b1d3a3a5415487f702ba3c0e1ba83589e0315342a04eff9d2e0ea41d78e9b08160be4389836f06d205941f481d69df73a5c77d83a9075e0ec474d8e9f02ca3bf6205836e9df7167402a8e9701023be474f832f022e0be411783f30816068c74d89c305521fdc0af898713ca0d7277cce971066020423b88f71dee068c4e48993150221243f987f71d4e3a6c1c8816506d60f8c1ed4ef78b3a01541178233021e04ec74c41a7895227fc4c589c50347068c00681a6807f00ec01f8e9103ee3a52421c8430dee211a77ac8af1026205c38c83811de73a9446a8e9c9de3047c2b580b31ddf18b474a4eed8e6e163c775c0470a493ba601f8e949dcf151c2a68ea10a0a1cdc02386330a4d3b9602a85409dc71bbc37e87849dc30ea41d78e9b0ffe3b7e1c8816506d53b762c68edb8a0a148276cc3c102d6070a76bc7f302b205ac0b08e9b1d2a0aa41bd83ad06b13b5617d808108020dbc38982f69da71fcc43d863710853b4631a81a09d9f00ec75780c69d9b0bec17e8e9100760332765c32106463b2617a8ec781023a4a762c37707023a6c74a8165006e00aa761c37106ee0e0474d8e95100a059438a886506d53b0628c803f0c5d3afe15487f50e0d3af6203808505ed3aee021873d0a9a15042a1859d0c8e3a4c0228e968a4b14142924eb980aa16740884eb78422031275ac4d1046a1292759c0510276090c0874eb187e60fd474d83c902d60dba059c2fd03fa02be057800301653abe08c8133028a3a4c74c832301d708d4074c0e9001603aa756c1331d21) (q (ReplayFast.packedGroup 6 0x426408c811f024e3a4c74c805504920cbc040810ca13316042b987230e7a15a486890cf21a63a4c8649098a1a7000c0008591212a039c0728e99064208bc26587610822104c38a8689109e1b544bc879312f9434626784eb1d321b2c0fd8280a19f4314749805521823a64124832f0991431600180010b22039c0728321045e13227e6c5691d46203474890bb1d4a16042b9802d11aa3f3474f8193023e049c7498e9900aa432410984f5205a43120c9c8d513a600b48558feb1d260154864902d032543364028402a1971fd485f502d810210248164193933242940c990c4a193015439e86410b4615127f5c0050002423411b8fea9f9b203485d8ea50ad23a8c74885810ae606447e650c78ad23a8c4cc85730b023ecc74d84e111aa18b475387f5217e27944c389c3134e286c313873d21863a4c02a81932182431c74c83ff07fa092434486410daa168c36050c1800a000486050c789c22354862c30d08e1430e00180010b22039c0728321045e0fec2644fcd89c223548618119023e049c7498e990492084c152846f0daa0ffc1fe8fcca18726641fd90a4a1831b2c84b81a50a8e18c42ee858b0a8942fe003800506ba0d641f98371214a11bc09390bd84263a6285dce911d4615a47b48ebf8eb61f3401687191d7e3a7417e8781149a260c4d289e321723a6c8548e9f215f42ec846c0030002423275fc7190012001c75f898314823efc3838e9b0fe242ba75fc71913a629343c0877d05f6025c45790bd1d3e42ac85b8009000e00143fa8ebf148e263c4f4835906ba0dc41f9846ca15713d485582331d3142f638c8009000e001427090a907f611b474d83710fea421e75f908706b142ee749805501023c4a85cc007000a1fd41bb8358a16f42c474d50b59d3642ce1e18f9ca1632014857c165071242b6200836ca14b429423750ab899e13d474c86cb04fd429e3fa8007000a00041ac881913ca195c85350a987863bf2853c98713860692852c46d03ea0bec057508d8b224232830c3f300f61d848304fb3900a1cf41e18f9510ea10342078fb2a0c30c3c17b480d9d4615a42c285750b063a94406873d075242747538719005a002400387cd0eb6429452689831382290452c8fbf0e0e3a6c3f8909110ea3a4c31886410c76164484990611d3d429638c83a90efa22ec74e821d213e428e74d90a182ca20141c4836aa13f1c643be88bb1d3a1e0417d88af0012001c00283ab0fea3efc74f8a4709c2263c7fa847113d20dc41f9835aa13b1fe4440886ca13708dc0d050998822104c344508f9176420e1bb881aa01b09047a0c3fd2019203631685851d4a1cf4016800500023a8c2b48ea71e82151c3e6875b101a260c4e08a5920fa3a6c8488e930b22420c3df81a920c20c8411790511d3d20363ad87cd0e3200b40048007145229343be88bb1d3a08748448e990d96425c4e189c5130e262c521907f13521c1c74d87f1101a42447dd865f1d263a7c318908ea12f00140009095034a3a4c31880550a85420e4028005000218c48415095800a0004202c231033d100e0b2838906da100c2028688a1270f0c7ca840d081e1a227a0cea70b0a3a940168005000215a47a08e9904221f343ad9089149a293c4c189871382296483e8a1d1d36424474985910bbe1efc06b819ea12301dc02a8f12a11f00b400180011f5e423611b908b864603b2844c7190012001c002877d0f0222bc45d82fb1d3a13d423a847106e20e241f98e9b06aa3efc843c9e914c2291a842c9c1034941f652089e320f9420e43a83c31d3e420611b819ea0ff290c4f2907d8012001c0028fbf0fea1d641ac835d06ee0fcc03d82f7201f0c2c74e4f41800a00043658f410c62069480789c0a0f701547494f418e7a00b400487cd0eb641e4749807700aa3c4c2a28e9b0b163efc7a085daa0f3001400082310246067c2f28a1b20ef2a1c4e0412f825e3a4a83ac6930dbd41ce3668662a0e31fcc43d883ea0df1c64535881506e2102c1b3506d8eb23c6a7a5cf4b13813c1e1d88f069ecf1fcc7b3506b800a41a600081a4a06f1ccc0048001206e14a2833c1f5042602bc17e8e9ca0cb1f343ad87ba9d6f046401682fb012e3a4403b8eb6a0c71d8446a830d0f3d3cbe00380051e5d41863dd87bf000a000408ac49f093606a2089c113004a045282fca5520bb28e44d0505b800a000482cc2330341415e1fa8f6ea0ab235427a897aa0a72a1c5264e2992d225cc71450518786102c266504f800a000c00081a11fd203b2826cfe901c9412e36487d30bb54126399875b0f9a1efa823d0431d4941164c98a30a0871d7438a504183b60eec1f8886ca07f272451c8a80a07b229c38a4f419e82290281dc97b1d5540e64be8eaaa06f1eec7e8cfd114213e267c48e9ea06b01dc0978211018d40ce7968a429fe31ccc2bd85851d463a942c68ff11e8e1492818ca87141940be5308a20a05b00ac815c16702c61a22814cf37138d409e7e487091ff5409650d9023950e2692810c07b0055407e43d87f30cc228a45158983130e29dc536883f0dd6206280ec22f0642038a80dc661141a2a1c51450198e463a92780c6330d9621ec331405980b23c0280bca150e0e264c5245015930629ac40950138d961972808ce9d07123a6a7f8c57b1fe1191e3238ea0a01f260c514865ca01b01e410581f2a017) (ReplayFast.packedGroup 6 0x3a6c0b28f9d20de3a723a6ceab1d4a3a9c459887f07523a8c3e986c90ad21cf43a68e9d12963a6c4028fef1f2a21b4320840f21f641d44718e7e929722cc38c87f506ee20545358a6d14de260c4c3898b13c62a645288f6f1296107486d474da1f242cc3a68e9aa1f33aac7528ea7116621fc75187d30d9243d485b8e8321f639fa3a6c73d1d563a9475388b310fe3a8c364858321f2190483a874d100221344708e828e9b3aac7528ea711660ea475187d30d9221b487d8e7f11c2228c4508dbf0e2a0d3c3a68d5f21fb0e4c44c50fb8ea21fbc1698898a1f31cf47558ea51d4e22cc1d48ea30fa61b2443a88731002238477086df21ef1abc872c50b0a793b8673f875107e222623f5c80d1d561fac74f8ee11d5218dc43e88f121da211a84fc1651d353b863168ee09ed343445264ee18e7a20347558ea31d4a1f4c3648ea7116643947b48e9d0b06427c4758e9b1dc2201436f86af0dd2190429e886b03a243ce2a78898a1cb3aac7528ea711663a8c3e986c921ea3b8485bc6930dbe19dc2c44ee19d563a9c43f8e831cfe365c1f28ee09ed321fc75290b711661c6483e87f520291fae40687eb0ad23aac7518ea50fa63aa431b8f691ece1c644598a7713064392829c75b0ef91fae40690530fd618b47558ea31d4a1f4c3648ea710fe22cc87a90f30c8241d46cb885b1d0543d634f85890d062382879ceab1d4e21fc6c78e771ce60eec770c75111311fae752880d1d561fac74e90f31d4e1fe477083c31dbd43ce84f8e9b0aea160c7d947eba1663b823f2c7eb05ae1f92878c74b0e29414e31686310e7a3fbc74d880d1d563a8c75287d3001215a4753871911661d6c7df877d20a62902868c98313c53fbe4028fee9dc3203474d8ee11d563a9474d8e9d1ed2427e45b871921720ddc43f87f5200327b440a899714e93b864068eab1d463a943e986c90ad208747b4871907f641f443f88b30fea260c5268a6b152e1e1c40a894b05f60dc4267846a901b20347548ee11d3e0ec484f4ee1901a3b847548637000a0004751909f07520ebc74d8f9d1d3a16147488f9708163a4c08f84cb134a26a44c1898b13a627148689000a1df090474c509f8c6e427c876c00500023f8a875ca7d13cd43a608c85e4a13f3d9c7b44fbb843a3a42770cea91d4a3b8474f83b11f763a7484f8f68a1c70c8c84682370952437e4d590ad94c2280284fc6370fe621ec7b387191176405453b4fbb9d523a7c1d886371f763a6c0b2838920d627244c98a811ece3a9c3ff90ac9f9b42447494fbb9d523a7c7b483b11f993b867528009000e3eec74e90df1d36059487183a91dc23a9c3f9887b0e3241be83789831482427a837c8bb20dd438e7528ea30ad2438a873d0531381294e4c78a52a1c718dc8718ea71ece1c6445d8a7713061f34872c75b149a1df2871c16507221ffc870c40b06d9437e7528fbb1d3a18dc1d78f691ece42e483dcf9f14f13eee31b8009000e41ec74d8f9d1f760ea43f887ff1d4e3d9c38c90c594f2261c521909f8eb61c1a83dcf69075e3f3631b80091ece29e44c38a43213d3dfe0d2903f1ecd3b8e1fd846e901b1cf44068fcd07524274753907b1d3a3b8c39184271d3e0eac7bf44279d2216042b987230e7a4274753802d000e00147518fb31d361fd41bb8427130626944f1835b07e64304265c0030002047c2c890c501ca13ac1188e98884f3a4439e909d1d4e15cc2c08fb31d363a8c31380030002274c21383f30822104c7b7868913ca43244c38e93134e047c2c880e701ca4344190822f0995109e2b985811f663a6c39186270e7a00b4860873d1d221c8c3b087151002274c4cc8ea3213a3a9c1bb87f50b0215cc00380050ad2034408f859121a2131426390c5064a269c4c389e506b6109c3cd82f7004a021434486410d7a1512213ce9121be02bc20e842716a62f9c1428152a1bf07ec214841f1d32379c12685aa9dc73a741d48e910e7a00b475185691d4a0bf445d90df1d3e0eac74d8165100a0dac436837110ee3b8c857c983134a42ba771c719149a29ac7718814a1bf15a475287191d220bf445d90db14a2262c5379083215342a474d50dd90ee204a841c8bb0e321fd484150db8eb61e1283dcfcd0752203474886270e7a3a8c8508e9b07563a7c270907b0ae6160446a90bb130626941fd90d4a17723542708ea313a642ea86cc3fd0d12432474990d7823e430a86ac4c721a6094c749811f2189094e86482530d11434e400875d115942ee3b083fb061a0bdc2638471010208bc0fa82131d263a6408f90baa197432474950bb8d9609e283dc3a921423a6c1d58e9f213a3a9c0048ea520f629344c18a41213f1d6c7df507b875242747538ea50e323a8c2b490a91d361f343ad8781213e0bec350858907f6157c2b082f69f9b2034748873d1d4615a485d8ea50e4615cc2c0862d1d4e3f344c189a51382278c83d8e9d21723dfe7bf8e9aa0f718b475387230e7a00b446a907b1d3e4234860d0d31d2541ee39e8007000a13847d98e9b0fea432c1ae835913360fcc1b8898708de28741098e99024e425483d90c09f9b3a8c4068e9121763a942c0857313a6286c7e68e9d21323a7c7f5d0d51fd63a4a86ac7230e7a00b4869c0552192433e3b080810e2a00ac400902aa13318b475385810ae6189c7d98e9b217227944c389a71386))) (q (q (ReplayFast.packedGroup 6 0x636336818d1ad63a8c75586c9032e3a9c43f8cc31e0e1e34754888f0c6e39ac35b864d0cfe243a3c6ce9f10fe1b24476873d1d7e3a7445a84d3128a2a5c4c189e320ae3a6c40287230f193afe74f8ebf1f3b0ea41d590a29d7f1cf443f86c91efe3afa7b7c8551cf93c1e7558ea710fe3a8c36488ed1e0d330e0c68eab1d4e21fc3368d6b1d461b240cb8cc31d52223c31b8e6b0d6e193433f890a9ad71ac483a4cc38cda23b40c68f6f1d563a9c43f8ea30d921cf4484890720ea161431387230ae61604748868901423a7447288b51d06212c6b540a19d561f44753887f0d9208343a68715109639f460587970142330a7bfc84b10be36527b7ceab1d4e21fc75186c91e0f15a475287d30e3222cc4a08a99130e293c82944b389660db2449c165072243820c6c62d03191e461a287e88f1f2a2452d424191021fe41cd88d1106106363368ea3032e15a475388931d4a1e447548f6f07623a7c47f89050b0a3a4439185730b021d843c783af1d3605941d88e9f07520634388836f0c4e1034344418d87520ec474f83af1d363e7474e81650c6e1c544048689081a0d9c0c684eb0482081426181f31e0e00947bf418d9d463a6437086cb03f606346004f6f9d4e1e4475487f30cda23b431b887b21da20fa3c8c5691d4619b475388931d4a1cf44818e9f0f223a1e1d58e9b0ec21c8c78747918cda240c74f89010e7a15a47518ea711263a94476802d1d0e1e44349895b0ec21c8c7878e9b20c63a741fa90e31d2615cc02a90ce9dc3424474d4e878e7a217475f47919d4619b42b488931d4a240c48088fd1dc23a7c39e88ed005a1d847b78e990f223a7474388051d360fd48718e9300aa02042a2802b0aba16048154e878e7a3a1a7bfc5ab0a891e4639e88d5042613d44bf87c70f2e1e442388f0f07e63a6c87187f51e5e3a4c4f280551d96261c2a28a5b0b161f0a7b7c005000215a43658233033e27044e289831316286c4d4908d1d2601542a285430b16151c2ee81271e493b8639e884b1d7f1d84743c7230e29224e4768009000e1c644498ea90c6e1fcc43d90c5107d224e38c802d12063a7c3e6875b11260ea41d58e9b02ca428474e88bb0efa29344c189a5211a3a4c02a80810055224e3ad87cd0e3200b400280011d7e3a447438983149a1df445d8e9d043a422474c8233033e270c4e28987131641fc4d488929d0f00b44d2907d112742347e68e9a8cdb18b4336480d91de3a023c7c61d0c99082e1058e908e9b1e2c3c7466d9d46203475586c9032e3a9c43f874d1d5218dc44788931d0e19ac33686930c9a39aa743cea71d563a7445a888f10fe3a8c3648e871dc219e435688e51d053b867538eab1d3a22d4447887f1d461b2483a864d1d0619fc4724e879d4e3aac74e88b510fe3a8c3648e6b1cee1b7c33c88e491271d3475488931b830ea41d883af12973a7c7ce8e9a91271d3475486371d4e00140008f7e911f223c16d88928e9b20347558ea710fe1d3475186c90e7a252c1d485811252189c391864120ea34c474e88b51b8221b4741880111c937067538eab1d3a22d4364884d0f1b1e346b5c7150f161f4473f4d31a0ea3a8c7558ea710fe1c8c2c28e910b0215cc1d490a11d360eac74f8bcf0d123dbc10683fd109a1e3475586c91a621c543c7c78f0fa23702494cea31d561b24753858107521cf443a8873100a200474d89291d3a239445a83771ad6358c6ae86df0d66067461b4d6b87d60e7c168889892530ea439e8875100a3a6c40188010e261c344398ea31d561b242c28e911252432487b8e93023e0fc444c82d705ba1d440a887d1170924a61d58e9f1d463aac36485810ae641d4344820d07fa35ac494879b1d79370666080a1181124a67558ee11d0e37046988929069e1e7c6fa84591ac535ae75586c9115e34c43cf87d11d0236fc48f834f1be611646af4d318f2e1d4487e847292971cf44068eab1d4e21fc3a68ea30d92410c74e88b51296190483a87231a6236546cb884d0f1934c6430885b0f1a3a0a4a5cea7101a3aac8218e9d116a1cf43a68ea30d9216143918581129621d4439880510023a6c47283771b2e34c436f86af07d643cc29e494b9d223a9c7558e9d116a1cf443f8ea30d92252c435880510023a6c47283771d0635ac36f83df073e432416682cf1d26054408f8b92a0871cf44068eab1d4e21fc3a68ea30d92161474886270e462d0c320907520de365448d884d208541be391886110b6410c7b7494b909e252a6ccce910c4e3aac753887f168619045e7891b10b63dba5e7c3ff1196434a5a1ce910c4e1cf47558ea320de21d443988011236432487b87d11d463a44749811f1d561b245a18d930ea23d0c16c8898923716042b98ea31d561b2483a86891b3208345e780a119121e6c3cb8d971236364a837cea71d221c8c313873d1d5621fc751894b1002213c7b790c90fa23a8c75586c921ee3a8c7488e93023e2e1c73e8f43009e01ac2a14f6f8b0215cc7518eab0d9241d43448e85041a302c0508cc30f361e5c741891b1cf9252e39e8f7c8e9b18b43a647eb821e3a4a3a6c7eb075220347558ea31d4a1f4c364802d032e43e43a68e9f07620eac7548e9b0e7a20148488f9510ea21b4749864121f608dc83a8c6d03da099a3a6c80d1d563a9c43f8ea50e321fac1d48009000e1d3475483af0fe6) (ReplayFast.packedGroup 6 0x114447488011142228c4368877102a29bc4c58a510f0a0bec03d82f688a33a9c74e8e9b06ee22ec37b86f50dd61144275897b12f21f1c4e5c8770efa20544d0ca51099729f453744519d4e3a7474d8377032e3a643658d6307d2076c167839e880302041d48ea51d42063439686f50dd63a8c2b490a11d360eac74f84e1134211443498401115e23144b188730c821b84800855d0ac21f343be8a4d149e260c4c389a5143a15d474890d71d26015412485411396043a200c693031a0ea48508e9b07563a7c752872d1d46100433b86e104263f1427086f50dd615a43e683fb08e2131c17d82490f023a4c52b84cb128b265c4d744018d2613842c4821d128a1b5480083ff0801251634986e10c8243da228cea1031a3a9c04083a921423a6c1d58e9f1342138475286f51d4615a46088213128a22bc34f88c508a240047e2855d0e5a1bd437585690f9a1df45268a4f1306261c4d28a1d21ae3a4c02a82490a820a944e5c54721d1114612689cb098e269422887cd130629347fa494584260ea48508e9b0756251474f4c119d42063475380810752428474d83ab1d3e26842708ea50e5a1bd43758ea30ad23a6460888af198615742ba8e91024e1f343be8a4d149e260c4c389a5143a435c2f28e930a8e3b92661c8c50d3e22bc75083a921423a6c1d58e9f1d4a1cb437b86f50dd63a8c2b485890c4e1f343be8a4d14a2260c4c589c114de330c86e88729987001400086310c8206848158689045e3d02608c3a921423a6c1d58e9f09c2065c4bd8979110e222482149a19d4a3a8c3e68ea30d963a6410986c309c23a9437a86eb0ad22684457869f118a1df45268983134a189c4e58cc30aea3a4486b8e9304920fec26349cba192093474982a50232430a4d0cea30d963a6410986c3128b13844bd8979110e0fec3c8847081033a9c75080811289263e37b86eb06ee42e44bec9e313063f6a4a2cea71d3a06347528ea30f9a3a9445d86f50dd615a43be8a4d1306278c85c8e9b100a1bd4375877d14a2262c5378a4d1306270439686f7102621dc43583898c6241aa045c98f13550206750818d13963a943968ea30ad20204349897d04261b541c488af118a259c3e68ea50dea1bac0048007000a000475185690efa29344c18981138241fc08c8627011600b42c4868900f2415a1c4cea11396251474f8ea51d461f341c449938812101c3444401861611c21c4c4f50daa084c349872d0dee1bd43758ea1005a001c002856908020dc41c48e9b06b2278c4f28983130e286c52689a70f020bec238908d1d26015475b902d0bca15742a3854088031bdc37a847508de3fd45268a55061610044c189931d223a6c4f189a1217d251636a86931d4a3a8c2708945115e23144b387cd182140063138cc2982342cc74d82131d4a1bd43758009000e00140008ea30ad23cbc3be907f149a260c4c086271986022e2ba855d1d22022c5fd87b31821330e2c4902b201a1a224a2d0b31d3613841098ea50dee1bac003800519861f1c4bb88771dc60dc44a24fc58aea3a42797c6f70dea1bac00380051382270c4c18987149a27947e28ff292fb3a8c74c86e10c8243243578e930a7a151c3e6907881033a940c6802d1d4615a40408e9f138a3cbc4be84f508c23a6480089c11306274c8558119024e048c842ce911d2601dc062497d8ad23a8c7528e9f138a3cbc457897d20023a6480a81190f9a41fe39686f50dd60014000877d149e261c50e85e50bc2151c2c5853d20fb18c40d2497d8dee1bd437589c113062934535877d0f8e43744be49c583ea084c10e8e991d2208cc8008127138a09e44c589d69e5f00b479784f51d3240044e0898313a642ac08c812702463a44749807720af0c2c0624f2f8dee1bac003800512f23cbc43b83710712251474d5001800a00047e6c233033d0206752818d0e5a1bdc37a86eb000e00142b484e121663a6c7e688af0d3e415c800887712fa1f1c3be8a4d130627044f1835906ba0dc41f9846b068a1fa416e8753212e3a6480a80bf1e861624040832f0abe0be280ac00500020a94117819ea00342cc74d86f70dd640041b89014a0af22bc7528ea30ad2084c10e8e991d22049c3e6872d0dea1bac3be8a4d149e260c4c389c1143a425c2a385e4a02b405482b50018dee1bac003800520020d627eacfd513c5415e2b48e6b21b540568598e9b000e001417d846b07e60d7480a89e2a0a739ac3be4fcd89c23a940c6819712f625e444388891f9a084c821c7e905aa076a7e6c4e112f61f1c661d0b31d361bdc37a86eb000e00142b48ee306e20d644f18983149a1e0417d83fb08e1272e75286f50dd600140008ea31f9a3a7c4e58e9d1176330c5268ebf130619548424cc3917615a47b749cb9d461b2c74c86c31d4a1bd43758569042613d44e58cc320863cbe37b86f50dd625ec23787c707e63fcc2008a4d1d36260c4f18f2e99870dc41c48cc31d353f3675186cb1d323a9437a86eb0ad213ac4e590531d3a22ec7e650538ad23a9475186cb1d3213ac4e586f50dd6084c8598e9b19860dc47719043915e3f3675f8f6f8f9a1df275fc6f70dd639ae528898b14de204a4e5c6c30dea1bac002800110ee19544be8979034a1f1c45789cb0efa265c52b4cc38dee1bac0038005128b0d644f189830f1b29ac40c418d8c5a0632336cf6f1b25)) (q (ReplayFast.packedGroup 6 0x3b8e43e86609d7f08bc3f5486b90d63aa275bc75b0f9622dc3bf47918be21e42438c8711d513a3e154815d0fee0dd41ad436d86da3a6a638c73318e115162a28ea09d0f1fdc38344b5896a3a7a638c5931dd512ae2558e9e920f0ed41e282de88e711cc74e47db9d52241c74f47a783ea05e23d1c04500391d863a787530f411c8e39987c70fb631c43e1430f8d761adc29e418780761c8c28c40cd80f60c3c3b085130e46033401587150f4a1a740c38621104618ba18ece9d063a3a420a9c15305aa053a116c08503ce0bda111c22d0ce6088a26dc7a70e161e8a26cc0230052031215ec4d9057a136a741c35f07a5041e0838101005536661d483ab213e2cba608c63518223a82028c05100ee00aa1b3c3c106cd34c6387874106660ce417b48738e1e1c4c435486f90de1c444394cc38b3a1502638c58d1d45315629585a50cfa1922608c6310c6e151439ec73d1d512d0e282858b0e661482597c3ab07623dcc74d4b2d8aba1aec34449cb838a072427d49c58ffe20c24c7c98f138a2ef42438ba2938b12242458b98931f2fa45d8849f1739262e2b785990acd15d601d80c7054a15d436a868885cf0b9c38a498783ca079c17c497b87860da2494c7150a5a402a492c1b912370f8c0ec48d582de079c1b644b39d3612cc1b5487590ea3a2c4958e7c90eb24f44928e80900b08bc0898e93100a2cb40708b72900b036406b8d0a8e9b08bc0898e930e9a2dd40708b2e8e9b035c06c8d0c8c5b0fcc17b4585819a3a42275c9e3150e27ba202c04508090cbe1978e9289c308bc12a82451d263a64038811d01c9114615b8742884f3a3c74289331d1510061d6884084273c7c749419382de05c434440a18012001c00287f506f6421a040cea1010218b4050418d8ffe1c520b2ca290cb502860c681651d4e06343968ea303263aac364887f01423a7445a87230b021d847878e9b131e1c5440088e5042624a46b5884b1d05084e7518eab0d92190442690751d05028675381931d46063439682130752428474d85850e4615cc2c0862707563a4474f84011ad6242448380a088033a9c0c982130c4e063439689290c8234c2109cea703263aac43f8ea30d9206343968723042635ac7bf8f7c84273a8c0c68ea703263aac36482131d3e27142c28e910e4621fc3968b430c8218ec83a906f0e9a246c400871484271cb475185851d2236646b58909120e1c8c2b985810c4e02860508688832706343968ea30326240c74f8e870801064e0c6872d03260ea41098e9d084e3a1c74f44278b0a109a109c19307523a8c46a90a11d360eac74f84e1179e161474885730b02189c85d8983134a436486a41939d46064c74e82131d3e10062b985811fd5084e75185851d22109c1e18e9b2172278c4c189d3143642620c9c18d0e5a00b4751856904263a7c2c28e910e4615cc2c090c1023e42348118192842723540c686f7000e001475184e121662f3c74d85851d2215cc2c0862704263b8c1b8835913c6260c863811f024e3a4c74c90c9049240ac34483fd00fe07ca109c6270426083474c868921923a4c86b8fe921290e264cb89ec810318b4040430b951228aa10ec4e11d3d02067528ea1031a1bd43758ea30ad23a9c0408f07043a3a7445d838902ca240c1858e9f07563a6a1c4c8bb0dea1bac4c78e9b02ca0c2e01689031d3e1f343be90af149908764768ea7043a3aa431b887b1b8243b4421421d9e0e240c74f8f9d21623a6c34c8ea31e0e240c74f8ea50f9a3a9c0c6872d0dea1bac2b4821d0b121574185877d149a260c4d289c1211a3a4c02a83890a890c2e7488ea31e0e240c74f84511d4a1f34753818d0dee1bd43758007000a15a4200881106b2278c4f28983130e286c5268a6b13861e04853906b012e19542f2421d92063a7c75184511d4a1f3447e89010dea1bac016856900f60c2c10e80c5115e254c08c877d1e5e41ac83f86551d7d114610989c50d963a62200cea51d463c1c3e6818d0ad21004318886710a641ac6cd895d1e5d10060c6872d21c908760168575061601ec10e902b0c4e40844c9805500b611c417884f306650206750818d010205963988ea881033a8404085691d463a9c7528eab1166063437b86eb10fe1bd43e9905281033a9c7528ea1031a1cb40168ea3032e02041d484011d3a22ec228869302ca19dc34186850aba158447484eb1d3e0eac74d88051e2621b443a80550a6625b47498267046e315463185bd18e513ae45d856912f613ac85441658d263a9445d83a9031a1cb437b86eb005a3a8c2b4858913163a7c1d58e9b02ca20141b5909110da0dc47498877102a29ac4c189a52119262e45d8ea31f663a6c275897b8dea1bac7b744eb86ee1bdc3758a51131629bc40d44519d4e3a9474e88bb07520634396802d1d46065c275866f0cee1a0c342855d0ac223a42288e9f07563a6c4028f1310ea01542998e9304ce08dc62a8c710b76318a228cea71d3a22ec39686f70dea1bac2b4845102ca20141b587cd10da0dc44e544eb9d4e3a9474e88bb0752063439686f70dea1bac2b484eb1d3e0eac74d8165100a0dac1b7886d10ea0dc443b86410c762054537898b14a21e1417e8417082a3a442c1868889d73a940c68ea30ad213ac34f8efd08a113ae7538ea51d3a22ec0c6872d0dee1bd43758ea30ad216247d98e9b06ee) (ReplayFast.packedGroup 6 0xda61b48e9a8993132474f411382263a4a799cf331d493abe7518eaf1d21209e4138ea68c4b18947534185830a3a52411c8231d4d20b64168ea6905320a475346298c523a9a0cac1951d2918ae3158e948c4f189c74a482f905e3a9a437c86f1d51150e2a18ea090cf219c754486990d23aa2430c8611d51213e4278ea890ab2154754485f90be3aa21decea9077a3a5a432c8651d51216642c8ea887af20cc0cb834d08ee0f5a25fc4bf1d3d3ece7d98ea887ab20cc23b834d07a90f664198197069a0f621eec19708ee20cc1a683dc86bf0d7c74d43bb9d520eec74f43b99d3e0ee474b43c19d3e3a5c1e08e9a896312c474f43c79d520f1c74d43cd9d520f3474f44bb89763a7a257c4af1d3d12f625e8e9e835b06b474b41bf837e3a5a4bbc9771d553bd677a8eaa825b3a4c0968e9084933a7c74c82491d25168675085a11d25014e0298e928097012c74940559d260154750453f8a7e3a821edc4771066065c1ed41db832e09a40ed43d3832e11dc1a683d2873b0d3420d817507390e8e0ba880b069a0e8a0e9c269032e05d40e941dd84d205d40ee41d7832e09a40ba81d683b3065c0ba81d887430d3420d880b02ea0e8227cceab09f23a62274ceab09d23a7a3f1ceab0fc63a8a3eeceab0fba3a927a2cf451d49139e74c84e71d3d13c674e84f11d3104e674c81391d250c961928e9e8fbf3a943ef8ea282873a640a18e9082973a640a58ea2827b3a8c09e8e9282633a440988e9289e73aac2798e9c828f3a440a38ea286533a7c1948e92864f0c9c7494ecf9d463b3c748497992f23aaa418c8311d4d11c62388e9c88df11bc74e446d88da3a723cfc79f1d491e963d28ea48f2b1e54752479b8f363a923cbc7971d493db606885b101123db205dc0bb1d210c161828e9c86130c24752430386063a92188ce9d06223a4217fc2ff1d390c6674e83191d490c4e75283131d390c061808e90862b3a9418a8e90862f3a7418b8e90860f0c1c748431b9d220c6c752431d863a3a92412c8251d4d0e3674d838d1d290e4674d8e9507223a9a1c5ce9d1d4e0e2c74d4f239d4e3c8c74d43859d2a0e1474d439f869a202c20d839e874b0d340ba841b10160e920c8c1911d2920ae4158ea688cb119474e446788ce3a7222dc45b1d390e9e20d817510160e9a227c44f1d390e6e7538e9d07363a52231c4631d390e4e74a83931d390e5e74e83971d29116622c8e9c86c30d8474d418983123a521b1c3631d35074674a81d11d310a0e1418e98852f0a5c74c4295852a3a62126ce9f049a3a6285ed0ef1d3d13b674c84ed1d39138e74c84e31d3d084674c8e9504223a420e2ce971d2a071474c412f9d3204bc7484285850a3a62149c2931d31085e74e8e91042e3a6285dce9d217a3a5236ccea30db23a6236eceab1d321b74751413b9d323a4c09d8ea29d673a6474b8e931d663a8a44ac80b106622522acc5b10a36156278ace951e2a3a6a29ec53d1d413b064058ec08c2f185c75147398e723aa239fc73f1d511cf639e8ea08e771cec75045358a6a3a8275dcea91d423aec75147f99d4e1fe475443c987923aa27fbcff71d51191e74b86471d510f3e74b8e9f079e3aa21c1ce9d07063a6a1dace97076a3a6a1e1cea91d3e0f0c74d43f99d3a3a6c1fc8e9ea023404474a509fa13e3a521b2c3651d353b6674f8e971db23a6a3cec79d1d49136e26d8ea48f431e8475246158c2a3a8a309c6131d451e2e3c58ea48bd717ac75145e98bd23a8a2f6c5ed1d45179e2f38ea28c07180c75146018c023a8a302c6051d45160e2c18e908b03160475245778aee3a8a2b9c5731d4915be2b78ea28af33a8c2bc8ea48b0f3a442c38ea48afb3a942be8ea28ae33a8c2b88ea48187030c74847998f323a922ffc5ff1d45162604487670b6216222bfcea51d2215fc7514f259e4a3a922bdcea30af63a422fec5fd1d4517ee2fd8ea2863f1d9c044841b063d244e48b883308ee244a3a1c51b10661d0a2d4c0d10b62146c2d4405d832e034428d805c9d7b3af474e430d9d4a0c3474e440b9d36102c74f4f1b9d3e3a6c78d8e9287f73a741fd8e9e865f0cbc74f500fa01e3a427c6cf8d1d493bde75081971d263bdc7514ef19de23a9a393c7271d4d3ac67548eb11d2d3f0e45d8fc2a167007c39d8542a163056c0cf902d02f142be15c82df0e720f6a099c8f702663a4c19187370b261f144d68eae9f9b056c7e650ab803e1cec2a043bf8e6223dc3de43b3877e0ecc16f50a9864204360868e92876f0edc1e382dea14f05741bd9097214741ac0bf509d950e26d284cc3df074d425e154815d0fea0dec1ac4997932e26fa84ac3591307278c4c19091936a05f2844c37106f60daa1e4ce9707923a6a843c6310387070c74b41b983723a5a4bac9751d553a1e1548e86a0ff0aa445d8efca0f319ac33785aea0df265c50b506ba1a226d282bcf5514b1103e74d840f1d3d414e010832105e9410e0ad8179034a40b683b89b486d70dac74d5001808a056c7f5c23103413f6e39890649f670edc74d4f9d82b6012431c90589eff16348244f7da13a3aa223ac4751d393dce0d882a49edf056c0248233033e3d061d48b2e9e5f1354119827a821f3a4c0d0822f021d3c7e1e583b905bd3c1e3ad87cb0ef93bf63fa815d06f6206c775cfd506b53b9600e8a6b150e2602436c86d1d51)))) (q (q (q (ReplayFast.packedGroup 6 0x207e40f8ea691133aa44448eaa872b3a741ca8ea6870f3a9c1c38e9a911b3a9c4468eaa910b3aa44428ea687333a9c1cc8e9c871f3a6c1c78ea6807b00f474a403980723a423f6c9170b621fb2199c0d108ee0cca10ace95042a3a62103ce99040e3a42102ce99040a3a52105c20b1d29083674a820d1d39087e74a821f1d21082674e82091d31114e2298e9c84373a7410d8e9884333a6410c8e9084433a541108e9c841f3a741078e908317062c74a494d929a3aaa4b3c9671d55253e4a78eaa918b3a744628eaa91873aac4618ea491cb245c405841b11c9232674e88c91d4d230675588c11d4d231e75388c71d49236675288d91d4d115e22b8e9c91a33a7475588d11d4d237675388dd1d39237e74e88df1d4911a62348e9c91b73a7475288db1d4d232e74e88cb1d49115622a8e9c819f033c74840cb81963a42062c0c51d2103260648e909e4f3a947938e909e3b3a9c7558ea51e3a3a8a0b8c1711d3505be0b78e9a82c7058c74a416782ce3a520d7c1af1d2d06ae0d58e96837b06f474b4ed79dae3a5a0b6c16d1d2d05a60b48e9682c33a5c0b08e9482d73a5c0b58e9a88d711ac74e426384d2034423b826284bb09a40cb80d108ee0972112c175011209a4112422382ea022420d8269044506c60d88e96839b3a5c0e68e9883933a540e48e96836b06d474b41b7836e3a5a0c1c1831d2907560cb817504d207521e2ce97078a3a6a196c32d1d250f2e74f83cb1d2d0f4675483d11d2d222e755888b1d4d220e75388831d51073e74a81cf1d31072e74c81cb1d2d00c60188e90838f3a540e38e96809b013474b403380663a522a9cea10aa63a8a2a7c54f1d4117be2f78ea28c13182475146078c0e3a8a2abc5571d453b9e7738ea29e173a947538f0b1d51200e4018ea8900320047544807900e3a6a404c8091d351ffe75387ff1d351e263c48ea48f271e4c75247e7922e1d9c3f347e5922e1d9c2d887e48fdf245c2d887670fdd17c62f88ea28beb17d475147d99d4a1f64751471d8e3a3a9a394c7291d4d1c8675387211d491c6e38d8ea48e4b1c947524ec39d863aa2063c0c71d213dd674a8fbb1d3902f605e8e909d8b3b1474840c181823a4201bce95006e3a4205cc0b91d2101ee03d8e90807700ec74840779d2601dc74845318a623a82299c5331d4114ee29d8ea08e831d0475045518aa23a8202dc05b1d41013e0278ea08a831504750432b86563a7a198ce9f06623a4a1a6cf751d3505ce0cb834d02ea05ca76ace9b1d3a3b5474945558aaa3a8a75ccea11d263ae475147e98ece16c43f448e1922e1d9c40588e091c7245c20d880b0ece238a3afc75f1d491d763ae8ea48a9b3a8c2a68ea088bf117c74e446188c23a72281c91704d211dc281496f92de3aaa4b8c9711d55117622e8e9c8893112474e44ad895a3a7a27ec91708ee106c27e428b85163a62148c2911d31139674f84e51d55137674e84dd1d3d257e4af8eaa92b32564755444d889a3a7227dc26908ee106c27d44ff922e09a423b841b09fd140648b8477083609a428042a185423a6226fce9d1d32137c74f42a385463a62277ceab09de3a72225c44b1d3925764ae8eaa92a7254c75544f79d5613dc74c497392e63aaa4b5c96b1d5525964b28eaa854b0a9474c46198c323a8a307c60f1d4518463088ea292d325a4755497f92fe3aaa46bceab11ae3a72469cea511a63aaa4aac9551d5525864b08eaa89eb3aac74c84f51d391f8675587e11d451f5e75587d71d4922067558ea911023a9a466ceab1d4a233475348cf9d56233c75348879d56221c75449039d3e3aac4818ea89eaf3aac7ab8e9e843b3aac10e8e9c9de73bcc7554f119d563c4475144c389863a7a08bc1171d251b5675586d51d31190675086411d51240675589011d51190e75086431d2d096674f82591d2d091e74c82471d2d095e74b82571d25191674b86451d51242674f89091d51096e74f825b1d25241674f89051d551b4e74c86d31d45092e74c824b1d25193e0cb88330a36193a475c9171016106c3b388ea91cf245c3b3841b11cd18be0ba880b0c5d23a63b3841b101623a214cc2991d310a6e14d8e9881f703ec74940f581ea3a4a07bc0f71d250a3e1478e9885130a2474c429d853a3a6214fc29f1d310536068808904d205320aac2690b6203440aa4157811216c4134815682a709a404485b101a2054a0a7c0d10b620224134814e82a303442d8808902a13d0e06880890b623d0a2fbc5f71d453cc604485b11e6104fe74c813f1d2104d674c81351d25052675181491d3117ce2f98ea2817f02fc748460d8c1a3a8a077c0ef1d2502d605a8e908c17182c75141459d323a8c0a28e909d5b3a4c7568ea282833a440a08ea2816f02dc74840f381e63a4a09bcea3026e3a4a263c4c71d3d13362668e9e8453022420d8269045108ae0ba8089083608aa113c41b02ea09a4113441988ee106c1a684188a6f14dc750452d8a5a3a82085c10b1d25169e068851b0b62169a2d7c51b01a216ba2d5c0d10b6216aa2d2c51b0b62169207ec0fd1d2503e607c8e928207040c74940ff81fe3a4a084c1091d2514e629c8ea08a5714ac750452f8a5e3a822ccce930b323a8a2cbcea10b2e3a8a2cecea11d461674749459b9d42166c75145a39d42168c749459f9d46167c749411182223a4a1b7c36f1d35) (ReplayFast.packedGroup 6 0x3a8c3688a3d151a2734100843b193e2584413860f11d215e2751c91d111e209c64f4ea1993214cc6488f63009e196464e83f103b20644013885310b62134650836b1d4224744938c9f1936209c3a888989d4332647b1804f0cb232741f881d9032232040c78e9b192a22043d5837719363a7e4b084749d3714e42978e99992e194c64844bd830a188431743538c5e071206ec70f1d32326c06e85930e8632543a385f7193a326449c90390d7612dc2d7856505ed037674c8c9b01ba325429b852d0bee325c64886531931037619e87110e1e2ae455b87ab1942130425b84bd182a323417b8c8501be0374014807b06de0ebc1a7835300d205340e2802f003a26340be8a6113753a663a28fb708a23254302c7410e7a162c2c886051d362c64305860d19323a6464f894f113e243448586bf0d6e305464b853f01c23d8c63c819d097a3212302c5910e7a1c443878ca111ee1ee463c86051632036460a84b509760bdc642802900f60dbc08e83af0489181639e8ca111de3c443f188f70e821d14302860b0c1a324464c8e9f193e258474b4e9f915e25e438787090a320084020803505ee0b7c1fd88bb11193a6645787410e8a1c3c3848e9b163218141a5860b0f4a1f9c74c8c909d37036c06c8c79182a0cfc19984c09d33255474bc65919393a5637086e90d5e1ab464a8c970b6e326c749c95b12da328441b8c9c9d2301542a14e83869609a26ccc51d0a79241e19085ab1df2159417a4477a1663a820cbc19708ee42ba099cea302663a421dbcea9076e3a6a405d0ab1d41106e74c8f731d2d0ece74f83b31d3505d620d880b02ea426228dce9b120e3a5a068c51b01a241e246ac8d51d350d9e74f8e9706ce3a6a698cd991d29330e0cb84771d0512ce2598e9e92f73aa474f897b1d3521ce4398ea88e473aac3918ea493173a8c4c58e9298ab11dc75080d11a610c3e1878ea08ec31d8475244e19d2e138474f491b832e05d448d41879d22061c75249cb9d2e106c23b89cb1d291e4674f8f1f1d2d1d9e3b387908aeb3aac74c85751d21041e0838e9280a33a5c74980511d2120ce7518e9319863a82228c51b106611424e2cea7138a3a6a26cc4d91d2124960ba89248b6316c44198c5492533a444948ea0819b3a440668ea49d3b429474e466d8cda3aa20c6ce9b031a3a9a787ce9b1e1e3aa2815d02b1d293df67538f7d1d55370674e8dc11d29424e74a8e9b1d52424c74f44039d2a3a742018e9aa16b3a547548e9b219a3a72850ce9d1d2a3a7c85a8ea8a0eb3a5474d8ea921423a72831ceab1d3a418c75248939d363a5474f88931d4d094e7508ea91d26094c74f506d9d3e3a4c8368e9a9dc33a4c74a8e911dc23a8248bcea921963a82044c0890ece16c448b90b6a0cf02242d887671016245c87a4bcf9d3e3a9474e8bcf1d5135ae48b85b11ad5064e0c98e9aa0c3245c2d89074a01b3a6474e8e9f1d22403474a4fef9d523a7c7f78e9aa0ab3a448308ea49327264c74e42419d3a3a9c7548e9504823aaa80ad0151d313e3e74a90671d31020674a85b1010117e67c78ea484d309a406885f89fb33aa474f8fd91d31402628d9008a017402c7484faf9f5e3a427cace951d363e547544f899f123aa2813d0271d2141467558e9d1d4a415474c4fb19f623a427e7ce991d3e106c3b385b11f9d3ed67da8e949c5338a47554f139d2a3c4c74d4fc99f923a427f8cff11d2141061348ea91d3e065c8204fa59d463a647d28e90a06b3a6474a8e91206a3a4a810d0211d213fe674f8ea920a23a6a78cce9d1d223c6474f4ff39fe63a727facff51d393f0674f8fc11d393ef674e8e951f7a3a7a4a5ce9d12963a527cbce9f1d4a3a4c7cb8e9a9f773fe47484f939d363a7c7c98ea480b33a5c75180591d411ba613489170b621ba2146c28d1d310a1e1438e98848b3a6474f82451d2d095674b8e9f04aa3a4a0ddc1bb1d2d090e74c8e9704863a4a372c9170b6209a437246df922e16c436f46e3922e09a437146e784d2245c2d886e6921f245c4198477121d0986134819708ee0982370c2690b621b82133c19708ee0344133425f84d2065c068825e84cb09a40cb847701a2099236bcea30dae3aaa36dceab0db63a624adc95b1d5525464a88eaa921b245c23b88331219245623b88331229244648b84771221242e48b8833121512e625c8e9e849f3a5c1278e9284a33a7c1288e96847b3a6411e8e96847f3a6411f8e9291ff3aac47f8e9e91fb3aa447e8eaa9ebb3a9474f8f5d1d3901e603c8e908107020c749407f80fe3a4a03ec07d1d21105e20b8e9a882b105474d4407880e3a72206ce9f081a3a6a209c4131d3d10462088e9e87fb3a7c1fe8e9c87ff3a7c1ff8e9c8813102474e44c189823a7a25bc4b71d3d04060808e92820b041474940f181e23a4a31fcea90c7e3a5a431c8631d51217642e8ea890a7214c754463d9d2e18f475041c183823a5a0d9c1b31d2d192628d88330c91193641981970c99192e0cb851b0c95194628d81971066194231dcea10c763aa2262c4c51d3d226640589171131224648b88331016224244bc9171066225a4abc9571d55258e4b18eaa92db25b4755485790ae3aa242dc85b1d5121464288ea8911f202c4198917111d21364268ea89097212c7544edf9d363a5476f8ea68ff71fec75347fd8ffa3a9a410c8211d4d)) (q (ReplayFast.packedGroup 6 0x22bc30e869b0c5e12f40c88ec119020dac38b901906a21da44098a6b150e29043d4870681331aa411c8c9721a6327404c8c910ca63aaa04ccc9721a6327444083f10d52326c11c85ef0bce17cc0368c99061e2c644a68ca10d3612f43ea809921b2071485286750cfa15342d78f530143090c0e140999932324c34582390d4a01b458c87d50da228fc53489b3066e0ea405082bf0256027404c8ba7031e076485383c88fab09cc0ee818f174d02861d4868b0d4a1b4451f8a6914ce1f543b4876d0f5243640e2841b079207d405090a6a1b318d42a650d38472195c32a90d29497292c38350d3993217bc6484eab993217a44b1830e947b228434446a99d56434c4aa8ca112c2327c44e82390bea326435485eb19261a2c2f88c911f6e2c641f88653192e435c3688a3d151a2a2c87086b521b143860c781910c3d436658c8c9907e232443298c9721ae1874649868b21b20a9434e862f1052220440f882b117a14643268c81004606e486ec37506d543666498b19050606cc5d381d9013a00c406750d784e609c45d38c15031e075c0d950d5897e244c42a50d3847217c42fa8eab1922326483cc7510ca6325c1f888971132214c41390791941433e1f890cd9132209a755c2390be2324464e85f50cb2326274acc9d19321f1c11c8ca112463c444bc875b0e3222bc3bf45c5809214a211cc5c5219a325474a823919213a5674a85c51926171c2e58eaaa19b3a542e28c930b6a16e4755cc99053e2c6274ac5c519261b2c64c8eab216e19ac3578c950b6616e46488b1900da1d4c1a58e950ab2055448b45d38cea19ec0b945c58ba6325c2e28c9d0cae430a865c99b1d272a244ea45d781f203cc01545c58b8a175c34f8e931932174c64b865321853a4e14f86e912c5175e74985d70c3d3a4e2e281190ad207d414980bd015e266c54489d50d960a022ebc3f10ba6325c2e280690a1632443298c99053e07740c845d38b8a174c64a85d7193216ec86146a78372193442d461f993e1a9c5d345d78d261ab4370829e8b8b2c642e285d3192a16fc86145c59632171464c85d52185171658c86930c3e049c08f828d0bae325c58c8c95022616fc2e28c91193601b43a9833f0ab208042a2873d0fda3a4a30fcc971632187c64a85bf0b8a324464d806d0ea6156479282010a8a1cf43f28e92a19300dc810461f96321a4c2ebc55d0d5e418430f8c9b0bae430a863c7fd2155431601d80508c3f1abc64b861f1d26169439e50c1803e0094062478b849204322e8c6bb0b5508e66498239193617342e88c9916323aac14f423999261d4c11c86af19321b2c2e78b1900d20a4c2ac85a30a263d0c03d858484731d4c64985d3192e01b42ac852d0f16326436486c70d8a1b2c2e7865516323274149828912c225545d38c15193e328444e8239218220ac353c6a7190143063a985130ab214bc25e802b01e627462b285aa8473077c1f8834b0cde18ac0ec90c102a215ac0fe8239117e27445058a8ea18316ac097478b8d22187e64b86df1d26259c4b6895b193e3274435861f0ff218bc40881911901174e35a85d3163243043c5852b218a324c2e885cf013a15ac64d8c99174e406434b86df12ce1e942b185a4a18b142c3c5d0c50ba62c64860811f0d6a32442ea85d70a92172c64c8c9b0a7214dc2d08c930d2641842c4896d20321e2c64e87150c3a431c015807f0d121fec43d8800a18f187425e81af0c9a3c2a862c5d31632431464885cb0a2e324a862c0350ba62c64295850f2012324c2e88c9aa18300ec2e98b190d6a430464980c90b9601dc2b28c910b4e14aa860d0c12187142c64850c18aba1ad42e990c11632175464c8297018a16ac03b50c19632048c09380770d96326437086930d2e032a2e9c6b50ba61b2c64c90b78d221b82859cc1504da2e9a2e9d0b319221ad42a485390a6e0a7c64c85d30b8e19646498c9d0aba1a6428b8515217e04bc079858900561e2c85b50bf8aba16aa85bc715097a207a859c06b0a560a7c80485d3993632642e985cd1922142c64950af919a1e7a06ec33301b936666488c951b32325a855c7fb0d11429634d862f104d426630e8648a0f3247464f4f7387e6132278fc161006e0142755cc9b19260c3c2db8695192a3aa635786e09d4f261400e4ea38a523a8600e8f2d130914ee35c864b03810c3e64d8c93193e1dc426d4201840201547b1804f061e327429d8c970c6e195c39e8c910d223a842978c951d4a08c475186b3182914ee10080551ec6013c29c853b0d5a3254348861d0c9a3a847518ea5851a0a7c60a80d916313a8e11881db0dc630541f183e904ca097c6408903208207b47be8ff706ee11aa750c29703aa063a187c20100aa3d8c0278025003e0fc40ed828d053e0a5c60a8b19018a2e9c06c811f013a32542f48c9284033d8c0278c990402325c3298655192232743aa83f103b2063c0c88ba719020c3c44c8827193e1a9e21d8474861f32641008c971ec6013c32a8c9d07e207640c78ba70d1a06440ed86371d363254353805500b616443688a3b15262a441878ca110aa240c6988c84861f164444087ab0f72326c63c89610fc63c441998c9f116223ea100cc991d3632543538f63009e14ec2998c910b76196464e83f10c3a076c0ec818f03222e9c640868d1d4219343358679061e1ae46508c1503be) (ReplayFast.packedGroup 6 0x1b8c14f8297057e18042bc87cb193508ee0d9812b0d6e037404c82390d9a0734394823b193a214c44b86490e8e016211dc0dd025624e4497887d0cb2326c64f886310ba324419f87150ea61f9c3c440dd825603744a8894d1932327432a8c970d36187411d81b9035e0c3c31788d1104620bc86e8c80861f04ac06e89511932253464e8655192e0cdc11dc12b01ba254464c894d193a195464b861d0d6e196464882390c96153206ec12b013208e406e8c9912b61b7436b830f0c062c64870857b023a07dc5d38223044a07840f381e5022611b43f586a907d2012c0ed40dd81ba32740958099192a08e436186590caa25fc6488c970c16187435b854d0b26192c7a981b304033b1c3f540dd8256255418790c30256026464a80dd0a3a325c35b909910a5037604c8239025625544ab85470c2e326464d8c950f5e31e419e8547013208e41f8806921c2194c10081dd03b2325c2a0813b0c8e1d0406e412b82563264650823b124e1ea464d423b847632440958c991d2e328404c8c950c1a08ec6488099192a25842338c971b321474302821288cf0fc4233812b1932435c8708b1900d20772233c23b0256328404c8c950472119c14486170d1a23dc124859309751a3611c812b1932026464a8ca10d56119c1418ba70d1a08ec14486170f521b4451d8a931522324430886a503663a5c11d86a504723c4404c8c9519421aac4b0888110b6327c4588c85117623ec1d590750d321f523d4c23b192204ac64c8ca112461ea2233c4670e511ea683c8c9c8e53305404c8c95047231e407086678276044a233c66708cd1a2e44089788ccf08ec33386a5182a32440958c9919421274642885b1d2d199e65088f7182a026464a86671632036408984678cce119c58c46678472199c09d46518cea1942333c23b1942026464a87ab0b26326c25dc60504021502233cc15013212ec64a423b8132325465082390f561ee464d8c790bfa182c58c82bf047623dc2338283182a12ee06c832e88cf328411d88f700da08e404c8c950f56326c3058b190f7231e40958c9904e2305425d8c85107220f464e8c9707e2076c0d9423b80da04ac64c82390132325465087ab193617f430582bf16321ee463c8467047609c460a81e10cce164c30282010a8a06cc35c825e8ccf09540ea818b0306041a11dc4670f5204ac64c82390132325465087ab193617f4649868b0c160afc58c86ab0da20a0c51d8c15152603644e78a910476199c47d446780da08e404c8c9519421eac64d87a91e2217f430582bf16321ee463c812b1932119c4b088891102327c45d8729050642ec60a81d901b21ec67638eb28e5309c40ee8c150316060c7ba811d020d119e03682390132325465087ab19361ea478885fd0c160afc3dc8c79067e1d4c09589790d461ca40f0828308ce08a403d882c88cf04ac3d48979193a08e404c8c9519421eac64d8f110bfa182c15f87b10f662ae455b88d108ce3a5438c8c81149a203c490ca8714821c1a416c229044e062c06447298d462c6404c8c95182a036424b849d191a3214451845703ce106447482eb076e0d7c3f58729003e0aba3eac61d0c5d1ea604c8c9519421eac64d87530256326448e8923193e433c64e4769909a1c52095c099192a328411c812b0c0e18363d58c9a825708e409586d70dba328404c8c9519221eac64d86010c1a25b44b38b19057e327432b8c970c3a438431787270a32007c010803b006a047411281d5049e1faa354c169013208e4301857b0a2e2c6408e81071ea601fc3f5412b847204ac64d86010c1a0afc34b8607194223bc35286ad0dc60a5a352cc910132325464b8d990a3a1cf215fcb19057e324a1a8c3f1113104ae04c8c950f56328204cc0990d52326c0958c9d06a23264499892707e2327c6508827111e226442987551d310d4604c82390bd217dc35786910dc6324c58c8297057f2e9c04e80cb81960084067412b81321aa464d8239125a434c490893910fa21fc64f8c97194232643fc869b105a1ad430e8863113e17a42fb86e30e2a324c58c82970ac62e9c344809d00f2032a04cc239013204ac64882bf193a195c43d8659192e326435a861d0bd21b742fb864916321c9c2ce8519023a00ea15fc12b1922026415f89631932194c64b86b50c3a42943268337831e06cc85981c4857f04ac64880990d5208e418790e10bd2157434c8c992076194c35d8c972132187474d85370c5e193428a8517103e20ac0d787150056187c45381e50d1104ae35482390bce0c3c04c812b193a0fc43aa8895104d04ae11c85ef1932026435488770caa40e464b86bb213214aa04cc6a91936162c11c80990c621ad40958c9d0c3a0afc19b85470bde179c036852b207225fc64989251686192c47689030d36321450881b30e6618bc53e8c15119a297424c87690f890cde0958c9d057e026430e86a90472324432c8c990bd21b7436b830f0c5e234441681f90a322e9c111803a857f08e40c78ee9174e0cdc6488659193217a42fb82be866f2e9c11c85e70be60afe6498b19013a033a095c0990c6221dc4408853109a216c42b812b0a8e14ac80d8b42825732141f886b50d5208e409585e90bda157464c903b16321a7c25e861d21ae18bc0e2818f0322145459782a50e2a42f451e412b990a328443b86a919362ae455b8c93061e))) (q (q (ReplayFast.packedGroup 6 0x1b42978ee9031e40840fd811d15f2053c2f94a958a5614bc0b081c503862adc444852d03e20ddc4e783f51546134455c895912ca25bc4b889cb1fbe2a5416683410e261c34365839f0f3e179c69e8d3f0ee234da55cc1911a652ade295852d03e20ddc4e780b50a5e21bc35d890307560fd40b081c3038a2a8c2a686cb216e2a52551c1ed08312a560c88d3a95271c347ef47a983b63d5a05ac52d0a561ea405a81f095233b1c0154a8ba13e3ba40158a198aca22c62d58ec6897725f41ac44678d2218ba0f8c7f9110221c205ac8b1016a07c42a684670a5a14ac32a8a1910e21c4c3868ff70d361a641bd854f1b0634bc2e683e9074612ec6cd4a198a9a02d4335866f0f5214ac29688b103e2119c32a8a190b561b2c361806d0a5e22244ac81d904861a740e182a502b205ac0978a6786f6425c0178982948305f451fca39137928667ef87130e1a1fc47fb837b02ba425c4f589ed1472281c4de8a7502fa3bd440c802f0e32160c45fcf8d0f4922c631580b588ce1ea40f88a190fe23fdc401862f055201b4295852d139e15342978ee90d9619540e2815f097a142c0c8818f005622fc45888fb016a3e2c1ac8bbf1a4e27b42e78a07166629d414e8817086a349205ac04500de057c15486c309ea290405a801d14ce22bc7798719102629ac54389c113c640540cf835d051228fa533c47505ca11ba05acac30b9e17345518ac91e8602d474f4a41808a057c1548985131a2a2453089c313d2067c1ae822f147f08dc4964a3b931a007250cc06d0f521534296852f0a563f7c43886bb111212f4289802b1162189c0ec852f0a5628fa0f8c06d0f521534296852f0a5607c450c8a3b1fbe21c435d888903b228fe25e85130c5e00ac0e1867d147b16ac0814a3b943207c4401862e943307c42a6866b0cde28647fb837b02ba425c4f58a39137a06040be81f5005a00bc2c185ab0d2201dc696858507d20aac1d14a198f521534296852b1fbe21c44aa89571b261f3450c8efa939f23f44e74a198e1a40647ef88710f9a25544ab8d92939f20047ef49b3a1d60d620f8cee90c4e01b43d4854d08ce14b4297852b0a8e06440c2818f0a22142c315802b0aca22fc43b88890cca28a45158a871512278c53688b11fbe1c4c3f888011fee23ec4d9896d12e2258c357879d0d121c640f88813117611ba4d9cac513a21af461e81c3046e06640ed8f5706ba24b61f984c6924f3bcc3ce48fb8aca168c03f86889163159435d88fd116122fe2b2887110de200435d88b18d1216ac03f482d80ee00aa414c34b0fd91ea63d4854d0a5a14ac4168fdf10e21d544588829113218a2414c7550d761b2429688b11132209c414882b1b2e1c546968563114e1f444888d930e521fb46448349087211b431283fd0d1122c636482d30fa21fb46c9482d8a9a1b243d487f910fe36543aa83508f531abc243854c8f13085c0654729868a1fb2368c31d0f491b160c8836a8d5701ec06346a9861a136a352c88905bd15b6390879c88cf14b429584670ada17bc2f885531b12362c49c87cb127e36346b883ef11321a3677c8f0a8adb119c29586c91b12147635784878d221b7a233c52d0a56119c438886f1b1a1fe47fb89030a9a1c343898487129e1d4c6c788111a560fa40c883a30a1612ee16682ab0fd21e92243c6bb1b16121c6c489510a1612ea243c6cb090e17646b8829d1681119e29584670d76240c4ab895912aa36246b88d8b090e15320c5c18b030600aa243c5cd0bb235fc5a0855d0b5603fc07e8cdd090e30ea233c88911021d54296852b1fbe3644389870d10023fdc401854d08ce1474357897112c625b46b884bb08fe122c2ae86931ada30ec0f686888a3b36446c486cb0a3a15b44b78d71091211fc2458cdd1ada30ec19f86bd02161fa42d5855d05c21e922b6cd8f207613d41bb88bb1a561e7c2adc2ab073d14764b289611ae2362c23f848b0b9a35b461d8d7f0d7a07b42ae869f0d1112ee6c58d8f0e1a1c4c3528d7e88cf14ac28e868d08ce14b425d86a91b121b1c36286c912063d5c6b8855b0b561af479a84c70ada362c3e685cd0bb235fc5a0806b067a0544792456d920636444b0833f1b1e1fa444e88fb152a2a3454588bf08660b84643455b8d92240c6c886c50d8e119c2ad855d1afe173c2e68b411b1601ac4b0834b1e86363c3f4889d0ada23ec50c8a9315211aa625d86af0b5619bc2b1855d0dbe35fc481896312da3f7c6c78d8b0e1a1a963b8879c8d1b1b2c6c4860d8d5e1b8433785aa8a3b14b4297852b0b46147425d86cb0c1a362412a81c30dce0584444806d03b9147629584670a5e147230fc90310dd14761978ec70a39183603683f103b51476124810d0272147448186059eae3cd228ec7d10fda362a25dc87110de36343fc887f1205119e3aa875310de362c3e88902866f141431a80490a450c3e39c85590a590afe3ae89108477229c48540998476325c15f8c9901ba04ac04c8c950472195432986cd193a32440e68755112e226442a882b104e187c14982831632305406c8f531d6600a40e142bf81ba04ac04c8c9504721ac434886e3053e0a5c75282bf042617ec648423b81ba04ac35b830f0476071437186cd19310c3e06e812b0d221a7434d8c99193e187c4978c9d10a6223c415423b8c3a04ac35b80dd047218bc393823b1932) (ReplayFast.packedGroup 6 0x3ba431586270d9606c40d683cf046a048c80c85510a5a14bc0668ef90056053c38a8565010a2c4c40086af0d113376481897699431aec7878c9d914e244264cc6af156d32567ba858499133be47c68eca99033be47654bbf91663c1a3e1c3230fa223cc3e0c7c10dea1f0a597c0371e252cb6081802a96330f8c1e94ac99ed6279218bc397062e0aba561c07b05ea0c0458c431b862a0c6c16f4a6f8fa21b3c2f14a41843a40e23d1c0710f45282e77c8c9886a33cac1b6425384aa070a05ac513016906561bd8ff72111033e3fa837b103102d612981950a5a14ac2a880b50ff221c444281d8816b065412985510a5a14ac05a837106f60e047fb8fdf10e20da435d88a907f2244456140b58a9e15340ca852d0a5602d43f887f510e2033c1f5888906d605c45df40cf8aa2094c0ec8194816b06542a88253016a14b42958351019e0eac5978ff710e20fac0ec40cf832a094c2a785510a9a056c295858b019e21bc5208ac29413282c5044a418a5614b464040cf920629bc64488b5115e22cc0be817b005e07d4792831d019e20a426d4351832a094c2a7852d0a5629047ef887115920d444814ac98a5614b4438819504a6153c2a8854d016a0eac0b88bbf158722240ec4a419fee200c339c1730ce618ba129c195016a14b4295858b04a605640b58b2d10de3f7c3f888010ff229040008003005e32545628fdf0ff20dec3f8886f10ee0aa412283f115863d5c2638f3507e60d6c4f289ed1512281c52d8a7510323bd437586ed0e322b2264ac87702d60dec0b4816d00520564296852f0b162b1464e85a10b46325434e8688993b0aa464e8ca11032123c7754c958b42168c0978c950d1132861548c9d103229ac54389e3134a0d6c24680ec993b1c64649cf2501992906295852d165a3f7c3fc81950a8e21bc43b87f104a605ac1bd854d0e260aa401481590b16290440c88170dd61bb438c88af193a328464c8c9299433f7c437824507e205f456189b51eae2a1c2638f3514b22b2264ec6cb02fa1994185c30b136d32661f983f5185f0c3417b4a41948229ca5dfc89905a60fac36487d10fda119c6af4b2d84a605a40b6816b005205640ca80b50a5a14ac0d58bbf039a2cb44388755185e1aec29687270e2a158c4538c978c521a22617c87110ee0aa43fa837b1132240c4ac8955129a30bc0fa8181136a26fc5438a0713c629d41ad88191d621c5c38c9062985f0dec3fa82a9192e30bc1ad89eb13da28e450389bd14ea05f440c802f0e3231e264bc37b0fea0aa41d083a3055618bc6488471005e0fcc649c17d20d60d6a596cbbf039a094c0d5816b055205a40b6802902b2065405a87130fe220043fc837b0a9a18bc34e8b2d07460aac648802f02fa26d454389e30c5a0d6a648c5830b092cb61bd82a90b162cb4150829d192632441ad89eb147226f40be802f192b160c0634c939206137c45a8a6e9923123c1fa8c33191b1b2427a4c89937e281c53a89b5150e29646444b2d86f60aa42c58b2d02fa26d44df8a87140e29644f18a7506b630bc644c9031f1221fc40c4b2d805e0dec2c58b2d18f222ec61d83f514de240a63ccf25187b3e342c24c3b8e3241fa5dfc253035601b40b582a902d205b40148159032a02d4296852b158a21c43f888010ff20dec5df81dd07da0fa4617835b13d628e44de817d030200bc0fa81f9165b403c2c284750d3e2cb2617c48f08f230ba5dfc7f906f61aec481854d0d9e2b1403681dd177e21fc1f48d6084a714bc129802a958b01b41f881dc84a714bc2958253038528f6000817c84a71ca42a64195816a14bc295819520ea094c1d5816103860714774802b10971af408181eb04c51ca635e85651479094e296852b04a63f7c43889030eaa30ea129c52b0a5a30f42a681950ff2200c562884b12061f4435d887f0d9218ac36f8e7d0ea61ca43f687e5067e346448385a111f640ac129868907fa08340f94ac58a5621bc2968c791589321e1b88ff4990b287c53e8a2d0cc92b16642852f1dd22b12642c195043a153464285650b561af41fd84c6990b040c0828f34990331e44374c3d90021f6c7ef4a8b9eea031a0cac54d0a5614b40ca8ff71fbe1aec2978a8a952b3e3417a4a198e26286417c41958a5614b454a858b016a06541d58c3d10de21c43f887f90e261c3476188b50a9a29be43f88ed0d921f444a08a9715362a1c53e8a5914de3e2440a4c7987e22b0a61ec755152a30ee1a88eee982b1c8477d4ab7890e17ba0caca95016a14b4297852b02c2070c0e281c90d7a1b3426b8ab7158612e42568bbf1b4e0d3c6a08f99032a2f8c0fd9020977f1b9c2f74ac390de3f7c3aa88990ff12ade26b86cd0d7a0fd427f8ab704c6167437388f31b4e37dc4548418956f1b3433981ed0dc6369a54ac52b0a5a07c44e780b5156e21dc3aa8889152a0eac4818fdf10062b0a5d3c0e901da0464091811f00de17e410880c496330c1c16f4ac98e1a1c4c19082e10f3e1f1c3df4ac382be0ddc3fa82a90a5a14bc2c5854700da076c7ab8ac307e60d6c4f289ed1512281c52d8a2b14ea199440c88170d861bac3768719115e153481d87c70fba1efc19082bb1e6a0b7c35e82490612241a561c4c70d7a42f47748ac3158b06140154ac38aca2ae63158688952b14ac29681f10a5e05840e18a9504aa07140b083770322)) (q (ReplayFast.packedGroup 6 0x42063aa83e5112941fe190807b05e940f60fb80aaa04b0c8417d82f2a02b0b4c1ea40a38146153274ac8d109ea25fa3e1c1e7083100e603d80c7019600e418082de816b144c54840a38f86028c2a88e9501693dee47d802a9d2b3a541e449299e560bc23e1c0a30f86154405a83bb1ed60f3a3e1c7c30b46168449480a30ff202d41d4852d0a56162c2a38c8d0e4e1a342b587cd207a22047638f7b202a4094826c6990b11409671f86551c9140563e1852d014602d4297868d1d8e153c28990149ef71f343ad856b0552176c8128a1b143a0c845438a8914b2278c52790650dd61bdc3c082fb05e23bbc1f98f7aa07b1f3436487e50e2a1d8c488904c9ef705741ae4c8d8ff223b44798c8c8f8724a405187f90a5a14ac3e18eeb0fa21c9c3648c150e2a15ac3f285630b5619ac35785891c851f0e494811f01461fe4296852b0b16151c191868d0ad61f342ef8a1b150e29643e187c1110223b44354eab950e2962494c0a3016a3dec49485a30b42028c3fc80b50a5a14bc2958eab110221ac47e8551007601dc77786250c5240f4344507980ee04bc10380c6a07b00ac48d8168a02b1fa419f834b1d324052755c9291d561f342d180a30ff214b447987e50d921c9c55b8e81207a2442826ce4d20c23a0205cc07706420bd47d58077201e2a8c20c810d03de02e42eb5047a01e0bda3c7c78f13c940963e08d190bb5405608681bb16593e3e19f87ec9253028c05a89291ef70f3c1dd85511ed707647774f698ac63eaa775c7f91102240c4354eab8a5a028c3464e9592363bba494c0a30ff214b4295868d0e4e24a44358e9511013a96357906092531aec4944e958f9a1b2447987e512521abc35d8e80925316ac2b189289a33298c64cca3914453236440886a9907236c26d40a38146153259ac33906652c763fa82a906ee3dea3d1c2350363047407440a3816a14b42a881b11d2a028c1e187a3166a320c48d852f1639320e0fa858b008a08dc038811f01ca26945438999161e15ac7c7802f01552cd648d8210935f011484047a3816a028c1e181b10aa214b429785470f4626bc48d8b1d9dd2427c54849af8b16011411b8071023e03944d78a07144a2c3c2b587cd0bbd2c3e80c8af99df23c3a3d1c0a31d2a06c42a880b50a5e162c2a3803b0f46246c77047a387860ea402282370f46056c0cf89c7138229845438a21135626d403d802b06c20d94646908d131b3b140be47a3a13e4082051ce950362153c2a880b5075214b429782a90fea057c68c83cd0776028c2d085a3049226343d189b306ee0d644f48a61133e0cbc763810d023204e416f80410d3a2a440f1822b1d2e15ac7c749b383ea2c3a3d1c0b51d2a3464051898d049206c40af87f505520ea42c585470f461c643ad87cd0ad626cc1bb88bb05fa0d647b4877e9367137c4d985df0bb6046436182a493670aa450d8a1d150e2a244f18a4f06b20dc47f947a3816a3a5468c83cd0776028c4c681b102be153c2a883a90f4627ac51c89bd13660dec550c02f02f926ce2d185a10a5a14bc7748e9715212636124852f00ee04bc258c32f0219028e0d8815f0fea0aa474a8551016a0ea4258891b131a047c2b580a321763e3c1bb89b31339028e28580a289771fd4154835906ba0dc41bb83f309be11ba051c4b1016a15440d88e951a32246c4c6856b0776057c0518f6d02a20b3427384bb06ee0bf41cf8c8289771c643fa82a907520fec235847106e222bc25d40a3896202d42a881b11a32246c4c6856b023e0eec3fa83a915420ddc17e80a30ab62c72550c0b50aa206c474a8d190962246c4c6811f0a9e137c2b5819114ce1f343b38b6894cf0fec235498d896202d468c83bb079a06c40af8e950a9e15441d4850b042200ec38c87f5055226340a18fd705be0c5c1bb88bb0975263601d86aa86230c5c18844b18362057c05a83a91d3e299c0c78e9f036202d468c83bb079a3a5428584b08f471fd4154835906ba0dc41bb83f309be0c6423544b1823e40642a78551032212c47a18f6d1df21e82258c7f50752028c1bb84df063211ac23a8ef30962326415240a382be0aa41ac8af9166a2a844f480a314c226343d14e9f8a5a14bc6494e9b82860b7a69ed02501c934660d88551016a246c2c580b5075206c474a8d190a5e3ba40c28a909a33057c3fa82a90a8e011411b819f138e270c5308a89144226ac4f2909706b20d74774837106ee0fcc85d8c8d00e23462646c07b201e34f4646846a9d330b1416983d29d2f4064315902b1002411a74ac1b10aa2366405a4e939d2626da5e7c7db179d36661f181da9b2f0114038904d0809363e19e81549ae3162c3e685da9a8304640918d3f80ee032269ec585018a15a408c85dc86230c4416f4d379e4a04bc0638d338d3a18ba18cc31306320b7a695c8a311d1349e01d90209a33047c072497d8e321fd415483f5117625f41ab4b0fa176085c01790a6877b1abc85b41b1816a0f241e78551075214bc0d681b1077a346477481c5152208d481081230d9615ac0a78b13161e1abc692c6930dc10ef605a81ad07920ea429783bd038a34660ae909706f627ac51c89bd02fa00b40179020877b02d40d881ad079e0ef42a8852f03ba1b2c7748d191e4a16040938a91046a053c7548b129a3302d41de855103ba3ba40d6852f152202d41de855103ba) (ReplayFast.packedGroup 6 0x3c0c10b4c0b937e18a401d80cd00ee20a42d185a10e4e153c051852d0a5e1b84605882d02d205840b690ab0d12229c45588a121fe142c80a50ff84aa03fc0d684cca02b03240638767044e20346a0c21d2075302e06685a3137e18a437086cb007601dc41487cd0a9e028c297858b0a8e23dc1d68fdb14c628e45118d710bc615a46a087671b2606b40154829819a168c2d089bf0e4e153c2a880a30a5a14bc2958c931052302c12181c3038a073480a90510c5200ac03f90f9a18e189438a875d11f54146121802100821e44194c1390652043280ac3d5065a3b1c60a8ef9021a0bd43fd829d05260c3448a81fd131d302e605825504d23bba414c72702da18a44144c0b981605847748a9098170eb43fb82a902ba00bc0fb8ec714160d744f589bd947226f40bc482982d2447c8554269a20a070a066c9bf01461cc4296852f0b16151c06686af0d7a1aec13488290f9a302c08f80710ad6177c7778a1b143a00bc5438a8914b2266c83280ab016623bc47b81f511a24402605c50b0a5e028c2a780cd0d5e1af435d858b0a5a26fc1348829202a00ec605880d1eae40ec4139038981701ec60550158f9a23dc1d683231a4e06b46cf8ce3067e1fa2414c54f0aa2151c649811f00e220a40e2802f0bba1f1c7a190150ad2177c50e8a89133602ac0fa81fd09be0a922eec80d0bb940564148727182a3be440f88230f4a0d143f690fe9053047c47b8323202a0a741498f431eda054419e8cf3131e2034828843118fd17764668f57207509a606686af0cf619dc33580a30e6214bc295858b0a8e1b2c09182690eb61f342f18a1b150e29644f190650f7e23dc19085dd02a615ac2c48b668bbb1fdc1548d271e3205640b0837503f2089c1ac883d180109a606686af0d9619ec33589bf04d2449477742698146153c06686af02461aec41489bf119a1b2c2a8852b1e4a3bbc7c684db0fba09a45bd8b8b106e43e2066c9bf0e4e154405187310b16151c77785dd22320914066875b0f9a44a408f856b0bbe286c50e8a87151229644cd90650f7e02cc476832109be0fec2645129819a17742a380a30aa226fc39385ab0aba3bbc88c85650ac6153c296803b181644a4895c297053e031a894c715103e208c8908f5712fd302e3f4876702860322066c547014615444df87270b56157477791190bba158c33786850a9e162c066802f023e01c460586c30dbe23342b687a50f8e0bec2f18a1d1512266c893c0a903fa0c32605c11f1dde091439381cd181615b43d28f43068a1fb47ab82a504560c32066c0cd0b5544662d585630cde1a143fb87310b161b2c09186e1224a44643e685e31436287c5438a7d14b2278c51690651fca20e48775125824607dc0a98225160544662b2803b223117764df85ab1dde158c34180a30fee1cc42c5854711ee0eb448a91251fb629745318a7d147229ec4f38a23108221248778655023e15ac2ee51258aba158c4df87270aa2028c066811f202a3d0c7b687a0a02b0c8c1d688f7168e405459840cd8aba14b429780cca2470dc40be51218fa221f43648e7ca23f1d74344511d9eae40e2406c7d10d92203288dc7ed119944662b1855d1f1a03243d0834b02a920a63e886cf11de3a044148b8a8b0f3be42c3511794ba291653e8a44a22343ac4ff501585664054199510d832220c269bc8cd0ad926fe05187f70e62151c43d911106f6444c4df83a92102425c4f289ed1512281c53c8a2b14ea21047f2881711da23bc4578f5712f21b0c33249bf814621ec888911306f605742a785510fee1cc4297852b0b16151c88682550386008c014816d222e073444a8d37005e05f44da89b7137e2a1c5448a0714b2278c5158a75212e199433080cf102e1b0c364883d0dda22bc7ab87bb0f8e25fa69bc12f1a6e04343ad87cd0e320c843df80cf0996297288bc6cb158a07741f48d610d2212f2886d111221a05b488ad1150b5619ac31751158cde18ba886c52f0a56070c35e85132219444e3fb873111ee0eb4420907b212d4446051887b0a5e14ac0b08ee9221242040e28a91221f1b2c091910d0d5e349c0a98b86a21b16ac2b2802aa2133ba40b091090385442e18682f4a2131ca4015510784121a22882c3b903b9440e03880aaa20300bc05680b305f60fec26f8470a1ff3d5c4bc50fd9512266a87dc629218d43e609186cb03ba2b141698155170d43de35085889ae31b2c6b850f58d961b846c44d8d875e18dc43d8d8c8d2b1a5436f50f384ce05bc0f6836ea1df01ec0ae82a906b20d741ba83f3208d43b60fc82769dbf1ffc76f420b8422082c12f40eb824603aa69ecd3d0bbd43a609190e584620392605c8cd11b621f436486df112e43940fe82931815439643e86c90dbe225c5c345879f1a161a1eec2db03b90f5e1eb82c707b942ae0b4816d21561c522c3c72111b2161c3d250e391b620c2870d0c70e29437646d879e934b0dc4235421f8416087c344414f805e01c408f887b0a8e053c022815b0c6e19845148a2b150e2a244e089a5136e40040d080e702fa08bc190838107f2137c261414f823e3b640b58245214e053c0ee8ac507d22cf26c6cd8d21b30fc444a50d78c5601e434450d38386212c0e250cf8ad207d405550c3875a057c02282370c6e0394859cfe90351429e1b8838107f23cfa84cc38d055d4226207880706dd))))) (q (q (q (ReplayFast.packedGroup 6 0x68447688f708163d5c53bc3a9144308bc26347678c6e1f34774909f1e2615942d5866b204215ac08f858916ca3d0c71f43ef8c6e1ffc393818d0ac616ac35e86bb1602224c20581d507de23bc510440f86521f343ad80cd01461cc42c585470c6e103c3f9871910f619845148a2b150e2a2452c8a7714da419448387bf1ece204c47688f706420ea445d83f9043a1312207c5a3014618dc2a7855106520334296852b0e4e0634777840f11ee0fbc4538914881f14bc06683290b42168c05186371dde14b4393818d0a9e15443e6852b081e3b1c205832f18d60bc42b587671927142c71f440f8c6e103c45383ef11de07541248a219eae177648d84c687df1f3473a87e905a60762194c0cd0a5a0ca42ee901907de3be438a88092229272619e815087df14bc05180cd06520fbc0b5852b0a5a177443d89ab9dd24424840910f03890fbe19480a30e62162c022863714421fcc43d83ef11ee0ec411b8323108229fc5408a61147226ac4e48f0901d90fbe19480a30c6e28842a8887b008a0334296852f0a56162c2a383ef02b619845148a87138206941d4814f19250fbe19480a30c6e28842a7855110f60334297852b1dd2427c01585650e5216ac35d840b1df2349c08f8d89064a05445bf889521020fbc2634d89823e21ec17984cd1eda42045bf4329819a14bc194816b016935fe53e8a7b108135c67638ef9064e0c0c17a482d84aa3b62194c0cd01461cc429785470aa2153c31b832910f635fc8388f6711da23bc47b83a91ae220b4469862b0d2207547ab90d912f120b62d185a1032636240ad8661214e28ac54489b702fa00b4017882c9b13168c2d081931dd2189c7bd4d7f90f618dc518ca81147228c43304d718eba201c20788c31adb23fc4564329814640642a785510b461684066852d0a5e14ac87c818d0eba0ca41d483b10c5234f63ff81930c4a0dbc206868886531d7431b8d890c521ffc31b81930c4a00ac3448ee900820ca447b891512363642194c23f081a0dbc19483b298d700ec314819300552d361b889c496830e1c0ec4aef950e29da510c0cd0a5a17724f1c69d018d1e2e16d81d88bbb1ffc60a44bba15a297a066c0a30e62162c2a382a90fee03340af83af09761d6c3e685dd008a1e2c2b5811f00e243fc55b85df1a7a286c1178a8714b2278c83289070f7e0d744768f5706423dca3c5c0a3019a0ebc25d86370a9e1d6c398852b0f1621ec7b38a7f14c2291c7df8d8d21022bba3c5c5dd019a14bc3c58a210b552c0647b823718d5288669385d31ddd1e2e066803b0a5e1a1433e85651dde05cc01545dd814603342a3815f075e12ec31b85510eb61fdc15487310a56162c2ee856b21fe0cbc3c58f6714fe29e45308a8914be28844f29065120e35c41ae88ed1eae09247b9478b8ad6168431b83af209a3bbc48d8d7e8bbb028c0668547075e12ec31b87cd0eb61cc4297858b00ee177443d8f6714fe2a045308a3914be28c483287bf224a23dc190812f0f15177605180cd075e00ec03b85a30c6e1544297852b0c5217740978b01042e2ce680780c496030ebc78188f707ae0fd46c881051ad917766cc90f48977028c06683af02be1fdc15487310a5a14ac2c58e9f0976011408f80710aa2153c31b85dd1ece29fc53c8a61151226ac4f280e706b20d74190837707e6209677c8821861a0bca2eec58b02be0ebc08f8ab700e2430c31b882111b6137c41285ab0d5e1af435d85dd1e862d04152891b21752096390811f0ac6157477787a51eda246c5a04821823e305441286af0d7617747a18b7b0d9223347ab897917022d34410842f1671209608f85ab0d0a19bc777882503fa08ac7b68b00956f08c46cb44bb814603341d7815f0fee0aa4398863721f63d9c53c8a8913ca0d7425d89b39d8e282a25dc0a3019a0ebc87d87f702be0aa431b87311ece29e454489e506b20ddc2a3887b150228e4518912513660d741f983710b46137c25d846b1de61e544478ab7224144963658662a1f7028c06686370b460ebc296852b21f623dc1eb8d91182a1fec48a50fb8b42168c29690faa1f340642d185a100fe18a487c511f89be08241fe846ea12b0aa484a50fb9df23054763832f05f2104487d511986ea44160fe81769d930cbc77c8ec893f72a1c4fd50ab865e3be47ac505194c226ac0734d899b321b2c87a86911b113c0e12484b093cf0ff40f949bf85520dd40fc90a306b1241e39887d1105323bc3dd48258e4216ac48386830ac615743d087a50e2a233446d882511de1fb44858375067e335a082c8a912290336051852d0a5e14ac2c58547137e15442a780cd1052279c2b58f0321fe0cbc082899b8486008c82881c2820b0714121856b0f9a168c2d087270b1618943148105023203cc2ef8a1d151200ac4cd8169215602cc34488a71156440626f84c8820b090c08288fb80520432082c2430b461684015810500fe23ec8638715114e22ac26484e71eae0a843f4880ca1ff1f343fb873111ee0eb47ed8a5d14c629f451c8a7b1446212442090158caa176a781c82913ce15ac4df85471ae2287c53e89b91dde0574605c02f1e2d279e41487cd0eb603344df80a30e6214bc2c5854700ee302c121812f021a0c843df8a5d14c629f451c8a7b13ce288c197803b0fee0aa439888f7075a212442086550bb615a477780c702ba) (q (ReplayFast.packedGroup 6 0x332649e8446949f2a24527426984d239d2522c8ed11e627961e1886e881b0f0c206836e8ffb0f247a9824f038509a673789391cf1079e522870682f729743dd40b99dde079c3fe88d106ea230446788af0a8e162c05180b90bce05742cc859f0be6155c31285130d12443c03f837502ba162c69f9079018e0bec0fc81e103c605ec4da89b9150e29f450689f316860cdc22286311ea60fd413447fd8a8e162c05180b90bde179c2f881e71dde117c3ad815d0b32167c2f9873319921fe43fe8ccb06ea18a44f24cc98a8e162c05180b90bde179c2f881e71dde117c3ad8cc90aae1c9c665888112fe3a5441883e703b9332e39985050fee18cc23485211426298453f8ccb10ee20fc47688f71a81332e4ba897f11da08741d68f769993151c2c580a3017217bc2f385f103ce3bbc22f815d0b32167c2f9873306ea1c9c312862913ca22044ba897f1062240c26783e71d3e0fd401781fd05fa05fc21e8c09937229f44f949e5855214143fb8633181214841f983f5141e3b1c1978a8905f227943b183590d120ebc1278f530219330676390a898130aa428287f70c660d6c29088dd9e5a2792234c5050c663a1c819852088bf1c84466904883cf02e42cc859f0be217cc2f385ef0146151c0f387cb1dde155c6b2845f11ba232428986250d1201fc336846919821b3411f8209054a0fb422681d9125705a40f9446988c211a448f86cd03ee302248fc23f054919b610780c688bf151c05180b90bde179c2f985f103ce1ccc2c58f7b0ff21d6c3e58eef1aca1c9c2ab855502ba16642cf85130c4a18a46b4802f199220c443b888508be332c660891d0f76297453e89b902f207d44c9847288bf162c0ae802f03b23d4c7bd85990b3e1ccc33686cd0486117c48e87bb14ba29f44dc817903ea0a942788ec7060a359c086445f9c962e3c639809d181e117c22982091bf23714344892b08fa1f6c746466d9cfe357c7218b85013a302422f84531be636fc48f834f0cda3a02664c395105643e46658cc1125e2e34724809f199135a603b8d3f018e118c10b8ac51061359e19682de99833304721809f1709332e7258b8f013e332a6b2c58b0f961d6c45b83751ace18a4413882f11ce35946af889f124635a26b3c37502ba1ccc2828e7f1ace20ac74486551246148481b90ff82fa427684e8a0c951701dc01b8a8aa06b00dc81a41e7817216642cf85f30bce17bc051858b0a8e3bbc0ae90ff118e236c46c882f06ea144c312868903ce443e01781fd02fe26d45438a0d066e3d4c0b48a9083cf01fc82a9079018e1b340f38d3aa2133e3476450ff8e4202e42f885e7209143ee28280491d420cda87cc45908c601b40ec81dd1f7d43d61f490ad85560e72840c037043e031a837c72120933be43ce4fbf84860a927c1c2a90dde0d6c7accef91d8e0cbc7ac4f7b8e6614143fb887d11de18cc41f8f390a413dce15483f507560d5274fc39d05560ab469f4d8983f23bfa6a7c3cf10dd27b64f6906f0a4934de88b87ba937f3a04745892f1d1926ae0ae89be8173028c4d580b90ecf1d4c3f4830f85aa156205cc9ab0f9a1d9c3fc80a30e6614142c58547061e22046c486310d6a14842d28a0d14221a0c337867d0ac615742b28a8714fa192c50d8a5d1ea6419482488ed064202e436186e10bc6090c69b40b99dde057439387cd0b163dcc81c882f11a23e2c6a78d5f0ad61b2c05c8f569b131d9c187806d014622046c487f91d3d3dce399883112ea0dc4476906514ba29f450889b9147a1492033c0671d3f1d3c2ac430f81461c9c4d587670ff2366429787cd0d92028c6cc87330a0a162c2a386310d6a14842d28a110d0619f42b1855d0aca29f432587151c8629747a9830f0ad6412403580b9064209540864d998d5e16946cbc66f0dbd34de08c810c8e9f1d3c39c87149357028c69b87210ece028c4d58d970d6a16942b1855d0ada1e8477788cd11b61f4436483751abe3c2c155830f05b20e726cbc50b0e42028c6cb8881119a36243ce4d97814626ac3fc852f8a5e36463aa890780da1562297c0a30a5e18d4483806d061d363650d85e29b13158c43986bb0b49241e43588710d760f3c2d2868312211d9e0518767120e1d4c3f48a4385aa4022483c58b0146151c39985050c6614845088a7d14ba1d6c4838a0f1512290c74385b10f9a142c6adce3f0eee39cc468882f1f16356a68ccd191fb51d9e05187671a6f01b48044b019df21e947c6830d144700bc88c47678b62028c4d587668b631ad42d849ab8d5e169433785630aba1b7c69b4767814618cc77c852f119a142c2b6452f8fa21b24734452d8aba1692051c0a30a9914ae7958f3e881f0fc40ec43ef88163cfa194cf83029f05ac1e080cd88160dba051c0a30a5e162c2a380cd06521f341f7816b081e053c47b8fdb1a4e298c2b5811f1472288c2ef414f935614b4066852b0a5e028c19483ef081e1d9c4e0855102d6162c1e08ed9029e1ca452cc03b005526ae051852d019a14ac297832907de103c3b389c110f605ac4d549c18e4e06323b3c16b0f9a158c2d5866b0d7a1aec76c81c31a4e23dc19183c50ad616246828333067e3932207c0cd07de05ac29780b487df0ca43ad80cd01461cc4296852f0a56162c2a3840f008a18dc2a8854f07de21ec3b3815b0cc228a45438a59138241944839001034a) (ReplayFast.packedGroup 6 0x15247804f719ee225fa508ca1104a9211e39888469dab0bf476a4efd85523bf27e0c8bb1f813eee3fa8fba9ef701247bd46d18e421b42414c731105139be17e8e6e81731cdc05c466d80f219b2824c15f1ee50c5e01e8316a04f0dec8534bbf8e322efa646c8f71919324601d8c9098f300ec63c436782d60d9a7d2c03b1f49171628285c4a01b058c8064cc38d7e43521efc3df19853ebe01d8fae9f9300ec8134ed180923b427b2c03b1f91186e284861a9e8b0cfc7a2435b85520d6a294c5050a51149e28285268563011c7b242a7854e0ac2291c5050a450d56154835486b30aa41ac435785520d5a1aec2a906b93b8601b8ee0a0134024051498b8106262a1a6c3ab069940de8078584a06719ac2c44f7b82be0ebc7bcc63903491b4646d86d09eef021417c4f719bf237d449c8dfc9ed3134c2504f558d1201e48404f2d8d6a1aec4354f218eaa225a74fc11d0151353e03d82f69943228c4734b4187be0f4a509c8f11081231e46388d90d1128367aa8a0c9423056c7ff499f84860432290c9e908bf29844cf43dd87ba1562228c3af065301247bc42b98fee0aa439b815f075e01244f6835c80cf028c2c585470e66019c2d48c71008e17bc2f385f30be228345088a13150e29f453089b513de26a452e89c708be1ffc3938eef0aaa155c15c832900e211443ad852102d60f241b7836b029e3cac1f9837106460bf40fe874381da1f14245843c8a4300bc3ff80471da2056c11b840b12f60dc4882838a88a31ffc290816b07920dac77c8c150f421cfc22845218ffe011c76882371df2305420587a10e7e25ec228c3031e450ca615c8eef0e4e1ffc01d8ccb065205ac1e4836b1a4e01ec02b80c906023c8a194c75b18e2284c53089c7142229f452e8a0d150e28a402387330b163b4431a9001046e1974330887719421f2c49187ba85733bbc39387ff18e2284c53089c7142229f452e8a0d150e27bc399858b1a9e0ae43ad83290ffe011c7bc83a90762102c5a0836885731ffc228816b1df230542b687a10e8622bc46d82fb05721482228c7ff008e3de41d483b108163be460a836f08a200a417c4d4f9dde1c9c3ff8c71142229f452e87330b16332c3ad8829065218cc6388a1314c2271c5088a7d14ba28345438a290cc221dc023815b0c7240046508d41846e3dc2650c7330b16102c7ab903911da1aec3e285af06423da2414c75b0f9620a24c2c2310345211e43e88ef108d117e2a380a300ce31c45088a7d14ba283c5448985141a2a1c51489b50b5217c42f985e7008e1ccc282858b0552117c3fc87271dde155c0ae8ca11a82332c35581f51d3e085c0c083711a9e2204771c8d11061353e3ad85470f961b343dd865d11da23cc0ea8ac50c62353a74fcc71141e2a241548505008e2614777815d1942350435581f5141a2a1c4da837503013a1e4818d4e9cdf0bec03d80c89b130c8c6b4c7a30389359e0ae8d889acb1f2c3dd4ccb9df23e343d0445f8552151c051806718e2283c5448985141a2a1c4da85a90be217cc2f385ef008e14142c58eef1ef6057422f875b1942332c69e8d4180e23c82665cf7b11a2332a69ec37500f6031c0fa8180994300b401d8071003902e63fb8639075e2122033c0b90146019c35a8b2d02d63d4c05a4b2d8c3a192a290c1fd02f70dac1b7837107e61112033c17b0eb6019c05c80a30e66162c2a3852111023bbc28987fd00920cdc5088a1314fa298452e89c71da23de41d4886f11da240c24c87c494871054344452182f6019c05c87ff01461ccc282858b0a8e18cc2908a0d1422284c5438a7d14c228a452e89c71dde2cb446788c10c4a20bc52190650b3e16640c98689082a0db2596c0b900ce05ec2c5854701461ccc28286330a4228345438eef142629844e38a1114fa2974514875b0c52144c52190650f8a17bc2f8859f0b322cb40248ed11ef2198424c83a910ee34f447f8974948718cc47b882d00923de441c866082f7142c05c80a302f61ad4650417b9dde019c466872101721ffc051858b0a8e05ec44088310a260dc41c587fd0c6a012419b8a0d14262a1c53089b51452271c0c0865d1da207d40fe826d00ee103609780c682f702e43ff80a302f61d4c80482c90e8630520bdc45f00cf02e43ff80a30e6614142c585471aca019c2cf859902f618c42908a1114fa2974521875b0f961eec47983c30c521894325816b211210343444ca18c4a144c3258b2d82d629167a98a909487028c0bd80b90ffe3594033859f0be2179c30e864b079205ac1b5882f20dd24765098a61138e283454389b50092056c7bc817d0a5f0ea4134c37106d505ee05c87ff1aca019c2cc859f0be2179c2f780a30e66162c2a3855704d21d6c3e585130ffa18d419b852f1422209c53e8a4502f51ff61e4816b1ea62cb40e1452f8f961d6c3ff87331ce639a445b891d071635043dd42699dde1c9c3ff86290c4a14bc4e0856d105e231c41381930d1229141b582690ff914be3ff875d0a5e064c344888503b21ff2134c8650c6a09a2297c70f10e621c465083c280cf028c29786b50b4a19f42b185650c96019c0b58f53005514be52180a31b3214ba521c0a30ea6290c3f64d6581461ccc282858b0a8e18cc2908a0d150e28a4771482d9ea620b269bcd370e0d35063998a5d14fa2844292804902d60d424cac9950039))) (q (q (ReplayFast.packedGroup 6 0x3d9c83884910885464628c870d102629248c7c9f914e9463684f8ee9148a00e41e0814f08161c3479f85191f3215a48c4918711760bf438c8813015e462e4d18a74a31315242c78beaa0db0bec0544f019d960bdc1f984a0800b00e439b80490c723ba47809187000a01c408e82310b26460a002c71905fa1cdc31c917303f6427c836800507523c6c2058a84800b18e402487f30e6e14147b38a7f065e1c1c00a8004a30f40642bc8518a2e70ec4119917f1ecd3c0639b854922e63c02002cf6714fe2a0422f8f9b03460694117800502260464054518586e220528c1c529200e03928c0c5930a5145fe5408f9b034545f64f88812a2f73ab40634269879209a28bcc6dd0ad218428bbc145019545d645d8812a2e728a48188526a2e318cc573516f9ec64322132ca3715390976132867b04b945b61c2838d05bd411e03d9046a2d71a1c48851698786459e2058f94a2cb27e452b5161868213f28afcff7213e0e147d9836aa2b73d4c12187eaa2ab401c638509388160bda805ca3513fd3c2603b87ea9e0f0c84117811295cb3c1c517c5691cdd23ae79c852691c714a450a8a72880723ac33888e2807300dc77781871f7a00e40218b2f00ee011c022853f0a82190c31e86310c8e1c443158ae5080500e601b8fbd22b628bc784862b0c4e1cf401c853d0c8242d27decfc520161c2c28c4f09a2b628bc39e854100b6013c0128ff7006e427c2bd85190e3e1cac784836b076e051c06483450c253c262bd8037070a3e647eb8147018d00e60c38eef1176456c517873d0a82016c027853d0c82191c31886270c561d6c8aa8719006e1f342c880390a3215a47e2877d212629345288323046e3aac83b902309961efc07686f71e12206c1b8834c807316443e680250c4e18ac3ad80370e161c7c28a900b21260c8c11b8039134e293c3bf82fb1cde0bd4766c33d066500e607480eb023208440e88038945f456c8aa81871dde00dc3f9887b0e622b9c5728f7520223b347b285190ad215ec7de8a2f14fe197c42286cb1b8207127dec7cd0e621d6c38c8a3714a64194795877d11ee3f02766d011213e1c24386854106d63ef402d8f6307c60f6a573c6310c6e3d8c29f4ae590f61fcc38c88bb102629c45298a6b15de1cc4315875b213e41c442288f7075242244748ae50b223d947e487ab0af61c34012877f06d63e647664ae595ca2b9c383452f90f61cc4297515b806e427c8ad857b0a321c348a38eef030e45542c9803722b615ec28c870d22be1c2c80586270c56427c8b09149117618d472c88e90cf21a1c849826722c708dc62f51619dde061c8aa8593006e456c2bd85190e1a457c385900b0c4e18ac399909f0c6214a450b894522c20f24322836b21263e6403d8ecea2c322ec8ac864b11d21ab435c861118c608c40a2515f8e661c643f9863310f614a45078f3713e229fc4099071117623dc7de515b8e66455477781870e32455c8ad82b10fe2401452e8f7f0646053a8aec49d1899456e31a909f0a92163c70786270c9e192c7fb86b9189a08dc1e186c4a2b319e433f864aa2ab061c01b909f00ee3b848628b2f009645547fb86270a763ab42bd80c9018e146430983451f321c7c39591528a7718d439985490f9a163419b8e0f1c264014325853b0fca297448086ad189a41947bf8e11093e0c8436583c30c09455677080771dde061c38c80370fe645548abc5490b1a2b446a0452f8fe621142978814a2ab3ab42bd818f018d061e7928186a2a70edc1b55151a0aa0d6a81ec1272079453e763914d9e560c3477c82f6a2971cdc76d514987921b128a3d01106a129f6038811d14f94396038811d21c9451677c840b228e0bcc3d083250e4a45128a3cef906060c248a2d09f0816450e1d98f3f06de0e1438882df06560be48a0c02505753a9e3fa83771d4d44fe17d82f4a27b3be4763913b865e0be289cc15f075e0d6289bc6311db544d602386351fd544ce3fa908ea263204c457903aa25f18d439b83af1ecd44b63ad87c4a2533cac17b511782ba3d3288ac15b0f4d443e20b8f94a1f3427c7fb81f521f20842882c321152943e60bd8a4909a20f0a86bc1ed04c13a9e45a88149a831ccc3ad8a8d8a0a405c29249ed82be01244f6835a95133cac17c4a87882e0dba536c8f714d92a16389836e94fb08d40724a7b808e18e46a04a6d87622122534c7a10f3a0bec457844494c33e7c1d68b1c94bf3bbc837816a948f02a452380aa9493110c22383f306e20db2523c2fb0ad21e8251cc4f51e5611ba503c2371da128165038a0493f3281c4fc49db940e276a00eca390039276651c89d8942b28e450a470794c21c1a51dca6114750a9e53082a6946f298452f498994fa2622516ca7d145926e653e89b8946b29f453d4a2795123a9a30dca890c3527c65448a6c93c32a244f849b7951226da4c0ca8713010b0653482c093232a144c849cd951a2732383ca470e0d277e52487068cd328dc33449dd946a19a230dca270c350b064f082c09323277c16042a793ba0a9a00ec991003926264c4801c9303260400e4a9580f63be454a50d5916e1f343f288e71cc5429e7b18fcea12b1cf47e7c54301461512273c4e71f9d2c060ae8b00862300dc188499b803e266a767c57b1d9d11a639b8468956f047455b508182ba425283cc07d21ad41be0ad81789e03) (ReplayFast.packedGroup 6 0x88434449e784a2279a509c879142545ce50b894501cd36c61e78f5304aa00ac0e1807f0c8a1a2263ec23503892be6366866495cf0c9c08b40398dba185a002ceef15f2001401c909f0e321d6c63e87f30e622b9c43d8db111760bf4774905b1cd61c2438685411c463d8c8b9840a9cd71c6428c85691cd61e12711c87b0fe60db41b783710752388c40a517d8e2239da8b9c7310fe60ec48b9505b80aa2a426d8cc7d10f6001457387310fe62be438c909f20223cac8a38f3f0e220ea42a08f671ec629e46d8917c98fb2be438c80050072427c7fb915f0e7a45a48a3853d0a8222ec17e86310c8e0094021804f00b6015482d8323046e46047eb833323523c3c63e82f1115618ac474518185fa22ec3ad8719230233fc3c2856b22ff052c8bf5181864601c445d8a4d149e408c54c80e30232047c8bf887f0f9623cc2698942a2ff1b743f18616a2e729b411b917ea2c30d1417a5147a13e451a7c9c64d0cd619dc2c4851895f32be47774f8591ee1c844e288cd10fa24347194e2190ee20c2675c73d18292be60028039213e33ac7749019230e14642b48af915ce3be421d840b1f2e01c408f85911f0a00940218f631f260be40408e209f0b102c002909f0a821c440c8836c88771cc443d88f720e229fc53c8a370116117c4f8843b00863d8c02a823700e2047c19180e288771fcc0158a9100de047c2c8832301ce3e140008819102610ec055515d87820dba8a4cf5705492be680c80050e7a2be273bc87b0fe60db41b7837107522064711d1911ecd388617d8321015a039c70bd0231331380e39887f310f222d44778815232220fa675c005213e4044662cf2b061a3be41b682f70e2200942a04cab846204740714005800a427c8088cab0ffe0d42655c0052022427c655871919d629ac7748cc50e6e1fcc8b8887b1e563cfc1d48f6714fe3cdc4098db1148a36d602391809b63427c8088f2b1e7e0ea47b38a811f360db43898db11e363f044c290ba9b63427c8088f2b1e7e0ea47b38a811f3645cc8cc4da587523cfa6bdc62b0b11357638c887f1166204a67fc71911661f2c3bf4ceb95de3cac79f836d07523fdc39b8ccfa2e23d9a662c005197f404484f8cbe99570014808909f195632fe7fb835099570014808909f1dd240648c385490c4e45c443d8cab129632fc7798f2b061a2914831846d0b1e25bc70a4cbf90f6223c4788e1f1c661adc3244cab8e6e37040249196994725145414c8f9e22418a4a5c3c11295301611984d5094d2fb611984d5094500160028eee8d8b1c84440847f919a271210ac87f1039001684f80051fee4524002915f007245a431a915d11760bf410a84d3080611fc65e91611bdd11fe0028039009218d48ae8215080645a4701909f11761c6482d847f0da62cb223fd16909a600e417e915f2342328c64f42159c06427c01c8005009245a431a915d11761c6482d86dd042a1b14655847f21b6063c0c88c05085a357223fc03905fa45a47fb909f082e23f41b6838d08fe2fb418f447f991e11fc65f4cab8dba22ec6628e6d1bde19646558e76998b00e417e91691fee427c86d841711fa0db41c68cc509f225a418f8cbb196a1eac65f4cc585fa03746d28df1063e125419c8cea8d8b085484f8039000a01248b4863522ba22ec38c905b1c061b7417e8ff722b2328c86d8cc50cb2333c42d86c499571b7414e896f0c2d328e01c91a917db0d141a18616842b427c01c8005009245a431a915d11761c6482d8e030dba0bf48d282151946383c7108cab1b9e107c6d8841717da385a655c96912a638743d58e229947001401c80490c6a457417e909f22d222ec38c905b1c061b748d2821522b2385c2b48577194623a4267841f1956467c6da8d7b05c2120467f4e178dba22ec308862b027623a42c98e1699470bf445d91a709f246a46558bed194546a67fb909f063e1cac1c6836b06da21a417351a7917637546e58bed8aee23a210ac8bb0c6a45a47fb909f149205ec267919f17da388410a88e9082e23f46d8847f1c4546964f790310e66149a701c005007245742a4856b0b1a22ec31a8e0f1c06385c8ac869f11d1467e8ac886710b625e486dc69b11d1416e17e8ff703f6134411990db149215ac4f789f513ee41dc22f89d920b609ec361919ea2bb3ba431a91692032461c77c8f0f0a92189c2c68e0f10c621a43258e191af21ae48ae50db83f60bf47fb84d1149227d452990daa3473be404385718ae2159a8d0c4fd06920d1c30b4bb184662e745d8825d01f5467e13b81a10232004c30885690161467611b80e2800b001477748d591aa08a28ccc3a903a2068c1ed822f046e0acc029852f9d8e045a002c005038a45c429791990e3222ec39b887b0fe6427c0c8881314d62bbc7b383a907620fba8cccee922e2461c2a4858f0c4e193c70751978a4e45e679c8f668a5f012484f8039000a45c4774887b0e6e465c17e8719117645c439b919902761d6c2978eb722f21e12297c7f3149a294457784cb14da14bc8cdc7131e35466602487f322ad465e8c385492036149a8cac845107e0ea447688ef11ee3d5c122840b098d464e5268aef108946464f88a78a31b23bc41f40058fe61cdc01c909f03f600148b8887b1dd229140388047023a463426882352306163c8c388bb05fa1c648c88569015e266422f8aef13ea)) (q (ReplayFast.packedGroup 6 0x44fa1cbc0050fea10ec154811b0a0a1d6c38c8733124229ac6ae821f03ce26a41b991d3008e164c6c483cf12060de627082c086e7046c282843b0eb600143fa82a90e321ccc7d38a0f0e0e271c02486350a52164c0af837307f60cbc481821d098a13241d4822f03510dce0af8f6085830fec10e84c6843f046c282843b0eb600143fa82a90e321ccc7d38a0f0e0e29fc8b8912f1b6a474a105c07b006e18b42c287650ec6087a08dc005023645bc0af807b006e10ec3ad87190fea3ef4160873d0c4e14f42a086310c82010c027805b00aa0dcc1bb8393041615ec28c870b226629ac868835b07e618b42ca82fb072d082e002843b023600dc8b782c10e7a3ef4313853d0c821504027805b00aa0dcc1c988bb00f61d6c38c87cd0b221dfc3be82fb0ad214642c2870b0422087c10582f70462228c631437380f600dc8078f75018a1614648857b13260bdc1788763067a1a24199815520190b0608d916f08761d6c3988005075e057c21d87190fea0aa48b891b282cf01c44c0411b8876046c17e88bb000a0ddc0b38ee90eb61c641b9873d0a7a150431886470086013c160837907260e5e0af88bb0e321e143bf85690f8e183c36e9133046229ac83b81a087271c648d38a5086f31d6c38c887f1d4e268467f42c180e21d6c08f85910f9a15ac3c082c114aa020482e80ac86e71d6c3fa873110f6475c7358f630e12150208dc16700e210ec3ad8719000a1fd408d873d0c4e14f42a086310c82191c01280270086013c02d815f06f20e4c1d5823706e606a408c811d138e270c85d8a531f3e27c46ae84f50dba470c30b91ad0c210e4e77483fb0a0e0dc41cb83930b2a240c10e846505ee0bc4385832505be1f84443875688cb0bfc23282df0fc2221c4bb45958eb61c64459887f102a29c45298bbf19fe15a417d85190a131c2c17b450787f63ba43ad85071206087428485190e161c3417b82ff1fae22241dd886c8a1315a42bb856f0b2a1454284459587f61c4c3b1820d0d1207cc82090bc8a130fec038871905ee0be438a82fb06422004430820d0d12131c7e090bd0f0a32ac4a28a568a0f0fec774875b0e3222cc3e583f70a321c2c17b8d5d05f629c4529877e87ef15a48f54379800a046c39e853d0c8e057c2a0804f00860094318816700e210ec154811f0b221f342b582c1010247741b983fb05ee1d946bd437382be0c8c1d582372166038a160c11f16c63d0c71c42a78ad61f3445987e51cc6419c71c411b8e62059c0388ee908761d6c38c80050fea0aa48b8887b1f26430c0b08f6300b214fc01587090e1e1c44321863d010a021c28c85690aee1a2444d91eb118a46d419188f7075a20fc53f8a79146e117c3838f9f13e21ef43e2801b00220024283850906ba204c3b987cf0f92165415383f7117202b4334811b06b20de41b982c0a3d72efc4d08d5ca18745c4002815f008a0ebc7f18cce9f271cc40b38ee908761d6c08f85910f9a15ac7c981611ec615040158709010e47027c9c07108761c64002815f075e475c8618ab7199e0dc485d84df14fe294c7f941679dd210ec02a905b23a6150429f81671dee1c247c9873ca3d319dc2c451e787ce13f28f2c9f1102d473e11b91ce887710ec0c351e39186237482451e18e620154197853f23bf18c4536516f82c245ba8ecc237075606a28dfc3ab06b9437e0768f69a1be12926b6c8f31ed1351e7a98ec7065e095408b48c3809218d4293443b887600148df8377232e16342a481911a8d10ee00291bf06ee3be43fa8ee92032465c28c85690b0215cc31391d902c23d8c2a0853f00561c44396873d0c62190c042887b08761a2420988c320e229e44f88817115e22d46b648c391da23bc46188aca3b3406477486270a3215cc2c0856923b2465c2c88005237e0ddc04091df0e62475a8efc04502be047c77c82a90e7a14f42a087150c820094027880110c21a248ee8f3305ee3cc420883ab167d477608f807105f63db40568aa7130226628ebc7f522e2475a8edcf9f14f23d9a8ecc005237e0ddc02a85410a7e1cb439e86310fea474c8ebc87b22720ebc7cf8a79108946fe77c830d237e1ccc8eb91cd0b26011c0389197023e45cc15851d7a3a60c347638ec9000a282c8df87f502be0eac1ae89e91e6e465c8eac58d0a920cda8e9c16123a33ba452251c9875a1ccc0af863914da41ec1ae51bf861a3be400287f5239246fc39e853d0a8218c432380250086057c17b83f307f608dc1d591cf83523e841ae51bfa32e3be418691c9239a01c400291bf1ec6150429f87090e221d0439d863d0c863be41868ebd1dd214642c085730d12264c46582f3115a1e7c19f87ed066623fa8e6c3210646472e1fd82f2a3930c3400287f500aa3b1c76485410a7e282c396873d0c620eb447b884914f23e7c1ae8159238f3ba401551c5918a46d28e1c35d06b20fcc4d251c1a09a14628dfc7310b22047c02283af01ce26a431b8a351ecd46f685e81f2a37715ec28c51b9828a1aaa8dbc9a91fce06828dac3ff1ad946ce6678a7f15021c1c7cd8011034946c675680771ea646be12a87eaa35b15a417d87c70f0146ae3e3877ea10b3ab484251a98232051411880e2a34f132c8994a8b9d5a2a2a8d2c7c712ed4686361865ca33f04640895199846a038a8cbcee9230d46065188f6684431f5c44a420d841a) (ReplayFast.packedGroup 6 0x44a40778115243544a62c690191902333c82cc30d1df2418c76587229c43056c82c4ccf865212747684c8191e61f443e0830d190102e60448049000a056c399919f0c7202e439387f314da2a047cd8cce8173022405c919e999f0ec40d24cc5946e271a05cc3b10c7223dc399800506523e6c5408a6d0172211c66788430fe20e2c4688e2081df1ccc2c685c51fa24192044c0ef198a1ec40778055198a090c8f9853f0c7a190c31885950e761c443878709233e1f2447b8731000a44a43ad87cd24f602247639271022e234493c8321077e297451a884910861fdc43b838b106102263e688f70fca244c40680891c9944a68948ef31d8e0c343d282f70b0215cc4c9527987520eb4921512991ee44a443e86c9122618a436f880d1d0a1fb4936c2d3112d331677b927901de015429f86310b2a1c243e48731233e0014662926ca4f715a42b5803b0a3149de3c0926f85f63b2a936c3b111ee49bc9368a6d20e2210c3fb88d124ed49be27a87cd0eb60ec447b812f1d8e49bc468927b14da210c3fb9276a4f70ec453f8a81146e3e6c1df81a3064208bc08b526f8ad61f343ad83b111ee1c649378ed3115e29fc529877c998b1f248cf83b100aa14fc3188cc4a4df0ec447b8ed324de046493652798b2a1c3c3e4919f1d8e0c3417b83f3234e3caa93bc87707162712937c02f02b6473c769887b14fe2a0422f8f9b208a28fc0d2866102fa05e400585c706e207d405682fb08e944a643c91131d8e0c34894526d87622a047cd81a3045e0802662c6c923ea211a077c0550a7e18c42ca87110e12467c3e48731000a49b40778cc524ee06f603b90c5037a1faa662c0050e121c44318926d0e7623dc0c3926f005e07dc77992410d96473c93a816b07163312077c005233e1f2439885950e121c4402a853f0c6249b40779279035e431293cc63124da49de01781f711ee49c493a816b06a30e2c1a8527582ba49ce3fb83ad02f2212457789b4a4e31c6443d911302d63cac73b51cf90f6473a921c16b07160daa077c0550a7e467c3e487310b2a1c24388863124da18f4321873b0e1e061c9378ef3248249c493981bd01de00ac01a9242a4e701542975271830e0cf40788157061a018c75e82f708124942937c63123ba47640b587f311b60e2c4e2836b07ca225a936c8f704660ec40d18f9b150229b442187f30fee21dc1c589c5108e2342935c7330b1a1492934c3e91aa9499e43d8ef4a4cb1c4438791c4a4c711c423588af11a20dc438c87f3103626843be519fa33e48ba930cf1109b5497e1bd87f502ba48dc0bf525d8fee24828cfd19f1a8d496e2a48edaa4b3087447f83ff0991495e2a48e0ea4ab010409c813524a7073416f5251a032146434c85730d11493e10481f2a49b0fe48ae519fa33e0924907832f2472044c09d900d0e161d948e0524b930226640565249a03200bc28b81790f4a26ec17d924788be02a2922c02f244202aa921c15706260d2c3cf521f805e14642b48179243e02c2920c70f0e123c4491fc5790f3948f64dc8178a4771a242bb8518a473007c0108116a4270f0c1fc9212a46f265c525523587f20dba919c03b0af6184c28c871f0fcd486e399858d24363dfa918c32111de3f02917c32f1e3148b61fc922b871648a63ff836ca44f1c643be51f790121a228cfc00503ee00bc8fb815b233e08bc0ad922582f226d483b8ed0a33f0cbc8cf80051d8e403419783fb05e2045c38582fb003e488e01785190ad202bc910c179243f26e44ce521d936e05e290dcfd10b89486609d858d0d92152414f8e10a42f007c01087eaa42b0fe47fb915ca4273fdc1b7521187f23fdc1b4520f861a3b22906c3f90782130a905c6c90cbd482680c92078ad21462902c8790fe620fa901c3a906e20d62900ceb30042461a8ffc02f23fb05740bc51fb8a0a056c0248a3aa3f30e2c1b451cfa39e41c28fbc5950e1e40328fac87d239d45760b5915ca3e701dc09787eaa3e30ea48f7c3211e6947b63e3879ea3bb18c43fb91d98e621b3443e9067239f2a04822865ea1cf439c3c044ff89fe0b4c2804ae5916e2b9475b51c38ec61a22105c569041546ce75691ad865e044a8d3c8f7075a1cc43fb815f23920d7402a8f9f0a7e29e43188848a3330fcc1978faaa31b057c02291cea27f0f8c1ec513b8a523ce441f4f3b9e7614a2897c2490225148629080aea18741ec42450b389a212924eec7370fee0fd41d689dca11f0fc444b4e9f80e207ec74f506790fa4632820c9ad01d9403676383fb227500160028eee9f831f2c3de4f938552057c022899493bb23dc4248a7f14f23cdc7cf89dc9ec31cf47854db59ec6191c29f4d898e1e16526bdc30d0f49325626a81c484a73d4c1e7825293bb0d74006852693230c8426448b992063df244dc73d0a791f3e022815f043e3fac26f47c98e7a1652334c4dd07ca131a2cac0550a81148e45190da8a0f071421dc071023a46621cbc0470a92163c29143739322277210fc15f23b1046e1908f18800b0e5c03d80370236141421d875b000a1fd415487190e663e9c507892114d6087c8e980470b2631c415885290af6195c8998fbb1929087e00287f508760aa408d85050eb61c64399892114d6357410f908f06e50e5e08d850508761d6c00287f505521c64399892114d6420c1cb44658eb61f347bf87810642)))) (q (q (q (ReplayFast.packedGroup 6 0x3b2c78084bb89761ef2948c39510614a3e3588910a51b2974945cfe706514a261218116a50f0dc41aa52858dd61e02941c731076249fe461925fa0520ca2921c71911661b2443f87850cb6411452a523391e221f4421521d938e0ca210ac71911660852900cf53048647ca8cfc0051f9b00bc0bf4ebf82d6431270cc3ed0a0538560dc886c9af31fdc1d6835c811301240444133a2220d7208ad21d145502261d58fcd1f42425a01fc089233e00fc099811504863854393866d1af21ec4399858d0a921f34002815d0ff2313470987e509ea23444408dcd1062122c241847d06e241943c783549af300fc0998e150e4e04541218089233e480446d858d0a92313475f84f51b9a122c2418e191af221943464ebf91e61b2470c8e11061a3be46b587a49c2b045401f81330112467c0028e1524fe1ec270ac03f022a04cc04492010b1a3d4c12191f3233e15246268e1507923fdc0b5836f06d635e422484831b993856002802f233e1fd41bd8e1509ea373424190809c2b1f4443f8e131c2a35c40dec7510fd90456099803f037a0454336c7f90792490a08ac005037a1c9c08a827f02661fe401f8f53233e057433688d1110220c43128629072a3afc01181690a3215bc919923d91fa24043445233835a220446887f91efa21bc38786450d12264c4564ebf800a29144e7c03503b919b60fb802f09aa1b347638269050209ec08c8ebe84d348f44eb4115837a1c9c1348133007e02248cf858d0f9a49ec08a888120d615243658e111c2643144ad81ad035e21ba0dec269026600fc7a98089233e001493f925f00ee00ec7de8ead0af609fc33681110fd6184430980c70e12095c0838697067e06f40b681bb2466273c344525f8eb61ccc282800503ee00bc38c92730552497a93fc68124e70f247fb8a4b82d64a02340c58d0e321d6c399850505521fd452581e70712297484b906509363dfa134c133007e02248cf8005030e406401781f70d021fe483591870af2008c647927d09aa49cc4eb89b902f206040ae8268a0d700142c681270a922d6403481dd05a6055a340c005030e07dc0179019026600fc8cf8681230e15e464784d520d549de0ae87f506f6282c82cd05902fd41ae011800524fa41ac4db89d524e70a0413d8119045e485a835c179030205741e481948d03061c044858d0d014166835835a8d0300140fb85490d962fac70886910c5e1a041124133807e04cc82c87b0a39f1f1c3e58038a0b3467c044905911ee1ccc2c69276a37718cc2945059807e04cc8cf80890e664064900858d237632062c688f71902416248fc7f3075a430c84b48479286293c54c4133908e1d6c48f919f11ee0224399917124e604cc2bd827f0c221c9c36191cea4e745c400288470eb6467c47b803f01121ccc282802f03ee49fc39392730a32008c93a83518ffe0d42939c73311ee00bc0fb8517148a0564939816aa4ff1c643f9907114fe2a043838a3f003205e2423c91f233e00fc04490190af245c493e8c8f11ee1ccc8e7887d0cbe28a4577883f108e1fc493c527d8d861b34788860e923f467c47b80890e66163448f9277a0ca46ee52e900522e2496a48fc0890b1a467c47b8005030e07dc48f4c87861a265677c87a4923f45c42a486cb1c32383c5f58e110d6e1b9634b86e0807f022431a803e8d9f07d415241158f9a23cc3f286cf1cca38e472e86b10d261b9205cc99514c900fe05c8089009200140ad8733233e045493e875b007e321c48f87170e1646ec09d86dd0c22185c2b487c724fe271c51b8a5324ee1ef293fcec702761d6c0d2928307560c8479587bd05ee296c17d8a4f0f0146ee002919f0112045493f491f807e00148cf80890172045413f91bb02761b7427a86110aee15bc94288d1110225e431288fd12021a24104891ea50b467c0448733190e001405c811504fe49f401f91bb02761b7430b87c71d8e18442b4875b0e324a144e389c3146e294c7cf87bd0f020c8417d82f11e560eac84b5285827618442bb8089009200140ad919f034a0ea41d58ff71e560dbc938c1710c5d321e01f8005233e022408a927d24e21c9c93f813b0dba184430b85690af61f1c643527fa37600ec756857b201e34fa938c8ed007e00148cf80890172045493e827f24e204ec36e84f50c22185c2b487c7190e23443454c8789ea00bc3ad815b199e271c4e18a53136e05e40be81f5190d49c608a827f23770124938427f807646ea01fc005233e022408a927d0e6623cc3e5803f0e161c9c459827f138e2a741948ed110fe120c4a1427f8f9623cc3ad8a3714a61ef49378cfe807f00148cf8089022a49f4024803f24fe271c13f52839d8e044c088822f004e06a41d483ab1fee4a06795836ea4ff04ec3e5919f11e61d6c0448733146e294c3de832102263b1c125823f0222007c28c85690aee15bc5df91f98c4a3cbe34489930ec60be213fc005233e022405c81150e66012493e803f02761f2c479875b06523b441d483ab045e12647fb92170f7a146452d8569149e2efc79591f8807f388483b89d31d8e1b3426a82331e5e09fc0fa81f7007e04642bd80c6a4fb0224024919f000a061c80c91870af2323c938813b0c22485c361822f1da241dc514830d1df2197c3d2887f11b549c601781f720de40b471041158092056c399858d0b8a285c8028fe114ba) (ReplayFast.packedGroup 6 0xca28adc03f0fda0b6c3a284fd0b2a16345ef4da3800a00fc0c384391d8e0bec77c82f707e607f40178441178747d44f949ab82b607f4017812709a208cc13b8e9302ed10e601f81871d8e0bec77c82f5065a455c7658521000a0dc41ba8439085626ac5e1915b0d8b3be439092190d8a233447b83b1138a1e7c446895507b6368a90cc18703fa00bc47987d120de1b244db8a99128d2f0e002803f0a42061c8ab82fb1df23b2c76382f506ea10e421589ab06e207f4390813501ee4acc95686fd178623344e2888d03b147d64dc906e978703dc90c86c918221f248fa8bc2a56700fc77c8521000a0dd44e087ff06e235c417d872102d62a441b580410a361d1428b87a0a55b3be44e0872d030e00bc9568ef90e421b1446688f707621e7c3e39292a55b056c76588f30fa22ec682b87bc935735c40fe8223024e1e1c5838afb09fe23323c3c15701ee0b6401a8a9109f62ec40b5452193561e1c09d8521255a01dc01d827f0af61c7c309861101920d14958c7e70db94ab601f852111761d6c38c8787253e26ac09d91cf0efe00fc00281fd14a226e41c08180a3bf014c08847878f0e00ec01f89ab0a4222ec38c8787254a480400283810eb61f34956877f149a295c7558aef13f2477c399858d1efe41942448495087d4abe222847b088d4ab629087cd0eb600fc4d588bb0e321e1c9529201025e001473785690efa2934755907715de477c399858d199e4192952c12f25494aae0ad91ad937205fa3c3c005007e26ac29088bb0e321e1c17e856b03fa0e043ad87cd0f0a293452b8eab13f21114223847b1efe0efc3e4478785fa15ac12491ad20ba29543e68786a35b02cc08c91ac8a4326ac29091d4a553265c53a4c0982b6111c604817ea54b09248d651d5827615e48c38611051a485a798c15b02f927560fe81808a433b1c4ea803f000a061c0fe802f0a4226ac1c0927723aa090c0b58a45242e04640c089b5137640c4577845f254a02a40058f30a3ab0014290803f030e07f4017838102b605fc4da903115de47548efc7c900aa14fc39887f323bd4a9e31a85c4955f08b411549d5807e061c76382fb1df20bdc00281fd005e406429089ab070249dc20b841513aa22bc45a87a50b0215cc11586d50a2e2914557815b23c326d40bf49d5800a148401f81871d8e07f4017927705f63be476589ab07024a8c8f08243030226d451f8eab15de29cc95287330b1a4a9c3e286ed13a94a9e47b848509160f2461c52a59ea61f2429f873111ee18c483851e1807e00141c0818705f63be476381fd005e0bd40ad817f136a28fc8188aef14e6478440d87f323aa1f228f0c6ef23aa2f0a798c54924d52f0e8f087c8955f00140ad82fb007e061c77c8ec705ee105420b82f503fa00bc80c89ab070214642c0857304561b5482d8a910b1a01247988aff011a141455789808dab064c1b186d5178a2f0c2dd8bc6a5473b1c17b83f303fa41a42204521830e00fc8ab800503fa26ac12483811a8e0cbc7cb913d02b6044c91c87f507e60464904852106b54a8619792389f9b07f47e6515785f63b227adc697044d275637e881a935700fc7ad84d1000a0e044d589d511761c648ab929f85fa00ec756857b1cdd455e3ad800503f2111c4fa89f714a627643c2877f0ad21f1c309860f02321b0c14049d593563d6c01f90190af2461c010800507023be44ea82fb22ae22bc45a8f110f39455e00284d103f2111c834c9f3137206024eacef90f4a0bdc3d088a30d36239478849ab807e3d6c4ea89ab000a41a40fc83810b1a1a0475f8223024e3e72834c03f1eb6275400281f90702061c11181270b1a3e727dcc111006a055a7cec4d1178a2f7c57f834707ce13ea7adc9ab1a8d27564d58f53007e00140fc83810f92165429f87310fe618c443d8181136a26dc51f8aef145629cc833865f10323bd43658719248126ae002803f070226ac834929f0e3222ec0fc875b1f3a134411991571eb626ec4db8a5313aa09ec13b86c302323ee28abc0491eb626d44db903113aa49ac13d85d504ed3e76002803f070241a494f871911764a8c7ce802f254209fa7cec005007e0e044d59069253e22ec38c8f9d25460f0c7fb80490a0a056c0fc8177136a41dc8ab91b3845e3b428abc9b913e626d401f88bb22ae1c144c0806f23660cbc17e8117004e05ea951c75b03f21f349518a5113723d6a951c77d24f64a863858f1aa53f00140ad803f03f2061c7cb802f09a208cc0bb89b713aa09dc13d8119024e1b0c2bc86109f3b26ac3999069000a00fc0fc83810fe618e47ce8f971eb6455e38c803f117600141c08a3f14e6206a855c9bb02ed41a600289ab01121fd41548505007e07e41c0873320d242ac38c875b0e0e26ec7ad50ab82b6061c8c38f05004226d486890ab06b541a64d580050fea012401f81f90b1a41a411181870e32455a834c381178a0e861f483a09357001401f87c900aa14fc2ca870f0e120e043f986310e6226ac01d85190b061f524d5c9ab03f2056c0178177136a2bbc5368f1a9357056c89c83af13d626ac7cd90689f831d6c4798fc0a50305ac1e49280a53b18d43304fb98c2e18443e38fb892530bec494529b82b601244c05299809238827cecf9d207e29b2489d03f035124364898679121912ee25d84a4a52f08bc1198f530fd54a5636e8fbea527)) (q (ReplayFast.packedGroup 6 0x2914020843917561f242c6854919492eae27f816f0f9a1d6c47b83bf20ca3b2c2c68d8888730d0c18f423982ba0dd41fa835a821f2f0421c8127023200fc0b7856b000a2e7476384ff0f9a0bf42908727021e007c0209217022208bc11f8321064e0c7c21087c90b1a2eac11c8cac88431d6c47b83bf0762296c5328a4f140a1e0c253842109512f065ce803f000a0dd45f74ba58fee44e25cec32f160e351c21cc16f0ad610e2583c119024e44ba21cc00502b600fc0b7802f244202ca109cf2306d505be0b7803f000a084c0fa81fd1d5a15fc583421382de00fc00284391ea6084c03b8ead0afe48043f58611049e3d6c583cf8d0195084e0b785211df2084c78889ab919a15e42b6491d9e9e05e22c3c15d07ea35e2109c03f000a05bc21c8ec71d66088c6a384d11ae23be429088f30a02161c5ee8bdf17d23c2c109886317c1161e47b84d10a0224345f4443982de148401f80051df210e4756857f0b0e3e3406586111a7e08b41138287242d10e60b7843923a9199e8888d6c8873001401f852102de199c0178d711df23b1c2688233044610e413d82770d86046430886171e221e5c479850105ee2fa45ce86bf21ad199e0178ef71f2e44f4197915707e624741248666923b0dd46b389b5137241dc4f98f7b087a111426784d7115e3c444408cdc8dab056c9114197807e134400281f9032d16f6216817c89ff1cb43998594887347d44eb42398d3208aa0cbc4ff087105be2908721007e26ac7638ef91ae205bc7a98197138205ac5228035008208e426884d30486233408b86d5053508e60b7819702d6291402080351df214844e08f531ae23b1c4d581870e4200fc0028239115e0a6c1c385bd0486045c36ac32d1e461d14362c5170f3916f60fe8223024e055c27d8afa88731f448ad8be4847305bc0cb816b148a010401a8ef90a4227043ff8f531ae23b1c4d58439007e00140c381fd0e4229244fa89e108be2a6411c88cd05360e1c2de8243022e1fac19681191e4602bc3a285690f3916f60fe822309f62f9a14dc16b0ffe27141b587470a3508e647987d10d92251a0cbc005007e14844d5816f032e3d4c7638439030e07f439083f50472111421e88af09a2090c08b87eb053616f40e690ac8b7b3d4c76382430fd6046401f83f5000a057477c818703fa148439087a50ad216040578aaf13322fac8688d78853700140c381fd0b7a0b8469a8d39178216ec14d8d3a8b7b3be40fe87a5174a1604557423993e626e436a41979ae23be41b883750ffe27040b58a4506da0dac01a8041082e0f2428d873b0e8e15247c2416f9ae23be476389ab087200fc002818703fa00bc2908721160e16f45f787ff13821cb40b788af0d8a0e1c1c7810f003e00d40cb8417082a08e4269828505c248e4088824b023241bc4dd845f015e15a42b385b38c4a325a142cd711df23b1c17a879f065a1f5c16f42399ae214843ff8ef913820e1c1c78721030e1cb4087819707e6007c5838ec7007e00140fe823905c210f491c811113ea0464142828f08be2f745ef85b3015d043e002815b1d8e00fc0fe802f0a4224748378027182226d4911921f20ee0464005810e832f008c01a819706dd08e61c783871df227043968d711d8e061c017872104720bd417b879f09fa0cb41b187d7123a2eb601a82de82df3be4290803f000a061c0fe8439135616f45f789c10e5a1ffc6b88ec7005e1c845fe84d3119a1b141c3838f175a05bc48e8035032e2f0c0bd4bad9df207f417b87a5175a10542c0822a97fb00fc002818703fa00bc6044bef807e0fd48d345bd9df226ac01f8005030e07f401785210e420dc41ba89c10e5a1b1445788cd09a616f2362c521000a27148378877136a40c457786c50f92152446146c591ee0ec48b888428b7b3be4290803f000a0dd44e0872d0ffe0dc46b88ec7135610e40c381fd005e1b14184816f123a3d041b68a4906d6007c01a83f305c227bc08b819713f608bc7d988f7094505be01f8005030e07f42908721004605bc28c86290f2e1e6c1158c0f17fa16f45f746c586ea0dc477c8ec705ea0cb43624b07800a056c01f818703fa00bc09384d1046609a413b49ab887200fc002818703fa14843908ec71a8e35c4197815b1356092495081130232488a4d5c00502b600fc0fe81272446007c7dc478782d60daa2dfd1f5133910e601f8005030e07f4290872105f6455c77c84390866134c466879f0f4a16045578bfd17de2fac2dd88f7181a256c60944398b7e3d4c21c803f030e3b1c17d8ef905ea455c7658d71000a07f42908721135622bc3d28581155e1e1c12187eb17d62c1c0b59218960f05745834beb8f9216342a48bea960f0bdc1f988f71af20eb47cf89fd1e011e1e7a9803f000a07f401781271f3a16343e4853f0c861cc447b86310d961b8493a8787160526ae21c803f030e0bec77c92a300091b5601f800503fa05748cf45bf887200fc0c38ec705f63be417b83f305ea455c00281fd0a421c844d58da30866134c46687a5234e16042b98417155e1b545fe8bef243216fc5834da3800a00fc0c39157087226ac76382fb1df20bdc1f98d7103fa00bc29087211b4622bc3cf87a50b0215cc557915b234e270420b872d0daa145c48ec7ff20b6152448e88c2a43303dc28b802aa34f00fc00290490756469c4f587c91f36) (ReplayFast.packedGroup 6 0x2604381835a802b046453b86d500763ef40b7803f0b2201140028aa501ce03a40018015002e01bc117823102862fac05e84211672150429e802717c12fae28c87170e161c9c17b88bb07e63bf42054be18c6232445f0863b0c822fac20884130d112fae0f991c305ed2f863e6875b02b61cc43df8a5d14b63f9c4dc8fa91f0e069420587ff07520dba59cc7cd0e1e1cf439d82f505ee1fa420584af075e3612552ca770daa00ec0b787cd0eb600fc2c88045000a056c4d489a720463e447f38a4f1436298c7bf87bf0dd61cb439885410a7a00943188feb034a0ea45528569173a161410cc2190fa92a962f0877d0d9222ec45c4a778daa403c01f8591008a2a9400186d5023629dc87484df01ce046410b80ed045e0a940b790c108422a9e2a0853f0e7a1ab430e864c94ef05bc3e6875b007e1644022800502b626a47c88fe714c60fec7bf87bf0f821cb4476853d0c623fac82781a509be29da552c03f0daa046c01d816f000a2a9403783fb1e32403c19282f70e1e1c2c28c8583084214f43188aa7018a085c88a902d20012a9e05e803f000a1504027853d02aa137c23584710faa20ba552c7cd0eb600fc2c88045000a056c2dd81190246295610b891d80f62ce236ac16f0f9a1d6c01f8591008a00140ad802f00e2047c2b585bb14aa1b5448e82fb154e2a949254a55805e0bf4059899920ba29543c08bdd8de21bcc4c0491d807e00140ad80450b2205bc3ad87cd005e01c408f85bb0ad61b5417d8f6d05fe02b416e89990fd22b8c57089808dab03748e68021010e1c2c8e045bb81ce1b547c886f90b75209601f80dd239a009438785408dab039c20e8f910df616ee53187be8a770fa40ec4521800a14fc810862302e513fe03d8ef9212510760738989135105be01f8591008a00140ad8187005e01c408f816f03fa10745538aa5131226744d480ab0152039c90482fb1df2414a20ec187000a07f40179019007e10742df8196883b00140fe803f023e0bec7b680350da9065e0c3811f00e240640558569241200d477c8f430f4105be01f8187023e01c4002802f0b2201140ad816f154e2a944c489a901ce0fec190882482df00fc0c3811f00e200140178591008a056c186816f0a0a1ccc0cb802909fe26a420e80e689ff141480289890b8a0aa431c9212832f037407389a913120aa48a6416f807e061c0a984df02de07d4002830d2032065c01280210a7e146434c87d509fd065e0cb84ff91b60fec2384197807e047c0388005005e164402280dd01ce26a44dc8f3106e20dec1fc846a82df00fc0c38005005e01140ad830d02de065c20ec32107f63be417941978e66141408f80710b22039c4d489a71f2240144c490fd14c631c438080ab0b921efa0b7c03f030e0014017811f061a01c42c8816f004a00842a092090e1e02ac4cc9023239a039a0b7c03f030e047c0388005005e40642c880dd01ce269c87e80ab0ad2482400f80350a823d0c38787a081bb0c841fd82f0807f065c27f803f000a03740fe81f9025e480403b816f0a422bf420e86250a924a0c5ee853b06ea478a0cbc03f000a03740fe81f92549037606e81970a422bf20cbc0dd032e480401f85bb09a23d4c03b816f000a24743f5803b1d7e2f841ba90691781247606e8197240200fc2dd84d1000a046475f83750d96060474982808b77351c0cbc52101ba065c57e459582b60dd48518b04832f247406e807702de14840cb8b9d0b7610742c684210642044c12586250c96152431a8e0e884318d490d441d8a4205bc5ce87cd09fe1d6c01f87c90b2a015447b83b10e1e04443f58321045e10841df82fb14ca4a4c502841d09512e76393927a8b772474002819702de1f3406e8077173a16ec5ee4be185f639bc06286a103c2089a5eec07702de04441908c1124352e76119803f09a213fc0b7875b0f92165402a88f707621c3c088929306420bec2104afd8e4e09fa48ec0dd032e01dc002832f15f9065e00280dd025a0754097410f936e41ba06ec10f007e05bc17e8521032e3d4c5ce891d0ad21c9c28c8021008218a475984d1175204443f586130c220cfc12b86e3063e25cc06e4ba989a20bf409e8439175202625e1c4a7094a0ea41f9836e97530fb427d491d973a00fc0878197000a3b1c75984d11ea613fc0b782fd0a422ea40888321064e24747558fc117861ffc0b58a4500820c7c06e84fb07c20f9c1b54bc3973a00fc268816f05fa0014017815d178227cc4dc8f16923b0bf40178999136a24725d4c22309a20bf408c80b308be27d45e0816b148a010421c851717512f061ba83f508792e760cb8d46960b056c1ba8f7284ef0eac1aa4197800a00fc290810f032e09dc5828ef7173a3aac83b8bc1000a46cc0894bc182de473c77b84ff0eb600141908ccf0f792eae02483b11ef12e760ad802f0b592c160cb8233000a043c77b815b005e489213bc15b005e046409d84d1046609dc4e989d720ee26e478281771dee0dc452f8f6e95fb0444089804b03aa09220cbc005065e065c08982491d8e04442ddc04b03a9065e0878005027604dc0ea410f821e3d4c5ce816f000a00fc3e68ec7175604443f58327048613441118127032e2bf45828afb15fe16ec4b98b02975700fc0b7856b000a2e743e6875b021e0bf408c80b31332417475590d114aa1e04377823902d6))) (q (q (ReplayFast.packedGroup 6 0x7c0108aa705f20c8406943958a7600fc0388005005e0fec00a804502b615dc2b783950a0a1ccc31a85c50842283c50b8f3709be289c7f08f9315ba0ca47688c1322b20ea411781930d6e131a1cac0050a7600fc0388015008a0e5429e85410c620094013804f0842137c1fd8aa50ade15dc01785150faa187453b922d0d9e1b521cac005007e14ec39e9171072a1086022842121c917768e286888a7700fc2c98071000a00bc022815b0bba15a429d882501c2036c17d80ad133241dc44dc1a10c1f18c48b8889a8bbb001401f859307f6005c00a8b39003e008401a804110163fec29f870f0e7a1d0417b8aa70c3a0bfc30782df0fce13bc2ee4b39807e164c1fd8017002a001428c87090e161c9c38f8ffb0a7a0094027805b0c3a1f5417b866b0d221a6c17f864d0c1e3f5c3f384ef120622244bc453b800a00fc2b4853b000a137c00a856f0aee00fc2c98071005e0fec0228515072a3fec29e8025004e013c30e87d5245a29dc36787f90c821c543b18689154b08248de46cf8c6219341d786b90d5a1b3c8214a778ad2056c08c924503ea17748de86d58ff219042bad1c30e290e5600284df002a15dc2b4803f00e200bc1fd80170eb601140ad870f0e221cf43a0873b22e215d431286d5239e29dc0128027009e0bdc290922d05fe0c140d2904305520b7c4e389c303ea289c1ca8a530de23fca53bd171000a00fc022853f154e193435c86b7054a131c0fa83a920851b568b88569000a00fc038802f008a056c08c81490bba14fc012802705ee148417d81a51e9602b22eec64d0d721adc2ee4575a2e21cb400287190c5e18848be837b23ad14ee038802f008a07dc08e8cab1c2e02aa0b7c0e702de1efa210c9a91fce40020b7c119239d005e00a803f008a00140c38579230e00bc038801f004210840fe906f136a26ec8118ef90a7605bc19082f907e6005c205416f807e01c4002802f008a056c07381190c2618443e38bfd0e0205ba29dc03f030e1084002802f002a07f483789b520ee461c011801f008a056c7fd85930e221cf431b81a50a430ea41d780cc884300548c38021049b3be410cc3fb185d05be01f8045000a056c6088aa70a0a1ccc75140d3807e184430781190f8e16ea00ac16f007e164400286d5007629dc00a80d304320c841268fab0a421c2c3b185190b06030c86a84211eae00fc8c485491b5e107c6e6424d860e01ec01f8591000a102c208841306ea093445d90db074a3562126c03b1f7a00fc2c880050e4e18a428c90d50186189421086891eae0932290c07b00763ef401f8591000a3eac387870b0ec614f42a08519004e160c061861d21aa10847ab91bd0d1209361268574884307e40918afe843300140b786d5007629dc0698421007e1644290800502de1b5453b80d305f6108429d8003007e00543e6875b0b220114604853d0a8218c4013804f0432304c69c8a530c5222ec38c877e84331504013853d000a01ec01d837517c208642b48b9d018e1a743ea421980f600fc0028aa516c6048c10c4aa5800a18c403d82fb00763ef401f804502b618747c3864d136a329483b8fff195914ee01f804502de005406982fb0daa0c045528123167200fc53b80d30daa00ec2c8800519ba1486205841105c20dd42908cd5009e14ea66ec0050daa034c01f816f14ee01ec00a8591181214f42a08631004e013c827822f0432160c06181f31a7215a466e4d398faa1ffc48d836e9a6b0dc41c0922899bb14f400280d305f629dc36a803b1f7a05bc3e6875b06ea18745f086890c9a329210cc03b0a32031c10c8726995b160c06181f30d11329640087630fb622b438a88af0e4e0e4c3c14c09807e0bec180803b0f9a1d6c2c887090e5a1cec93d85190f7e1fa40618a5b17f636ec52784290f052ce601f804502de034c36a8a7706021f343ad8591000a056c59c853d0a8218c40138c090816056c5fe8c0918252ff651b8bfd0df61efa609c15b1376271c0d283a91e7e0dc47984c0982b60aa45fe89bb1f0d2ce63e6875b0e5a1cec3df87e914ba2b8c5708988954b1f343ad803f0b222dcc07387e9134e3e4438f8a4f14c649ec94287be920b22ec5ce40d3802a29dc36a803b1f7a05bc01f800500f62fac062858303ea034c19082f105ea0fcc205841108261c3c1ba8c3b0c4a1a240c08be1136a1ccc81882b081a71b5401d801500f603140fa800502de29dc01f8591008a108459c853d0c622a940018c090246034c482840b06ea303e0ad8177205a0682604c00502de1b5403d8421007e164459c8541009e00543e68b7316520cfc3c587e8954b00140b786d5007629dc03d8beb084200fc2c88b390a7a005406285831f7a2a940918207120a102c20983750c3a2f843444bfd946e28ec37c87be920b1b5401d801500f60314103803f0b2205bc59c8541009e14f40028a7717d6160c7de82f70ec6435430e8f570d12241412685dc96731c3c59c832505e92a9601f8591008a2a94073401594ee1b5401d816f0f9a00fc2c88005002a02fc1a185190e4e1c7c45d87e91cc6436c34d867f0c5d005608c8a770daa00ec7de816f007e01140028015064201ec5f582f105ea160c1f9840b0822104c3878375187618943448be117df15247f84be1807e0114002815b0a7a18c43208ba5075e3f2a00bc3750552056c7c389b521a2) (ReplayFast.packedGroup 6 0x46c5f780e7195a36bc4d4827f000e1c5c384870b0e1a079c7f6924c97df00ec023806f07f6403c17b870b0a322fbc13f4dcd8fea079a6d7c03f1b46046c08c8ad1002e164c0238015000a039c65689a904fe2bf44dc870d222e49326d1c1190a7700fc00b8593008e141400a8005005e01c429d84df048a368c1e792150552057420e832107f6130a6d1c03f00e2005c2c980470e6600548b88529142e3cdc4a28a7f01ce0fec19084c90986483447683a90fee21226a7c8ed0f7514ee00281f7007e01c40178ad1002e011c28280150a764854154815d130229da29dc03f002e00140178d4f07f60c84038875b0b26011c39991710a52283c80290fd14ba02a405588290eea087429d4d4f80e21d6c2c980470e66039c4d38f9121fa298c05480ab0eea1efa656c593008e3dfc4d680e695a300fc00b8593008e1ccc2828015000a061c0178071195a2b442bc91870c22184c00f8023006a010434887df0fb21e446a78245038618c43ea8529245a283c6c4c2a902ba289a6a7c1f7023a353a568c187007e047c5684d4f861a2bfc77c8d3b9d7a337634e8224995b046401f818700e2005c2c980470e6600540028ad1230e007c0118021006a32b41228cdd01ce26a480285290c6234e631983cf0385337618680dc995b0534652c2d303b92b4601f8071000a00bc00b8593008e1ccc282801520d60ac42a484df048a283c50b8ad1144e25140ae80e706424832604c75b0e62053c553c2a924b9279e83d835a88433e346a74017954e005c00a8f630a821cec3a087110e1e1c2429f86431b6a45c401f800504fe00bc03881fd18120bf44f380a901623a7c08c8569239e184436e84210fee053a4f3caa7002a3d8c2a0870913ce09fa604c27f007e15e48c380350082302430886130d221f7c78882df0dc60732604c0350af232b40a6834b06861e82553c017002a3d8c2a0870f0e1214fc321863d154e329401d8fbd00f6349c28c81690b061a242098fab05ee0c846044ca5807e047c00a8f630a821c24553927b002e00144f380b2954f00fc2c88017002a3d8c2a0870f000a061c0178071023e07f44f380a9032e0bec57f869d155d279e00b800503fa00bc00a8f630a821c444ce89b9029e1e260ae8efe832f061c08f807120da065a36bc31d0f1100e67888038802f00546da8f630a821c4492687f70a7e190c31e91710e6200fc55389e7194a1b5c12291cf19ba419c2108aef002d337626f86dd24ca184415285770ade441a210c75b0e62419c4778a7f146e1ef406d8828802f005436b84df194a00fc7b185410e12279c13f8071154e0014388924d02ba1cec1fd80170ad210843098611064a4ac200bc9b5133200bc055801701591b5e652803f002a3d8c2a0870913ce09fc0388db50e2249343fb800502ba1cec3a0853f0c7a45c439881f7023a29dc57783fb20ce49142b485190842184c308803500820c944b686d712ce0b7c7609290994b00fc00a8f630a821c244f3827f00e200140178db50e2249343fb873b0e8214fc321863d22e21cc408c8ca509be091465685190ad215dc2b787d507f633544cc8aef20ce49943448169010a493a66ac0ab015a07d417d8471105e11aa656c14900822ce2652c119007e00547b185410e12279c13f80710e224934002815d03ee0fec92285690a32108401a8325029929de4da8c0a93cf2a9c3ad80151b6a3d8c2a08711249a1fdc384853f0c8618f48b88731007e00142c8927b0f9a29dc01d8fbd023614643df858314ba28d483392650d1205a403c820f13cd29de08f87cd0b221d6c398802f00e229dc26f824507f62f8475590650f7e23b44c84be19332286c05680ab0bc20bec0fa86c924c52a9e00a8f630a821c44926873b0e821c3c29f8db522e200fc002818700e22a9c2bc9187006a01045f086130fbe3c4416f91dd03992f860208035249a1fdc0ae8119167207dc8ec8ef324912ce60a59252954f0c34002803f002a3d8c29f8643030e164453b84df005e36d42a08711249a1fdc387863d22e21cc4553899915de0fec83382f724ca3af40109250954f061c08f807107f63af417b80212412494405581f51eb929de08f81f702a61b2c57f86e516e126963e38cca81a726042d6401782fa0bec0fa89a4802b00540698017154e00ec2bd800515fa0e0401f8a770e6618d42e28a0f142e26dc7f08181200207d48dc4a7784fe1c2457e80050a8229dc29e4aa7800a2bf401f85931f923ebc53bc025009e20963ea869d03aa3e9200bc0d3002e0054002802f03fa2094837800503fa0bf401f8071005e01140ad89b51376408c22f8a5321ca02c405485690232184436e8bdd1d6d209601f859301a600140fe801705fa01c4017804502b6183c36789b5137641dc22f81a101b202a236ac7170e4e22ec3c246cf83fa00bc8374509881634d2069c01507f6034c13f807b201e142229dc9a914ba03943dd822f11da1322210c7090e1e146401082f8872b0dec3fa908082df269c52d875b02de00fa069c53b007e01c4002802f07f6005c3ad8015008a056c1ca80d30a0a1ccc31a85c50842283c50b8f3709be289c7f08f9315ba0ca47688c13075208bc0b884c70c9e242432540d3807e0114002815b0d9e14f42a0801f004a1464385872705f21f54190869101a51b3e01f8045000a056c384870f0a32)) (q (ReplayFast.packedGroup 6 0x6bc28487311b5e1c9c5f780670a8e05ac01480270ef23d9412a91f30fd6045c809813114521fa475592311ab51de63e68e351caa1de43f48345196934f63ad87310fee151c15485050c6632045079005136e3e9c52e8d3d0b1a1f343b38e549a7b1d6c01d91b11f5e38d43b68e550f7e182c69e811a9c1f476c84b4daf835e142443d816b0fee05b40b08731007600a40ac8daf0c5e1a7461e4daf86f60aa43ad8719019e29ac5398921147e00240be4d6587e6416269cc10d0b1633ae19087c499031ccc6388edb0b1616348d84c3b842e3e925f7c1af02c205ac01d85190e4e0dec384870b1fda1c5c0c382a902b2009c28485430a0a1cdc00b875b0b16277c57c8707147e285453589e910320d6441d8a3d0a512be62828733124114260b582a902c2009c1e7803b212a141457c81870a321c5c384870b0e1a1c9c7f6887106f621dc40c87330eb6142257cc027212a05840b581590a8e2fbc1178255048a30ec43b80470a8e3ebc6388a0f142e40c44db894514522be4440837b02fa0604332800304e6039257cc54715f12fbe2a38027212a05840b5802900da2fbc61d8755158a15647d281f5042e0dd46388a0f136e060261dc3cf1d0e21bc4768faf19012fbe1e78027212a05840b5802917de2b148f98c3b00cd2fbe1e78e8710de23b44848bee987701b401d875507e22b142ac88991eae04ec7d28903098e3cd469f821707e60cc461d831a99031ccc638900514ba31348829019134b26943e04c4d8eb635925f7c029004e00ec5cf82550e660cbc08b810d0b160464756812f0b4a19bc5f7854714de286c755906522112fbe28c84bd0e4d2fae2c18fc50d112e7e39e8b5980aa3f3a59cc73318e23f443e24a778b2631c44e9cfd10f81247e39887f720cd226e3fc8cea8c271cf43238f630a89084e01f80df002e001410981870b26011c2828323005e01c429f89a71b123fdc94080470646164c29f8f9114c626a47f391288a7f01c47944213807e037c00b9171072e40648028a5d1901037e0c3891f01be084c7b185410e821c3c29f86431b6a00e401f80170646001444d83331d9a1f7c2bc8612923f037c1098f630a821d0438787090a7e190c6da8039007e005c0028187064607f408f889b06662cd4766833f15fe1e7c3518aae913707f447b8d0f176a24544c38671045518462c383ad0fee430a06fcb590426001401f8017007236d43078f630a821c24387873b0e82061c308811f10160ccc766833f01be418a405cf2b1041184647b873106460eb43fb891f061a212446d8a7f0f3e28dc3e387c0842700fc00b8237008a00e41918213138e022c0768071030d084e01f8045000a056c44d40df90fa243447b832316622e549368332807300fc2c88017000a061c2bc9187005e007c0118021006a0104405853f0a8218c4388872d0e7a1d0447b89a116b207f45cf803901be184430986910fbe1f5428d821281bf00fc00b832302322ce411a843b24fa408c4e982788073061c002801711ee00fc2c89187008200d401185790646003406a80df14ee2ce430980390fbe24341998b3094ef134453b89fb17852e7e0ad8045046e0ec4837902d03512d660028017230e008400f853f0c621504396873d11ee45344d0c15d14160eb43fb90c31af113fe7c684fe8da71ffc0a7453b8d3a08aa0cbcef9061a47320b7c98123c1005e0b780170a76065c00a86d3048a1b4c0c3875b007600145ac827f15fa15ec8e78717070222ec3088e6f0dba1dfc4d0821496b300fc2c987330a920ac45ac8c4d200a035c52e8f7e8da7061c3ad803f0b2600140fc803b030e1b4c13f8afd0af61c5c1c088bb0c2639bc0c087c70efe2b4652989ba8da700fc091854916b1065e0b780170232065c0a281430a92061c3e6803b007e164c0238ff11c26146438f87e88a131c1c53841978a7600140fc816f030e00fc00b8593008e1ccc0cb827f15fa1c5c1c088bb030226d451f903114e614a429286571039065e08c816f0076061c29d803f002e011c0028549231201ec7f880bb17d505be29d8197002a00fc17e8005002e1b4c08e824503fa164c56883c102de0c8406b840b173e0a54261416f807e0bf400280170da6047408f80710b26011c399816f136e1422568c071005e011c28282a902ba26044da85088da700140fe803f00e200bc054899d137214260fe802f02f206040ac815d0a11065e01f8017002a00140cb8ad1023e04742bc9187048a1844309801f004600d402086910da61f7c3ec8791038618743ea81cd0c921fe416f873f18292b460cb853b000a07f401f80170b262d6457f82230a9215e414b8610832f14ec01f80170b26011c3998505002a065c50789a70a5213843188ad1230e007c0118d3895a30ac401f41979df2046400281fd007e01c401790fd1b12065c054840b230e0bec01082f68a7700fc00b85930e66141400a8ad10eb62fbc29d811b1b5e09fc57e857b0e2e1c34309924d0f8e1fd43df8a5b05523e9a6d7c11b1b471ccc7bf8a5d195b4014158453b97de2b443ad803f002e164c02387330a0a0054002802f00e214ec08f811d239e137c1228cad064248341fd8d890992296c6a74cad8eb600fc00b8593008e1ccc2828015000a05bc3df8a5d200a14a46c4917124292fbe568875b007e005c2c980470e66141400a81191b46) (ReplayFast.packedGroup 6 0x425c3fa837b091e0d6a13cca3313b60584014867304f207d481b4d338a86151c0038029004e00ec4f18d331d5a04bc11986cb0cba28a483b81a3075607547894d33804e278c0ac8007104a271c08c8237011630f265acb1d1903203c1ae4c3d9f922b8619180e893c718c431b86352129209611b80450341150e0038029004e00ec0c385190e2e1c2438687270e561c7c2a1875b15c6161406382fb02322b847e48237064603a480789a9134e22ec76290eb0996293c824881b0efe3c4c37b87f30f9a050441289e295c300a401d85190e4e2b8c0638ae10a852b8e3108d3303052b8609781d5030927966368c590b8e314a2a1c03b0c421464393870b0e121c5c0038029004e05ac0b08fed0c5e1a74063818713ca150c3238add90f6444a4f2c75b05521414399868113be3ab47c88fc91d9d278e7578ead028e05044a28323076e29943e288ed1fbd26364dc89a8901f0fcc823467389a243b22e9cf371dcd142631081e302e6060a228cef3043a11b2003c451000e142401485d30ce6060c63c46738c4219ca2e9c00709fd114600386210a1200ec77784ff005205cc0f18c3c83d30ebc00ac7f71089001e2848029004e00ec0f48015000e3bbc57e80670a8e15342aa855718221ccc02486210a4e285c8188fe114520ca476886610cba0ea411788770d86114440788351072174c2c98ead0fd5174e2a680490a8e1ccc293900514ba1d6c56e8e350f761db42e9480f8ffe263439f887088a30ca41d4802908a205cc43781e312061b347d24007802a07a43ad85090052009c01d8719000e005c60885470a9a1ccc0248527142e40c47f08a290c3e3c4c15487f50ba5187e1948661075221dc43d887f0c3d001e0148159004e00ec2c589e31e2605c44f285470a9a17cc19b8635018e283c81881f5136e28a40c081790cc2203c00385d293cb00a4013803b0a321c2431785430d3a03448bd49e385521fd42e985190e12150c28287330c6a405c2e24015802a06122e9c5470a9a1414399901711850056311863103d2142401d80150a8e15342aa85570e66230c327864b142e40c433589090d5a1ad42e98fe114523fdc1e1866110ee21b439f862f131b26340a290011d5926367fb8029019218541a28f23081625ea00ac03b0c4618c40f485090052005457e858b0c5e278c0148159004e04640a28ead008a400411889c71386022c4db80e901ca046c001898c8d733ea43fa89e483d31424014803b03d206140ea86b90a321c9c25e866b0cde1a742d5840c8d73028c036878b0ab11a562d280a289cf00ec69e86950e3e14620ebc067173907560ea82d903ad07a6284801709ce07a4124806d15c107a627381e9007600a400b86950a12009c60887cd1f92395435c825f103f0a0c14480c689cf00ec01480170d2a14240138c110f9a139c190921b0aa214445718531103e2b848f98fc9005206140ec84e307e244ac49d890320712b8e0138c111caa3d94571481f8c42005c2888509004e304427383212436154401d80290d2a1f347e7864d0d6e1ab44068c810e2a207c571d1f315c307540c2481f8e621d6c7e48ae318c22b843df823114b63d5c7d4881f2071320600b8509004e304427383212436154401d802905c60cbc19280c90b0a055414947778776240c444886c89cf00ec014801709ce1a563a98d3c89cf188427380270052045c7e4850918221f3472a8c611a1608c4402811b05461a544818ff90992104420981730eed1a5636488b71cba398c356869485473d5c1518bef8d923972273c0270052045c7e48509008a304400b87cd0eb6056401d873119022fbc52e8a5b1fce3fac69e8ae31caa31846858ae11f52188c32680d7023618a433c84e7196934f63f483450696032265ac6210e62009c608875b15c639545708fa90c9a3bbc2e986b708161322640c02718221d4c2a78e550c42193a5f7c0270052045c7e48fdb11da3c644148509008a30443e6815915be102c17884c906023d5c3f4823118c12b7e1d78f8b034a3e845d24777807600a40138f130c563bbc0c48f8b117623a46ac4509804e05ac0b08bef0a8e06bc2848daf00ce1cc43bb89e913d63cdc51b8a3f208a2b7c7e7854d0a9e1544387874119021f343ad8cb51f5e06ac83288290f7e23b41908ac307730ee42728f34996b1cc4014802704aa47cc08b90131fca0c8441b87bc99031c9c54a8b0119960c9488d4adf8c6632023bbcdaf007605ac0d785090fee2fbc0b0802902b2009c3bb87790da20c7438780c919063f3c03587530ab2182a3bcc37522a11dde0d785090e6236bc5f7806702d61fdc2a382a902da0584013875b1a7a3f3c2a6854f0aa21c3c3a087cd0ef22b7c7d78e1714ba28b43bb81e715c61fa4877833f1969385e39887f720ca20f487747778fee2974516877721de32d641d8fe5039a2b0a3bbc7cd0fee43bc192883b0fd2398471c90a50eee398a56fc7cd02d61fdc0148159004e09548f98117196a29745168fe510762b7a6adc3711dc532d6190875b0e621fdc3de883d15bf46641ae477997de05ac0b081af0a1236bc03387271a7a15343e680271f9e1c3c2a7875b0e621fdc2a382a90ef22b7c4ef81e7208a29748098f5f048a3d5c8f98faf20ca1efc87788ed23e12bb61d48f3495bf1f34014802715da2b7c3f48f65069646ba3bcc7cd0eb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdac07882bb22d9324e1d58c5f865e3cd2483c06d1802241c15281831f323d042638f3505d70bac01549078eaa3d5c4b28d3107560e348b689071f29082e1f8806d0eaa225415e85590c8e076c42d884d0a6222642af83190416300459982a51eae259462f909f1f2a0dac1c6916d120f241c15d82ed0e29317e3fa83f5231a0802599c1831f320dac1bb8d2d1a52170c5994c0189ea42ec152420b87e201b43aa85591dd2157c0a8820b20b63b1c0c48117065a0b7c7eb8305055d082e0a88755112a216c42685590a623ba42af887717f23f5c38a905b02b2082c84f4bf9865a0aea5f8c59111ee2de25b7c71922e92a3e46284091159159e0438566945f427c8b490f3152128263f4903a92c71dfc517877c84170ddc3fa875900d61564320863b1df21c643e688bb102a29ac53890d114a60d6c3bf877d05f60bf4105492d8e2e20622afc53300c21562286c96d12e2258c15e86ad10a6215c42d884d063224b428687150abe162474b492d805224b42b58a0920562a3c38587cd1c9639346ec8d81117612148da4a8f8ec61c52504c7650acd24b680c8e970ebe1e72483c50d203215ac45d82fd063e32c245ec7f502be0d6c824892c8dcb1b9414346c78d96048c5b843198eaa0c622e6c071063700bc6c442bd8eaa0af418cc90701450af615e86c30eaa21dc2a3806d07e2198c2ac8a2920460c644b1895712da1b1c2c88e5b1caa1eb43e685cd0086016c29f8f250636136a2e6c5911caa1f3480c87ad1a0e3f3c2e6870f0e822dbc3cf811f06351b1e361854710ee198c5148aef07e201b43aa8055173e22547b58d5507521b1c5628eee8d8f0a3414f81c300521faa18cc319112e35622e6c33d20323f3c84a870f11ee1e747928151065d0c663e88e550fda1f9416988971e8a425215ec755120e300436386c90d961d54051831907e2324c44a8d4d1bbe17344aa89611cb6396415e8b6f0b9e2fc244ec2ab063d0af644e82890526317c5fc848b086a22f415e8a09151d173605185cd1ca9353614e896f1a99324e18c80a318021b243658613173e324c14591631ead324e84a805b07e201b430981d9173e300418c80a31bbe1d5403683f10d9206440c785cd0a1614446a88bf91caa38d421689610b9e11d45b78f6d062117362e68bf18a1638d218ccc010eaa0c642c883f1173e2d9644a8eee863301b41f885b50b86028c36581d91ec63f3c2c887090e1e1d0490083190a162d9218cc6cb0b2216d42e086c902720a4c649875507e201b44b087e90a160c645f84c018eaa36bc2888d910146394c036850b1c7a16e42db8b7b1cd20d2c1f881d9158a3d8c30982931f9e2b8c7908c010fd21c3c3a08961063307f418c87a49b5f1d5403683f10ab2028c7778e53112a35662c88b9e9aab1cc4421884511ee1fdc4164d5387562c726a6ce550bb22dba699c6a311c132963f98ca4996b406438a4ca591ee20fa61ed021005615842c44c3789be131a61ac647212930ce361861498630e5c2c7804722e52e6e43d87fe95c706ac693440d83ea07e420645458fea32d21d1c9eb147e06020d5c543000e00a40ac8027007609e406380c903ea060c0d589e3074620944e189b702f208dc7e48323209d0e8e014803b04f2031c0c185430192009c57180670d3a078c3f5900f044e0a0a0d5cae300ce00a401383a303561faa1d1c16b15c6060c0fa854702b2009c1d186130ff20bec7e4832318e2283c7cf89e1201e3e34758837517821d6c1aa848516710e8e0b587f7074627a411c900e8747009c79b8a371dce3f2447b8fdb1f1909e62a185110c42001c014803b1a6605ac0b082790a8a2b8c31785850cd619bc348869b07463b5c43d90d114d63eea1d1c16902c205ac2a1806b000e184c1d18b9a8c27028c3094b9b80d6182c0a2826303ba08d41bd83e9186630dc61a8c3117361b343b881f9191d0e8e1bd85a70b1e156416882db0ea60e8c6a98d550b9a35322a2c2791a66150c0358547000e019c65281450a8a1fe4309858f0ab21d243aa874f06461d643fc8b3911da32340df886c8a8b019c0b0816b0232151c0148159004e30f46ac8fc90e6223dc4d086311b5e15144f48741146e3b348328a94934323dc39887f7075a21244d08a7f146e3f6a6acc7f7075a18cc39b80470b1e3bb479d8a0f092e3e7c6bc4c3d82d6019c0b08159004e30f2640c7f7075a08e46404c3d8fee0eb461e873111ee26a48758a351b5e2122652c2791a6605842a1806b1ab2153465281549ab3001c13c82350232150c2a3802718e2401c61e43dd80d6055416b855884f334cc0b0854300d604642a38007004e00ec756812f0d9635643188e9304f219941ee81ab1c2d0f7643d83dc9d2734cc0b0812f02d6001c0148159007608bc70b8ae306f6276c2c289eb147e06040fc900e9c2f35643188ead025e1b2c699816102d6150c03585110a8e001c014802700ce045c1908e1713d227ac51b8a3f208a1994749887d1d461d6c3e683be9d4723345804e93804e00a40338117064242543fc85590e923dfc60a4e178c6205840b58543000e05640138daf07bb0f7484a4daf8c6218cc6bc85870a8a1c3c4074d599d5a04bc3658d3302c205ac2a181190a8e001c0ac803b202628a48188aef21a209e44ed80671ab20eb46bc87f7092e1cc44244d598a8e184c3998edc93b7) (q (ReplayFast.packedGroup 6 0x15740b088b10055424e0b08f63238e1b2c7b181610042424c8618123170e054c86450c380a2175c0938b86a1273d8c8008c34a11308d41198050a0ff03142ff8584a0eb0c2428d506d80962a42835c69b11c941667fb8f95078e0c6281bcff706d93a6e43b887f0dba447218bd15921b50c4685d81d1039e0c5c1888e9b018940b67eb8f0ea00f427c3ff839106d9400643d8eee9ff31a842c482108d8f27c47cf83710d8e2e9438c887b0fe6404445d88149fe7102c1b64ff191a211ba7f2c53f030d3f7631b83b124653f2e2a6800499c301246704fc58a8e465a7dec037046e3e3483f8ba69f771bb47534fb9804a278a7d0c5470a92465a7cec0551e1100e62c580389f331cc447b832322593e4e47787d1220a1f027c7c73905bd3e1e3a987ec9f0b05747bc4f039d8e3c0a7bcca0b1af13dde28280491d253dce35785aa9edf1e8426d88e50e413dae10880c69ebf1f447328f8f1a1d3d761fd90469eb741bc7a7ca3b1375108677c84209e97011c0734f4587f6104c4724f3b88223dda794c5fb0bd2005a782c6070bea005a658c23511e613541918c49185a32c419d82c70665327664e88729e030bf475b4609805e428a2fbc6090bee00fa77fc5fb0bd200fa776c6070bea00fa771c8a912213b761b8838106f6484247dc02711f5276e0ae89da8d5322bc45a86a89daf1c8434488c70eba1e72762cec702213a8e31c80490e6e338471a85c49d2700bc0ad8a269d1f1a4c2c44e5b9d8e442a729c7370c72171479c81e89c7b3ce44224e358a8e385e2c5803e9bbf0ddc04a4daf9166364638c881a9ab30bec4fb82bd201d35562bd81aa9aa30aa428287370fee277a509c7f31425353630485f7000934c61e090889a5b057c1d781a89a5307b41334d198ad64822683c3af06b9339e1f98d791e55338639b86390a4d337e1d483ab20e933667fb8fde99630cec2814aa587fa2a9264bc15d06b20d741ba83f3043a1322649c1f7005e440a632c03b00a205a40b68bea8ef305743bc48938ffe224a631cc8911ee1f0477c8f8d23d92a261908a8898031eec24d87be969b00dc38c877d0f0222ec17d8f7501892cce022821e96473cac823407980f2083c81b4b0b8fea28be1bd8a2e958b141439b8fa8945f05741ad49e78f9a15ac68c85e091d716a47bf82128cc71c24386886a8b8340643ce45319d8e0bda18cd09f22da0db2175c737009218e41d888eb10910af626881f91781060e1b68f3f1fee0ea443d86330e6e460205bc179030205745a640b580da060c2078183158a060c3aa82bd0abe0c6443b806d07e206cc0dc81af0ab2184c321863d112a3c84175829f053a02d405b853101e20cc492a802a8a63045c79a807f010623fc64b40b7816e0cf44f340b782a200ec05b40b58eaa15643098f21112a02d429885c102a202de57180b70055170619e834b064617041d687ff10561e1a2e0ccdf19b6170467045318a1e00ec7a181511eda0c8c19e8b33129a136c2b58ce719b2120c60f42eb8eaa0af40d9855f06320bac10042ef89ea0a92175c3f10eaa01b42ac86131e42225415e863d0c8614c40d781b90366060c2af831910ee151c17582ef0cc63d5c4f3c4c31e6a1cc447683f308160fec0ae87f706ea279c41f4663912a28bc15286630076047c1918b251616120c5914a2f92b228ba331c7270d3a15d60158085010e431c2ba42ef8e4e0fc4036866318c6300417782a4980325646004c638076047c63182a512b22fc2631c11f052a16445888b3f09062d2a331c7551eae0a94393832506560b7c02082ef8d3a00ac1778085010e4382175c8770d860a844ab866314524344175803b023e2fc426383f308163a3c16042eb96660bac600d02116f3047c5f842eb85d6131a599cf35145f0c8c47b85911a1d282601781fd023e02aa483c041055d1b1e1b88ba50721194633b867d0c99193e328864e8a1b163c363418383063bba105c64d1101060e3aa82bd0abe21dc2a3806d07e2156444a864703b6060c3618297053e198c51589f104161366693909f1f761362105c54710ee060c36186631452408c1f8806d0eaa225415e85590c8e076c44c86db053e25b44298ee90632143482d8045023e16445b9853f0f5a2de20c1c3f100da1d5444a82bd0ab2191c0ed885310b621343208ee90abe0c6443b854703060a24145820b045e241c1248a2f07563f740d14907808a01c408f8591167e2d2c5bc80e5090a26a47f381a102be459a105c3f100da1d5444a82bd0ab2191c0ed818305060a24117885b0c823ba42af88770a8e082c4839167008a057c7ee81a0920f099c0b19020841708bc770824900ee40d41d580c50ad23c940d182fb0e321d6c3e690e683070fc40368755112a0af42ac864703b6214c42d863b0c8222642af83190306082c14e8907098e2596693841308222fac0d5490787e201b43aa8895057a156432381db0632157c8f9885310b608dc2c88c3918ca1214620420ba3e6084460082a51eae259411b859118c601ec45d8c7883070fc40368755112a0af42ac864703b6214c42d884d11320c6410584f9120e300415281831f322ccc7a083251e69241e09c833d1e6a08dc19185911841082e1f8806d0eaa225415e85590c8e076c429885b109a14c444c8ee90abe082c483829d02a2324c658445588aa2822658d09f1e26) (ReplayFast.packedGroup 6 0x28c2a7850b1c7215ac01d807b035600ac29a853300b63d8c05d83231d9a342a05dc7cd04ea03d42c88e550c6e38e42b5807b007601ac2718d0b067a05541518de301760a4c2c240bb8176403c1708bfb083e36ea271c7cd04ea03d42c88e390ad601ac190811b0a5e0c1c05d830105be2fec0aa84e31bc610b4934452f80f600ec71c8585196e0bd43bd87631cc61a7447388e91dd510a611b8ae087af3b1c17a8f1b06420efa14cc8af244e2342147c7190fea2be213ac34b0d3d04c617d813081eb142c07a426b8b1a01242ef8f4724d506ee7a9928882630bf41fd80fb9d8e0bc207ac7cd01ea15ac07d834306960cf41a38caf0376340c6ec82fd04d63b1c178848107f503d609880f5000e00ec5484131825e04642a387cd00860154935858d2062286c36585e281eb04c434f812f0f9a00ec0d58a9101ea03e48448c610b1a0152125c03b035600aa07dc69f00d61f342b5815704ea0f5c657824b01f63164170832f1b6e125c23e848f1c9a3764135829917ea12fc48684f512a610a4725424b8ad61a7c035815704ea028c02a824b049214ba125c7cd014638e468187b91c9a0154763811704960a3c6ec848108f609ac6db88a9122a12fe4338b9e87af15ac3e68275014638e402a82fb05fa3b1c25f83d71a060bd417881170f721c3c3b18f2b07f6092c7268b5907562454433826a87af15ac13a82fd097e1f3419080fb065a0cbc62c83d7173e17ec1d5826b10ce0f4c72684ed091637622fdcf2b1b6e11f414e8dd887af1f342b58ad915ae1d6c39888f707620efc726826b14b624341ed83d71f520e0c1f285e58e4e23444e244bf9d8e015405187cd15b22b5c08c85470eb6090c6a38613022e316439888f706420cb472683bf121a298c52d84f519323ea46ec85e511a2120c23e86c312fe09ac6db888d07aa3caa13ac7cd0ad62b6456b81190a8e1d6c399858d0bbe38e450d8a1d00ce03f407f90311d56293c38c8fa918b2340c29287bb12421e0424f80490fea0bf490a41bb8232151c3e682c505a60d0c19e8139026215ac0dd8caf05fa3b1c1788f2b07f63a641ea8f5304da30d20ddc131027204642a387cd0a1e09b405180550d9606ec34991e91a4906ee19e8e5d1a2e1ee47408ec715ce2a4425f86bf0bf606ea136c56b0f9a1ccc2c685df1436287481890fd0a4a00040058049207a474a135c7cd04d60d0c1a5833d068e35cc1368139026215ac6c08ec705ea1d942c486a10d262f4413a8d9284db16446c285a9014509ae03587cd0d3e09b40518d850b221eb40ab807700aa00ec365802b1b2606ac34980bd0dc21ba45e886b10d5a1acc48b8d9f1b1630fc41b826b1b3625c46b9426d8f9a1a7c035858d1b0a16a43d680fd02ae30fc01d85d7035602f42ae8bd10d2a09b43578d928f5b1f3409c812f0d3e15ac2858d808d3f1d4c3f445fb9d8e0d0c09c90d705e117ce6c0869f12fd17661c0914e886f1c841c590e2884707f40bc42e5805e45340fe906e8513056c7518a171fc22eac7bd8f9684e7142c71c41cf85fa1e02078c58d1436287481890fd24d60cdc000800b015607f40e2407d988e01f47b880f116a6073c6fa86b303223ba40c78d4317ce108c0f682730bf617bc6ed8de7013a031c03b80db04c63532139cbe701e22d4c00285e90bea376c6fc809d018e212c25c84b51c021eb467841cf84e617ca03ecc4705122d4c03e828d039e37d42e185d90baa379c6fc90091ba901f61468283038a06440c28ee91bea2f9c6a18437084601f46ea80050ca61af46f7861d0c9614e4172802a80fb0a0c5f38b5321a637e403e809d1bb6179c6f387af05c233c203ecb5321a615ec1468615206a207c35e80a300fa16ba869c28317ce17f46ed809d00f6207a7b8c6cb1bea1acc85b4d4d896a33c2078c18b01e237546a68f711bea434c623806907e2076c32981b31bdd435607880051a9a37d409d80fd188e434e13685f3831e2f9a078d0d30be6379c0c58df901e21ebc67850d38be600146f385930a99062e7db860b000903c66a68df5027603ec07b80f1188e09b40c58be6a193162c305859301bd108e1b881f51b56108c237443797ce327c6a1843708e9431e4e381a09aeb35d46f7822f033a3d4c0e180290fd62e3e35d8910971318cc853493397122d3c5a8893316a52e265c4893f126e2e3a5c4cb85126a2e225c5cb8b127e2e42861c32301d2424e4d687c0a0033d4c7844b6580da048c0aa81b580da06d43aa85591ec60724589c7550ab22d9461a41b5836a204485b86af162630d42c8900116e92c4e40886910dd242dc35686b30d5e163c7778b1116ea21ec11a8e86836b01b440890b70d5e1ab43588f631ea606d42ac858f02460f74777875516ea21ec437481190222c4c0a991d2962720448e983dd22dd204677481610a1a048c09380508a1b05845898ee9102200ac7b18f530b521432589c6cb000a2d742a488b090231b2c8498811170e1d540e385589023424c01080250d96058443b90c316f618cc03681910ab2142c7778b3b0ea62d9c43f8811170a3a1c5c485b716e2434c42583c916263e2c844856b1de5430e80090930c8a430c2b28694a1871b2c2c68b70a12700948498c351dde1b2c43d90d9170d424e458854f000922c645890931ec630d486c8eee91631c7c39d8f631f9e1ad477480a30a32))) (q (q (ReplayFast.packedGroup 6 0x1d6c84684290232138c1c080f515a23cc2092c32300e6162c3e6875b0f7e297453189b91f22049447b873d03fe429c646850f211a0e04798412586461f34039858b0eb61efc5328a0514c63e4452e89b921d61f9405081250c620dcc03a8d010cae194c68f896d1a350dce191873d212a429c013815b046e143c8468b0502f23fdc2de8bc2824b0c8c3e680730b161d6c3df8a631f2229747f381250e7a07fc84a90a70086056c84d41ff8b1614e435a86470b5601142ae853f15c5049619187cd00e6162c3ad87bf14ba28d40509071173a01d468a8d050d6a42fa03ac6bb122a1a0c2d5407381421f3400b803f064616442da860f00e61cc47cc88f714ba28d48388075024204946858d0f0fca256c4aa8d090cb23432092c8f70b222cd41998ecd067e0cec5b98cb71caa39946f184e30d6e243448a84331182398a090c05b0e82150203ac0a1007e164400b83230f9a384c67b833f06660b2c3f44073814216d4307803f0b22005c19180050f9a1d6c6da804502b608dc0d0904f138e270c51b808b17fa1efc3e0842900ea01cc37b87350e5e23d447c8121024a26dc0bc817d09c607fc1be837f0c360dca2dac0a1007e005c1918da28ac30c8419183fb05f114d62b1856505f114be35d86bd099114462ae90330b55138e0918119023e138a287c3230b2203ac02284290a7e0464271c03b14a9107e6bf8a5c854f0bf42b582a70166046478142e98eca3cb42d242a7824e07dc05742a38ad6028401f858b0f9a1d6c15487f7154e079c5268a5d0f021efc832832111ee04c213acec705f23c6c1f987f704e7057c683426d8f9a139c5b485d51c85041e0178eee820300ec69f40dd8ad215ac01d8543005502ee191811a8143037405d811f020e164405080a30f9a142c0808e38820f037405d811f00f6037405d811f00761d4c13a410180f60a8a05dc0a1014602ec02a84e30142037405187cd0202173c2e182728203028402a80a301761f340838e5d04da15ac71c81011d1e15843f5426d8142028c05d81011f3904560ed81dd1e3d041e06e81070b721f342858e42820f028402a80a301760804080c0a100aa037405180bb1d8a040408381270519041e35986e50076142c06340dd8142028c05d87cd01ba04542c8805504da2e1415387eb02220ba42b5810685d32e140518055054e1fac3598b691a4a0a32153c077010615ac7478b68822b037405080a301761f345b98b710fca1a7c4b3834516ee2c7c3bd850b16c5037608a80a1014602ec3e686cb0d920a9c2c88b730d3e0d2420f82cd05a60d145a58b29163e0c8c174856b05fa2d8c46880dd07f6143c012802908e21a8461e42e996520c8c58f803b023601ec062842b05e2084459b839d08150a9e05080a301761f3402a82a700ee044420f8b730b6a0ba2153c0bb0f9a09b42b582e884db028429741158142028c05d82a700aa138c136856b01761f3408a82e98a162da208ac53501420a9c02a826d0ad6028c05d87cd0b86049c17482fd012e026c76387eb0486304408a90bb0a162fd208ac51102b60452174c26d024e14d42e180a1054e01542b58719014602ec3e6875b0f0229444dc8a2d05d200bc2888c11222e090c0b5921720b514462a3865c85d31d6c38c826d0ad61f343c08a51145a049c29a85c301420a9c02a80a30a8e17ec921865b10f6142c39e86131dd201542a7855115ae2b6465785110d2a079c3f887f50e2a0ba478946958f6e1ecc6818e4d05c20ce448184bf20b20eac6c045fb9822071229ac26d0ad6028405187cd04e60284153852f80aa028c05d84e3883e3b12153c26d0ad6028405180bb0a8e1f343ad8591023e0a9c5b985df16c61a7c1a4841f143a143c1a28b29149e0c8c07a8299239a0fec3b290f708e109b603d826c820f00ec2b481ab020d09b6050826d00aa00ec015850b0355107e19f869e84db0284051859104da0a8e2c8803b0142028c05d87cd0ad2031c2738b730b9e048c14b8e5c84db142c3e684e71c71096e7d48a5a81eb1c6445d896281df13d44bc40a181ea163405d85470f9a1d9c12d80a100ce09b401d80ef2402400402886cb04ae06ac6928e5c81df1634077426d8142019c3b3858d0f9a15ac13940a184b603d405d85470f9a1d6c1518f53083e18c431984e31d7e05ac1e4826d0141138e34091d284db049c136441f9ea616343998edb206240145148a5d0f7e0c84763810d2026090a151c25b0b1a151c077c3370c6a285c077921b1fc2126c24f81a284b71d9c07a858d0e66151c3e6875b04b6019c38c82a320ca23b420f8337009218d450780b509c61ad4325867d0d29138e38c87330a0a1d6c57586b91a81107e2c687cd0e661d6c2a380f504b6019c38c82a30f7e0c843b380bb1ea6095408688fb0042020c03b86950ad619ac33a86790d6a16246d886331c7d0a8e2c687330a0a297452d900524d63b6c19b800f0c623e9c3fa882c84b71d9c07a858d01761f34197811304b6092436590b71cb903d62c687330176151c3e6875b18e216a48028a5d0f7e419419083230ece2dcc402812318c2091431a80b5051a03d213ac50b1a7903d672e88ed1cc2248c88e40bb8a8e1f343ad811904ea03d42c880bb0e6631c42d49031200a286c52e85e30f7e419419188ed0d8601ac1ee82a30ab21b243aa9038817703d42c882750f9a) (ReplayFast.packedGroup 6 0x18bc28a8887207623a4188443180e6050c0e8825f0b561f340508f730d6a0d0c288803b0d7a1aec33c86750cd600541be843118da39a4118863713c63d5c88e873d1dd6221c012903b11d218bc28a8310886301cc28887cd0cb21b2c2ea86531ce23d5c5be903b017e02f441390a511d2064453343439c12390c3298e3e84bf005403980a10f9a19dc337867d0aba158c2b28e0904be0f645b48343067a390c32c86531c9238fc03483f10a6e19447eb876887b3046408f803b0a32031c393862f04210d0e3e680730aba19dc337825f04db0a7c5b441d1828600541be807301421f3413681d10cee19bc33e855d0ac615945b482f905ea0d0c12f829f1c12390c3298e3f00d214e40a8896484bf1b2c3708e4283a30df400a80730f9a3dcc2d586bd03a21b2c1188c6c83a31af435d86b50cf219ac7ab911d0a5e3cd481d83e508160fec1ec88e90e7a3baa0a1c01500e602843e685690ad62e7401d927b0e121c7c39581d11ee616ac33586750d6a1af43178fcf13ca0094027823102850746050927b0e561c7c2b4856b00762e7400a80730f9a19dc342866f0cfa159431780dd009e050c365823104be1b8463641438422031c0a181d105bd09b603980a10232047c09184310cde19f42ae856504da2e7401d862f1ed510c60918f57023201cc7b985ab0cd619e435d86bd0a5e3cd481d911d054a0f8c22b88e911020f64205426d8246047c08c807301421f342ae85651c12340c06b803b04da316414380c6802b0df403980a10f9a3d8c21885c3002a048c12285b50c3616ac2ae856501ba340c06b8c588b6b0dcc39880730b1602843e6875b0d9220a45318a5b19320dfc2ed8ad515a63ea45ce401586e601cc2c580a10f9a005436488ef105221f45318eab19322a5c2f0894111662e7200acf6300e602843e685b50b5615742b280dd1c1200542a18d268b6b0dcc7b1807301421f3435a86bb0d7a1abc7e78ed907721cec3fb8613002a16d47cf85fb0d9622c47348e81107a325a309ce1d1c62389441b86cb1c5a3d5c44a88272075170e2188f6306fa01cc05087e50c26191c2e185ab0d6a1aec35e8fcf07721c3c39d87e905aa0d141a58b1b164e473417e8ac28b87184c3f283731ec601cc2c580a10f9a15742b1856501ba177c5ab8a1b06960be475590d10fd2102c7ed82dd0fee23b40a88e830b85191e1be84310c261f947b180730142048c122861b0b5615742b280dd19ea035c625461b86fa048c122811f08623d8c03986b50d763f3c1dc870f0e76072c56146138fca3d8c0398613023e048c2e582451eae16ac35d8f35035a349a309c7e506e63d8c03980150b6a3e7c2e58f730b561ad435d8fcf0e7617ec35e83b90fd222c416a81dc8bf70dcc7b182451db21fdc2e145cb80e615742b284e68b873d5c1228f350752325c8b745b58e6201cc2c580a10f9a296c50e8a791fb601ec69388ed01ba05ac2f087f70cb21b2c3298845048a3d5c576401586e61cc4039858b0f9a15ac2da8a5b143a29e47ed85e111da19643658653048a3d5c79a83a9002a0f022dac0730ad60dcc87e85b519260ef61de88b08b6b01cc2c585b513ce23b47cf82451eae3cd427184c907520f043f983f307f616f61bb83568b6b27c452790fd0ad61f343ad86590d963d5c27187190fe62dbc40c83fb05320dc474e44e3a1fa01c42b58eef1de200bc1fd8cd488630dcc3988f6306fa01cc2c580a10f9a1d6c19087bf14c63aac82e8431067e1fa43a58745214e1ad431e85ab0cde15742b280dd09ce14647608eef00e2047c778802d19260fec26f8be088630dcc39887cd00e6162c3ad83210f7e298c64c8a5d1372296c1be80a108622b545698fa9173a176c2ef904b1c121b0c3658119023e3d5c12282a51ba607140fa8217018632a4215818088630dcc39887cd00e6162c3ad83210f7e298c7c88a5b1ec60df41bf80e9045e0c94271843102a2054c0e5443189c6298c64c8a5d146a1cc4039858b01421f3403d8d2701ba150c0b585e10aba02fc05e87f70cb21b2c36486530b5621147ab86b50d760ea46018cbb1bda10c416044e394c6326452d873100e6162c05087cd0eb62aac5548fa9173a17845b486530a222df40d78d2686ff293c2ea811f007604641b98f6300e602843e6875b09c645bc69380f50a8605ac2ae83751ee616ac6af86bb105e20ac406897486fb01cc2c580a10f9a1d6c0928b3506663b3419f837d1ec60dcc3988f9911ee01d452e8a5b17222bd457990eb1f52047c2718eef1a4e161c0b5437d846e143c58a811f00f6314c58a811f0baa00ec0648c6d0aba3dca092c32300e602843e6812519fa0df447b8373046e143c613437d8646162c3e08d1d14c61aec03a8f910b560dcc21486850aba08dc2e5826718b1049619180730b161d6c1be87311f3223dc03a8a5b157e2b047d481251ddd0df63f2832300e602841b9823706fa14e41bf850f8d7a099c34285aa86ff308c60e86570ca630a44b68c2486fb0dcc11b832300e6028484a86b50b561a142ae856504ce037460f43739ec630d2092c7e5064601cc2c587cd024a1cb439881ff214e3f3c1be815b003e1f0452e8a631fce3e444d78373075207c20ffc3230c62191c0ff804502b608dc8db437d91da32348538fcf02b6007c1b989a91fce26bc1d483ab19b10dce039858b0f9a)) (q (ReplayFast.packedGroup 6 0x28402a823b0b42162c3fb82a10e4e0d842c4851900420df447b89a11c1a195c727437d814208ec039858b0f9a0924197810d1e6a04641d485e1192e43ac50f436180aa00ec09783359e060c463fb80730b1623dc52a8fdb0f1e08e2150c73100e6162c3e6875b0e3221ec88980cf14d63aac55387bf15ee2b6c19088bb1d1e3c620efc14312ce25b44ad80a100aa08ec03985a103be0a841888e8f00ee00ec938802a862321ec72787d511ee390431b882c8543050c4ad896d12ce25cc0ef80730b461b8405080550476168439387ff138a18941c382a1006a145c0ec8243062214dc4e083351156290a19ad15d11ee31746ee847d1b710c461218021004601540508e9108ee070c38787e906be0b3e19382f885431ffc39380730b42168c02a80a10a323a3c03b8ebf18d600ac32683631d221c3c45641df8142015403985a1173e1cf41b9863b1fee21b47d9862f0e4e27141b081df0a3200ac747807683bf00d40ec4129802a050c03985a10b4601540cc8d250d263a3c03b803b02522e7c39e83730c7605c40ef802b032618bc101c8fd0e4e22044608f7d06c227120efc03b0c5e1c9c44087f9025e077c0ec82cf040620c41ce8a54840725447be83d31e05077e44087f907d20f8c41889511ef905c600a812f007601dc050805504761f343ad8eef1dc20d0c1c98a548253005403985a3033234942d08e8f025e01dc34980a100aa08ec0a187cd0eb61cc418889e302523bbc77083430fe621ec1d791928253278c097803b00ee0df401581710326193470e8b7d0a9618bc14682a1052e23046348ded180639cc19a81df086a1a3c0948203139a26c21bec3af1c1e1894326913f1b150c463988015025e01dc05080550476050c03985a30b161f343ad82431d7e043419087bf14ba296c8758a4f062218c41a189a11e050d0e5a68eee86233afc3fb8e91038a1c3c3888c6502ba32048e28f8b23320d6a0ccc0a100aa08ec0a180730b461f34704869103321b8477787270c4a1464011803506220d0c71f84770c6e195c4cd8e4911ee255c7264343804219341218c5905420a7c0dc8dd9021a3604241832e86232e7c39e8373124a076445c8d8107d23d0211dc56b00ee03720ccc0730b461a4437080a10f9a06640e8cee9030a416a0ccc7d51d222e7c71f873b10f618dc72481cd1129050e03985a3090e1f9403985a30686050c1be8199047620320ccc0730b461f9436487cd01420d0c0a1837d173a390c7778b590b42015431d86290332162473f8077007622dc015831103a10df6393837d0ff21c520a1c6c90f9a1f9403988b302861a6c73f437d901a448448588a5111e3f1a1a1c73d0e76423c89043118ff61a1c36488a711562034740837311e605cc12fc38b12f5074602a8077005616842d1868902d207540978a5483331b243e687e5014201cc0a18eef0b422e74721858900761c9c413882322421cf41b9871503aa228409788e714a9050e43f88b31cfa39fc44788e108062e7c39e88531002228c450885b1d021c54479871f11321374334810b0989005603980a10f9a00540a187e50d92063c71281cf0b5619ac33c86b51cd2195c4f18e7d009e0fc40ec81991ddd073e36487e500e602843e686830cde15747218b9d033322cc4708e7e831f1abc6cb8f7282870054022837d00e6162c05087cd0eb6050c0c786c30d5e25cc7b9866f0cfa15742b185650dc2172c1ec856b0bc2286c50e9023149e138c29f8719039e15820c7c143002a0df4039819904be0d0c2d586b50d7a0c44050818f0fd21d2c0e8418f85a60b541a581db054a07640c7434380e6158c2b283430b9615ac21891610fd110c608f82dd0ea23d0c5b5865916cd0d0e05085cb0ad6047c5ab834b0686054212fc01500e6028419f87e90e961d1412f86b50b5619bc33e85630ca21c5476087f884bf02840e8c4770a3106660a18015008a0df403987cd0eb615a42ae85110b5619ac33a86790d6a1aec0cc831104be0cfc3f482dd05b61d143a881db1f9e25e4013843103a218bc4748ff907f6403c93144319dde3bac4688823105e056c56f8ff2862313a4188834385ba1fa212fc0730d7a1aec022852f1e6a0fcc1d4825f1dde056c0d289c31f3e3c642058f8b06a9097e3e6825f13d20fec1f9840b0fea16f212fc7190eb6294c3be88bb1e3106660cc80730aba16ac35d86b50a22050c00a837d0c6e195c4f1873d1dd63fbc027815f0622074412f431189ca1ea212fc7f50d7a1aec12f419980e615742d586bd0d761ad42888569028600541be858b01421f341888e1b18a2176c31b8231033a066450d873d1dd63fbc7ab90d103a21fd41ac8cfb06ee046a188c0730aba16ac35a8511028600541be80a10f9a1b2c7ab831106860cfc3f482dd05b61d4470f81d91dde21ec0e843438d6a373c35e8c4f0d76162c67c852f1e6a035c08d83f308160ea47d88b5b02be286c05f90d1194e10ac1aa431186fa1b2c7ab80730aba16ac35e86bb0d6a14440a180150c6e195439e8eeb1fde057c3fa81d104bf14bc79a83f307520d748688a6b16de3c620e8c0730aba16ac35d86b50cf219ac288833f0fd2221c439897911d23d720a1c01506fa01cc05087cd0286074412f8f730b5619ac33a86790d6a1aec1a18511007610c470e8e250c6e278c32a86cb0e7a3bac0128e2d1eae) (ReplayFast.packedGroup 6 0xec05980550476050c03985a30b161f34571801b1a4e24740f1844b208e1c3c3b18b590c462faa00dc05500ee006c571810d064200ec3ad81d506e63afc398815d0f7e297452d90eb1372293c14c891d03ea030c0c0837108da0fcc6bc922e8037085c1774019816605c40948015028601cc00c81f503ee13d400d80ff02160a9200dc1430142015411d81f71d8e13d403985a10b46162c00d822f0492090c11f89e302060bc417c8a1905fe1c3c3858b592382008c01a891b015e0dba081cec71e560eac4d081a3173e18ec4e18f2f1f3e425c314401b8286028402a823b03ea07dc76384f500e616842d182a5027204d400d8103080e3cac20480af1d222e7c387873b122a115417a40af80e6162c3e68631124a02ba081c01b1d8e028402a823b028601cc2d085a30b161f3417c8a190e1e1c2c5ac91c10c62249401181f306de02be4d083730c76103c0ec83ab1e5e0b6c3f485f2803740341fd870f098624945ac401982e200bc0598015025201540a180af03a21b2c27a8103040605e400c801b02b205740ad837319821cc4039858b0f9a1d6c3df825b06a1080e050823b00e6162c3e6875b136a26ec7558a5305323b1c08683210f7e1f04193873111da40ec4bc88870fd1040e00a812902e202cc0e886cb005e028402a823b00e608bc081810b0492090c4f1815b02f226d44dd907708be06840d1800b075624a405841d18142015411d80730b4207448268bf283a302bc03985a10142015411d81d1024e050c27a802f0b161f3410d82090b12390c6eb828318ae080c103820b11da25544a78fdb1c8a297443d89b905431c9c05b420b9c8e23dc1fc832f0991081e5cf873d0c7648f43ea8f7d1c8e122c1e142038142015411d814300e616843e6875b02ba05e44da89bb1d564344529829903ce2e7c31d923d0faa1a2a0f3c0730b161f343ad87310fee3f6c3df88ed11ee0c845768c9683a32d9c87b8b02815f00bc0508055047601cc2c587cd023203cc07f81d10bc2286c50f8a1d21a226e487e80af01560bec098801303cd074603980ff01e6046401780a100aa08ec2c587cd03a2080c4dd902f08be177c05780ab0ca604c400589a106e60eac82142038142015411d811900e603cc07f91ff03a1079e1788ce7041507463e6875b125202bc4ce89a31372295c0e887810e320e2a0e8c02f0f9a1d6c05789a314ae3cac3c0871902f21ffc0ac836c816705c400a80a100aa08ec0a180730b161f343ad81d1005e0bf40fe81e7023202cc4cc899d13462bbc4dc8a2514ae17842ef87810f061b5436586530cb21bac3778719115e06040bc80b706ea056c8ca888083cf05c40e881fd0252079c365812704462c0a0f3c17103a207f417e802f002a028402a823b028601cc2d0858b0f9a1d6c0f3820306e20e0439387ff2382008c1b583a91e06081c105873111ee3f6c52e8a5b146a293c3c087830dde22bc42088771389082e8378372840f1d6c4da89bb1d56294c3c087830dd622bc3dd89c511ee2202101c1fd05fa028402a823b00e6162c3e6875b040606044dd89b914a627cc3c086eb1e061efc3dd8489092a10f2101c02f14ba298c4dc905d1ea1079e02a815d14460bf4050823b0f9a1d6c4da89bb21a2117c5298781054e1bbc11c41d182e2005409480a100aa08ec0a180730b161f3403b803b03a20dcc75f837503ce080c062820704860c448a4420786ea1b2c0fc90f5178d080e08c812f0d9607e42f081811372287a0f3c077014208ec3e681e7025e02f436584e71c85079e75f803b0142349c2a181690b06089c19a41d182e2005401d807700e616842d180550f9a1d6c571858303aa04bc0e881f5040e030c0ef86250d12349c3b18509082e0bda0e8c015007601dc02a817115c6160c0ea812f018a0744050814300e616842d187cd1a4e3c0c0f384bd1a4e278c31082030cb217545c6820b16f9080e69387270c42278c70e85370c9a1fe438a82e70ec6080c6d941e7802a00ec03b812f018a0c04151817083a3005402a812902e201dc01d8ae303aa04bc0a180730b42168c3e6875b03a203140f38f0306020a84151c7e905ba1e2a150c58313c639a429b86230c9a145425e87f905ce1c546df876304070fd463541e780aa00aa0e8c12f00aa01dc571858313c600ec2d085a303ea030c0ef802b040e0a540e841df870203d4568818083a318842848689118207443268deb1cda10cc65c41d18e7a080a0b8c01503a104a6348801503be3ba4094909f20b504a605081df1dde1c6403980150b461b840a1812912da015411d85a10f9a1d6c0b8887b03ce01dc0978211169a294426584d883cf1cc42c48adb054505c605081df1dde1fd415487191dd201cc00a85a30dc2050c094896d12b6015411d85a10f9a1d6c39e837302e2162428c870d0e3e21b43f48345067e3a640988cb30f0231ec55d8a510f6a079a0efc073002a168c370812903be0a845cf837d0faa0054097807706e61cf45cf81430252259c4b6895b00aa3df41b08249021a0cfc3f482dd12490df600a812905420dcc5cf863b0e7a077c03985a30dc2050c4b3896d12b602842d08589005e0df412487d50e4e1fe428c88310eee008c0108041073a2a94344832f24b10df61d5839506c31c9c3fc8f7d168220c2150c1df00e6168c370814312e6259c4b6895b0d86)))) (q (q (q (ReplayFast.packedGroup 6 0x35c426980bd188602cc0f581ed05ed02ce2698d711df20c0c05e80b3188502f611b80bd067a23cc5a78df701b224346f083730d76244434185ae817b08dc11a8ced05e60bd4070849f01ae021c6f08df7169e1aec454814b0b4e243c1b940b389a623cc6fb890d0d7e244413388a9114a3ac46d340af8b1e3d2a050c045233901ce319918280a3217438a401b958a283a00cc56b0495005603980150032016c3a08fcf0d6a006c05082bb00a216ac09286510799014600a801900b61d0405082bb003601cc7e786b500a20b1416587e901661a4437080af0f9a1d6c2d081991d1e01dc01d812f005604343118291047e1934344923d10b60f1c4bb8173118223141c98b4c8143005416282cb0fd202cc34880af00e600643a0805b1f9e1ad405087cd065a1b842d5867d0aba15941ec826c803702cc361801b015e006400a82c505961fa4039858b0f9a1d6c1b98731017a0c843df8a6314b632642f0837f0f9a02bc039858b01661b0c00c83730e621d6c05e83210f7e298c64c85e1023200543a0805b1f9e1ad416282cb0fd21a4437085a103320cc4747803b1d7e0c4478f40bd8166006400a874100b63f3c16282cb0fd201cc15d81bf079604942d081991d1e4312059c7cd00e6005416282cb0fd2006402d87411f9e02bc00d82c90d6a02cc05e85a1058e1a6428b858900ee00ac0d781d9030902f635a8e430cb217547248b690c3a03fc35382ba816716ac2ae85651c8617545b4815104f22962028c073003200543a0805b1f9e1ad40a185ab031e073a00dc0af00e6006400a874100b63f3c35a82c505961fa405087cd1c120144830801a815f01cc00c80150e82016c7e786b5014203744e8823a80a301cc00a82c505961fa405087cd1c1215748268015058a0b2c3f480a10f9a382403980190e82016c7e786b50aba16ac16382c900a23b840ec8ebe80a301cc00c80150e82016c7e786b5058a0b2c3f480a10f9a38242ae85ab00ee0b1c164858b0eb601443618d250bb604bc50d8a1d00763aac8688a4f068607641b9824306223d5c0f3405180e6006400a874100b63f3c35a82c505961fa405087cd1c1215742d58077058e0b243ad8e250b0600ec365802b025e188c028864d03b23bbc815834311fa0e4c27a88c52075014600c801500b601dc01d802b0e8206bc7e74019802a0b1416587e900e602843e685a90a9202bc029823b1c1215742d2866b0cea1ad42c48e1d0c6618d439f83d11e3e18bc0f8401580e6162c05087cd0eb6005439985a90a9202bc00c811901f203cc07f823b0bbe286c50e90311d56434487e8a4f0a4a3dfc832800d0002002c028812f015602b407881f505f604c449484f5053211d424d8495250d014600a873300e6162c2a4801902321f3405085a901f208ec2ef8a1b20623b6c31986311d5641947bf826b01fa02bc36580b30b4a1abc7128c510696127c3f487511d0d006600a80af0a9201cc050801900a21b2c05985a50d7a1abc6288b5d04de3742059c6cb00e602843e686770cde15743708e071c4a15ac2e540af8a9201cc6cc801a80a315240398733015e014436186af0db6256c2d2867d0aba02f42a480730b521ccc2c580a10f9a2e747a485db0092286c1219031226e02ca028c0af0a9201cc2d487330b16028402885a50cfa157404180bf173a381c0608edb1c0a40143258a5d1ea6090c8548f7e818318cc32a88811c1502fe33e866f0a921ccc05ec0bd11860d4a05ec71900e616a40418563141e40145278a5d0b9615ac23240518a9201cc050866b0cea1ad435d86bd00a202cc1a986351c3638142e78b5a816715240508b9d1b9638346258e05091618cc31a88811d0d014603986bd054a07d435d86b50cee19ac2a485a901421f343ad858901823fe4061821703be01444bc8881105618cc05940518d6a19d441790a500a202ce6a48dcf0856329a028c6bb0d6a18cc31a886f035a0142057c54900e602843e68b5f015e38942e78e090aba169433586790d6a1aec35e85891c3a40e481d82a50c6622044748216815f152403985a901421f3435786db0b4a19f42ae8e090ad62e743179034803300542a4807301421f3400c86af0b4a19bc2ae86e10dbe13d44b589731c5e24147044019802a152403985a901421f3400c801b09f213d47ab80af01662d7c14585cf18a638242ae85a50cd619e433d86b50d76162470e8e31007618cc31a84970ffa10646d940b389ee3d5c27a84f9002a152439980730b1602843e6875b12de25744b487e905a21d2c3a280b30f7638cc52e8655200a3b6a059c0150a9201cc05088f70166169435a8f2d10de32347fb83d30d020712059c5630e2a3c3c3fc8377073e22ec6a540af8a92006c03980a10f9a38944ae87e91c5238ac3a288bb173a323470386b50a59006e05087cd0fca1b2471240198a9201cc2d480a10f9a1b2c7128b5d06921fa409382dd05b6045200ac01502e202cc00c801b00e6042c07e803b0b42168c02a80af017e02f42c18ae2817f01cc07e8a54817b00ec02a8ae3123a00ec03b8055041e030c130802b05e205b44c940af8492075412a401b82e2028400a80190166015411d814300e616842d1858b0f9a1d6c00d8119025a04bc36585e115c628742c180bd017e293c14c80af08e2349c3108992815f13bc0ee401b82e2028400a81290032) (ReplayFast.packedGroup 6 0xec4598e7f0806403c82384570b0903c60788ea50aba16ac35d86c901e503c607887d10b222fba095cf6901d104961d5815f0fea04cc25440f99fee0f240b5836e81e723cc3e88e8081e335ac070c8f30fa2164473240dd8fe63bba060c897016721f46ff4097812e03c404b8341068a030405987cb05fe22dc6fc889f11ce19ac4884097818202cc00a87cb012e037407086bf0d7603cc191813d022503ce07983470692201461340f399de306c674834b0226036459240e1812e038406040dd812e0304059801509aa052c06e80e19dc6244445382f281bb1354267890d0cf21afc35886bb054a044c19180e1127a24dc0798c2b01ba30a2079c323090608dc3a6837310aa164c66d40e182262cac61280d91a11025e060833d0676025c26a84d301e6025c05980c1067e243447987cb01c23b8c4888683114e229444f832701f213546e2847d08f231cc6ce8287198639fc49e8e8881f31f2c45989310e4e1c5439e88510b5e164c73040e1867e0cf419080150d621aec30b85470a9a29dc19340978166030419e833b067e038419087cb19362d4404d808d012e0bf41938be5023a42ec07c89110d7e1aec62280d91bc503e63e58c9b05fa2b3c566890d114e22a4452889f05ee37e401488b306a21c9c0ae87150e5a1cf47e08047017103863e580f916a20384092821702563b8c4888da9114e203a095c6bf0d6231141388df2824b22dc6fc889f0d46239a070c0f919362f9486081251dc603842128da8824b1afc35886bb188a0a9411a8f0881f3135426980c301e7038435f86b1054903867718911113e11c2060c8f301661f2c06080e1067a0cec19c833f1c9a2e446668dfb013e030c06540e1818223cc05980150f9603e407980e10196030c08083231a3a0d2467940f391e602cc3e58345068237ec078c4d305fd038607880b30f96005447980f901f60c8c76382f101c22c843bd80a705fa03ca070c8f3016600543e5809f013a33345d783491dda038466384d3126e115c66940fb98fe027c59840f9827a0d2c1918d1c81e72e5c5988b090646115c07d40f1818223cc05980150f963414726832306920d141a58eed1d8e37746598b6d1c8e0bc426989370136394422b8bf681c304ac04f8b5481bb34cc41340c389aa134c10b40c18a1602cc00a80c1064604f41908ec71d721ccc77f856911e61f2c3ad82d705a600fc2c5859f0bd61eec7408e3114ba296c8028a4f177e030c32988971cea17142bb85150a2e189442b81b7035e15d2061cec7137e21d44578dfb0f060d04178929f0899030647980b3002a1f2c0608d1d069218046798d1b127a24dc68f8d2105ae0b4c86640c191e602cc00a87cb067a0cec19f8b911bf613540608eff0bd2399414680d918e9030647980b301860cfc19e80c1064d030e47980b30f960cfc19d8dfb1d0224dc74688750ad2162c3e08a5b149e2efc41340c18f9600540798e64817f1ba433586e6816735c416b832311e602fc0608119018603e405980dd0b223d7a059c0c101f2030c05f88f31ae20c8c07086bd196204b40788125016613c46fd89391bed04b60618d7101c21af465880c101f2046405f83031df2133c26982a5042e047c08a41298e424372078c0c31ae2038435e8cb1018203e447983031df203c42788dfb0fa204562bc810281e3038433c866b018623cc6b8832301e2239445a8d2106763802078cef90606030407c8721104e1e7a070c0c101f2030c05f88f31ae20c8c1818ef901e2040c08a879f01c2236c26980b3104e0492059c0c101f2030c05f88f31ae20c8c059833b1a3624e468e40b389a6030407c80c3017e23cc05989391bf504966ff833b1a3d038616b82d3112221e4070411585ae0b4c3908799112221e42134103a0321e8207ccef91ae20b5c16a82d3058a1f7c19f811f158503c606180bf11e635c419183031df203c439087a10aba16bc7b040f185ae0b4c43f889901c33a2c7428d1f127e0cec6ff40c386063be4070833f01e21aec488889f018503c6070833f067624340608119017e35c4078859101e7164c2a6861681e324ec4288ef905ae0b4c44c8f0a81c3030408c80bf1ae20c0c77c82d705aa0b4c1628ac305e6047c45487df12221aec06ec5790c29030605f88f31ae20c8c1818ef90182243406e8f3305e622a448886bb0d6e42542c98d091e7a2ca206ec32311e60304486833d06760cfc499889f12221afc35d86b701ba135426982a508ae0bdc01290950b262c4423e8b4881bb2c345a582370b260dca060c0c1067a0cec19f8b8b16a9030668d8b3106960d1c68e893f19e502fe4798d7106460c0c77c80bf0182037439080e116620d2c3d08d1d0fa2180a070c3031df20cf419f8b910f421f442bc40dd85ae0b4c44c887f172a0cf468f40bf86063be43588911017e227c179833f018740643cf40c1823223cc1818ef91ae2037408e811f0db21f7c2bc80c309b603047b7833b11460bca06ec119060635c454a842106760cfc0608f2509b6115c06540c3860635c416b82d3023e15e4641889910fe393c04f8cd0818323cc269812b1bf61f4406086b3018610842bf80cb03da098c14340c3823a026c1438be8818323cc2698dfb0fa204ac77c8cb118921b6406c8de90bd2136c7b78ddd1146027c21040bf91524a3a05ecc7f01362ef2059c3031df2)) (q (ReplayFast.packedGroup 6 0x1ec5df8569019106fe37b80310eb635740df8a7105f6294c67f41bf806222cc3e588f323d621fc6ae856913e2030c54c8942837b21fc4a1415585523732095c8f31f8231341918e168187006426a80c322ed032e06584d309aa006403d8c3a819700c4065812b02a906be40a918f012904ae191812a82ab032c478803110fa06bc3ff83230f9605540c282371d5605ac54b8fad06a106be43e80cb00621fdc1d688f106461cc420f8184835b13ac22041998ffe0e1c1da878682ab23c4191818514ca28142538bc3076205aa065c8f1006201dc06583f302aa0eb43fb83f50e62403c1788321030a297451a818f90fa21020aac8f10062055443c87f311661c640c78812825722cc43c88f10f9604ac0c2418f93e22a643e5894282ab032c1f9807700323ab44788031200e063c1d881550b3a3e7475c822f0642129c8058fdc831f1ffc1f988f1012e05ac1b7836d076a0e2c45b84fd121a20bc700415580620ec475180490c72056c50b90051fc229740d484930309032e03b80191d5a23c401880cb140228dc0aa8321030b1cc47e04155940228dc4ff90051d721cdc0aa40cb80ee006475688f10062063c1908eb90e6e06147a983b11d46128c802822f14ba032c0894185803223c47568077031e0c84086822f030a128a0c7c8f1094206161d883ad1d7d05ce00f857b1a7d05567518f530222032e2c58c4c8063032c82a8030825709944a1403182aa04ac1d483b1075a00c45258713164503861d683b10ffe49e2018c155121a04ac1d683b10752441401888f1012e03843ff8787070e13f46798333056e3052070c1550062441409583a907620eb4070873102d623c400c857f030a3d940b9418591e2280453f84a5240a08bc31881c30c663d8a0b9ca371349038638b87090e1a1c843c383711c0618c4853859301c104ae095803102aa23c488284a113fe43ac00c857f012e243403d8f8d152a3be40648333006e0b1c1598f851aee13f4591412b8062055447891050942280404580190afe04640a2823501d24324486812b19621084665825d03da098c3848643214d00c600c84d5028a00c20aac019019644140aa8119028a135411a817320aa23cc095873d06e604943464173819600640aa8145046a135408c910508420fcc0b98373025723cc2c9812a82e72a5403d80cb003205540a281411d9a0b1c15a81d3165d05c6023804506e505b67fb878682ab00640a1c57f00f63e3401d80c8827f3e3408a412d80522f0a079d15501d9032e00c857f1d5a3e340804031803215fc26a84d30dad006600c80310b161b2404b88f30fa21634065812d027e1cf45cf891701e6244433886df028621fc0aa40f3803200c42c687d1012e162c065812d027e245c364848701e504fe479887d121a3a2a096c019006216342c5803f016a18c45cf83f11e4100c609f816d11e600c43648019121a05cc09681711d0905ce04b81bd027e24343e888f300621b2400c80f31cca05c634885a30dbd05b643e813f806204fc0b2c7f90e7a005460a4155802a03cc15f8f0a827f23cc018813f0032245c5cf873d10fe1b2404b84870286214c0de80f282871f4400a80971d0a39f442e82bf21e21fb209fc87f00621b2400c888f025a168c48684871d0904b63648e5f025a399a018c097027e050c43f85490d921f440188e27037a3892018c7d110fe1b240188f871cf9050e3648549027e025c0a187d10fda38940338e5c829740c40b24143827e1524364801902861d443aa87d11c49050e2a486c9028621f472f80671c4d050e38e87f90e72050c01f82e90e29050e36480670ea61f4472e413f8032052c28e803f027e15643aa8749028621f43fc84870d621ab4435413f8032147409f414b829600c428e803e80631d54018414b90fe14740a1c03f027e15643a987d11cc104fe036803e8063226416c855880330054191813f0062163c00c80970fda3e1c10982cb05b6134c27e833319d104fe2d4803082730fcc1fa882081c3011c3f9873711e221e4319913a8063006404b87ed05960384018855d0ba204e41b98237012e23cc191850f066630b209cc8f10062006404b80150fda0c8c06580750f260b2c3a88ea50666347c68d892f1a4100c604b80191f0e00c2099c9eb1f3626ba096c6b10dbe19c448740f184ce34a40f582f88063025c00c803111e203843f6832300ea0b2c3a8833310fa347a070c019012e032a018c0970032032c0188519003e3ba40ff90948063025c00c8031203215ac3f7803b0a9e1d2c28c40318032025c01880cb802a3e1c06f40318032025c00a87ed11e60c8c165871b0e760ccc68286bb121a0afc38a88011221006601886c9003100c624386b10d5e038200cc09701e204b409980cb00f6403c0188019019216140aa8216803301ec00f81390fa600647214139806e01ec77c8ccb08421b448a6871707e61aa477e4031812e0b6401880c90b0a04fc06185030b223782099c11f0266054403585911c6e39742e48e1081971f44078812d0196134c04b8df30a020a72065c133023e032c3e98e5d0b72390a099cb8516e216dc5b340cb99963e34210872109b6032c45186a311c9018e80c8062825b1f4407880971c8604b42b5811f20322e14031c15100c601ac28c412d802a03cc35d82bf01e204b4097d019199504b603d8e4303ae) (ReplayFast.packedGroup 6 0xc400c826501a611cc777859300e21ccc1548505005e05746c4841d14b602f462687c105da1f1c08a40d380e20aa428281f5217600bc0ae80d284cb0dcc2c98323006201c40b8873311e619b415485050ff2025c1cd845b005e05746c4841d141e02f429483330c621cfc1e88fde84bb08ec07f89110ff20974418845908923b1c17b870f1c2a3272130cef90a61097600c8097047608fc28184cf04ba3be4763830d1af63acc2f5879e84bb220c43b8019027603fc1b9873311e6025c3e587e71d8e3acc2c5859900ce31347558a970c4a252434486c304b715dc30c423f8ff22214948423b8ff2083c26987f901fe00c447989111d6236b420c83c902da0e440fe82170d3a2fa210bc8f309a600c40fe822b17d23b8c5ec420f812e13f40f588851061080e7a9873f07a22fe20f3c1fb038906b60fe8bc081ff03fc0f381ad0406134c40086830cfe19c433c8031012e1c9c3b191d303c61c54758837503fa08ac39c82170f9622dc3f3820f03d62f2210bc03103fa057439384d3003215e446387a505f62f044f989b91445080e0d688c901fe19b40f3837310021a0c33f86710cf200c4399872704061d8c76391d308121c54797802f02ba22b4428832110623f041b88a5d042726e40be4203803215e4101420f91e619e41078ee3113e36aa107ce01114636b20f5c09723cd06b60f380ff06e61414341867f0ce219e401887331d8e474c0f182a90fea06b43ad87191f4e248452d8a4d1f823c041908f2e835b1fd41bd8ec7006207ac50584d3116a07f40d6823884071d7410141e781fe079a103ca7d038907b61548d8902ba269c00e80ed13d6276a0f3c03100e205c41b985050d0619e447983230b5e164c0f387c70f8229dc52d8547000a00bc6c481e283cf0dcc2c986790d0616bc399832311e600c403881710a0a00640f3875b0f963f0459c8e6514b6151c7718005063603e20f3c8010eba15e42e088a3113e232c7588dbc83c7105c07c40ff83da1bec37c80ff046e00c403881710032078c479854d0646081c2c5860f03ce0012103c07101da269c4a28e9314ca400c8cb41ed81fe08dc018807102e2200400c81e30e7a153419181ed0b1603b44a28a651f821d8c65a41ed8c1e001406f815b1f8233140d041e7805e056c51d90c683c7141407f82370cf2099c018807102e21a0c04b81e30b5e164c1918ab501da30844d383331d260acc66f8c3883c703fc11b867904ce1a0c01881e703c616bc2c984d3012e31041038c3883cf08dc33c826700e205c433881fd04562ab47bb89a70b26422a07fc8010062006404b81ed01fe079c3ec8ec703ae465c8c3802f03fa008c020803520de26d48688b05082e0edc1b741e7812e1f9c3b1874521e103fe00c81e70b3a1ccc02488f30b16083c40081e703da03fc3ae85c1003215e2105c15f07560fd4333835c81ff00642ce858b041503f60188019012e04ec07f80fd0a0208a40fd898e84171ccc02488f30416083e6268a5d200a18d4294420b913e228c341867f0ce219e40188019012e15e48cb8ed7230e232c01781fd0456008c01084d324ee2fa41b7820787c213f20f6c01903ce1674399804911e6162c01880970a8e019c2f385f10a4a155c2aa8a0f200a07b47cf89b714ba1b3c626876303c604542e08b1d0612228c1db8f9483cf19e400c803f03ce17dc09d823304c219fc33c854d0c9618d43668c6683cf00fc2a380310032153439988c3141e40140f689b7149e1b3c0f3929f0eb61f2c45b8fb48407232c6bd41ed8d0619fc33886791d8e075c79783210e663f047e888c283d73b1c0eb41e78eba00fc400809713fe3b1c0eb81e3039e0fcc1fa82f906423c3411787eb00961d3c82c41e387520eac88741d78eba102461741cf91e6134c6b68f07094506f680780371eea41fc00240cb84d209ea061c3c902d902261d5918c806302240188019039d00c60eb80c3006206f41918fc114ba40147f380cb02e2022400c809703c60dcc0ef823702b6067c0d089e30c1e016c027834d0aa63c8a0f1cc710a8e2bf20efc15d02e20dcc11b83ab033d075e0448eee837b06f47a9801903ab15ec57141bd811200c400c8097037a1f9c3a98afc837b02240de8eee83a700dc7ba891c837b06f400c8ead0186022401887cb039e00fc2a381d114ba3f041908805118640a476841d1a00a230a0e7c06715f906f600c80cb02e73bdc1b940c38196006439983731dee032c399837300621f2c00c80970186162c0b9805b066606fc3f385530c1e06f20dfc237064623cc6138d1d0d7e45ac13341bd812e1ccc0b9805b06660c8c044803100322bf43e585530a661f9c68841739f92030e065873306e608dc191817100621f2c47987c1218629745318a5b14ca04647f38f91149e281407680130186278c41240c381961ccc1b986eb011223cc018801f004e2b941a88a5507563012044c0310f9623cc459808909a6030c7558a970379030e061803111e600640df8fc1189a0c84191858b1d5a01dc0b981108187022426980310f9623cc459871905f63adc5298a9d0379022680781bf007600c400c81cf0b16030c7e0832106463ab403b90851d72044452a82f11eea3d4c0448f2a818700c445987cb11e6296c7558a4f152e2efc2b480c30379073e0df803b11e600c400c8c4d14c6296c7c88a4f1d5e))) (q (q (ReplayFast.packedGroup 6 0x3b1c7a982f9022e04343e1859f0276244428081fb17d1082e269808d0062082c76582fb035a3bba11ec08d042604dc1fa823d02be46fa11ec031011a084c09b8239047626a411e83230b2635a211ec08d042604dc11c91d284770234109813721d608e477742138e621ccc44d40919d9604548cb87c70a8e153453b8090826f23cc0468019026e465c2a3854d061a045476587c714ee474c763815f0756230c50581bb91ba0d7209bc137203206ec457830d003223cc08a8ecb0f8e025c1098a5d0f7a1f043768efd07e6282c09c8261004a086c7fd421386f60574018802f0425086e15b8332841f1c940dfc03d055d04de39088db037502363fa808d0e4204dc46d81bb011a3be20ddc0190af235ea09bc08d0fee03fc3fa86f70dfa00c400c809709a63be444d8eef11e60dd40fe81bb0a8e019c08391e30f62140411186cd026e17dc5f141bb8fea3bbc0fe837502ba00bc0bf8a3f031e162c2c9803e831f1bdc37e89f714c606b493787c4826f3b1c47983f509a63d4c3f58aa304ae24446d64107864602e62c98b3881370364523408d8062023417e84d30dee1bbc00c8f01149a295c8188eab13f23f0409581ad0646151c2a680919186474a046c7f50dee1bf43778019011a1f2c0488781149a40c47558fc102560c84191854700ce153476388c31ea6026c2ff811081231bdc01887f50fee1c0c15480190ad23bbc017815d011e05cc04d83ab026e18d402480912085026e37b803105521c0c3fb87f51dde00bc0ae808f1d8e006406d87cb0e4e023437e86ef0172026c095803f0a3229742cf8599004618a431289b9017a264c12787a703e502e67638eef0f9622bc3bf8a4d14a23aac4dc8fc102560c8403380b90375036e39383050732241a05ccc0b0061023e0188071064605c405c8fc0811b00c43fa86f70f96041c4578eef005e05740468399011e086c04dc0310fea3bbc01787f70e4e08fc4798019012e151c03385550aae0b7c0ee81bf00de01c409d832d23bd023e01887f5020e22bc777802f0e4e1f2c479801903ea023c0fb809b0a8e06fa04dc15d006200bc3fa87f70e061bdc1548019025629744c481711d8e00fc2cf859d017a04dc203823d125502363f887f5020e22bc777815d006200bc3fb877b0e4e1f2c17d87030dee0aa400c80971062220c3f3808d03ea023c04d81f708e6083c203812b017a29744c481710b3e00fa046c0970fe21fdc01887f50e4e20c444187e702ba00bc47986f70032063c08c808d20ae31347e0812b0b16036c190854d0a263b1c0888137004e29120c7c15d006200bc3fb87f50f9623cc07f86f70032063c107812b14ba298c4dc905d20de02ac03780711d6604ec2cf89111721083e018802f11e600642a3850b037e2da4038813a820f00c43fa823b04ba041c107425d8f9623cc01886f70dfa1bbc00c80a70efa29348188eab189a3f04095858b0646151c2a68ec71186474c0fb8eb284771f2c47980310dee1bf437780190232027c3be8a4d20623aac6268fc10256162c06d83210a8e1534763811111863d4a107c0310f9623cc37b86fd0dde0064107801300de01c4049877d149a40c47558c4d0256162c2a3854d1186474c0c78eb2841f1f2c37e86ef0062083c2b4877d20be02aa107c7f70fea03fc37b8eef041e057411d40ff8d0e03fa11dc5470437415c095420f8fea1c9c3fb88f30f963bbc00c815d031e1c0c37b82a9037e04ac28c8a5d004226e44c4906f02e23acc09d859f12222d820dfc0670a9a04dc3d8832314ed063e26a8128826f0aa41d591fb243904a636682690501034e47883ad031d02f607f891111e602f43fc8019012e034c09484d3041e380445b8ef9182a1cf491f81371dda37dc4978dff10ae18d46f8413784ce08dc62441298ff20d441c5821b1e56009c01489c506d24534441885b13c61f9c73a40d381fe244447980d30ff203fc269820f07ea10646d640d3817a0eac07f891111e61fe411f80d304ba04a438a873f0e7a1ce41e9826b007e164c6c34129812e1c3c77c87e705961d441e9886c81a7086c11f80bd075603fc48888f30032367c1e982b3037e3bdc31a8b2d1ce902f607f8019047623cc48880bd01a604a42c5803f1d8e3acc26a825d026e37ea12ec019012e1d4c2fe87e7190d04a611d812904371f1c09bc7cb1df20c343cf412981fe034c00c823b122202f409b8599025223cc10d84d50d9a37ec7768df684373b1c7a987f9048604ec08687150c4a0bb41718689043611c209bc8f3003237a426a87b082531ce439f870f1ea623cc11f8019012e09ac09483211d96396c76383050f960b7c6fd813709aa267a094c7390e1e23cc04b825d021604a418682e10f96371c63a847d1bf509ae00c80970fce17ac6bd41298e1e23cc09487cb18ea37ec74684831262367c42c8e8a84bb396c3e587e71a39034e05e80ff122223cc11d83730ff2006404b83230b26034c12e87150e7e0ccc6878d2119e624dc49a8d1b0bea347212ec5930eca0bb42d78d0e81a70dcc2c9832302e21ccc479866d0ff200c404b825d06661cfc1e88fdf0c6214a450b9005128a297421d8c4d01a60c34238425d8b26343c29a85ae817b03fc488823b04ba0dcc191803100e205c4399866d0a0a02f41868fc114b6099618d8eee817b0dcc1918171012e08fc28188f30cda) (ReplayFast.packedGroup 6 0x85c5f486450d761afc5ef81c30b263d4a049c7210cd6236405e4091921a02340b587ff11e2025c0cc835109fa134c0478c1501821d1c059408f811e023400c80910256151c0338093149a40c483b854d0aae08f43998ec7118606640ee8eb2812704ac2a38091011a023c3ff80190a9a024c1c5835106d205ac1d482708127006409580310aae15541438091011e00bc04681fd1e0202540b58a5f012626d204ac8b709a602343ff809706de0db4524838f012a146a095c2870122023404787ff0062025c09581af0ad21c9c28c802300820d441b6831f09a622dc41781eb193d04ae0488031005e023400c8a4d14a23aac09586f90df61cc439980f91dee056c0388045131106be14387cb0eb61e043c188b7035d0a1e048808d011e1ffc0188019012e0bf41c5835106d200a40b583a912520c8415983331dee1ccc9468fc084e31ccc93f41af811a023c3ff809107160da41d4835102d6056401388f300321bac37780db035e04ac52e89e31fce28d45368825065205ca0d7c08d0032025c2a3854d0aaa155c17583b681271bac00c8092812b1bac00c89ef012740c4755812b0a8e230c2a640918f9623cc047808d006200641f98f2b09a607f417e88b7088627bc4fa89f920623aac5298a9f1e02251c375812b1f82151c033854d06461b34138408f811a00c438c808f07e63cac1c082fd012a4594780408f811a02443f980f902b61c1438186f7006200bc00c808f02e63b1c0248093050229348188eab0256151c4614093811a00c417e892906423f0452e8a5b1312293c0498bbe812322cc38c8019012e02440d7887f0a9a15546ae8a6b13e23aac54c88f30eb61f2c39987e715f2250c3de847b15950a063ad8cfe847b00642a6808d140e3b9c07c41af811a0fcc795887f035d024643f809107e6023479581af91661c640188381035d02460488a711ab90616489884281a70ec439b8a7b207e284a053c1f7030102465298a37006200bc04680190eb62efc67f812b01261be437d87310e6603e475d815b1475023601880d3047a00bc0ae837b01221d6c1408bbf19fe029c851828714ba024411e80d3011a28bc84b83ab091a0612143c0d301220a045df80310eb633fc053823d06f6057401791ac8503034c048823d06f6023452884cb1b5d08f6069808d00320a048cb800504f2162c3e580d30e3223cc09587c10df20c8c11e427984f22972140c0910032153439985050a8e23cc069808d05521c643ad810713be474c50a88c2835f0bf40d7427989963572138c8c30f6109a607681df8b163f2a069c0911dde034c1d580190eb61f2c13489a914ba077c77b87330256151c93f41df806200bc4798071008a08dc19180ed077e1ef42c986f903be36244e1426981a60eac00c928b1dee3f9c06983ab02be26ba085c5470009007628280470039034e048810b064600c4038818514b6034c1b981710a0a0992069ca5d146a023439880d284bb1d6c57c423d811a0aa400c858b0b3a23cc3ad87cb0e6634da085c0910e4e023400c809723a6097406d823d0aee15bc1358279065a09a452e8a35021613543d880670b3a17ac0e581cd0e660b7c069873911061d5a085c09123a6097400c823d0aee15bc135827904d229945028a5d137223cc190815d006200bc763810b0f624a5c0fb84a5094e0d3c0bb410b803209ac13c826914ca28143e588f3065a0c8477f8ec70b3e042c2f5828101fe189448889930d123a045c88c7502d207cc1388208850323cc1d6890d094e3a045c88dfb1b3e09c427683d484f33b1c7a98019022204342cf824f23f109ae2f685ff007d09a619081859f820614399837284bb023401884d305fa08e427581ac847b00648e9815d006200bc76380911ea623cc3e5823d04ba13540fb86cd025209a413d8119045e4a5c086858b0642415c3e0425d8eca1d8c76387271ea6090c3d8813b00ce167c08685190b660bb4011924e847b02447a980190f961d6c4798ec70e4e02344c5823d04861ec409d80670b3a167c08685190e660c8401186290c4a1ef44c98a5d146a034c07f924f0b6508f604891d30f961d6c479815d006200bc763808d03ee1b3411e8d3b08a60be4190825d0e6206147e980d284bb0dcc3998bb0847b13543e58019012e38645f28eed17c5024677c8090843f21fc40b42138a8e162c002420ba322206207ec3f5061a0452048c08d0032082c07e837302be0eac04889c713d20d740b98137941601147dc821e8123082c07e8373012200c400c808b1d760c340b9854d1d9601c411b803901d903f60488733026d024610580fd04260eac1b9873301fa084c1d5820b01fe09ac04680910472071211dc59301d9024607e88b506ee0fd426988f3006200644f490d11e6e27bc6ef844105f607f4048421387ea2c748688f9f13de27f46ef926f1ad9082e07e83ad0e62284c53c8a61026d03f60468019042604dc1fa823b13fe082c1d6890d1ada0c8c07e91c91ded03f61fa8d6d06463b1c47984d3094608bc190825d1ea619c4343810d01fa045a105c23b13e600c4109813701fe226c11e826b13d628fc105826f838a09b60ae8a2284d70fd426988f30062025c28081fb04d62444335867b083208a45ec426b87ea134c01880970a0207ec6d687c317d109761fa84d311e600c400c80971ada128c1908323045e)) (q (ReplayFast.packedGroup 6 0x1cc0608091232e3bbc2a380a30aaa155c63880470e663cdc53f809510f618cc652407380e645bc0398ebf008e3bbc060858b036a0f240c8816c80e7030403980a30122165c2ce859b1ec60dcc17e858b02d63ba4777802b0e3222ec04281bf0a3206bc3868a6b029e3aac7cc41bf8eb603042c5809102d615a42bb8785149a3aac7cc8d3123ee053a0d7ceef0fe621ec4094073818201cc1e0814f22d23b7c3898f1b008e162c0da40738182162c04891d3008e01cc2a380670aaa155c0d78c71012b0f248e980c10b16285c4a28094835f011c0da4073a3a603042c581af00e607120dac7f30e6e21ec31988e316dd01ce39b8071008e047411a8072835f3bbc8e981e321b60f240b683711fee3ac477788bb0e3201c40238ee900320bf4060858b012205ac399875b035e1e143bf85690f8e146438f81b513de29ac0bd843f103a07ec26788770dba25fa0dac3c90182162c81181c7012906be1918a4d14ae3aac81189f90f8a03b4245843e825b0c0c83a40c181820f240968005012218cc39b83a923a63b9c79b8a7f030b3d9c777412d825a0012060c005018204b6048854c825740c463840ff8ebe15c2069c32702210306002854723a631c479b8a7f0e663b7c04885550aae011c2c98a17128a0254319907111da1fcc833887b194a05ac0a7840b10123cfc1c288951cae192412c84c7099a13a4195916c812b3ba4048816b02da45a4103857b1a4e01ec757805701920c048b6409182d6030404880ff012a0012048c0910b1a15241e4863301a63bba07fc09101823ba407f86310c661ff207fc0910a921ccc2c68edb206228a480981c4812b3d4c0e28811012a1acc35681c281a70ea41e4873722f23b6a060c0c102460712060c0910b5200140e2809987ba06d204bc1230369025685b8810812302440028f63002a02543ff81991dbe0e4439083c10032233441881c71625025600a8091000a0dcc43d8097012a3c7c88285911a1a07145b28123067a2dd204ac3731ec60244002809710f605ac774802b012a3b1a04bc7550392225204ac591023e005477c8b7500d63db40a8833d1a1a0bcc191840a81233d8c0b58ee9005615948e9808f9ee622c40e24031900e2a1a00cc08f00323254018408d8e76429a018c097011a006404880c311e2023c018900710f2026404a40318062023479540978032023c04b81c90a060712018c019011e025c4e58019011e071404c808d0032024406188f1006207ec5f4887d0d9a37fc6fb888f0d2e1ffc46a4099811a0064048890d01850246046808f20220e440f584d3012221e447888b50132223c6fe889f20d5026643c8095911e37fa049c2fd063e0262048c08d00320f2407f808f2022134c0f58391213e23cc0488f530256244435b86bf0385024600c837311e6023404790111fee3ac4269803100e205c4191859318fa437a00cc091012600647518f3714fe3f7200cc8f3012a134c048808f011a006404b80ff22be13f40608391116a04ac48886b70d7e19ac4728c4701a643546ba412b916a41ac70040d3812a22d404b808d011e457c27e80ff09a619ac4728e0110aa21fc6fe40c1811a3fdc0498733011e427c7a0836d07e60304002854701a607444ff410f8e4a0c240df40d391e602540488019039e2fb409d40c1811a3fdc047909f06d6025c04a915f09fa03fc049873311e6134c2c58b8f0c6a17146f8900510d2216c52e8dff189a21fc34640958122024c046808f213e451c1a88ff7012a3ce47514091846e00c4038809300920234047909f11e60c8c2c980ed0122022c7fb8a011786134c8a34093811e00c400c8ee90a9a461c00288f30f96162c2ce8071008a08dc191909301d9024611b8045006201c41d8808f011a0c8c07689a9011628d450080951e1a1ffc8a3408f80320304048808f0b390246060858b0062024c0fe8091005e1ccc83789b520624a9a060c031012607f4048802f011e00fc2a380c10e66230c0878a0e8183023c04880191ded023e04880c1011e08dc0228031012607f40ad802f216205e41d889b520ee281c44d40c1812208dc018809303fa134c0ad808f005e023445a838102fe26d44dc8aef13f627cc04a844708823fdc17d83f311e60c8c77c812d05ed024e047808d012e024c77c914f10160acc19940bd8b3a1f22059c73d008605c44194095876223c476940938122056c047808d1e5645348a780250052011411b835106de1c447fb88f110f20ec40698fcf0c620612048c08f011a006404b816b0122024c4788879012a243405987d901823be4795914d061a3af405e836f1e7e021c163870d100e20244488da11b9211e42478dff18ee11742818247190e15f434440c1811a0f1405ec08d012e3be48a78333101502ce04a808f00320c3477c8114812b0244049803109a622d41c081fd016602f404a8d42817b025c27e85010399025626988f1012a3512059c03103fa024445a84d3012621e447881eb016637f46ff8095913e0252059c3eb074e0b44448409589a623c4472866b0d46243c5f440938122023407f8ff701f20f243c3808d1e5623cc046803109a622d40fe81eb082a024c115866b0d4624447004093916a134c4798be917ce244433588e4812302340b5808f0062025c3ff819906a2134c0fe84fd0122226c07c8eb10792105447980930456) (ReplayFast.packedGroup 6 0xa545dc8bbb0caa06e45db409380620f147668073001e07f447b8323012600542c88ef903963db417a82f3010e021406c866b04562ef403a8bb481b3164447b8323020a16ac6874093803200c41e28ecd0646081c14986dd00e6003c0fe8bb903722edc329854d176500c647b800f00e605ac0e7818d03fa085c12382c505920adc01889c9029a060c0498c0717ae06cc14e8ba309062fa2018c16b00e6003c47b81cf031a085c12382c7058a00c427d82268063073c0b58073001e23dc0c68217048e0adc03883230062060c049811f18622fc45c186430b561a14337822a8127073c0b58073001e23dc0c68217048e0adc16382c305960b1410390a700321b74007807302d606cc14a80d91e220c7c17e8093182e120c64540d9847a40ec81c831f112a2332018c1cf02d601cc00788f7031a085c12382b703fa00c400c8bd71612047c0c18207180e190c31e81b3174603642478bff17b6165c170841505da1a245d782fd1e2215f408142078b26011c47b8731064618cc10385290f8e274a123c1fd00320ccc59a8ecd059a0b4c19d833f044e08f45d78b0917d20bf4215811f1df23c741d38bcc847b08f436d86a3207508f61158aaf082a2a12113c1fd09a204741118afa842f01cc007818d03fa073c0b58031122a19ac33d86bf0d621aec35b822b0386015c7b183331d9a164c19d8aff023a0a920c6c1cf02d600c40c689150d7e1aec35b81c3009a015c7b183330b260b5c19f82070c66156492b418d839e05ac00c818d042e3be47c690191a4e3c943d080570fba0cca10bc7f300e6003c1c0816b11761c6440d8a6b1d563e642c981e19ec6349a0c6c1cf06460064007816b0ffe0dbc1b583f305c20bb41b8818d002a1d6c0f082270dba085c52e83bf0f8e20ac4178974844f1d6c47b87310646134411a8eb5097627f44f084410ee610f210bc9b903e70604039418d80321c84466879f0fba086c0c641e180e6003c0fc81f500f6085a0e7c00f00e605ac0e781e1048e07ac0f981f503fa01ec54a8217802a3e92105c36f0e263eaa0f5c10503d507ce0e78073001e078447b832305062ef20f0c8f7064607e40f9867b0d0e078448a8bbc83e707e4131866b0d7e089c5de41cf91ee1cc41918019001e01cc0b581cf03f2134411a8ab3183230b45cc8ab118362564111895312ba30a454a8c2b184e20d43ad88bb0ed61c1c3ff8a011785073e007807302d6073c1f9836f1e7e1c4c3ff82f3055607341d341cf8646003c03981cf002a2a54038811f03fa07cc3198c3083e723dc0b58f630386190c0f9810516620a4c5de41cf839e23dc39883230032082c3e387e10fc61f0452e9005146a085c02391ba842f23dc398816b1ec6070c3188643039641c40f987ff020a0dac6878f230a6e0aea0e7c8f7064605ac2c98f630386190c0e781f28417006436e88f7064605ac1038f630386190c31e81f3020a105420b8d0f185a338c051859709061a24679829d04b5081e47b87310646006402386330a523cdc8028a7f14ba41c43e28f990eb226aa0f9c8f719ca07ae1b788071229073e0828ce3185a03645988483053a33ca007c00f24e507262bc9260838f23b467540c1823a324a02cc11901d2039c11a80710289003e79581c9038e0304007816b245621ec38c81cf030601620e8c7f3141e3cdc4f88a7f103221141b88da480b31cc46528a7f146e3e642c5859300b1073e43d87f30e221cb41b7836d11ee0ea41b8820b1081072600a80c0838f0304007807302d60f041fc922d204e49343f9887b0e322064388870d14d629cc0c1903115de28fc00a8ee704fe029c26f8245098e23b43989070830718c45c440c18182003c0c1924d20323be438a830d1de61e7c3ee821b1015060e03980c10ffe20240e7818281830304007807302d600641e0922d204e493444787131012071c36481cf0392237c31741cf8b0218ba0e4d0190b821e941a2831d00c6047c2338b86838f40642bc8c870af21fcc80c88af11be205c7608a6b037f40c477341839de6406464340dd80fe030e12781f2801f453c00a800e80db00340bb400f80e605ac007858b007e151c06183c107f248b4813882d04aa0d9c03686310706407c0ee88ed11de13d426340c3801e162c01f854700e605ac00c914f01863afc2a68737036a06fc0c083711e5603740c187fe837f265c5198f2b0cc22e6c06e41b583ea07dc27a813b252906be01781790cba07d40fb86c309ea04ec7df40dd86da0e2c38c8e76818700fc319854c818321dc43d87ff086d02562a3887b0cc228a4818914b0a99003e007919b2499003e00780918b3a153401f400fa29e1d6c0b583510e321fcc47b87310a0a18cc43d90712276003c3838a7e80e7024406080732022030c06e80950c66167204ac0731e560244060858b00e6252c80880c3035e297451a809507521cc447b90070fe621ec42040dd812a0ea4039901101861cc44a588f70182162c04880dd035e297451a88490fe2451a0d7c0191f32323c386914681bb1cc447b858b01ba29748a3914f1d8e1c4c3ad8a890f89037651a80dd10910256039901102d614aa039c09500e63e5c0d7809507823b7c03980c10b1602440a791690fe21cc443d81b5008e44ec47791970af23c442aa8557228906d60519196835f18c404a814f22d21c445c44095a3a6))))) (q (q (q (ReplayFast.packedGroup 6 0x104088887b0fe605b447b873120e229fc53c8a3713e2206477a86ed0f3e1f1c1eb40f980e6003c1c081fd030201cc00781fd132e29d44dc89f301f226d45778381006205ac5228f971ae200d4020811110f61fcc40c86eb194a05b63188633030602343a087110a360b7c1f487868223003c03983c902da04441d3406d80e6003c0fe823d00da004c0ee8073001e0e0411a803102fe265c4dc8a7513e603e47cb8ef90032090a07cc073001e0e0445d8719088a20741f9887b01f1090e4dc89f3132e29d4039800f07023c4480c857914d21e741f980f910f61fcc77a41dd8ffe1c9c0a78019048e1c540ee8223919a49020eec2470062262c11e806d033205ac5228041006a01bc7a9800f00e607741218eb30276167c0868327063e0bdc20b8222848f08f403687ff029e00643938199006205ac5228041006a01bc7a980730e1e07741218eb30276019c0868327065a0b7c3f0888b0ead08f6007803105f60bf47648ef900323c4408a41eb8b3a00fa036c06d029e00c48cd41e384aa3d4c258406d80e600c4007806d070206640b58d351ea63b1c20b8415152200d40ee8eb30b32167c2d9410383ba1b72036c073001e01b41e4816d0222040c01881eb0b3e166403680f903c6088e20a85b283d701b4018803f022201cc2ab81dd0f61040e08183a682230f241f4816c82070f240b6803102d60ab4522406d8e620064039800f03fa08d401881110b3a18cc47b81eb1e223be408184d100da07f44ce89f30162111c2b48201915e1702081cef91e2200c4763859d0c66162c039800f03fa08d47a9816b048604ec36e810d064208044ce8a5d0162072c3e285690a8e019c3768103168621ec17081d0840318cc51a90710af203ea0f5c0310b16003c763859d00e607f411a8f530eb607ac121813b021a0c843e28a5d00db40144dc806d03f107ae3ad81fd09a208040fc800d02ee26d44dd89b91d56117c4f981ea84031d6c507900521fa278452e81eb8162111c3b887ba822301cc00781fd00623d4c0b5803f11ee08f42aa85571d8e1ec4548822300822ea4100811104ae0c9c18f851b03d62eba11ec073001e00c400c8f11007e151c0fe82350a9a15e4319823d133a275c05481191d8e1ec494b861509a21b0c13d423da00a26e40368526846b00c4039802f1d7d089e92389ba840300c47a9820084431c844668ef9117d05d61af8175055609820fcc5291c6a149a082c72108fd025635d8104806300c404a86d2827f1cc43df87c50f8e23bc09f41f38a8e061a0e6c733056106e611782450246039204ac09506e621ec03981f3005e1fcc0dc9019001e0e040fc89bb132e117c53a8817115e073474f80c105f615a44ca41cd812a0dcc3f98073001e0e0443d80311ec607cc0fc899714ea20643758817116a22bc51989b515de06e41e0816b048a3d5c0e18631039a197c83886c311da40ec110897883f301cc4ea800e81a347945074095806201cc0a78809012a005c068862e812b00c420581b909fe3be4039802f001e07f410b859303f218cc04a421780e2164c02385a9023e005c2a38c71141e285c87e894501524094073420786420bca0fcc0311fee053a0f9c1b9006213fa0dcc031001e07cc0a787ff0fe21c34389840b06ce05ac0398d3501f240c400a8ee704fe01c401781fd0372146401082ad05ee0be4192831e83e7003c0398a6b03e61fc43ff8381117636420f9c031029d07963e087bf11da1cb43988f7c83c31d6c375876b0f7e073e2c585930a9a005a0e5c0b1015215a408c8618837315a42bc82fd11761c64058918b1035053600c86c30dba134411a811d1d3e432c13e413f8dba03ee30c80670c2903661c08fc28063006406c80fb00623be4788813e80631d6c07d807b01b2003c0398031029a07d40fc8fa4806303ec06c803106e6164c399817107923fdc1918a0f14b614a463887c50c62151c4768fdf0e1209fa0a6c031136e0f240b6837103e503ee06c8031079205b41b883730b261ccc07c841503c6003c7fb8eb102e20c8c00c807300e207f407d875b05fa05342a381b90a5218c40e58a5b134e1f143df87a300b203b447691cf093a21bc0688881045622ec4748bd483970bf40fe802f136e278422288af1176220415041b98646283c50b900513c2251452e8742829b164c1918c71020e283c50b89e1128a10f424580ec81f7036400c8f111df201cc00781fd00620f240b683711fee3ac480c857920d229a206cc03106e6164c39981710646036429f8cad1351036600a816b152a349c04980571d99024e7c680fa806305ac01883c50126036400a8a951f1a3b3407dcf271a4d0366049816b040e0782049c031075223dc191800f00e6024c2688235023a129c50189d90ce5024e039800f03fa00c447b8019012603640a680fb08362c2408f86dc81f7003c03988f700620f1404980d9029a03ec11584150372072c10385a916f1072e0f290a70e1e31544c340fb8646006436d86a30d4240ec0c68cf316623484682811f085e03ec3f18f11113a335a0c6c33f0665053606c809300e6003c0fe8031029a0634115866b0ce224520c6c67b0d0e24520a6c01908361b742c8811f00ea2bfa06cc031078a006427c833300e6003c0fe88f70646036414a8bbc81b300c41e2801909f20ccc191801912b2257c039800f03fa) (q (ReplayFast.packedGroup 6 0x35e41f981e7991e0c342c88260831f05741d687f70e6223dc00c88cd0e42060c38787110e82063c1b88375106221dc4208a791f3e35e47c281391d8e0634831418f82ba0eb43fb835913d628fc840802f031d078e09683ad0fee1cc447b8a37003223343908c6303ba0fd40f188491082060c43b871110620dc41ab89eb147e06440ae8aa083c71c8451b812d11ee07741fa8ef90032233463183ad08be29e47cf85871af23e8c00981e30f3a1e7c2b482fb03ce02c20f1ca37025a23dc3e387c10646474a0eecef90032418c18687c71d961f020e4ca371e6e006446687210e6606b4007812d0fee0eb431988f710922a0451f81c92296318c777854904da323a0e4c7331e6e00642c9858d03f2147c4ee8c8e835b1ccc31a80490b8a164c0fc412d86e63bbc3fc8019119a1c84440883106e23cdc007815d039206b42a4926b00023b1c505812d212106b600c88cd0359072679b87330032233415881ada48230520b4c12d00322334390800f02ba35e43fc888110620dc41ad8355075205a20c7c0f9160105a600787f706e626d43f88019119a1c84440883106e21bf40ae806d10de21c447692410a92041c7a9817d005e01dc07c824a825b00644668721001e05748188eab21a235e43fc888110620dc41ad835500321fe444083a90dee1bf4466872110620dcc007806d10de21c4476870f025a28fc920858d18021f143e38c890902063c831412d86e200644668721001e057492080190b1a15249358c010f8a00043e38c8902fe07f483140dd947e26d400782a90eb60a3c061c015018600c206dc01901a606d4048800f02ba00bc31987370b5a0eb43fb8aef11ee2122069c00f03fa0dd40ae802f02ee003c1fa837502ba00644da8a3f21a235e41aa87f911020ea403688710446030e00c812d11a2034c00a8019025a298c2ce8727039222043fc80150b3a1ccc2cf859900ce162c76388d10eb608fc41883990c4a18a44c980db05e23cbc23181690185036e1018ec706420c9c3df81ad0f8e116406e82f71dfe1c3c28c87571759034e7638f53002a00fc39380db0aaa155c0d78203047e0b7c09e80d2835b1f143df88ed234904b653189f713d6003c0ae875b05fa0dd409683f5047206b42c583550dee121424087c483930064399802f001e05743fb8633075a23dc4248611150206d44de41af802a0244319800f0fee1cc40ae875b0a8e06dc6a38019075a23dc4ee8849150228fc82281ae836f151c2c580670e3211a20b6c1fd0369044600a8091007e167c19781110c4a1922088c00f0fee00540488633007e162c0cc80311dde00bc0ae82551ea6045c0e183a902da26d408841998e6220a47e9906682db1fdc3988eab15de4344414884911da325a08bc727004600a447d811704d6019c28c414f9dde1c9c3998019106218a41b88aa1136a265c8188eab146607e405b81f70dc61b3432e865f0a3e313419788ed123213342278c0c816f04ec781406d8c7e1fe41b98631001e2204036809500e61c9c05b88cd1dde20c41b8814f191e00bc007815d06e61ccc2c6854921fe3b6a0a7c02f02ba233439981fd02fe26d48188c152482163492d40b786e61ccc00780150eb63bbc0ae802f016e151c01f858b029e26d44dd89b920623aac868845f13e607e4005816d05fa0dd40fe80a901623b1c08c81e307ea0d542228771180105b601f85990b161c9c1b987f911021ccc468823f106218a40b5816d01ba3bfc4e7851881bb25d44bf923d0892116c0b480dc82db1fe4440872711a220c41cc823f0b161f1c3f085eb0f76146447680351efa1cfc16f416b91a21b7474a84f50f8e353c4bc414f805e003c0ae811184da06d40bc40b7829e1c9c4408373005e00540888a29145640c44f08b43025a23440da80b6829f1fe444080150e4e0dcc4da89b9206227cc5a1803f0aaa155c09688d1047e20c41cc820305bd04b600a800f05fa351c15e87b0822300bc007815d223206ba081d09d02fd025604a80f98af600547924095835606dc693406d86e61ccc31f86450c6201b40b885930a5240c45148073012a00540a387e315fa15ec2a391a101f5025646687dd062a3c9426d407f86020322039c00f06e614140b887330b2618c42948a0f00e20992036c7f911020dcc007806d0e4e01cc00a813d0fc601fc2a3809510620dc4777850b02ba00bc07d86c302fa0c2c32e4095802a04f4007806d11a23bbc2a387e302ba00bc1ba81fd0a1605fc07d89970d8628cc32e407f801e0dcc0398015027a3d4c01f8599012a2304467868900fe093c193810c812b3bbc3f1872705aa0b4c16688810ff2003c418839d09e6040c4bf40738e4e0b4c16688810ff223343ee8eef10620e741898c83039215cc28585a5007d01b61b982d705aa00c400a8559030d00c66aa90c4801f00c475f80f90e4e1ffc018816b029e291400c8235119a3be400787d70d89003e07c803102d6291401a8111046a35c439381990ffe053c00c8041119a0a1417d8c1503ba01b4039800f03fa3c8c0968203065a1d041b7816d11ee15242c6855907e6452c01f8a0f012a27846be8d01090210f211ac01500d907761b8811180da0054018816b148a010401a80f90ffe0dac1e080190e4e23346b8829b182903e6039800f070200c40b580f905f60bf47648a4520323be46b88019006a) (ReplayFast.packedGroup 6 0x20c2b180151ae208d47fb901924a23c3c011803500821ce439f886506d60fa416f423580ea1fd45058a2e84370054811832302e216447f242138646080e2c987c483f33c4449341e78076079a0f8c02d005e079e07c851883c706b479b81e283cb3dd401b8584839305f40d3c37b07863b720b4c15902be484a07dc1a700e203ec1b98505001e0aa40b8816902ba00bc0dacf4f04d905a61b98549001e03ec1bb87f5055205a47e241a7801e03ec1bb87f505520dcc2a3818702d31c6445d881b04ba29aa07dc3730a8e152407d86310c8a18fc0b490190af23b0433785af002d05a61b98505001e1fd415481710e32164c399875b202e14a207dc3730a92151c07d8169031f09fc3858f5c82d30dcc282800f0fea0f3c0b8854700e205a40c780051dd2162c0d180f111da1ccc13c8c4c83470fdc28c418f8fea0aa40ae8d5d005e3b920b4c5490a0a003c15485471f8a461c0ae837b005e007c0118981038626d4053824481f70dcc2a48505079e05c42a389031d0e21dc0788c8f04fe01c410e800f0fea0aa438c80fb134e05a40ae837b005e26043c6416984fe00142c5837881f709fc3fa89f10b9a001477485190bd217ac89840f18e122a4a077c5490a0a151c7e285cd030d038600c80d5001e03c4070863701de21dc77780fb1e6e29fc47b884281f701d400a80da81e3006444080d501df0e2c2f240d581a6035403a80150121035600c818f11a2035406983731102068c0d380ef06660b4c16a81b501f503be06a80d306e605a43188b331fce27fc1d58019064608dc39e80ef1efa23b425483f3138619040b8818f157a306407882670e16021412082f10b9a403a0d3c0d501a60dcc11b80191102068c19183ab02d218c45998fe713fe1cf40778f7d11da129c26789c7146e01d43ad818f11a20b2416381a70f8e25fc0dac1db0db9069e02d873d1ff60792077c0d301aa05a400c88810346063c468837310ce069c16482c703b61b7407741a782d203544338019031e234406983730e7a22041b041a3802a01d20c7c075002a034c06a837302d218c47778b0513d63e6c599809082d3035406983730e7a006484a81f100b62c6207dc4f30fc625fa069ceef01f6034c1d580c30359034e07d801900ea037400a8031005e034c0da91fc818701d450b8a151fc20ca406140fb80ea05a4507900514ba285c4a28a1501aa05c4282875b002a1ccc2c983230f7e01643e38eef01aa05c400c85cd00f615ec07d86dd0076356406441699dde0354638854700ea00540b4815d0e6603540b8859318e2151c1918075002a1d6c282801911020aa44d48a5d15fa00bc038843b147605ac4dd826c82d305740b8850505522bf409cc02f00e22622090c527042614a206dc0911d46036a06aceef00ea005409c80d501b7036c01840d580ea1fdc39888f7075a063c4248a7f146e00547cc85930a9a04e403a873111ee0eb43fb818f109229fc51b8f990b263d8c2c5875b06460efc53c8f9f08be022c00a8eef02ba0aa400c854102421c3c0b48c81111a00bc03883d503461c1c18d876d0ede035405641a3864600640088abd087645fc10d418f8c6601d400a80910e6223dc03a8015034621dc0d3818f14fd068e3188139214e01d400a816913d2063e51b8f990b16153430741698e221c24777815d075a1fdc00c83590b0e356a09cc73111ee01d400a81058c6e0eb43fb884914fe2a0479b8f9b1666026e7518ef680eb006439088cd013627a453f81c9020a01d409c88f70e6235e43fb83ad02be21241ab837110621c440c1413982d2072400c88cd0e421fe48864075820a1c8400c83f307ea41540f381a31df2323c831826102721f7408f821b06663c2c16482b311ee0eb40a88b3f00ea2d1a0b4c10502ba026c53f89e90e4200640b488f70e6235e40c787f7075a161c1f981a31092418c77c826103061f7410d813882d304140ae82a90392006446687210ff220c41b8816907e60fd482a81e703463be411a889b191e3b2c130850500e2011c08f841c82d304140ae809b13d209dc0b441058392026c4dd8019001e04141b8839102b608d40be41e382b6271c4dd8329135e05f45cf800120f9072604d8a7f003221dc44088f70e62069c00783b10c6e210a0d3c7f70801068e1fa830c826b05741868f8d06ea161c0fe90a28137072451b80190136003c3ff81e311ee0ec43988637182a1cec3a081a71d8e35c402a914f1dee07e40ad8203020a0dc479182231502212437e823502fa26d483b81a3045e08cc09a8d390fd508d601782219e4a0882111c15b1f3628fc51e81a4840723dc00c88cd0e4221dc05a884300722a046318a3f005e108a0fcc00f00323b7c1c883db07ca04120d3c09b001e078c31b83b111ee08dc19181f907e6069a0fcc3230136003c11b804503c607240458f37084201c405080ed023e3b9c01c41e38392226a04dc1c90136226c0c7c3ab02be1cc43fb863714da2a0453c8f9b1f3e2ccc096c9b306b9026e0e48019119a1c8409688f70e621fdc1d681e3031e026c4248841030621dc388910c8137079c1d687f711ee117c00c8a7915063e7c502835d06ae3e8c0098ef922de07e48e983230b2212842548f11085a026a0fcc161191e16448e841e780320fcc1fa81e6831f0eb43fb873111ee1c8400c815d031e21243088a791f3e))) (q (q (ReplayFast.packedGroup 6 0x40145278c710a8e005c2d7856305ea0bec1408eee80f300dc03787cb0eb6005447690351d5a2a2c45b84d71dde21fc42380f480df01bc0628005010600dc47e8901120623b477780f9030e079c00a875b0e321c2c315862701a6048c1b98597046e3d5491e8141028a01e426881db21b622ec1f6807c82471414399821314ba4014083c15501bb06b400740d3835600dc2eb898b1ea90316041806f120623b42a38eef018a03741bb80d30e66478c78f80f90646041c53b875b0f8e04ba069c3f501f23bbc1b9854d1aa600547cf8c8913fa034c09282372069037607c807b01b90316037808301f223f4480890311da0314313907901bb403c0f240c5801e03e47778547006e03142a681ad141e278406e875b1176041c03b929f1d5a43e406340dd835a401452e80dc818b03e40d58037002a189c83c802b00c2031400a85590e922c3a069c233216503160078ee1046e1cf47fb915f213e00dc77c807b204210847c68a950e9e1c54027805b1a521c9476682df018a032419d82110afe13440918b0c8107240c04180d3049e058c11e8261864605c403882370a8e03cc39e854d002a164407689a921d6354c587423d91da240c037808301a6093c0b1823700e205c419188fd000a162c07689a9128a022c11e90eb09962994500873d1aa61f0484f8ff717861f1c26784d1161e00543ad88bb21b61b743e2897f0dee21dc42a836b0e324612079c59301e5096e6b8909f0e361c941db803320d9058e12780d3010601bc47e89011206096c4338162831300cc5fc8f1482c73ba413083f506ee0eac6a989e91e6e06b482d81630312106469142619dd2427c82d86270c95096e12780d3010601bc47e890112062e7c0d68a0f1f3e354c84f8ff71dd2189c8368a9100a6096c387873910ca0dac1b7916d082a35c400a898b1571096e03789030106034c1278b9f035a283c7cf8d53213e3ba45488a4f13c218d447e890104ae0dc41c6825b0eb23be431580150e324a7c47488bb0f0a32f421c82e31702344c04e92ae84b701bc84f8ee91522014c8368ff722be093c0698083120640b4787825b1ae21c5c1ef80150eb63b5445d878510e204f40bd894d013a2e0212dcec7059e40b212bc04b1fee427c1b583c7206e10548af862715721d944c5902d002a35c2127c06f23a60dcc0b88903064601bc476824e81a701bc48188ed01a60dcc8e9832302e2093e283823d935225148028a650e6631c40e682130eb63f120b3c7f502be0d641ae81a906e20fcc11990bb08dd034e481806f19be23b404188fd1202059c31580d302be078c191817100e208dc09283f303fe10147f48caa83ff08dc191815f217613d40c8819f08de271c779808b002a09a20f1cee90122416c00a902b1de640642b98c8682cf337c02481ad0c6a285c7f081a502be32fa069c06f197d020e777806f920607fc0b3806f01060384049802f03fa030e0ad8a0d0359024e07087f900ee03e401d824b035a103450780c3136e0ea411e8180810723b448181ff00de0124069809303c6056c0b38901049e49ac2a3803f030e16940418565136a3d34172424f81a64064476890303fe01bc049858d02ce283c8028f9f136e29740ee8ec70702412417280dda032322407c80dc83c700bc80c80f91912061c2a3926b200a297406ec7231995024e03781ff1206024c1d5837b03c5024e0ff816700de034c8a780dd012607f40178381048f056c0bf8195936a40c40d640939d5a024a07fc0ff035903766aa802303fe059c03780d3229e1ccc47e8901230e00bc1c080490a8e03742c5852501ff283c4db8f3081bb00a478880ff032615f44698ef90b81034e48181ff00de23b448088fd02ce1d6c00a815b00921ccc0d68635141e285c80289b71fc2297419481a125320ea41d584990dba04ec3e287bd0b161f1c30a80f90ade15dc0178193032a3cc2037c1ff1206003c15480d30fea05741bd806f000203743ad871915f2424206ec06f0002240c0ff8167001e034c1bd815d0fea26cc4c1835a80df240c0ff8167005a003c069837b02ba141406e802f212200bc0ae87f5055243444c08a2f00de282a06ecf53048100b600780d3002a037488b802d005e3554522416783fe1ccc282890311da05c42c98243001e034c1238c710a52151c32b81670426297452d81550e3203ba0b3c15d05521bb43ad80cf030e29ac0178166848f034c3fa87330a0a283c8028f9f0b9a2974517823904261d644074243835a40a450341ff86e61cf448188ed03fe2e7c84a832302e2013c12181331fee091c1d4840f10e1091e11b832302b626bc4e389c3011626dc0be8003005e3ebc076413382b603541d58133212d090e013823702b60dc41a689af1fce27fc25483f3206e0dec06a41ff90ba07fc39e8091002a406477d41ff90ce2174318837302b6240c1918171046e08fc4e389c3011626dc12182470b1614e40ff80ed00e20752123c17106460dcc0ad873d0a82037c00f8015047a05f40c08003005e07d48d480f90d5508f6013823c84870c8c2a685330b2214fc120c0f915c508fe0b8909a847b0dc40ca80d506d5086e00a85ab01bd020e48188ed1d5641dc041821b047a05c439e83730b2e056c11b853d0c62068211ec56f0cfa19bc39982130eb601d480c8ec08107434433e868511fa2404481803f0b32) (ReplayFast.packedGroup 6 0x448c3ad807102b600bc0ab87bb0dd61be451389a7029d055e3ad815b005e297453181391f221bc40a7d0e509be4454237846b115e0bec3bf4113813e1fe403780190552044a083c7cb0eb63aac08386fb0f75044e205825e81df03bc05fc051013e059205eceef013f027c05e8156813f01bc43f814f017e044c04f8007003223b42c88163116a04ac54b8a9b1d56132c7c48ea682af01bc028887f029e00645cf885302ae1b2448484870322358205fc06f0d9200643e8805106e6001c484804302e2425425f8853017e09240e4819b1b2a0a5c0da41c998de418414f829718b62c5c04e8ba082af01bc0a786c900321f4443f811300a20dcc003890906ee055c0218171212a12fc42980bf049242ec0da819b090e31ba0dacd9517a6418414f8d83013a2d120abc11306ee053c04f800700de00644768163241d02fe3648127017e39f45c3834b00d2055a0b1c5911df20c348e68083135a14fa0a7c09f00a2053c4da812500a20dcc003806f003200bc0d38f30829f001c077807102e2027c037887f00a20dcc089815f05520064092802f034e3cc40a0c981132e1bc453a80ce82571f443648940817b01445cf863100de21fc1b98007003200bc0d3815b1e62034c4cb85471466482c05e41298046461a092c54d232d044e028809f021b1cf4587409f80a20dcc003806f0032027c8b4802f034e3cc49548214813f001c03780f500e205c400c87cb002a23b40e7810d0f82298c52d8f91149e039c5df809f050104360378019002a01442a680170b2e1fd448487db064204343138ee903461c2c79d8ab8821b01bc00c805106e61fd4003802f034e03fa083ceab13021be462640ff9aba4aa479840f5802a03be028809081a71984185817c801b0f3c80289b90a4a3b6c00680010c62070c0e4816080a3001c037801901fe3bbc01780ef1d8e0cbc069810d07f601440d680c3142e07dc7f0824909be0ca41d484c280a303bc763806f00320cbc00380d301fe1fe402880f51dde04341fd82f11212003c1e782551ea6041c0ae84c30c6211840a7410d805e00640fe80c3001e09547a9815d021a046409d84d7025103d6037801901de014419780ff01a623b443b8853020e03d4777410784aa3d4c08b825281eb1ccc00c8049035a18d450b9031200a3f845148a5d142231342c580170226151c839813a81df014407f806f0e66141400388ed02e201c42c98c4d14ba296c8028eef06360372028c0ff0e4e034c003806f003224243ed8ef900a203d4083832f00de00643ed8909000e034c07f87271df2014407a8107064215e4777802f0a0a23b40b8807101de1f1c2e088db03fa030c00782a902ba06d2083ceef1df23cec083918700ce468c2d94107805e3be400f80230042086417c81fd0972030c0e140ef8b2629dc3e08a5d14b6401407780dc81ff034c037801911da041c07f920f203215e477c830d0f4208648e687c7004229dc2a3918681ff01bc00c87330a0a001c476875b0f961c6407f815514a229741408c4d0f7a164c190813081ff001c0378019001e45a401781a701fd041e03787330a0a001c092875b0e323c045268a512062041a092c06f116a034c00380191212406477c80511d8604940a080170a8e21fc095802f03fa05140078f971e1e18d42c988511cad05163fa815d102e4aa40bf412b80de006448487db22d218ac3fa8627102e1a24535812b02350506399858b0b5e3e5c89e87f507e604bc7e289ed23a504be0fe83a31615049677c901901ea3b0c069857900de22d400380190fb61a1433791a311ca17043d285f10612461c8cb802303fa08ac5e583a51fee0332091c2a91f2d046e208913c81a701bc00c80d30b52001c08d8127023224242d280150ebe1f44476812502463d4c7814125800e046c093811900de006448480d30b4a19f434285a9002a1f6c2a39251003e3c0a091c0490b1a0054399926b200a29743dd86fd1f2e44f480683f31f1627b208dc0d300de00642d489090b4a00543af858d0fa21ccc00386c90a92178c50d8a1f206226e429283370002003c80691d31ace09ba07ac85f10ca1c52069c06f0032005c0698f870ea60c3a069c06f003216343e889090d92121c72e40798bd617f400b400781f201bc00c800700f103162a6818681071f442c887c080fb1ccc1014079952a12dc210405190c60142003c06f003223b400a87cb00f21cf403e81cf000e153457e81e70e16020c08d92130f823fb413c408380de006403c8373002a01f40e7854d002e2bf40f3870b01061c64003803b0f9623b45728a4d14a23aac26587c122660c841e1840b0415020e45987cb002a00640a28fb704623d7426b840318e612b46fc407d80ee16747568eb909823e7203cc06f003201f403c87cb11da29dc2a387330eb61ef452e9005002a2bf40d680fa80fb01bc399875b11da1f2c03c87bd14ba401400a81ad006101e60378019002a2424476832100fa01dc756807905f6032400f810d09720bc203cc06f00320054476890900fa3ab403c83210f961d6c0418a4d05022bf40188067009206b431a8113142e3f8450840838e6640c475587bb0b1606b48d8407d86421ccc00a80190b26313403d8a5d14b640145278c710a8e005c2d7856305ea0bec1408afc80f30c8403780190e66242447680790b26313403d8a5d14b6)) (q (ReplayFast.packedGroup 6 0x1812068c30d07f61142044c0bf133901be4cb8a751031007e03782a901123be42bc9019003e3c4464781150b82332c06882fb115e23340fe802f06ea05743fa817f136a26ec4cb90d108be29d440d86f11f0617e474f89810dba011c2a681ca803f40642bc806f01123be40cf80d106ea007c88481db227a046c0fe83f3028629a421e8eed099e135c124813b0a760a920a1c9f3017f26e4136401f833e034405f8f8d005e07f42fc806f02ba0dd4154801f0a0a011c0b7401f833e034405f8f8d005e07f417d806f02ba0dd42bc8ef902fe26ec22f8e9f0286170445781f91046007c39d8c1483f321fc0a24143833e034403783751f1a00bc0fe815d02fe26e44f982fb01123be43ec8f050f2a007c1d0829f028a33246b1401f833e034403783751f1a00bc0fe815d0a9a05fc4da90d115de461c01a8023003e0c0c184808911361fdc5d282710f22091484340bf833e40642bc80891df204543d280bf0a9a005c8c385970b36008434d82f70826104412985b2817f01bc068815d06ea40641548505008e050c0f381f103fa02fa0a1c0470a0a01bc2a3860b18e2283c2e68142833f40642bc806f01123be4186900d049a321c8e68115004222bc46d81cf0f8e461c3fa85470a9a21fc3998c71141e40144f88a5d10261bb43df406f81123be478d806f061a09348e680290042484c80c9187022a323c2a3854d0f8e23bc53b418b808a07dc837898d04dd04d677c8303064a0bca037c06f01a103761c6909f081645b41d9832b06de0be4388914080df01bc04484ff0d9e003a037c0dd136a41dc007815b01123be478d8045081615348c3801f0046278c0d280170752166c79f836f00de1c44404864d1f9d03764da903101b9022677c801900ea3c440448579203204542e08ccb191e0bec45780d1070207f40178135001e01240ad817f136a26e483b89f3088e29a423c847d033d04d680c80191e2215e46658c8f01a200bc0fe8075070204d40ae90a2826b01d43fa823901a1031639b83b10c7201244228a7f15023cdc7cd8ea30242056c53d40898112024400c8f111df215e480c8125022a153406281f905f617e401781fd026a053400785bf039502260449095003e15348c340fd85ee2cd417c408981220dcc39e8631161e006478880751df21fd407e808881a33bbc77c90191dd204948cb85550aae062c2a380d100323c4408a830906060a4c1008ec723a6087c39991e2843f18d484f8f1300a60b7c8b6821f22bd08067778125232e15542ab85472032062c0688ef900323c4408a830906060a4c100800f04c21fcc153426184c2003a153c63507621cdc43d8e3d1dcd0a4e1b88377001e427c1498637043f33847a087f30e6e21ec71e40d1a32e151c2ab8555024a15e477782a701a20ddc0079169228a18dc63887f3043e3c42068c2a7232e151c77c8eef053e0494100916918e21fcc43d80d084033be4777829f232e04943fa820110f6034477342a7824a3bbc77c8f1b227a474c151c7f506ee0fcc0af835b054323740d64205810a08148de421f9e6e29fc138418b8afe00dc7c6807b1996062c06442019df2001c7d08593008e01c46388a0f142e40147cf89e113e2251452e8201043d01ce44080731d0d087e038857920323bbc3fa8377053e205c10f8f11022a3a6c17d81fb023a08cc534844701ce13841f984cf13210a7e2bc88af116a3c442e04201808e164c00c832301aa072478880ed0fea0ddc7c085790402206a14ec0152251041e008810683db07b406a429b8c6a187a13cc2791ddd0a66609800e852f0ddc45e4295a4ee01d20a2c37b028906e60dc825483c300540f04175874205d2149cff722a5036638c80d885231cdc89d428fa1f23dd2146c047230503ce02380f2822f009c08b4275865e09d2145c92d0e410a1e4148f92850b01c450442838a8a035213ec505253509ee0fe840c84ef00548e742718e62419a137c071195509ae0228fea84d301148744267805e40f2132c73114d9098e4be80d484bf1d8c547425380323d12127c11f160d08f61d88520846701148724219a226035210bc0071fb108566a980d4839f16440e742139b82337a105cef91015080e4ed80d483b70bf48ab41c9963a03520dac07b18f1066e7fb897a8307001c7f74177800e3f7a0b2c0071ef9058e003886c82af242c003414f800e21aa078c00701e104a631b818282473a942f44113800e198a07ac7650acd03be003886e817b001c439405186e200bc0fe8051001e0dcc154815d0a0a02f40b880bf80e205ba05ec051001e02f48568ec8817b09541e7800707ce317a028c051013f01c40fe802f06e201bc2828ef9013e26d4818929b18e20aa42a38ff70786102c10b812906dd027e0ad8fcc80df1cf458783a1113501460ad81fd005e0dc48ab812300a201bc02a809102ee26ec22f80a90232049c781406f82b607f401791fb215501460fe802f06e2001c0058f971d920cbc18490ad074a0eec1f3889b1e6a18d41178c0e800f014439e809f0ff2305400380bd017e07f4028837302b600bc03788ed01ea05c4038810701de3c043798f5a81df00540ad801901dd041e038801500321bc478080ef839e041c52640bf80a2027c3fc873d182a044c00380ef00e205c405f805106e602f40ad802f00de006447687cb039e041c4da8a4d07f6) (ReplayFast.packedGroup 6 0x8bc79a84c9042e218442783fb212a013c7998f6d0ab62cf208dc15f00e2047c5078a171f3e25141ac835b0a7e08cc07283a907e60c847ab822f09850436075805d003e037c802815f0fea43ac085835b07e6043409a835907523f9c774901900823be439e86270e2a046c012805b009e0bdc184813701de059e44386a4826f14e42998016823720040af8591023e001c84a89e30c8221341358f57052e131485e92510aa2028c4e48b74821b0c341268bcf043a3bcc0128087035a11c484a86270c820832085c37106ee0342075c0df0fea01740b8801f064603ac1b9815f07561644085853f135243ac7f3813706b9042e1d5815f003e3be41418ac91f7903ae08580df01d60172085c01f00ba163c19181710a7e26a480285a9021649aa06fc05d003e45a4086858f001e08dc0b88ee9035a0c8c50b8945174d017677c8ec71ae201745cf873d00aa037c08d8f1b1fee05d47898019110e216c0c4411b81be01745cf86410236059c1bb80191de63b1c0eb9019043d046e02e837302be1fd406f8b9f0c821cf40208007003e3be408d801913660eac1ae90d114d60a2c38a8801109a21846b78d2f03763bcc643844912f2349436d81e2837710640f7818d9dd2416a08dc0df00ba2e7c31d86410e7a44f408d84131dd2416c9288e970146080206fc05d1d8e037c1bd806506f60dcc1d58235044e27aa06fc10d00bb01740b380df06f617620b3cec71df209341bb8f1a81bf037c3fa89b323a60eac0d6815f0375037e80c8ee902cd017602e8ec71df2474c06f824d1e361fd415081f081bf010402e91d30c6a012400f85491d8e1ccc0d68a0f142e40c47cf8fe11452449480c8ee901be478c0b3c2290612426206fc019229a3bcc27a821302cd0176763801f00ba003c0ae854900ca08d44f489eb1e6e28fc51e926a80cb3b1c12680652211017600f8041035a40c451485492539010600f8ef900ba3b1c0c68041201a45341d589b30fea057c1ae89e913d628dc7cd820f01be0a74113cb9f0c62088a06fc05d1d8e01048a68ef9201a26cc3fa818d02be0eac1ae89e91e6e037a10fcc870b02078a107c05d1d8e01048a68ef9201a26cc3fa818d02be0eac1ae89e91e6e0dec06fc1ad173e190400c81d70c56078a020c05d10ee010406f838106ee05d206fc05d008201545cf86410e7a3b1c06f8ee900563a5c2d082018ae603d20f8c15f20923d641ad41758e7a3be47fb8f0f04b6058a06fc05d00822e7c318873d031a2c3c3fa80df22121de41d5812f844627aa06fc02f03fa1654032d13d07e604ba020c18d00ba007c0f8858d0e6601043fa837713660802020c065061201041c6820e808301747638ef900ca0c2417b8725043e1ccc00f858d031a21dc02082af02ea0d8c0778a910c6203dc2e28f27141e26dc113406584720e0410f805d003e16340c68d711d8e21dc77c8b0f0e72037c17b8065141e26dc1138f250076092c07b8d3e844f017476382e50319037e06f818d1f1a00bc123421f80ba007c2c6818d1d8e3be417a8309043e08e41c0822684730174114d15f213e35c45878ee90e721cfc83682de844f21dc02e818d003e163410f8ef91d8e0be417a8309152a35c40ad802f03fa2c3c39c810300cb1ccc2e2863101de0d941db806520d9087e77c8ec705f20fcc399801f0fea0ddc100c54913d907c60c6805d1df23c6c151913c831b01747638877000e007c0078373031a0f3c126910902363b241978d4704aa03bc1bb83091e6a19142d2887f0cde0ee47ab8ea9073e08a40fd86cb178d063600f83730b1a1ccc02e8ec7031a474c2a480191de6003c00f823513d23cdc8178edb2032418c64387c70ad240520c6c01f06e6003c02e8ec7031a151c8e980df046a27a479b926b00020a520c6c00f1d8e474c80c80df03e20a5206fc1f503fa06d202ec05d01be0dcc007818d01d7007c54a832100f6163c0e68a0f142e3e7c4a2823501d606e610881b4831b0dcc00f85a9152a003c3fa8ef91eba03ec00b832518e2283c7cf8779022b06d45b2821081bf007c02e83730b1e14140078171000e047c03885a901be0c8419180fb079e005c638887f141e285c2e68945013206e430240df86e6163c0b8853f135240140e6405d90ee007c2c880df022a017408f8b0f0e7a16a404f8237064610a407989a9128a151c53288eb000a0e040fe802f2555027e7fb840b22d20f0c0cd836f013e04ee014824c81bf21dc06f811580e2017206fc87701be01762108a9520323c940c381ab1a4e332c15a8061031a0174257853301dd037e0af87f50552007c2c88007023e045417d830d06ee04ec77480df035a15243998635141e27b48f190fb18620a347cf83f321720c840cfc22f02df0ea426640df90fe0c341bb8309003e047c2c88877000e037c2a880a31eda2cdc1f4839e81bf406406f85190aba1e5c3cd8f7312e904ee01781fd044e3cc208ac01f0b2205c408a853f135243ac7f3900502be1fd443b8ef9035a21fc09d802505ee0fcc1ad835d06e20ddc1d580d082773be480c873d0e2a057c0b88007003e278c84a8b3304d619044308f5702760fec77982c112f21b94238413b82be3ffc14b4115803e164480c811f02be1fd40b880071df20c8476591cd1e660bcc1bb83f306b627a479b808b04d2039411781ad0e7a425438a887f10c2)))) (q (q (q (ReplayFast.packedGroup 6 0x26a44a290eb14ca07240ee404d80821cc40128041003e01341d68f6714fe29e451b8f9f039240642c888f703b90136020887b007a00cc01287f3003e042c0288845107e0ea4476805f009a005c035860d00d101ae1228f57038a0b04263802f02ba07f46b24069823e054c36588b116f62cec1d081b30581013602f80410fe621ec028883f11da007c08f8025008e163c02685a90009017e02087f310f6014441f88ed108a0ea4038801f023e00f40198025016a017c023858f186201341468321013208bc302405f804a00cc085801f023e00f4051859116ea355c0a98245038a0e841604051804a00cc085804110f6007c08f803d0fe629fc5408a791e6e28dc51f8f9f13e20e5c02f83a900a20d6c1f9813500d202d42a880a302a216445ba4069807a0094019804110f6007c2c88069181609147ab80cf098e130c37681c680d307141de800480a33d8c00f815902ba3ba40e2802b02a6021c04b805080bf00f400f8a7f1e6e0e5c7b18a791f3e0094019810b00821fcc707835702c23ba41f9802b026a021c0288b65038901460478004807b00cc01280410fe60ebc0af803d0c6e01440858731174a41ec02f403d804a01041d7803d07122a0c398805f8c6e3d9a021c87b008100f6763815f1df23de413a4033804a010400f801910f200cc08c811f024e0cbc781824f00aa3d4c2c58e528067010443c8019004a00cc0218377007a2e94868838914d62a0c75386eb0c6e07a201ec025003200cc021803d227a0fcc02f90d11616474a02fc01903b622d41bb89ef088a07f48e9403d803200cc02180250082007c45a88790b221cc447787d1007a04aa021cef9061a472a01eca9715363aac2658fbb0f7500ce0208879003200943f9801f06420cbc2c8873111de020c52e8a63146a26e47c88841107e14fc07483a9075e18c4021822f038600a40b0826d04990096020801f1df2003c0538f1b023e01c4022802500660c842c888ef01ce26b404140338142029c069803d1df2102c09a803300be010401288791e36007c08f800f04160bcc45a806b1a3201a45c9879b16d501ae03586370aa2193c5bf40d380be0104012887901ba029c2058135003e3be478d811f05ba05443e88b8c80bf01044478025814e102c09a800f1df23c6c0228071003e047c050909f0082017c16e871b02a221ec31b80d30eaa1d1c002858b0e62039438a80250642039c4d48a351ece0ea40c88f3e804b0be450c80250d6a3f3a069c0d3003d039631c85a9016a005a02fc0a1014e00f416c8ef9081604d401980dd003e3c6c020887b112a047c00780d302a601ac02f80051e26021c7b985ab0d76447206ec0a7081604d400f8ef91e36047c050800f008203743eb8033007a21ec31b82d9112a034c0a9806b00be3d5c0028d191e26021c7b985ab0ba21ad44bc87931c81034e31b859116ea2dfc2d885a90ca2034a06ec0a7081604d400f8ef91e36047c050804110f2037416e871b0e8a1d4c3a88151000a23bc5ca87150d76201c0ab40dd814e102c09a87ed003d034e35a821a807b102c09a909f1df2037479f810f076500ce205909f006600f48a140a7801e01043f9801f0c6e029c08f859104ca328c21440a780821fcc007887b018a028484f818c8143003c02087f302b618dc05083b100a2453c1c0822315020992028c04500a1028600780410c6e21ec017801f1df23c6c205811f00e20114050824d041600a4190859120a20a62050c071023e056c017838103fa3cc40699245132e171c519865e813f047c0504081a0de003a02ec02f1df2418c0fe8a4680a308dc1d881a91fc22a0c132404d82ba0aa401780710a0a007409c841d13d626a41908b0b212e03941f9819e80830204026802f00ba01c408681710082007c02883230a7e26a47f384cb013e04540f6409f801e2c3c503873c80a3014402e804d00e202040b88041014e027c00740a7834e00bc003815d02363cc4053817f079e09140fe82c08237057415481411369045637880ce80a30204026802f00ba01c400f811f021a05c43e880510552057408a81fd116a07e208acef9061a47342dd86ff0839014600c8ff70816066c1e1805102760dba026c05d009a04362c8801e81d73f54067404d88420fcc7c680810082007c77c81f3009a037c39e80eb145619943648b0f0fea2c2c80c8f2521a21e945358ef481d702047cf8b0b161d037e19b86352035013600f807b1f1a3be41b98f25030e092c3b0804d0ab1020602e801f01d6020454a832501be0dcc2d48115002d037e02e80df01d6007c2c880811df23d742108a95095612d42578321006e01ec7c68171000e0a5c4f4808b174e08c41088f250b09020600f805d0b22007c08686c90fa2052c39e80df0236057c02e8071023e0aa40208ef902ea406477485470e2a001428c9207024602042f08a1b02e2408c4c080e515e221344278ae9033a2b1a0bac05d003e043408f801f0d9201043e88c850bc5052e08d810d003e017402085490c6a31c4364814a8237043402e801f01d603ec1b9858f023e1f4463890310d923632086c01f00ba047c0758171000e16440868373079e16a40e68017142e02644a282451eae47bc29f410d81d6037c085801f00ba1644038811f0fea05c402080071df2406408d81ad0e7a043438a89a90a7e08cc07283211eae) (ReplayFast.packedGroup 6 0x66443e88290f9618c40948a5d011a1c3c51a89b910820ea401482f9064a1f9c02e834f211e370a014c02f001e0574008802903863c5c122405d805e00b6016800e80670dcc0078011002e162c019832102ba0dd400082fd0eb607f4017807102fe26d44dd89971d56117c53a80a91d3e02c484181190ad204fa026c829017e2972025c021010a48ea019c00f06ea0dcc3fb815d03fa18241ad83f30022005c2c5803300020bf40fe800f06ea00bc0ae801102fe26d44dd90d108be0d6474f83a9048a3d5c2614033801e05741b98001005e0aa44778107105229740198138805b05740be40118002003c06a805d00221ccc282804b009a0aa43ad81550e0e29744f4909716161244246807d0059017e31883a902ed017600887330a0a012c007804d01aa0aa400091d30eb6097400a8323008e164c0aa8a6b13520164841850703a50046025800f009a03541548373075a21ec028873111ee210453f808b00ba00440e2916f23a60c8c21d405d8e0e1d6c000405181d6425a025c00f00860352020c37704c500f6585837b074500d6440800f01aa3a1a012c015000100768cb8eef0e62071400e809100463a8a00ed1971dde21ec00287310c6e00742cb859b004a01140af83af1fc607a2012ceef0e32427c2058205004a451c45d8e22804b20244038ab8804718dc43d8a0f1e6e1b1c53f8f6703d2007e1d4909f07dd007631b871910f600142c58731035a394c205909f03a1002e0fa81fd07f211ba000c05100160004020400b804a4422000c01d00a23be40008f1b201a44f40ae837507e6002c44d87f706b627ac51f826c8017007c2a4801f0b1a0144000913d07e63b241848ef9201a35c41978f1b003a02240058119024e09247818f5300a6012c15c8f0b042e3e3a005c01f0b1a1ccc02880011df240340fe8f1b06ea05740ed802f0152002c0818524800300bc00f80511df201c408f80010a0a011c2d480170a8e31c45078a1721fa36244a280350816081c0574001803e047c2c88071005e007480c8ef90002226c52e8a631372326482e803500ba00f452380ab0f8e15a43d280231ffa233202ec00114c6417401a8c9914ba26e400e889b003e047c2c8807120323be4133856900461e9453788cc80a3007403a404d8fea0352021c7190039008e01a801f004a047c00e80751df2151c00b802302a607dc060860d0b8e2c0c1168cdc806b00940178071003e047c17d91268047151c012802f00e2007c08f801d00ea1c8477c803d0156291c2b492070f4a008c01a88db119a208c417882704da3d0c477887d09662e5201ec01d00ea07d40fe83fb09be236c2384001803a3bbc00e80751df200041908f3b032e007c2c8802500e2047c01781fd0086267401e82850152236417d822b20a60bcc68c840b00ce20bc7c58bc4808700040cb802503fa00bc4dc8789010100ce4dc80428003007c2c8801d004a01c408f87211df200cc3e387d120c623343cf856d05f615a400089b9008201744cc902301ce010e022826d001d0006038899d13520002020c01d1ddd00060738001015900ce00e889b0e62007c2c887c10f7e23b447786fd0dfe1c04020804d1dde26e4012802f0086003c028801d119a007c012811f0e42321c0198569134628942ef405184da0092026c9b921d600740128075003e151c00b8eef0086003c0ae826d049a0fec068821d0e52480c263404382b6011409c4041803a23340128071003e047c4ce89a901ce00040198eef007b0094038801f023e00743908ef903fa0a14054856905f61e92019c01d119a0094038801f023e01d4390830d07f6087464390cf08e1009600e801f0b22010452e802511360a1c01e402580822974019801f0b222a541908733004a1efa020c01f21d640140e6842107e63be400e80751eba13fc44d87f70ef209cc8b7403d803a0882012c6fd0dea007c00e80750b223be47ae84ff008e1524012852511ba1de2019c01d1f1a1c8400f8ef90f8e1f448574025803e007403a85910e6615240238525142e25142d48017152a0c941908037174e06e41188b64803b0074012803700f63e3454a801f1e4a06d40c3824b019208440308d8f01ed009600e842107e63e34020801f1df2009488484ff0b222c2c4f490d1146e29ac14387f320323c9493387a4804b0094020800f11ee006400e807b1f1a010400f8ef920323c940c38ccb0f4a092c3b08961129e157c43d86371cf1009656e8040803b0094020801d0066010c10c401d804a00cc1bd801d00c900ce00e803d23a5007601e8041003e047c026801d038a054c04b850d0c1a45c200ec04d008218cc00e804d0c6200f40198ef91ec6429c38480510752017c186824d1d7a0fec779821d190e11c4014858103860894122405f80820134028883b007a18c48538709004a00cc00e810b00e2007c08f83a1011201743ee81fd005e01c400f811f1df20a14054856905f6018c3d289611679014601e804d0c62429c3848041006600743988025021601c400f811f212e27a44f590d1146e117c51f8a6b00ba1f1c028826d032d01462c887f30f821efc41b86ed10310076026863100e2007c08f803d006600941548041075a0144017815d212e27a44f58a3708be00748538591064623dc38487c10f8e0172028c6310c660eb400f90a70b220c8c47b87091ad2)) (q (ReplayFast.packedGroup 6 0xa400683b1003626ba014c0030016151c31b887b0cc206fc514400d8006002c022863702b600340d2801b8ba6271a006c003075e1ffc001800d1aaa08f2006c0030016151c022854d1dce155c282864f141e285c81885cd1fc228a4205829b03b2246c3ff838706d1002e001863702b6002c1d889af1fc22a0c00687f304c9002e00180450c6e056c006800b075206947f08a830e623d9a005c00d00021c6400d800b0022355413f870d2469006e001887b075e0142008c0030c6e0e0406c8a6b14e643441118d5504fe2e941d4870d0199003657e800b8006011431b815b005e002c00c83b1026626bc4e189b713e2410c0be800d03ea07dc0fe83710fe621ec27a8f2b1dea11ba006c003005e01140ad904302fa07d40fb81fd06e2234451c400b8006000401780450c6e1cc400b81cf001a1fcc43d87190332003c10e801100520dc4016800b003500b6001815b118a235c77a8a6b206241dc0d681a50b2e166c1d48193204d00a6001815b00de05f200dc0030c6e056c0bc9043136a0ea483b8aef034241c411788ed058100460018637075e383a007c003005e056c0fe8b6f255205e2006c001001a0fec00181cf005e011431b815b001e1ffc1c58369075206948218ab7138e07d426f8a3708de20a4468400f8006073c01780450c6e056c1d787f72102410c55b819906e207d426f8ff0801b000c0e780010eb600bc31b815b03fa0bf4837800300e201144da89bb00c241dc22f81a101ae02a2004c03b01e205dc28c88030b0618ba001c0090006474a004c025000600c4006802f00121ccc2828011001e0aa4000875b0052006c0d387f50e3248dc016401b80220f3c00d40298052000c0d7400d805200cc00080350f961d6c2a380090e66000c7a9801104aa162c033800d065e22cc38c8a5102621dfa01ac0110006351a019c0290a8e0024007863310fa28c448f4029804a00440018255001e00a40b68033043a00d400383cf098e0fcc01e801a806b00043ad8003005e0024008800f02220dec38c802d147e3542019c003005205b40088033000e0f3c00881db001e0dd412a832f1e6a133426783f3028610f2019c003005205b4000802f0022003c088887b11760512014c001000600fc2cf85990b1600240088255001e0cbc0148033000e0f3c79a84cd09be0fcc1ff83fd03ee00f42d940338fee18cc0cc402980060044007832f026209541ba81fd009a060400383cf13723cd426689f3099e0fcc21e4009804a0244001c0250006003c000875b00121ccc0238593005100262a680088007018c004854700021d6c2a687330b2631c48028a5d000601740198095006900ce2bd86290012019c3fc80071aaa1d6c00887cb0f7e0c8405d88b71a4e03d40198ca10826104473185b30c0e096432286c0806700441e780071f56133438781c102ed000e0318009000215342a38c71141e15ec8028a5d0b26011c399875b0022003c15481b7006611a45628003017623443df81e10eda38ea001c063001200042a6854718e2283c2bd800f0eb6164c1548ac5008e00cc31981b70fee35542ab8555200a29748188a29142e25144db8f9f0e6605741ba802d06b60d6469380f500060fcc1d4805700ca0c8405c80e70f7e20e408c87c71866196a032c07b00223eac1788763060e0c0416f84e50986096412885b280c7003c0ae80090a8e0aa4038802f0a9a14140238ea118e10026012800880530194031401b80da00d2004c011002e162c00480290e66003c15480010eb601a402386330a52006c57e406980ba2bf2014cf6300120752010cd55204100260108011002e00240e285a90c1a22c2004c0210022005c2c5802900121ccc02380010eb601a402e807280d31d6c3998011002e162c0078065855218cc294801b1ddd0026014802100220dcc000801d1dde21ec004862b0022087477480170b36165c7b181610056021403280690c7a01ac386870b0bb901ae28c804b1e5201e447f903a80d305847748f6300560044853870924ca189c02540658b36165c46288d70c4e1a22004c71900423ba43ad800f0fee004417e88bb06ee39ac40a870d14d629c4604845f00123a7a014c0210022005c2c5800f00521ccc023803300021d6c031ceef00bb011c008800f055203ec3fa8719151900ce3fb88ef10fa18cc14840298042004400b858b001e0dcc3fb800104f220a2010c025001e004400b858b0042141439980470b9a283c4d3852909c2003c154815d0a0a00bc0388047147626ec008826d0c660fec0bc8007079e07dc61b4021801e0dcc000875b006600bc0ae8011002e162c1fd8029043a01741b8837b11a211b423782fb03ea00840bc806180e226d44dd8eab08be02c405485690232047409f4021802200cc00083fb0052087402e8371001e0dec468846f03ea11b417d80170b36165c017815d064248843938071016202a42b4811d0a3218a4312911f00423cba02ec011006600041fd8029001e0dcc3ad815d002e162c030832100c626d402e40638e62003c3fb80111d56434481187c506b223b41d482c1045e06c41224061802200cc00083fb005208741b980170b1601743ad8731001e1fdc017815d00e200444da89bb1d56434422f83590752130c262824511da07dc08e80c10f761dd4054402986e61cc400787f71ec6004400b858b11de) (ReplayFast.packedGroup 6 0x39bc14740238016000400a800d01f206ac0098eef006e1cf42a6800503ce008c38580f11f9e044c1f2802900f6013c02d902d028e01fa014c00300120eac0204023801a004c01b85392041004e0018013070200340118077007603e401440238016000c00680130012090c00080150a9a079c38580f9117606ac01d873d02663fdc11b832300f64084027805b01fa148c01186410faa34a434e8c91166a30aa011c00b0006103c0a740138016000c0048075002a003457e854d0486024a006c0030016001c0118013001a427c016800111761c643ad801505fa3fdc0048019035a3ba45078a1720622784527894514521e143bf85690f8e00d48368a9100a600f44438047062e216c0bd836b03f645b436e84f92075011e0018007002600b40008015001a008c3ad81ad141e27848188a290e320bf445d8a4f0f0a15a43bf87c70012285c4a28035007a27c431a80470cd619e42cf88e91cb21eac73d4047801621dc774909f15223fdc40e837106d60db442c841704ad00f60058003000e18d484f88bb05fa3fdc0048019007a011c18b897712ea133c36e81fb1491011e00585550a8e3ba484f8a9100a641b405e862b008e468400580071fee002400c89750c2a23a409e84170631011e0038ec7001200642f7810912ea34ac17c403d8016000c77480050a32167c313864b022500d6001804900e20c8c11b823a8047002c0018013001a427c016800111761c643ad801505fa3fdc004873d0c4e15340488005016618ac0388323046e162c2cd859701da26a44d38fe70996293c3c2877f0ad21f1c0118877103a0dc41b684171485008e0058003000e3ba428c871f1fee002400c814f02c618c41d483c7130a1b7481c89750c3213e4291814906310036001802d070200bc0fe800111761c643ad801505fa002479880230a9a02444dd8071029a0032019c09f000500b6777802f03fa002403a8015005a000c01780c2805b002c00180190e7a02440b28045046e0ea485840138006001c004801907ea085406a89e921a20ddc3fa8a5313de29ac000804305fa00543ad88bb102a1dfc222843f10ee1f1c0fd84cf0dba40e2004c00b001245a401987f500021c64154875b0026008601680028027000c005801300f600cc3fa8377000222ec38c815f0e7a00847e78035009e016c43b881514d629c48688a5306b60d641d481770e2618b417d830706020a040b34021800200540098009006e04dc01040358016000c3fa83770002057c07783a906b24344535908280670024777401f801618ec32086888013002c0048ff70786000400a80130af606ac06640098006000400a801306ea00240198077007615ec048827b003d002600582a90002005400987f50e32420c535857b0356434412e8d27212e1cf42a6813707520022019c00306ea000400a815b00261c9c13f85470a9a31c45078a17136e3f840c0913500f607d47d240318016000c0b1814f075241f2014cae304f6015400fc1950301004e005801322d2000c00f87f500021d6c02182a9005200b62828733202e06b2014c003000e007c1bb87f500021d6c45d801505fa010c0af80910a9a0e4c0228071039e0a043c2877f0ad21f1c8418a6b21a2408c1ad835904660fcc1d486dd1eae186414b84c50232407200fceef0027002c000802f03fa004c0d387191176007c1e180230016000c7fb873d02c63cc443b92a91039007e01780031e624aa48414013801600bc0fe8013078600741b8801f0047091c001401f80161fe439e882b02c50076005840b0335004e0008013000606b484e826c8027000c0058375002a00bc0ad873d04da05cc001800b00e2011415489b5137643444c08bdd14a61c0c780835907520592003c0070017000c0058013009218e439b81211e6e29fc00e83b103090076001800b003a004c02486390e6e0484000802311250076001800b0026012431c87370242285c7f08f7a803701ec0de4013800600040058731002a006c00e88f7002604147704013803a000400a800b03be000c11b8045076200047cc801f14ba004c7f386370351007600080150122000400a854d0006002c022801b00020054398863700521c6443d827f1aaa00743868231005a102c73b402d800607a481f8d2c8053002c777401b80020054048801b00020054005807103be007e0018323046e011400090411f31006e0008015003e006c0f5401f800200542a6401b8006002c002858b008a000400a8637003a08c411989a9134e3f9c3638d2d003e2612008c01503d5003622f8a532356072a005c003003621ec3f9800d018a002c007c0250121003600780150006002c0068077003621ec31b81f30cc228a48188ea300aa3c94125400f801a006c0058ead001e151c0f9857b02020044807400f8006006c43d800b0c6e19845149031013500360128003005e006c006887b0fe6002c31b815b012201241448ea3001e283c79b83f9136e0a646058027016d006e00d8075002a000c00d800b02b6024406d90291755006e01280030036002c01487ff07f20e2c1b483a90122497c75140298006002c0488f7b20523a8a00dc0250006002c31b801b0ffe02440248ea3142e3f841948a1100060cbc08b823c8037000c0058375174a27a479b809a801b000c31b83af06f604bc84b400b80020054001815b0016))) (q (q (ReplayFast.packedGroup 5 0x165c2cd862b0c4e3ba439e83fb003a1c4c3868801109e213402584c51f9e0bdc1958325009e0c1416f401d8012001c001800b07f61cf40b4800d04be40ac3448205010a2adc01583a90a7205da00ac00b00060024003800d2142153400285970b363bbc3fa862b039e3ba4092873d02d2007c386811302c60ea455b8015003a097c011d1eb1aba02945388a530501007e00480070a32068c79480791481007600580030012001c006854d000a165c2cd862b039e1cf40b4814f02c60ea455b80150026097a00ac00907f640ac102801e8027000c0058009001a428477787f50a9a04943ad81cf1dd201c40b480451aba1f2c0d18a710e16294c5fe91cd05f60a02006c003001a090c004800b0006005400686350026056c90983c307f2069c00e89c713863cdc4db83971e6200bc6aa400d8026003401280090a9a09fc3858b22801b000c005815b00263fdc39e8023001a270c4db89c714a6022c00a802f1e6205e46058371004e15340018009003213d40fa8071046e011419180e301da046404e858b007209dc3ad8ff4804f01c41918032801b000c005800c8047002c00180090e7a0054009815b24260f0c1fc8183034e009c318801d138626dc798802f048100760018009000e011413581a109be288200ac0090016004c7fb838b003a006446888810e4e20c2009c2a90002004c38c87f5002a005e3ad8020802b005c0008009000604cc00a854d031d005e004800b0006001c00987f506f60004099815b008a01c40178f310046420407f89b510ee0ea410e907721a203bc585863107e628840d0401380060024000813302b600543ad81cf00262bf405d854700ce153439981ad0c6a037c50b9031200a21dc7f08a2914ba44d43e7865d0f7e37940b54013801600240018001002a01140ad82a900e200bc00981330a9a005c2cd873d039e1c9c3fc83fb0e2a00a43b2876306e200b419082e30316137c23582090b6500b6003800b00061cf40ad802d110200c426284c907522adc85e85b280630024001802f02b6133c26f81f704621b34065402d8016000c00480070ff2058c1d485b3156e42f488040138026000a014c0030012002c003802f00e21d6c3fc81330552056c022817d136a26ec83b902304fa2604119873d0e06137c018908111020ea43e584c506422ff2011c00306f6046c79840138a0a3a840d6400d935e017c11f40098006002c004800d002600dc07c8eef0002005445d802300ee4a7c7568091018e06b45078f9f13c2085414740238006002c009800d01f23bbc00088bb002a00dc00480450646008c0d68593141e285c7cf89e1128a01ec10a80591d9e) (ReplayFast.packedGroup 3 0x1d6c15487190fea0082007c003001a06b40048003000a001c00686350092285c7f083fb065e0ca4508816e801b003c002c025001200340028017003500160018071002608dc19180050a8e03cc2a640058012000c009832300e20034109823700320114002858b01da26a48759005035a007400f815f0fea2adc1ae83f303fd007e0058009197d007600580090ff203548a340138012004c006801b0026005e006800903a6403c03d85ed03c9004e009800b0012003400ad0a105523bbc3fa80010086005a009c00b0012003485081251dde1fd400a80230025005600a81cf0016001c004888711120874006854d000a)) (q (ReplayFast.packedGroup 2 0x4b2000c0250002001c2a64001804a001400b80090016000401f9197012218ac2cf85990026189c85a4001800a001c0088000800f000c00780150012001c0248635035a283c50b8f9f1fc23b441948ccf1c42080c247848309ea3cac6d64017801e002400280e0802b0064007c0090016003400780148027) (ReplayFast.packedGroup 0 0x400f80090006005c002800f001a06b45078f9f0002084c0af80130fea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529055 : (runProg 6 (evenMask 217) (s529055,get4 s529055 0) p529055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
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
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h21 h34 h44 h55 h76 h106
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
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
  have u119 := (R u55 Z2787 55)
  have u85 := (R Z5878 u21 21)
  have u98 := (R Z5882 u34 34)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s529055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u113 Z2930 113),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z694,Z3610,Z694,Z694⟩,⟨(R u85 Z1478 85),Z5178,(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨Z2070,Z5752,Z2070,Z2070⟩⟩,⟨⟨(R u85 (R u65 Z232 65) 85),Z3079,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R Z803 u12 12),Z3856,(R Z803 u12 12),(R Z803 u12 12)⟩,⟨Z1558,Z5329,Z1558,Z1558⟩,⟨(R u109 Z2324 109),Z5865,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z340,Z3243,Z340,Z340⟩,⟨(R u85 Z1105 85),Z4762,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1656,Z5472,Z1656,Z1656⟩,(R u49 Z2501 49)⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3317,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1307,Z4892,Z1307,Z1307⟩,⟨(R u98 Z1967 98),Z5621,(R u98 Z1967 98),(R u98 Z1967 98)⟩,Z2757⟩⟩,⟨⟨⟨(R u65 Z20 65),Z2976,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z716,Z3692,Z716,Z716⟩,⟨Z1504,Z5214,Z1504,Z1504⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5777,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩⟩,⟨⟨Z264,(R u109 Z3139 109),Z264,Z264⟩,⟨(R u76 Z822 76),Z3995,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1575,Z5372,Z1575,Z1575⟩,⟨(R u109 Z2364 109),Z5883,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z360,Z3269,Z360,Z360⟩,⟨Z1129,Z4798,Z1129,Z1129⟩,⟨Z1786,Z5508,Z1786,Z1786⟩,(R u113 Z2553 113)⟩,⟨⟨(R Z534 u12 12),Z3378,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1337,Z5070,Z1337,Z1337⟩,⟨Z2016,Z5651,Z2016,Z2016⟩,Z2783⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3021,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z753,Z3765,Z753,Z753⟩,⟨Z1523,Z5260,Z1523,Z1523⟩,⟨Z2232,Z5804,Z2232,Z2232⟩⟩,⟨⟨Z291,Z3185,Z291,Z291⟩,⟨(R u20 Z1006 20),Z4367,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1599,Z5408,Z1599,Z1599⟩,Z2433⟩,⟨⟨Z392,Z3285,Z392,Z392⟩,⟨(R u84 Z1219 84),Z4832,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z1814 u97 97),Z5537,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u113 Z2617 113)⟩,⟨⟨Z556,Z3422,Z556,Z556⟩,⟨Z1379,Z5103,Z1379,Z1379⟩,⟨Z2038,Z5700,Z2038,Z2038⟩,(R u55 Z2811 55)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3041,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z773,Z3823,Z773,Z773⟩,⟨Z1541,Z5288,Z1541,Z1541⟩,⟨(R u44 (R (R Z2266 u12 12) u42 42) 44),Z5832,(R u44 (R (R Z2266 u12 12) u42 42) 44),(R u44 (R (R Z2266 u12 12) u42 42) 44)⟩⟩,⟨⟨Z320,Z3205,Z320,Z320⟩,⟨(R u85 Z1051 85),Z4633,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1636,Z5439,Z1636,Z1636⟩,(R Z2483 u108 108)⟩,⟨⟨(R u65 Z434 65),Z3301,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1264,Z4867,Z1264,Z1264⟩,⟨(R u109 Z1906 109),Z5578,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 (R u85 Z2714 85) 113)⟩,⟨⟨(R u109 Z648 109),Z3512,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨(R u84 Z1425 84),Z5142,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2054,Z5727,Z2054,Z2054⟩,Z2883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u113 Z2939 113),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z700,Z3619,Z700,Z700⟩,⟨(R u85 Z1482 85),Z5183,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2074,Z5757,Z2074,Z2074⟩⟩,⟨⟨Z247,Z3085,Z247,Z247⟩,⟨(R u76 Z808 76),Z3868,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1562,Z5347,Z1562,Z1562⟩,⟨(R u109 Z2328 109),Z5869,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z345,Z3256,Z345,Z345⟩,⟨(R u85 Z1109 85),Z4767,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5483,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2506 113)⟩,⟨⟨(R u106 Z495 106),Z3321,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1320,Z4896,Z1320,Z1320⟩,⟨Z1974,Z5638,Z1974,Z1974⟩,Z2762⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u106 Z2986 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z721,Z3725,Z721,Z721⟩,⟨Z1510,Z5219,Z1510,Z1510⟩,⟨(R u106 (R u98 Z2179 98) 106),Z5781,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩⟩,⟨⟨Z268,(R u109 Z3147 109),Z268,Z268⟩,⟨(R u49 (R u1 Z850 1) 49),Z4033,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1579,Z5378,Z1579,Z1579⟩,⟨(R u45 Z2385 45),Z5889,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z374,Z3273,Z374,Z374⟩,⟨Z1163,Z4805,Z1163,Z1163⟩,⟨Z1791,Z5513,Z1791,Z1791⟩,(R u113 Z2557 113)⟩,⟨⟨Z538,Z3385,Z538,Z538⟩,⟨Z1341,Z5079,Z1341,Z1341⟩,⟨(R Z2026 u119 119),Z5659,(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R u55 Z2792 55)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3025,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z758,Z3773,Z758,Z758⟩,⟨Z1527,Z5267,Z1527,Z1527⟩,⟨(R Z2236 u108 108),Z5811,(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨Z296,Z3191,Z296,Z296⟩,⟨(R u84 Z1010 84),Z4455,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1603,Z5412,Z1603,Z1603⟩,(R u44 Z2452 44)⟩,⟨⟨Z397,Z3289,Z397,Z397⟩,⟨(R u84 Z1226 84),Z4841,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u44 Z1823 44),Z5545,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u84 Z2664 84)⟩,⟨⟨(R u76 Z594 76),Z3428,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1383,Z5111,Z1383,Z1383⟩,⟨Z2042,Z5706,Z2042,Z2042⟩,(R u55 Z2841 55)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3045,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z777,Z3830,Z777,Z777⟩,⟨Z1546,Z5299,Z1546,Z1546⟩,⟨(R u45 Z2312 45),Z5853,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z324,Z3209,Z324,Z324⟩,⟨(R u85 Z1059 85),Z4675,(R u85 Z1059 85),(R u85 Z1059 85)⟩,⟨Z1641,Z5456,Z1641,Z1641⟩,(R Z2487 u108 108)⟩,⟨⟨(R u65 Z443 65),Z3305,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1283 u81 81),Z4872,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z1924,Z5583,Z1924,Z1924⟩,Z2737⟩,⟨⟨(R u109 Z657 109),Z3559,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5147,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2058,Z5731,Z2058,Z2058⟩,(R Z2889 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2959,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z708,Z3645,Z708,Z708⟩,⟨(R u85 Z1487 85),Z5189,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2078,Z5763,Z2078,Z2078⟩⟩,⟨⟨Z256,Z3100,Z256,Z256⟩,⟨Z813,Z3880,Z813,Z813⟩,⟨Z1566,Z5363,Z1566,Z1566⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5873,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z349,(R Z3261 u119 119),Z349,Z349⟩,⟨Z1116,Z4776,Z1116,Z1116⟩,⟨(R u106 (R u98 Z1752 98) 106),Z5495,(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,(R u113 Z2512 113)⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z3325,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,⟨Z1324,Z4900,Z1324,Z1324⟩,⟨(R u55 Z1987 55),Z5642,(R u55 Z1987 55),(R u55 Z1987 55)⟩,Z2772⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2994,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z729,Z3730,Z729,Z729⟩,⟨Z1514,Z5226,Z1514,Z1514⟩,⟨Z2189,Z5785,Z2189,Z2189⟩⟩,⟨⟨Z272,Z3163,Z272,Z272⟩,⟨Z962,Z4193,Z962,Z962⟩,⟨Z1591,Z5388,Z1591,Z1591⟩,(R u109 Z2411 109)⟩,⟨⟨Z382,Z3277,Z382,Z382⟩,⟨Z1172,Z4812,Z1172,Z1172⟩,⟨Z1799,Z5519,Z1799,Z1799⟩,(R u55 (R u49 Z2586 49) 55)⟩,⟨⟨(R u76 Z544 76),Z3393,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1360,Z5091,Z1360,Z1360⟩,⟨Z2030,Z5666,Z2030,Z2030⟩,(R u55 Z2801 55)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3030,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z762,Z3813,Z762,Z762⟩,⟨Z1533,Z5272,Z1533,Z1533⟩,⟨(R Z2240 u108 108),Z5816,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨Z300,Z3197,Z300,Z300⟩,⟨(R u84 Z1015 84),Z4557,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1609,Z5416,Z1609,Z1609⟩,Z2459⟩,⟨⟨Z402,Z3293,Z402,Z402⟩,⟨Z1239,Z4855,Z1239,Z1239⟩,⟨(R u98 Z1848 98),Z5560,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u84 Z2672 84)⟩,⟨⟨(R u76 Z603 76),Z3467,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1387,Z5123,Z1387,Z1387⟩,⟨Z2046,Z5712,Z2046,Z2046⟩,(R u55 Z2848 55)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3049,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z786,Z3847,Z786,Z786⟩,⟨Z1550,Z5305,Z1550,Z1550⟩,⟨(R u109 Z2316 109),Z5857,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z329,Z3218,Z329,Z329⟩,⟨(R u85 (R Z1070 u81 81) 85),Z4699,(R u85 (R Z1070 u81 81) 85),(R u85 (R Z1070 u81 81) 85)⟩,⟨Z1646,Z5462,Z1646,Z1646⟩,(R u49 Z2493 49)⟩,⟨⟨(R u65 Z452 65),Z3309,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1288,Z4878,Z1288,Z1288⟩,⟨Z1953,Z5602,Z1953,Z1953⟩,Z2748⟩,⟨⟨(R u109 Z664 109),Z3599,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5159,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2062,Z5742,Z2062,Z2062⟩,Z2893⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z2970 u42 42),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z712,Z3671,Z712,Z712⟩,⟨Z1496,Z5209,Z1496,Z1496⟩,⟨Z2082,Z5767,Z2082,Z2082⟩⟩,⟨⟨Z260,(R Z3104 u108 108),Z260,Z260⟩,⟨Z817,Z3888,Z817,Z817⟩,⟨Z1570,Z5368,Z1570,Z1570⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5877,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨Z353,Z3265,Z353,Z353⟩,⟨Z1120,Z4788,Z1120,Z1120⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5500,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,(R u49 Z2527 49)⟩,⟨⟨Z525,Z3372,Z525,Z525⟩,⟨Z1332,Z5058,Z1332,Z1332⟩,⟨Z2007,Z5646,Z2007,Z2007⟩,Z2777⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3006,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z746,Z3756,Z746,Z746⟩,⟨Z1518,Z5239,Z1518,Z1518⟩,⟨Z2209,Z5792,Z2209,Z2209⟩⟩,⟨⟨Z285,Z3175,Z285,Z285⟩,⟨(R u84 Z971 84),Z4271,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1595,Z5403,Z1595,Z1595⟩,(R u109 Z2421 109)⟩,⟨⟨Z387,Z3281,Z387,Z387⟩,⟨(R u84 Z1209 84),Z4820,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1809,Z5524,Z1809,Z1809⟩,(R u113 Z2603 113)⟩,⟨⟨(R u76 Z548 76),Z3415,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1373,Z5097,Z1373,Z1373⟩,⟨Z2034,Z5679,Z2034,Z2034⟩,(R u55 Z2807 55)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3034,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z769,Z3818,Z769,Z769⟩,⟨Z1537,Z5281,Z1537,Z1537⟩,⟨(R u44 Z2259 44),Z5826,(R u44 Z2259 44),(R u44 Z2259 44)⟩⟩,⟨⟨Z309,Z3201,Z309,Z309⟩,⟨(R u84 Z1019 84),Z4607,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1629,Z5434,Z1629,Z1629⟩,Z2476⟩,⟨⟨Z406,Z3297,Z406,Z406⟩,⟨Z1259,Z4860,Z1259,Z1259⟩,⟨(R Z1869 u108 108),Z5564,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2681⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z3473,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1391,Z5127,Z1391,Z1391⟩,⟨Z2050,Z5721,Z2050,Z2050⟩,Z2878⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3053,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z799 u12 12),Z3852,(R Z799 u12 12),(R Z799 u12 12)⟩,⟨Z1554,Z5316,Z1554,Z1554⟩,⟨(R u109 Z2320 109),Z5861,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z333,(R u55 Z3231 55),Z333,Z333⟩,⟨(R u85 (R Z1075 u81 81) 85),Z4754,(R u85 (R Z1075 u81 81) 85),(R u85 (R Z1075 u81 81) 85)⟩,⟨Z1652,Z5467,Z1652,Z1652⟩,(R u49 Z2497 49)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3313,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1297,Z4882,Z1297,Z1297⟩,⟨(R u98 Z1962 98),Z5609,(R u98 Z1962 98),(R u98 Z1962 98)⟩,Z2753⟩,⟨⟨Z683,Z3604,Z683,Z683⟩,⟨Z1474,Z5166,Z1474,Z1474⟩,⟨Z2066,Z5748,Z2066,Z2066⟩,(R u113 Z2921 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u113 Z2933 113),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z695,Z3611,Z695,Z695⟩,⟨Z1479,Z5179,Z1479,Z1479⟩,⟨Z2071,Z5753,Z2071,Z2071⟩⟩,⟨⟨(R u65 Z233 65),Z3080,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u76 Z804 76),Z3857,(R u76 Z804 76),(R u76 Z804 76)⟩,⟨Z1559,Z5331,Z1559,Z1559⟩,⟨(R u109 Z2325 109),Z5866,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z341,Z3244,Z341,Z341⟩,⟨(R u85 Z1106 85),Z4763,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1657,Z5477,Z1657,Z1657⟩,(R u49 Z2502 49)⟩,⟨⟨(R u76 Z486 76),Z3318,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1315,Z4893,Z1315,Z1315⟩,⟨(R u98 Z1968 98),Z5622,(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z2758⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u106 Z2978 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z718,Z3694,Z718,Z718⟩,⟨Z1506,Z5216,Z1506,Z1506⟩,⟨(R u109 Z2122 109),Z5778,(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨Z265,(R u109 Z3141 109),Z265,Z265⟩,⟨Z823,Z3999,Z823,Z823⟩,⟨Z1576,Z5373,Z1576,Z1576⟩,⟨(R u109 Z2365 109),Z5884,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z362,Z3270,Z362,Z362⟩,⟨(R u55 Z1149 55),Z4800,(R u55 Z1149 55),(R u55 Z1149 55)⟩,⟨Z1787,Z5509,Z1787,Z1787⟩,(R u113 (R u98 Z2554 98) 113)⟩,⟨⟨(R Z535 u12 12),Z3380,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1338,Z5072,Z1338,Z1338⟩,⟨Z2021,Z5652,Z2021,Z2021⟩,Z2784⟩⟩,⟨⟨⟨Z88,Z3022,Z88,Z88⟩,⟨Z755,Z3767,Z755,Z755⟩,⟨Z1524,Z5263,Z1524,Z1524⟩,⟨Z2233,Z5807,Z2233,Z2233⟩⟩,⟨⟨Z293,Z3186,Z293,Z293⟩,⟨(R u84 Z1007 84),Z4435,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1600,Z5409,Z1600,Z1600⟩,Z2435⟩,⟨⟨Z393,Z3286,Z393,Z393⟩,⟨(R u84 Z1220 84),Z4833,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z1815 u97 97),Z5540,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R Z2626 u119 119)⟩,⟨⟨Z564,Z3424,Z564,Z564⟩,⟨Z1380,Z5105,Z1380,Z1380⟩,⟨Z2039,Z5702,Z2039,Z2039⟩,(R u55 Z2812 55)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3042,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z774,Z3824,Z774,Z774⟩,⟨Z1543,Z5290,Z1543,Z1543⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5833,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩⟩,⟨⟨Z321,Z3206,Z321,Z321⟩,⟨(R u85 Z1053 85),Z4635,(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z1638,Z5442,Z1638,Z1638⟩,(R Z2484 u108 108)⟩,⟨⟨(R u65 Z437 65),Z3302,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1267,Z4868,Z1267,Z1267⟩,⟨(R u109 Z1911 109),Z5579,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u113 (R u85 Z2725 85) 113)⟩,⟨⟨(R u109 Z651 109),Z3553,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5143,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2055,Z5728,Z2055,Z2055⟩,Z2886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2946,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z702,Z3620,Z702,Z702⟩,⟨(R u85 Z1484 85),Z5184,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z2075,Z5758,Z2075,Z2075⟩⟩,⟨⟨Z249,Z3089,Z249,Z249⟩,⟨(R u76 Z809 76),Z3874,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1563,Z5351,Z1563,Z1563⟩,⟨(R u45 Z2331 45),Z5870,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z346,(R Z3258 u119 119),Z346,Z346⟩,⟨(R u85 Z1110 85),Z4769,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u106 (R u98 Z1749 98) 106),Z5484,(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,(R u113 Z2507 113)⟩,⟨⟨(R u76 Z496 76),Z3322,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1321,Z4897,Z1321,Z1321⟩,⟨Z1977,Z5639,Z1977,Z1977⟩,Z2763⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u106 Z2988 106),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z722,Z3726,Z722,Z722⟩,⟨Z1511,Z5220,Z1511,Z1511⟩,⟨(R u106 (R u98 Z2180 98) 106),Z5782,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩⟩,⟨⟨Z269,(R u109 Z3151 109),Z269,Z269⟩,⟨(R u84 Z920 84),Z4035,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1581,Z5380,Z1581,Z1581⟩,⟨(R u45 Z2396 45),Z5890,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z379,Z3274,Z379,Z379⟩,⟨(R u85 Z1166 85),Z4808,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1796,Z5515,Z1796,Z1796⟩,(R u113 (R u98 Z2558 98) 113)⟩,⟨⟨(R u76 Z539 76),Z3386,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1353,Z5080,Z1353,Z1353⟩,⟨(R Z2027 u119 119),Z5661,(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R u55 Z2795 55)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3026,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z759,Z3774,Z759,Z759⟩,⟨Z1529,Z5268,Z1529,Z1529⟩,⟨(R Z2237 u108 108),Z5812,(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨Z297,Z3193,Z297,Z297⟩,⟨(R u84 Z1011 84),Z4497,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1604,Z5413,Z1604,Z1604⟩,(R u44 Z2453 44)⟩,⟨⟨Z399,Z3290,Z399,Z399⟩,⟨(R u84 Z1227 84),Z4851,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u44 Z1836 44),Z5549,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u84 Z2667 84)⟩,⟨⟨(R u76 Z596 76),Z3430,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1384,Z5113,Z1384,Z1384⟩,⟨Z2043,Z5708,Z2043,Z2043⟩,(R u55 Z2842 55)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3046,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z780,Z3842,Z780,Z780⟩,⟨Z1547,Z5302,Z1547,Z1547⟩,⟨(R u109 Z2313 109),Z5854,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z325,Z3210,Z325,Z325⟩,⟨(R u85 Z1063 85),Z4677,(R u85 Z1063 85),(R u85 Z1063 85)⟩,⟨Z1642,Z5458,Z1642,Z1642⟩,(R u49 Z2490 49)⟩,⟨⟨(R u65 Z446 65),Z3306,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1285 u81 81),Z4873,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z1940,Z5584,Z1940,Z1940⟩,Z2745⟩,⟨⟨(R u109 Z659 109),Z3560,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u84 Z1435 84),Z5149,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2059,Z5738,Z2059,Z2059⟩,(R Z2890 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z2967 u42 42),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z709,Z3647,Z709,Z709⟩,⟨(R u85 Z1488 85),Z5192,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2079,Z5764,Z2079,Z2079⟩⟩,⟨⟨Z257,(R Z3101 u108 108),Z257,Z257⟩,⟨(R u76 Z814 76),Z3881,(R u76 Z814 76),(R u76 Z814 76)⟩,⟨Z1567,Z5364,Z1567,Z1567⟩,⟨(R u109 Z2357 109),Z5874,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z350,(R Z3262 u119 119),Z350,Z350⟩,⟨Z1117,Z4779,Z1117,Z1117⟩,⟨(R u106 (R u98 Z1753 98) 106),Z5497,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,(R u113 Z2515 113)⟩,⟨⟨(R u106 Z504 106),Z3326,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1326,Z4901,Z1326,Z1326⟩,⟨(R u55 Z1996 55),Z5643,(R u55 Z1996 55),(R u55 Z1996 55)⟩,Z2774⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2999,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z730,Z3732,Z730,Z730⟩,⟨Z1515,Z5230,Z1515,Z1515⟩,⟨(R u44 Z2197 44),Z5787,(R u44 Z2197 44),(R u44 Z2197 44)⟩⟩,⟨⟨Z273,Z3169,Z273,Z273⟩,⟨(R u84 Z967 84),Z4195,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1592,Z5389,Z1592,Z1592⟩,(R u109 Z2412 109)⟩,⟨⟨Z383,Z3278,Z383,Z383⟩,⟨(R Z1180 u119 119),Z4813,(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨Z1800,Z5521,Z1800,Z1800⟩,(R u55 (R u49 Z2587 49) 55)⟩,⟨⟨(R u76 Z545 76),Z3395,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1368,Z5092,Z1368,Z1368⟩,⟨Z2031,Z5668,Z2031,Z2031⟩,(R u55 Z2804 55)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3031,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z764,Z3814,Z764,Z764⟩,⟨Z1534,Z5273,Z1534,Z1534⟩,⟨(R u44 Z2247 44),Z5823,(R u44 Z2247 44),(R u44 Z2247 44)⟩⟩,⟨⟨Z302,Z3198,Z302,Z302⟩,⟨(R u84 Z1016 84),Z4573,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1610,Z5417,Z1610,Z1610⟩,Z2470⟩,⟨⟨Z403,Z3294,Z403,Z403⟩,⟨Z1247,Z4857,Z1247,Z1247⟩,⟨Z1850,Z5561,Z1850,Z1850⟩,(R u84 Z2673 84)⟩,⟨⟨(R u76 Z612 76),Z3469,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1388,Z5124,Z1388,Z1388⟩,⟨Z2047,Z5713,Z2047,Z2047⟩,Z2854⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3050,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z792,Z3848,Z792,Z792⟩,⟨Z1551,Z5308,Z1551,Z1551⟩,⟨(R u109 Z2317 109),Z5858,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z330,(R u55 Z3220 55),Z330,Z330⟩,⟨(R u85 (R Z1071 u81 81) 85),Z4717,(R u85 (R Z1071 u81 81) 85),(R u85 (R Z1071 u81 81) 85)⟩,⟨Z1647,Z5463,Z1647,Z1647⟩,(R u49 Z2494 49)⟩,⟨⟨Z455,Z3310,Z455,Z455⟩,⟨Z1292,Z4879,Z1292,Z1292⟩,⟨(R u98 Z1956 98),Z5604,(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z2749⟩,⟨⟨Z665,Z3601,Z665,Z665⟩,⟨Z1447,Z5160,Z1447,Z1447⟩,⟨Z2063,Z5743,Z2063,Z2063⟩,(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2971 u42 42),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z713,Z3689,Z713,Z713⟩,⟨Z1500,Z5211,Z1500,Z1500⟩,⟨(R Z2107 u42 42),Z5774,(R Z2107 u42 42),(R Z2107 u42 42)⟩⟩,⟨⟨Z261,Z3105,Z261,Z261⟩,⟨Z818,Z3889,Z818,Z818⟩,⟨Z1571,Z5369,Z1571,Z1571⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5879,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨Z354,Z3266,Z354,Z354⟩,⟨Z1121,Z4789,Z1121,Z1121⟩,⟨Z1765,Z5502,Z1765,Z1765⟩,(R u113 Z2549 113)⟩,⟨⟨Z529,Z3373,Z529,Z529⟩,⟨Z1333,Z5059,Z1333,Z1333⟩,⟨Z2008,Z5647,Z2008,Z2008⟩,Z2780⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3009,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z748,Z3758,Z748,Z748⟩,⟨Z1519,Z5241,Z1519,Z1519⟩,⟨Z2229,Z5794,Z2229,Z2229⟩⟩,⟨⟨Z287,Z3176,Z287,Z287⟩,⟨(R Z988 u81 81),Z4279,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1596,Z5404,Z1596,Z1596⟩,(R u109 Z2422 109)⟩,⟨⟨Z388,Z3282,Z388,Z388⟩,⟨(R u84 Z1213 84),Z4821,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1811,Z5527,Z1811,Z1811⟩,(R u113 Z2604 113)⟩,⟨⟨Z550,Z3417,Z550,Z550⟩,⟨Z1374,Z5099,Z1374,Z1374⟩,⟨Z2035,Z5683,Z2035,Z2035⟩,(R u55 Z2808 55)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3035,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z770,Z3820,Z770,Z770⟩,⟨Z1538,Z5282,Z1538,Z1538⟩,⟨(R u44 (R Z2263 u42 42) 44),Z5827,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩⟩,⟨⟨Z310,Z3202,Z310,Z310⟩,⟨(R u84 Z1020 84),Z4611,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1630,Z5435,Z1630,Z1630⟩,Z2477⟩,⟨⟨(R u1 Z408 1),Z3298,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1260,Z4862,Z1260,Z1260⟩,⟨Z1871,Z5573,Z1871,Z1871⟩,(R u55 (R u49 Z2682 49) 55)⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z3475,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1392,Z5137,Z1392,Z1392⟩,⟨Z2051,Z5723,Z2051,Z2051⟩,Z2880⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),(R u44 Z3055 44),(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R Z800 u12 12),Z3853,(R Z800 u12 12),(R Z800 u12 12)⟩,⟨Z1555,Z5318,Z1555,Z1555⟩,⟨(R u109 Z2321 109),Z5862,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z334,Z3234,Z334,Z334⟩,⟨Z1076,Z4757,Z1076,Z1076⟩,⟨Z1653,Z5468,Z1653,Z1653⟩,(R u49 Z2498 49)⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3314,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1298,Z4889,Z1298,Z1298⟩,⟨(R u98 Z1963 98),Z5615,(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z2754⟩,⟨⟨Z685,Z3606,Z685,Z685⟩,⟨(R u85 Z1475 85),Z5168,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2067,Z5749,Z2067,Z2067⟩,(R u113 Z2924 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u113 Z2934 113),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z698,Z3612,Z698,Z698⟩,⟨Z1480,Z5181,Z1480,Z1480⟩,⟨Z2072,Z5755,Z2072,Z2072⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),Z3082,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨Z805,Z3861,Z805,Z805⟩,⟨Z1560,Z5341,Z1560,Z1560⟩,⟨(R u109 Z2326 109),Z5867,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z342,Z3247,Z342,Z342⟩,⟨(R u85 Z1107 85),Z4764,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5480,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2503 49)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3319,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1317,Z4894,Z1317,Z1317⟩,⟨(R u98 Z1969 98),Z5628,(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z2759⟩⟩,⟨⟨⟨(R u65 Z24 65),Z2979,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z719,Z3696,Z719,Z719⟩,⟨Z1508,Z5217,Z1508,Z1508⟩,⟨(R u106 (R u98 Z2170 98) 106),Z5779,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩⟩,⟨⟨Z266,(R u109 Z3143 109),Z266,Z266⟩,⟨Z827,Z4017,Z827,Z827⟩,⟨Z1577,Z5374,Z1577,Z1577⟩,⟨(R u45 Z2383 45),Z5886,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z363,Z3271,Z363,Z363⟩,⟨(R u85 Z1157 85),Z4802,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1788,Z5510,Z1788,Z1788⟩,(R u113 Z2555 113)⟩,⟨⟨(R Z536 u12 12),Z3382,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1339,Z5074,Z1339,Z1339⟩,⟨(R Z2024 u119 119),Z5657,(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z2785⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3023,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z756,Z3769,Z756,Z756⟩,⟨Z1525,Z5264,Z1525,Z1525⟩,⟨Z2234,Z5808,Z2234,Z2234⟩⟩,⟨⟨Z294,Z3188,Z294,Z294⟩,⟨(R u84 Z1008 84),Z4449,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1601,Z5410,Z1601,Z1601⟩,(R u44 Z2440 44)⟩,⟨⟨Z394,Z3287,Z394,Z394⟩,⟨(R u84 Z1221 84),Z4835,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z1817 u97 97),Z5541,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u84 Z2661 84)⟩,⟨⟨(R u76 Z592 76),Z3425,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1381,Z5107,Z1381,Z1381⟩,⟨Z2040,Z5703,Z2040,Z2040⟩,(R u55 Z2813 55)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3043,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z775,Z3825,Z775,Z775⟩,⟨Z1544,Z5291,Z1544,Z1544⟩,⟨(R u44 (R (R Z2268 u12 12) u42 42) 44),Z5834,(R u44 (R (R Z2268 u12 12) u42 42) 44),(R u44 (R (R Z2268 u12 12) u42 42) 44)⟩⟩,⟨⟨Z322,Z3207,Z322,Z322⟩,⟨(R u85 Z1057 85),Z4641,(R u85 Z1057 85),(R u85 Z1057 85)⟩,⟨Z1639,Z5453,Z1639,Z1639⟩,Z2485⟩,⟨⟨(R u65 Z440 65),Z3303,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1273,Z4870,Z1273,Z1273⟩,⟨(R u109 Z1912 109),Z5581,(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u113 (R u85 Z2726 85) 113)⟩,⟨⟨(R u109 Z653 109),Z3555,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨(R u84 Z1429 84),Z5144,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2056,Z5729,Z2056,Z2056⟩,(R Z2887 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2947,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z703,Z3642,Z703,Z703⟩,⟨Z1485,Z5185,Z1485,Z1485⟩,⟨Z2076,Z5760,Z2076,Z2076⟩⟩,⟨⟨Z250,Z3091,Z250,Z250⟩,⟨(R u76 Z810 76),Z3875,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1564,Z5352,Z1564,Z1564⟩,⟨(R u45 Z2333 45),Z5871,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z347,(R Z3259 u119 119),Z347,Z347⟩,⟨(R u85 Z1111 85),Z4773,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u98 Z1750 98),Z5485,(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u113 Z2508 113)⟩,⟨⟨(R u76 Z497 76),Z3323,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1322,Z4898,Z1322,Z1322⟩,⟨(R u55 Z1983 55),Z5640,(R u55 Z1983 55),(R u55 Z1983 55)⟩,Z2768⟩⟩,⟨⟨⟨Z35,(R u106 Z2989 106),Z35,Z35⟩,⟨Z723,Z3727,Z723,Z723⟩,⟨Z1512,Z5221,Z1512,Z1512⟩,⟨(R u106 (R u98 Z2182 98) 106),Z5783,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩⟩,⟨⟨Z270,Z3153,Z270,Z270⟩,⟨(R u84 Z923 84),Z4121,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1589,Z5382,Z1589,Z1589⟩,(R u109 Z2409 109)⟩,⟨⟨Z380,Z3275,Z380,Z380⟩,⟨(R u85 Z1167 85),Z4809,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1797,Z5516,Z1797,Z1797⟩,Z2575⟩,⟨⟨(R u76 Z541 76),Z3388,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1354,Z5086,Z1354,Z1354⟩,⟨(R Z2028 u119 119),Z5662,(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R u55 Z2796 55)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3028,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z760,Z3810,Z760,Z760⟩,⟨Z1530,Z5269,Z1530,Z1530⟩,⟨(R Z2238 u108 108),Z5813,(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨Z298,Z3195,Z298,Z298⟩,⟨(R u84 Z1012 84),Z4537,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1605,Z5414,Z1605,Z1605⟩,(R u44 Z2454 44)⟩,⟨⟨Z400,Z3291,Z400,Z400⟩,⟨Z1235,Z4853,Z1235,Z1235⟩,⟨(R u98 Z1845 98),Z5551,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u84 Z2669 84)⟩,⟨⟨(R u76 Z597 76),Z3452,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1385,Z5114,Z1385,Z1385⟩,⟨Z2044,Z5709,Z2044,Z2044⟩,(R u55 Z2843 55)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3047,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z781,Z3843,Z781,Z781⟩,⟨Z1548,Z5303,Z1548,Z1548⟩,⟨(R u109 Z2314 109),Z5855,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z326,Z3211,Z326,Z326⟩,⟨(R u85 Z1064 85),Z4679,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1644,Z5459,Z1644,Z1644⟩,(R u49 Z2491 49)⟩,⟨⟨(R u65 Z447 65),Z3307,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1286 u81 81),Z4875,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R Z1949 u34 34),Z5592,(R Z1949 u34 34),(R Z1949 u34 34)⟩,Z2746⟩,⟨⟨(R u109 Z660 109),Z3561,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5151,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2060,Z5739,Z2060,Z2060⟩,(R Z2891 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z2968,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z710,Z3649,Z710,Z710⟩,⟨(R u85 Z1490 85),Z5197,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2080,Z5765,Z2080,Z2080⟩⟩,⟨⟨Z258,(R Z3102 u108 108),Z258,Z258⟩,⟨(R u76 Z815 76),Z3882,(R u76 Z815 76),(R u76 Z815 76)⟩,⟨Z1568,Z5365,Z1568,Z1568⟩,⟨(R u109 Z2358 109),Z5875,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z351,(R Z3263 u119 119),Z351,Z351⟩,⟨Z1118,Z4780,Z1118,Z1118⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5498,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨(R u106 Z505 106),Z3327,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1327,Z4902,Z1327,Z1327⟩,⟨(R u55 Z1997 55),Z5644,(R u55 Z1997 55),(R u55 Z1997 55)⟩,Z2775⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3003,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z732,Z3737,Z732,Z732⟩,⟨Z1516,Z5231,Z1516,Z1516⟩,⟨(R u44 Z2198 44),Z5790,(R u44 Z2198 44),(R u44 Z2198 44)⟩⟩,⟨⟨Z276,Z3171,Z276,Z276⟩,⟨(R u84 Z968 84),Z4221,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1593,Z5391,Z1593,Z1593⟩,(R u109 Z2419 109)⟩,⟨⟨Z384,Z3279,Z384,Z384⟩,⟨(R u20 Z1199 20),Z4817,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z1801,Z5522,Z1801,Z1801⟩,(R u55 (R u49 Z2588 49) 55)⟩,⟨⟨(R u76 Z546 76),Z3412,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1370,Z5094,Z1370,Z1370⟩,⟨Z2032,Z5670,Z2032,Z2032⟩,(R u55 Z2805 55)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3032,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z767,Z3816,Z767,Z767⟩,⟨Z1535,Z5275,Z1535,Z1535⟩,⟨(R u44 Z2248 44),Z5824,(R u44 Z2248 44),(R u44 Z2248 44)⟩⟩,⟨⟨Z307,Z3199,Z307,Z307⟩,⟨(R u84 Z1017 84),Z4575,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1616,Z5423,Z1616,Z1616⟩,Z2471⟩,⟨⟨Z404,Z3295,Z404,Z404⟩,⟨Z1256,Z4858,Z1256,Z1256⟩,⟨(R u98 Z1856 98),Z5562,(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R u84 Z2674 84)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z3470,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1389,Z5125,Z1389,Z1389⟩,⟨Z2048,Z5715,Z2048,Z2048⟩,Z2866⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3051,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z793,Z3849,Z793,Z793⟩,⟨Z1552,Z5309,Z1552,Z1552⟩,⟨(R u109 Z2318 109),Z5859,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z331,(R u55 Z3226 55),Z331,Z331⟩,⟨(R u85 (R Z1072 u81 81) 85),Z4719,(R u85 (R Z1072 u81 81) 85),(R u85 (R Z1072 u81 81) 85)⟩,⟨Z1648,Z5464,Z1648,Z1648⟩,(R u49 Z2495 49)⟩,⟨⟨Z459,Z3311,Z459,Z459⟩,⟨Z1294,Z4880,Z1294,Z1294⟩,⟨(R u98 Z1957 98),Z5606,(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z2750⟩,⟨⟨Z671,Z3602,Z671,Z671⟩,⟨Z1448,Z5161,Z1448,Z1448⟩,⟨Z2064,Z5745,Z2064,Z2064⟩,(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z2972 u42 42),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z714,Z3690,Z714,Z714⟩,⟨Z1502,Z5212,Z1502,Z1502⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5775,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩⟩,⟨⟨Z262,(R u45 Z3108 45),Z262,Z262⟩,⟨(R u76 Z820 76),Z3890,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1572,Z5370,Z1572,Z1572⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5880,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨Z355,Z3267,Z355,Z355⟩,⟨Z1122,Z4790,Z1122,Z1122⟩,⟨Z1770,Z5505,Z1770,Z1770⟩,(R u113 Z2550 113)⟩,⟨⟨Z531,Z3375,Z531,Z531⟩,⟨Z1335,Z5062,Z1335,Z1335⟩,⟨Z2010,Z5648,Z2010,Z2010⟩,Z2781⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3018,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z751,Z3759,Z751,Z751⟩,⟨Z1521,Z5242,Z1521,Z1521⟩,⟨Z2230,Z5802,Z2230,Z2230⟩⟩,⟨⟨Z288,Z3181,Z288,Z288⟩,⟨(R u20 Z1000 20),Z4319,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1597,Z5406,Z1597,Z1597⟩,(R u109 Z2423 109)⟩,⟨⟨Z389,Z3283,Z389,Z389⟩,⟨(R u84 Z1214 84),Z4823,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R Z1812 u97 97),Z5528,(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u113 Z2615 113)⟩,⟨⟨Z551,Z3418,Z551,Z551⟩,⟨Z1377,Z5101,Z1377,Z1377⟩,⟨Z2036,Z5686,Z2036,Z2036⟩,(R u55 Z2809 55)⟩⟩,⟨⟨⟨Z139,Z3037,Z139,Z139⟩,⟨Z771,Z3821,Z771,Z771⟩,⟨Z1539,Z5284,Z1539,Z1539⟩,⟨(R u44 (R (R Z2264 u12 12) u42 42) 44),Z5828,(R u44 (R (R Z2264 u12 12) u42 42) 44),(R u44 (R (R Z2264 u12 12) u42 42) 44)⟩⟩,⟨⟨Z315,Z3203,Z315,Z315⟩,⟨(R u84 Z1021 84),Z4625,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1633,Z5437,Z1633,Z1633⟩,Z2481⟩,⟨⟨(R u1 Z414 1),Z3299,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1261,Z4863,Z1261,Z1261⟩,⟨(R u109 Z1899 109),Z5575,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u113 Z2712 113)⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z3503,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1393,Z5138,Z1393,Z1393⟩,⟨Z2052,Z5724,Z2052,Z2052⟩,Z2881⟩⟩,⟨⟨⟨(R u65 Z227 65),(R u44 Z3058 44),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z801,Z3854,Z801,Z801⟩,⟨Z1556,Z5325,Z1556,Z1556⟩,⟨(R u109 Z2322 109),Z5863,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z335,Z3238,Z335,Z335⟩,⟨Z1096,Z4758,Z1096,Z1096⟩,⟨Z1654,Z5469,Z1654,Z1654⟩,(R u49 Z2499 49)⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3315,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1300,Z4890,Z1300,Z1300⟩,⟨Z1964,Z5616,Z1964,Z1964⟩,Z2755⟩,⟨⟨Z688,Z3608,Z688,Z688⟩,⟨Z1476,Z5170,Z1476,Z1476⟩,⟨Z2068,Z5750,Z2068,Z2068⟩,(R u113 Z2927 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u113 Z2937 113),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z699,Z3613,Z699,Z699⟩,⟨(R u85 Z1481 85),Z5182,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2073,Z5756,Z2073,Z2073⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z3083,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨Z807,Z3866,Z807,Z807⟩,⟨Z1561,Z5346,Z1561,Z1561⟩,⟨(R u109 Z2327 109),Z5868,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z343,Z3250,Z343,Z343⟩,⟨(R u85 Z1108 85),Z4766,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5482,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2505 49)⟩,⟨⟨(R u106 Z492 106),Z3320,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1318,Z4895,Z1318,Z1318⟩,⟨Z1970,Z5631,Z1970,Z1970⟩,Z2760⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u106 Z2984 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z720,Z3699,Z720,Z720⟩,⟨Z1509,Z5218,Z1509,Z1509⟩,⟨(R u106 (R u98 Z2171 98) 106),Z5780,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩⟩,⟨⟨Z267,(R u109 Z3145 109),Z267,Z267⟩,⟨(R u49 (R u1 Z846 1) 49),Z4019,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1578,Z5376,Z1578,Z1578⟩,⟨(R u45 Z2384 45),Z5888,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z368,Z3272,Z368,Z368⟩,⟨(R u85 Z1158 85),Z4803,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨Z1789,Z5512,Z1789,Z1789⟩,(R u113 (R u98 Z2556 98) 113)⟩,⟨⟨(R Z537 u12 12),Z3384,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1340,Z5077,Z1340,Z1340⟩,⟨Z2025,Z5658,Z2025,Z2025⟩,Z2786⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3024,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z757,Z3771,Z757,Z757⟩,⟨Z1526,Z5266,Z1526,Z1526⟩,⟨Z2235,Z5810,Z2235,Z2235⟩⟩,⟨⟨Z295,Z3189,Z295,Z295⟩,⟨(R u84 Z1009 84),Z4451,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1602,Z5411,Z1602,Z1602⟩,(R u44 Z2446 44)⟩,⟨⟨Z395,Z3288,Z395,Z395⟩,⟨(R u84 Z1225 84),Z4837,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1818,Z5543,Z1818,Z1818⟩,(R u84 Z2663 84)⟩,⟨⟨(R u76 Z593 76),Z3427,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1382,Z5110,Z1382,Z1382⟩,⟨Z2041,Z5704,Z2041,Z2041⟩,Z2840⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3044,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z776,Z3829,Z776,Z776⟩,⟨Z1545,Z5298,Z1545,Z1545⟩,⟨(R u45 Z2311 45),Z5836,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z323,Z3208,Z323,Z323⟩,⟨(R u85 Z1058 85),Z4643,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1640,Z5455,Z1640,Z1640⟩,(R Z2486 u108 108)⟩,⟨⟨(R u65 Z441 65),Z3304,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1282 u81 81),Z4871,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R Z1920 u97 97),Z5582,(R Z1920 u97 97),(R Z1920 u97 97)⟩,Z2734⟩,⟨⟨(R u109 Z654 109),Z3557,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R u84 Z1431 84),Z5146,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2057,Z5730,Z2057,Z2057⟩,(R Z2888 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2950,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z705,Z3644,Z705,Z705⟩,⟨Z1486,Z5188,Z1486,Z1486⟩,⟨Z2077,Z5762,Z2077,Z2077⟩⟩,⟨⟨Z255,(R Z3099 u108 108),Z255,Z255⟩,⟨Z811,Z3879,Z811,Z811⟩,⟨Z1565,Z5357,Z1565,Z1565⟩,⟨(R u45 Z2339 45),Z5872,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z348,Z3260,Z348,Z348⟩,⟨(R u85 Z1112 85),Z4775,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u98 Z1751 98),Z5487,(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R u113 Z2511 113)⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3324,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1323,Z4899,Z1323,Z1323⟩,⟨Z1984,Z5641,Z1984,Z1984⟩,Z2770⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u106 Z2991 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z724,Z3729,Z724,Z724⟩,⟨Z1513,Z5224,Z1513,Z1513⟩,⟨(R (R u106 Z2185 106) u108 108),Z5784,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩⟩,⟨⟨Z271,Z3158,Z271,Z271⟩,⟨(R Z934 u81 81),Z4157,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1590,Z5386,Z1590,Z1590⟩,(R u109 Z2410 109)⟩,⟨⟨Z381,Z3276,Z381,Z381⟩,⟨(R u85 Z1169 85),Z4810,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨Z1798,Z5518,Z1798,Z1798⟩,(R u55 (R u49 Z2576 49) 55)⟩,⟨⟨(R u76 Z542 76),Z3390,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1357,Z5087,Z1357,Z1357⟩,⟨(R Z2029 u119 119),Z5664,(R Z2029 u119 119),(R Z2029 u119 119)⟩,(R u55 Z2797 55)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3029,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z761,Z3811,Z761,Z761⟩,⟨Z1532,Z5271,Z1532,Z1532⟩,⟨(R Z2239 u108 108),Z5815,(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨Z299,Z3196,Z299,Z299⟩,⟨(R u84 Z1014 84),Z4539,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1606,Z5415,Z1606,Z1606⟩,Z2455⟩,⟨⟨Z401,Z3292,Z401,Z401⟩,⟨Z1236,Z4854,Z1236,Z1236⟩,⟨(R u98 Z1847 98),Z5555,(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u84 Z2670 84)⟩,⟨⟨(R u76 Z602 76),Z3460,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1386,Z5122,Z1386,Z1386⟩,⟨Z2045,Z5711,Z2045,Z2045⟩,(R u55 Z2844 55)⟩⟩,⟨⟨⟨Z194,Z3048,Z194,Z194⟩,⟨Z785,Z3845,Z785,Z785⟩,⟨Z1549,Z5304,Z1549,Z1549⟩,⟨(R u109 Z2315 109),Z5856,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z328,(R u55 Z3216 55),Z328,Z328⟩,⟨(R u85 Z1065 85),Z4683,(R u85 Z1065 85),(R u85 Z1065 85)⟩,⟨Z1645,Z5460,Z1645,Z1645⟩,(R u49 Z2492 49)⟩,⟨⟨(R u65 Z449 65),Z3308,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1287 u81 81),Z4877,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u98 Z1951 98),Z5595,(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z2747⟩,⟨⟨(R u109 Z663 109),Z3598,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u84 Z1438 84),Z5155,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2061,Z5741,Z2061,Z2061⟩,Z2892⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z2969 u42 42),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z711,Z3651,Z711,Z711⟩,⟨(R u85 Z1491 85),Z5207,(R u85 Z1491 85),(R u85 Z1491 85)⟩,⟨Z2081,Z5766,Z2081,Z2081⟩⟩,⟨⟨Z259,(R Z3103 u108 108),Z259,Z259⟩,⟨(R u76 Z816 76),Z3887,(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1569,Z5367,Z1569,Z1569⟩,⟨(R u109 Z2359 109),Z5876,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z352,Z3264,Z352,Z352⟩,⟨Z1119,Z4781,Z1119,Z1119⟩,⟨(R u106 (R u98 Z1756 98) 106),Z5499,(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,Z2522⟩,⟨⟨Z512,Z3328,Z512,Z512⟩,⟨Z1331,Z4903,Z1331,Z1331⟩,⟨Z2004,Z5645,Z2004,Z2004⟩,Z2776⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3005,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z741,Z3738,Z741,Z741⟩,⟨Z1517,Z5233,Z1517,Z1517⟩,⟨(R u44 Z2199 44),Z5791,(R u44 Z2199 44),(R u44 Z2199 44)⟩⟩,⟨⟨Z277,Z3173,Z277,Z277⟩,⟨(R u84 Z969 84),Z4269,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1594,Z5393,Z1594,Z1594⟩,(R u109 Z2420 109)⟩,⟨⟨Z386,Z3280,Z386,Z386⟩,⟨(R u20 Z1201 20),Z4818,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z1808,Z5523,Z1808,Z1808⟩,(R u49 Z2589 49)⟩,⟨⟨(R u76 Z547 76),Z3413,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1371,Z5096,Z1371,Z1371⟩,⟨Z2033,Z5676,Z2033,Z2033⟩,(R u55 Z2806 55)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3033,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z768,Z3817,Z768,Z768⟩,⟨Z1536,Z5280,Z1536,Z1536⟩,⟨(R u44 Z2250 44),Z5825,(R u44 Z2250 44),(R u44 Z2250 44)⟩⟩,⟨⟨Z308,Z3200,Z308,Z308⟩,⟨(R u84 Z1018 84),Z4605,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1622,Z5430,Z1622,Z1622⟩,Z2475⟩,⟨⟨Z405,Z3296,Z405,Z405⟩,⟨Z1257,Z4859,Z1257,Z1257⟩,⟨(R u98 Z1857 98),Z5563,(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z2675⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3471,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1390,Z5126,Z1390,Z1390⟩,⟨Z2049,Z5720,Z2049,Z2049⟩,Z2877⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3052,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z798 u12 12),Z3850,(R Z798 u12 12),(R Z798 u12 12)⟩,⟨Z1553,Z5311,Z1553,Z1553⟩,⟨(R u109 Z2319 109),Z5860,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z332,(R u55 Z3229 55),Z332,Z332⟩,⟨(R u85 (R Z1074 u81 81) 85),Z4723,(R u85 (R Z1074 u81 81) 85),(R u85 (R Z1074 u81 81) 85)⟩,⟨Z1651,Z5465,Z1651,Z1651⟩,(R u49 Z2496 49)⟩,⟨⟨(R Z480 u12 12),Z3312,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1295,Z4881,Z1295,Z1295⟩,⟨(R u98 Z1961 98),Z5607,(R u98 Z1961 98),(R u98 Z1961 98)⟩,Z2751⟩,⟨⟨Z682,Z3603,Z682,Z682⟩,⟨Z1459,Z5164,Z1459,Z1459⟩,⟨Z2065,Z5746,Z2065,Z2065⟩,(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u106 Z2975 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z715,Z3691,Z715,Z715⟩,⟨Z1503,Z5213,Z1503,Z1503⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5776,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩⟩,⟨⟨Z263,(R u109 Z3134 109),Z263,Z263⟩,⟨(R u76 Z821 76),Z3892,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1573,Z5371,Z1573,Z1573⟩,⟨(R u109 Z2363 109),Z5881,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z357,Z3268,Z357,Z357⟩,⟨Z1128,Z4791,Z1128,Z1128⟩,⟨Z1772,Z5507,Z1772,Z1772⟩,(R u113 (R u98 Z2551 98) 113)⟩,⟨⟨(R Z533 u12 12),Z3376,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1336,Z5065,Z1336,Z1336⟩,⟨Z2012,Z5649,Z2012,Z2012⟩,Z2782⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3020,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z752,Z3761,Z752,Z752⟩,⟨Z1522,Z5243,Z1522,Z1522⟩,⟨Z2231,Z5803,Z2231,Z2231⟩⟩,⟨⟨Z289,Z3182,Z289,Z289⟩,⟨(R u20 Z1005 20),Z4365,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1598,Z5407,Z1598,Z1598⟩,(R u109 Z2424 109)⟩,⟨⟨Z390,Z3284,Z390,Z390⟩,⟨(R u84 Z1215 84),Z4830,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z1813 u97 97),Z5530,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u113 Z2616 113)⟩,⟨⟨Z554,Z3420,Z554,Z554⟩,⟨Z1378,Z5102,Z1378,Z1378⟩,⟨Z2037,Z5698,Z2037,Z2037⟩,(R u55 Z2810 55)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3038,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z772,Z3822,Z772,Z772⟩,⟨Z1540,Z5286,Z1540,Z1540⟩,⟨(R u44 (R (R Z2265 u12 12) u42 42) 44),Z5829,(R u44 (R (R Z2265 u12 12) u42 42) 44),(R u44 (R (R Z2265 u12 12) u42 42) 44)⟩⟩,⟨⟨Z318,Z3204,Z318,Z318⟩,⟨(R u84 Z1022 84),Z4627,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1635,Z5438,Z1635,Z1635⟩,(R Z2482 u108 108)⟩,⟨⟨(R u1 Z420 1),Z3300,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1262,Z4864,Z1262,Z1262⟩,⟨(R u109 Z1905 109),Z5577,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u45 Z622 45),Z3510,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u84 Z1422 84),Z5140,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2053,Z5726,Z2053,Z2053⟩,Z2882⟩⟩,⟨⟨⟨(R u65 Z231 65),(R u44 Z3064 44),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z802 u12 12),Z3855,(R Z802 u12 12),(R Z802 u12 12)⟩,⟨Z1557,Z5326,Z1557,Z1557⟩,⟨(R u109 Z2323 109),Z5864,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z336,Z3241,Z336,Z336⟩,⟨(R u85 Z1104 85),Z4760,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1655,Z5471,Z1655,Z1655⟩,(R u49 Z2500 49)⟩,⟨⟨(R Z484 u42 42),Z3316,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1305,Z4891,Z1305,Z1305⟩,⟨Z1966,Z5619,Z1966,Z1966⟩,Z2756⟩,⟨⟨Z690,Z3609,Z690,Z690⟩,⟨Z1477,Z5171,Z1477,Z1477⟩,⟨Z2069,Z5751,Z2069,Z2069⟩,(R u113 Z2928 113)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529055 ok529055)
