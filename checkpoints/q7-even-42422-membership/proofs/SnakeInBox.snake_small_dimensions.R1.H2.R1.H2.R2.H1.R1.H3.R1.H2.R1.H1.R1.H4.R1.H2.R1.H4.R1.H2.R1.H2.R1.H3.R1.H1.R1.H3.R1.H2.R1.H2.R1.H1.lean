import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s529136 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9335178535360133824700) (lf 57349) (lf 57349)) (node (lf 1515685) (lf 1080976068271767619) (lf 1515685) (lf 1515685)) (node (lf 47834058006599) (lf 7600923345159537033262) (lf 47834058006599) (lf 47834058006599)) (lf 123709890961617)) (node (node (lf 1171471) (lf 141303956250849) (lf 1171471) (lf 1171471)) (node (lf 11879702673) (lf 8265042144118633463824) (lf 11879702673) (lf 11879702673)) (node (lf 122609573945487) (lf 9298122883533751631926) (lf 122609573945487) (lf 122609573945487)) (lf 1925227)) (node (node (lf 30238247673875) (lf 3277107) (lf 30238247673875) (lf 30238247673875)) (node (lf 138001528610987) (lf 1008923970718318616) (lf 138001528610987) (lf 138001528610987)) (node (lf 1761367) (lf 8265105227498765598796) (lf 1761367) (lf 1761367)) (lf 141303419117745)) (node (node (lf 122606352326799) (lf 3482023) (lf 122606352326799) (lf 122606352326799)) (node (lf 69823216607263) (lf 8855401012569777553438) (lf 69823216607263) (lf 69823216607263)) (node (lf 1810643) (lf 2015350) (lf 1810643) (lf 1810643)) (lf 140204310323415))) (node (node (node (lf 1335443) (lf 1153061709118619870) (lf 1335443) (lf 1335443)) (node (lf 129205167038635) (lf 1135039055815114819) (lf 129205167038635) (lf 129205167038635)) (node (lf 1035941177416278150) (lf 9371873826633658515502) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 942181)) (node (node (lf 96217938927759) (lf 3260675) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482805) (lf 1080943082922999824) (lf 1482805) (lf 1482805)) (node (lf 44535523123217) (lf 8265105217603160948794) (lf 44535523123217) (lf 44535523123217)) (lf 110016824881924623630434348)) (node (node (lf 118209782145171) (lf 3547567) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738221977645) (lf 8855256896282189807644) (lf 35738221977645) (lf 35738221977645)) (node (lf 118211661586583) (lf 9150548944137946316878) (lf 118211661586583) (lf 118211661586583)) (lf 1126035163149394130)) (node (node (lf 35736342749201) (lf 3219847) (lf 35736342749201) (lf 35736342749201)) (node (lf 140200551833775) (lf 9150395803058917769260) (lf 140200551833775) (lf 140200551833775)) (lf 6510321741) (lf 141303956300021))) (node (node (node (lf 1677860873) (lf 70926889590897) (lf 1677860873) (lf 1677860873)) (node (lf 130304812884139) (lf 8264852992934283558928) (lf 130304812884139) (lf 130304812884139)) (node (lf 15638143177) (lf 9297978767246163886132) (lf 15638143177) (lf 15638143177)) (lf 1990819)) (node (node (lf 2214731791) (lf 3244303) (lf 2214731791) (lf 2214731791)) (node (lf 135802505339063) (lf 1008892084880637976) (lf 135802505339063) (lf 135802505339063)) (node (lf 101553901283135817486237712) (lf 1080969471202066496) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 9298240007368016167116)) (node (node (lf 10330573028833030774792) (lf 3359063) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 106115557187741) (lf 9372026939125384740892) (lf 106115557187741) (lf 106115557187741)) (node (lf 48934106603545) (lf 1135039055815114836) (lf 48934106603545) (lf 48934106603545)) (lf 112434676543674628493180980)) (node (node (lf 123705863954577) (lf 1008895936393117712) (lf 123705863954577) (lf 123705863954577)) (node (lf 96718788228421268288241696) (lf 8855301941074556616748) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 6510338079) (lf 8523833459))) (node (node (node (lf 5167620107) (lf 141304359002361) (lf 5167620107) (lf 5167620107)) (node (lf 105015240155279) (lf 7600869285471334072336) (lf 105015240155279) (lf 105015240155279)) (node (lf 15906480331) (lf 8855301946572114755638) (lf 15906480331) (lf 15906480331)) (lf 15638257863)) (node (node (lf 936845490254913672) (lf 3490077) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12953526455) (lf 963870381587218456) (lf 12953526455) (lf 12953526455)) (node (lf 132506252353741) (lf 9371864833728054919240) (lf 132506252353741) (lf 132506252353741)) (lf 13503584177088205996110)) (node (node (lf 12684894365) (lf 3260771) (lf 12684894365) (lf 12684894365)) (node (lf 9298010295745849426076) (lf 9297969747952281223198) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 66526426767385) (lf 9372063005305799114848) (lf 66526426767385) (lf 66526426767385)) (lf 113039213253971786519461942)) (node (node (lf 1026919682631049378) (lf 837765199141748782) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 141300197695649) (lf 9298167914032467279916) (lf 141300197695649) (lf 141300197695649)) (lf 53332690018385) (lf 141304224768245)))) (node (node (node (node (lf 90119) (lf 70927023792191) (lf 90119) (lf 90119)) (node (lf 1450121) (lf 123156241842260) (lf 1450121) (lf 1450121)) (node (lf 98531217785703672605851654) (lf 9298023799943902789678) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 141302345474209)) (node (node (lf 43433863553039) (lf 9482770506747171700960) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686381) (lf 8855355968876922372112) (lf 16174686381) (lf 16174686381)) (node (lf 8191291231262545068174) (lf 9298167919530025418806) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16846266603)) (node (node (lf 30238247673863) (lf 3178813) (lf 30238247673863) (lf 30238247673863)) (node (lf 1126003273486385306) (lf 1080987063388209176) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 47834326425623) (lf 9371954907919625748556) (lf 47834326425623) (lf 47834326425623)) (lf 1153054011597390000)) (node (node (lf 105014031999119) (lf 3342709) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691405495) (lf 9150666011339979096094) (lf 106115691405495) (lf 106115691405495)) (lf 1827027) (lf 9372063017957968232630))) (node (node (node (lf 1543626759) (lf 1153061708849987774) (lf 1543626759) (lf 1543626759)) (node (lf 8633859947400709554314) (lf 963849490866044944) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852103) (lf 9371909855430677545006) (lf 48933703852103) (lf 48933703852103)) (lf 843843)) (node (node (lf 113810124955787) (lf 3326211) (lf 113810124955787) (lf 113810124955787)) (node (lf 12685058213) (lf 9298122862643030704144) (lf 12685058213) (lf 12685058213)) (node (lf 53331750395977) (lf 7527172407557188288576) (lf 53331750395977) (lf 53331750395977)) (lf 132507057873101)) (node (node (lf 819742003734659206) (lf 3260743) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 68723839311917) (lf 9371810766343270563868) (lf 68723839311917) (lf 68723839311917)) (node (lf 135804653068439) (lf 9150593980134220103758) (lf 135804653068439) (lf 135804653068439)) (lf 68727597867109)) (node (node (lf 53328528777241) (lf 3539325) (lf 53328528777241) (lf 53328528777241)) (node (lf 9371810785588751548590) (lf 8855256905078282829868) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 6241820701) (lf 141303956299993))) (node (node (node (lf 13490069641) (lf 70926889525313) (lf 13490069641) (lf 13490069641)) (node (lf 1062946280693907620) (lf 7600833256674315042832) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 99740291179273090748661770) (lf 8855355988668131672116) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15906709733)) (node (node (lf 82209907429036952849072136) (lf 3457297) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 855785096552431766) (lf 1134993975837704216) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 114912858317001) (lf 9371909865326282195008) (lf 114912858317001) (lf 114912858317001)) (lf 9298226494919463764140)) (node (node (lf 10671595675) (lf 3277145) (lf 10671595675) (lf 10671595675)) (node (lf 103916399599773) (lf 7379481342685233922078) (lf 103916399599773) (lf 103916399599773)) (node (lf 66526426882121) (lf 9298167937122211463254) (lf 66526426882121) (lf 66526426882121)) (lf 139104933028021)) (node (node (lf 123708011454609) (lf 123156241842200) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691421873) (lf 8855355984270085161004) (lf 106115691421873) (lf 106115691421873)) (lf 15101321431) (lf 17114816755))) (node (node (node (lf 3020136465) (lf 141304358969585) (lf 3020136465) (lf 3020136465)) (node (lf 7010555477762724118670) (lf 7600878292670588829712) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15906611405) (lf 9371864823832450269238) (lf 15906611405) (lf 15906611405)) (lf 8121098345)) (node (node (lf 1269907) (lf 3244321) (lf 1269907) (lf 1269907)) (node (lf 16711688377) (lf 1144014369366392856) (lf 16711688377) (lf 16711688377)) (node (lf 123709085524113) (lf 9150593976835685220424) (lf 123709085524113) (lf 123709085524113)) (lf 13503584177087937364014)) (node (node (lf 1302559) (lf 3195245) (lf 1302559) (lf 1302559)) (node (lf 35738356244511) (lf 7084387480700872769566) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709622509769) (lf 9372081032898448162936) (lf 123709622509769) (lf 123709622509769)) (lf 140204444672243)) (node (node (lf 12282290311) (lf 1144009971319988270) (lf 12282290311) (lf 12282290311)) (node (lf 9445602264933595545760) (lf 9372026947921477763116) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 70925010280481) (lf 139105067180221)))) (node (node (node (node (lf 548875) (lf 115457138711704186634616894) (lf 548875) (lf 548875)) (node (lf 1908873) (lf 1080981569252753494) (lf 1908873) (lf 1908873)) (node (lf 127007486189767) (lf 8855355985369596788782) (lf 127007486189767) (lf 127007486189767)) (lf 141302345375905)) (node (node (lf 81605370723237347941498886) (lf 9482770504547611443392) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8855301943827497320592) (lf 7896134284241535614992) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 999912930287337614) (lf 9372062982216054931510) (lf 999912930287337614) (lf 999912930287337614)) (lf 15772246187)) (node (node (lf 84022336846697872777953286) (lf 3244351) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738222026797) (lf 1135039055815114776) (lf 35738222026797) (lf 35738222026797)) (node (lf 119311441748167) (lf 9372062994310682837068) (lf 119311441748167) (lf 119311441748167)) (lf 7986913395)) (node (node (lf 8191210140627843104910) (lf 3252619) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200686117039) (lf 7084333445201925619756) (lf 140200686117039) (lf 140200686117039)) (lf 1728715) (lf 2039929))) (node (node (node (lf 10134560903) (lf 70927023841377) (lf 10134560903) (lf 10134560903)) (node (lf 4094009387) (lf 1134986279256260624) (lf 4094009387) (lf 4094009387)) (node (lf 14564270279) (lf 9298239972726016966702) (lf 14564270279) (lf 14564270279)) (lf 1925349)) (node (node (lf 113811198828687) (lf 3178765) (lf 113811198828687) (lf 113811198828687)) (node (lf 1098981675520925860) (lf 9298167898639304491024) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 53331750395921) (lf 927847081992372288) (lf 53331750395921) (lf 53331750395921)) (lf 139104396091621)) (node (node (lf 963870386419851398) (lf 3162443) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 68723570745373) (lf 9150512887853136592924) (lf 68723570745373) (lf 68723570745373)) (node (lf 9076798002144061571222) (lf 9372026966613175435342) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 66528305913909)) (node (node (lf 53328528744465) (lf 3178881) (lf 53328528744465) (lf 53328528744465)) (node (lf 9371806279240076607646) (lf 8855274919476792344620) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 15101304989) (lf 141303956283577))) (node (node (node (lf 2885804043) (lf 70926620958785) (lf 2885804043) (lf 2885804043)) (node (lf 1433647) (lf 6862972500923845558288) (lf 1433647) (lf 1433647)) (node (lf 15772278987) (lf 963869282075836468) (lf 15772278987) (lf 15772278987)) (lf 1941733)) (node (node (lf 114909770817679) (lf 3227927) (lf 114909770817679) (lf 114909770817679)) (node (lf 1107989974220062870) (lf 1116987273641295896) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709085573321) (lf 9298239982621621616704) (lf 123709085573321) (lf 123709085573321)) (lf 8523751503)) (node (node (lf 12550660251) (lf 3318163) (lf 12550660251) (lf 12550660251)) (node (lf 139101174472861) (lf 7895990176750040891422) (lf 139101174472861) (lf 139101174472861)) (node (lf 66526963769429) (lf 9372026971011221946454) (lf 66526963769429) (lf 66526963769429)) (lf 1117027414004498612)) (node (node (lf 8265006124671624773776) (lf 783720904101576748) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 141300197744825) (lf 8855364991469339918380) (lf 141300197744825) (lf 141300197744825)) (lf 14967038159) (lf 2072701))) (node (node (node (lf 5167620101) (lf 141304358904001) (lf 5167620101) (lf 5167620101)) (node (lf 855780697969049742) (lf 7084387473004291375120) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 44535523106831) (lf 9150512902146787754038) (lf 44535523106831) (lf 44535523106831)) (lf 16712016103)) (node (node (lf 12147990675) (lf 3195179) (lf 12147990675) (lf 12147990675)) (node (lf 4094124075) (lf 963882476215304216) (lf 4094124075) (lf 4094124075)) (node (lf 8265082710607389065360) (lf 9372026963314640552008) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 7584194641)) (node (node (lf 34636696838159) (lf 3342701) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823350956087) (lf 7527172388865490616350) (lf 69823350956087) (lf 69823350956087)) (node (lf 123159866687688) (lf 1392682) (lf 123159866687688) (lf 123159866687688)) (lf 140204444672215)) (node (node (lf 860217) (lf 963870386754863158) (lf 860217) (lf 860217)) (node (lf 614467) (lf 6863008546213539004462) (lf 614467) (lf 614467)) (lf 106390194929471084095537184) (lf 141304224653501)))) (node (node (node (node (lf 1204359) (lf 141304358953151) (lf 1204359) (lf 1204359)) (node (lf 10994736874783114616842) (lf 1135030262339436640) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 127008023109831) (lf 8265069182209072152622) (lf 127008023109831) (lf 127008023109831)) (lf 9445746397715736690848)) (node (node (lf 113809185431691) (lf 3195139) (lf 113809185431691) (lf 113809185431691)) (node (lf 1378164162030911540) (lf 9298086833846011674640) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 62127843434573) (lf 9298023806540972556346) (lf 62127843434573) (lf 62127843434573)) (lf 68726792233005)) (node (node (lf 84023517546408279848181766) (lf 3375425) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 33539064504349) (lf 9371720694350722990108) (lf 33539064504349) (lf 33539064504349)) (node (lf 135804250415303) (lf 1117005965339295822) (lf 135804250415303) (lf 135804250415303)) (lf 16846332147)) (node (node (lf 53328528793629) (lf 3375481) (lf 53328528793629) (lf 53328528793629)) (node (lf 140200551866551) (lf 8855220876281263800364) (lf 140200551866551) (lf 140200551866551)) (lf 1663131) (lf 70926621122649))) (node (node (node (lf 13355835527) (lf 70927023808577) (lf 13355835527) (lf 13355835527)) (node (lf 103915728511147) (lf 9371648630159615164432) (lf 103915728511147) (lf 103915728511147)) (node (lf 128107132035271) (lf 7527091336166825705524) (lf 128107132035271) (lf 128107132035271)) (lf 1990887)) (node (node (lf 7600842271574581174410) (lf 3293453) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 3691307031) (lf 9372026932528314974224) (lf 3691307031) (lf 3691307031)) (node (lf 62127843385361) (lf 9150512907644345892928) (lf 62127843385361) (lf 62127843385361)) (lf 139104396091565)) (node (node (lf 10330573015638421454856) (lf 3260753) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 95509714830349899919622172) (lf 9371909845535072895004) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1777753) (lf 1135024762163740756) (lf 1777753) (lf 1777753)) (lf 64328208916533)) (node (node (lf 87046201075363972785569808) (lf 783715955024183312) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 70922862583841) (lf 7600923344060025405484) (lf 70922862583841) (lf 70922862583841)) (lf 1135030266232406172) (lf 9187586568371679461560))) (node (node (node (lf 11476885643) (lf 116061638510497148659564608) (lf 11476885643) (lf 11476885643)) (node (lf 3154468879) (lf 8264925050528321617936) (lf 3154468879) (lf 3154468879)) (node (lf 6241787981) (lf 9298276004821570879540) (lf 6241787981) (lf 6241787981)) (lf 974951)) (node (node (lf 936836693155233928) (lf 3375385) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 3825639449) (lf 963869282075574296) (lf 3825639449) (lf 3825639449)) (node (lf 132505178595473) (lf 7896125307828606435400) (lf 132505178595473) (lf 132505178595473)) (lf 8523669583)) (node (node (lf 4093911069) (lf 3539297) (lf 4093911069) (lf 4093911069)) (node (lf 7084401006900703232156) (lf 9297942726354516951070) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 66526426865689) (lf 9150666047623862812768) (lf 66526426865689) (lf 66526426865689)) (lf 69827109511255)) (node (node (lf 1368227) (lf 94568939421740) (lf 1368227) (lf 1368227)) (node (lf 106115557171361) (lf 8855401020266358947884) (lf 106115557171361) (lf 106115557171361)) (lf 14966972575) (lf 68727329366077))) (node (node (node (lf 9887797121270329458692) (lf 141304224751809) (lf 9887797121270329458692) (lf 9887797121270329458692)) (node (lf 4362477585) (lf 8265006115321614434320) (lf 4362477585) (lf 4362477585)) (node (lf 6375989263) (lf 1116992771199762486) (lf 6375989263) (lf 6375989263)) (lf 16712081641)) (node (node (lf 12080873618) (lf 3326251) (lf 12080873618) (lf 12080873618)) (node (lf 138001528627387) (lf 1080977167783411736) (lf 138001528627387) (lf 138001528627387)) (node (lf 5839167571) (lf 8855365009061525962828) (lf 5839167571) (lf 5839167571)) (lf 141303419347153)) (node (node (lf 105014166282395) (lf 3260783) (lf 105014166282395) (lf 105014166282395)) (node (lf 34638576148511) (lf 8265069173412979130398) (lf 34638576148511) (lf 34638576148511)) (node (lf 136354476007624) (lf 1704016) (lf 136354476007624) (lf 136354476007624)) (lf 136905775308983)) (node (node (lf 1515687) (lf 1080963973643788342) (lf 1515687) (lf 1515687)) (node (lf 15302492360) (lf 7084387489496965791790) (lf 15302492360) (lf 15302492360)) (lf 141302345490649) (lf 9445872513900345131228))))) (node (node (node (node (node (lf 90117) (lf 9445872510601273245884) (lf 90117) (lf 90117)) (node (lf 1351817) (lf 963883580894396494) (lf 1351817) (lf 1351817)) (node (lf 56630151028807) (lf 8265006131814288850990) (lf 56630151028807) (lf 56630151028807)) (lf 141302345474265)) (node (node (lf 25839664226315) (lf 141303956250817) (lf 25839664226315) (lf 25839664226315)) (node (lf 16174686383) (lf 8855337954478412857360) (lf 16174686383) (lf 16174686383)) (node (lf 113813078204559) (lf 9371909859828724056118) (lf 113813078204559) (lf 113813078204559)) (lf 893035)) (node (node (lf 17044108140551) (lf 3309875) (lf 17044108140551) (lf 17044108140551)) (node (lf 1126004373065261226) (lf 1080981565829988376) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 65426915254343) (lf 8855401037858544992332) (lf 65426915254343) (lf 65426915254343)) (lf 1153054011597586640)) (node (node (lf 122608365609119) (lf 3178869) (lf 122608365609119) (lf 122608365609119)) (node (lf 96114251527134608856891438) (lf 9371909846634584522782) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1810635) (lf 2097280) (lf 1810635) (lf 1810635)) (lf 140204310192311))) (node (node (node (lf 89070240874630) (lf 1153061709118619838) (lf 89070240874630) (lf 89070240874630)) (node (lf 102816082649227) (lf 918813493921251344) (lf 102816082649227) (lf 102816082649227)) (node (lf 1035945575462789254) (lf 963865983540953134) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 827459)) (node (node (lf 113810124972175) (lf 3285391) (lf 113810124972175) (lf 113810124972175)) (node (lf 7852236853) (lf 1143993478645710864) (lf 7852236853) (lf 7852236853)) (node (lf 62128917192783) (lf 9150548933142830039098) (lf 62128917192783) (lf 62128917192783)) (lf 110016824868412175078228012)) (node (node (lf 100615985488007) (lf 3162439) (lf 100615985488007) (lf 100615985488007)) (node (lf 35738221977629) (lf 8265006121918684200988) (lf 35738221977629) (lf 35738221977629)) (node (lf 135804116164759) (lf 9298122896727891165262) (lf 135804116164759) (lf 135804116164759)) (lf 2007157)) (node (node (lf 53328528793617) (lf 3391869) (lf 53328528793617) (lf 53328528793617)) (node (lf 140200551833759) (lf 7084369473998944649260) (lf 140200551833759) (lf 140200551833759)) (lf 8389402717) (lf 136905775554793))) (node (node (node (lf 4899151881) (lf 70926889590881) (lf 4899151881) (lf 4899151881)) (node (lf 130304812916909) (lf 6420241635954756255760) (lf 130304812916909) (lf 130304812916909)) (node (lf 14564270217) (lf 9298059832039456702516) (lf 14564270217) (lf 14564270217)) (lf 1089999768121016482)) (node (node (lf 5435957263) (lf 3260687) (lf 5435957263) (lf 5435957263)) (node (lf 105015642742935) (lf 918821190502694936) (lf 105015642742935) (lf 105015642742935)) (node (lf 101553901350691461298487312) (lf 8855401031261475225664) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 9298240007368016167084)) (node (node (lf 2080612379) (lf 3178841) (lf 2080612379) (lf 2080612379)) (node (lf 139101174472891) (lf 7084324430306089467934) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332287348809) (lf 1144046255204073556) (lf 53332287348809) (lf 53332287348809)) (lf 139104933028083)) (node (node (lf 106113677893777) (lf 1080953530431176720) (lf 106113677893777) (lf 106113677893777)) (node (lf 96718788228421268288176160) (lf 9150449846254446313516) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 6376054863) (lf 17114833147))) (node (node (node (lf 1946296325) (lf 141304359002353) (lf 1946296325) (lf 1946296325)) (node (lf 105015105904807) (lf 7896017190651223769104) (lf 105015105904807) (lf 105015105904807)) (node (lf 14832771277) (lf 9371846809433940754486) (lf 14832771277) (lf 14832771277)) (lf 16577781959)) (node (node (lf 1204243) (lf 3359007) (lf 1204243) (lf 1204243)) (node (lf 16711622839) (lf 1008906378532012056) (lf 16711622839) (lf 16711622839)) (node (lf 123709085556881) (lf 1080973869248577608) (lf 123709085556881) (lf 123709085556881)) (lf 13503584177088205996078)) (node (node (lf 14832378013) (lf 3309923) (lf 14832378013) (lf 14832378013)) (node (lf 9298023808193998979228) (lf 7896026205547059920926) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 103972048137830297584173128) (lf 9298276037806919712880) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 113038991888536552793096246)) (node (node (lf 12282355879) (lf 918829992434565166) (lf 12282355879) (lf 12282355879)) (node (lf 141300197630113) (lf 9371954890327439704108) (lf 141300197630113) (lf 141300197630113)) (lf 53332555800657) (lf 141304224768237)))) (node (node (node (node (lf 155655) (lf 8658083903) (lf 155655) (lf 155655)) (node (lf 1908913) (lf 131952334995540) (lf 1908913) (lf 1908913)) (node (lf 98531217821732469624815622) (lf 9371810776238875213870) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 141302345441489)) (node (node (lf 43433863667727) (lf 9482770506747171700928) (lf 43433863667727) (lf 43433863667727)) (node (lf 12953460881) (lf 9150503874056812068880) (lf 12953460881) (lf 12953460881)) (node (lf 936862535504150670) (lf 9371954895824997842998) (lf 936862535504150670) (lf 936862535504150670)) (lf 15906726091)) (node (node (lf 47832447000599) (lf 3195197) (lf 47832447000599) (lf 47832447000599)) (node (lf 1126004372998013082) (lf 1117015860944044056) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 65426780905495) (lf 9150666036628746534988) (lf 65426780905495) (lf 65426780905495)) (lf 1153054011328954544)) (node (node (lf 122608365592719) (lf 3162487) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115691405471) (lf 9298239963929923944478) (lf 106115691405471) (lf 106115691405471)) (lf 1827019) (lf 9150697582724241866934))) (node (node (node (lf 4764852231) (lf 1148555360443547838) (lf 4764852231) (lf 4764852231)) (node (lf 8633913990596238000266) (lf 1008885487810838544) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527527676485877768) (lf 8855446057362144362542) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 942187)) (node (node (lf 113811198697611) (lf 3350935) (lf 113811198697611) (lf 113811198697611)) (node (lf 134702859460773) (lf 9371909838938003128336) (lf 134702859460773) (lf 134702859460773)) (node (lf 62127843418185) (lf 8265042170506912530496) (lf 62127843418185) (lf 62127843418185)) (lf 132507057873069)) (node (node (lf 963857191810515078) (lf 3293511) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 68723839311901) (lf 8855355975473992138780) (lf 68723839311901) (lf 68723839311901)) (node (lf 135804116066455) (lf 9298167932724164952142) (lf 135804116066455) (lf 135804116066455)) (lf 68727597867093)) (node (node (lf 53328528777233) (lf 3383707) (lf 53328528777233) (lf 53328528777233)) (node (lf 9371810785588751548574) (lf 9150404810258172526636) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 8389369885) (lf 141303956299961))) (node (node (node (lf 1138699) (lf 70926889394241) (lf 1138699) (lf 1138699)) (node (lf 1062952877965025450) (lf 8264916043329066860560) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 13893214411) (lf 9298077846437966217268) (lf 13893214411) (lf 13893214411)) (lf 16443580645)) (node (node (lf 88520417992841) (lf 3522833) (lf 88520417992841) (lf 88520417992841)) (node (lf 1107989974287311014) (lf 864785690750451736) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 123709085573325) (lf 8855446067257749012544) (lf 123709085573325) (lf 123709085573325)) (lf 9298240007367613317292)) (node (node (lf 10537361547) (lf 3293529) (lf 10537361547) (lf 10537361547)) (node (lf 139100906021021) (lf 7527055295275178770462) (lf 139100906021021) (lf 139100906021021)) (node (lf 48934106505241) (lf 9371954913417183887446) (lf 48934106505241) (lf 48934106505241)) (lf 1135043461982863588)) (node (node (lf 864779649745649808) (lf 123151745310744) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691421857) (lf 9298077842039919706156) (lf 106115691421857) (lf 106115691421857)) (lf 15101321423) (lf 17114816747))) (node (node (node (lf 5167620113) (lf 141304358969569) (lf 5167620113) (lf 5167620113)) (node (lf 855780697969082534) (lf 7896026197850478526480) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 1062970472298815690) (lf 7896134305132256542774) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 7584161865)) (node (node (lf 1728659) (lf 3326241) (lf 1728659) (lf 1728659)) (node (lf 1531963) (lf 963875879145439256) (lf 1531963) (lf 1531963)) (node (lf 132505178546321) (lf 9298167929425630068808) (lf 132505178546321) (lf 132505178546321)) (lf 13503584173789402480686)) (node (node (lf 18144022421519) (lf 3244397) (lf 18144022421519) (lf 18144022421519)) (node (lf 69823350956091) (lf 7600923336363444011038) (lf 69823350956091) (lf 69823350956091)) (node (lf 136904298930391) (lf 1163278) (lf 136904298930391) (lf 136904298930391)) (lf 136905775538391)) (node (node (lf 15503646887) (lf 1008905283517022260) (lf 15503646887) (lf 15503646887)) (node (lf 9445602264933595480224) (lf 9298276000423524368428) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 70925010214945) (lf 141304224719085)))) (node (node (node (node (lf 548883) (lf 141304358985975) (lf 548883) (lf 548883)) (node (lf 8560118009300832780424) (lf 1080987066810892384) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 113812943986823) (lf 9371864819434403758126) (lf 113812943986823) (lf 113812943986823)) (lf 9445746397716005191888)) (node (node (lf 81605370723245044590043146) (lf 9482761497348356702400) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 3959873589) (lf 8265069165716397735952) (lf 3959873589) (lf 3959873589)) (node (lf 1712209) (lf 9372080996614564446262) (lf 1712209) (lf 1712209)) (lf 1941613)) (node (node (lf 84023517438318590189256710) (lf 3277119) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738222026781) (lf 1144046255204073496) (lf 35738222026781) (lf 35738222026781)) (node (lf 119311441748119) (lf 9372081008709192351820) (lf 119311441748119) (lf 119311441748119)) (lf 958579)) (node (node (lf 8191210140077751713934) (lf 3277175) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200686117023) (lf 7527055302971760164908) (lf 140200686117023) (lf 140200686117023)) (lf 2056403) (lf 70926621139061))) (node (node (node (lf 13355786375) (lf 70927023841345) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723179) (lf 7600761199080276983824) (lf 59927477723179) (lf 59927477723179)) (node (lf 15638012103) (lf 9372026949020989390894) (lf 15638012103) (lf 15638012103)) (lf 1990885)) (node (node (lf 6420178585566483398790) (lf 3195149) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1499191) (lf 9371954874934276915216) (lf 1499191) (lf 1499191)) (node (lf 62127843418129) (lf 7896134310629814681664) (lf 62127843418129) (lf 62127843418129)) (lf 132507057823949)) (node (node (lf 7896026205551422750854) (lf 3178833) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 95507501207548606221221916) (lf 8265105201110486532124) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9076770979996205891734) (lf 9298276019115222040654) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 68727329300565)) (node (node (lf 53330676293657) (lf 3211649) (lf 53330676293657) (lf 53330676293657)) (node (lf 1581121) (lf 9150422824656682041388) (lf 1581121) (lf 1581121)) (lf 16980353229) (lf 9445854497302812360920))) (node (node (node (lf 10403045515) (lf 70926084087873) (lf 10403045515) (lf 10403045515)) (node (lf 3288719403) (lf 7084333429808762830864) (lf 3288719403) (lf 3288719403)) (node (lf 13893197963) (lf 9298122882434240004148) (lf 13893197963) (lf 13893197963)) (lf 2007269)) (node (node (lf 114910844559503) (lf 3277079) (lf 114910844559503) (lf 114910844559503)) (node (lf 3825655861) (lf 819750793317302296) (lf 3825655861) (lf 3825655861)) (node (lf 132505178595529) (lf 9372026958916594040896) (lf 132505178595529) (lf 132505178595529)) (lf 8523751471)) (node (node (lf 12550627467) (lf 3440993) (lf 12550627467) (lf 12550627467)) (node (lf 103915996946589) (lf 8264925058224903012382) (lf 103915996946589) (lf 103915996946589)) (node (lf 53332287332377) (lf 9298276023513268551766) (lf 53332287332377) (lf 53332287332377)) (lf 1135041812513980596)) (node (node (lf 1008911880453079184) (lf 837764099630121004) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691323553) (lf 9150512896649229615148) (lf 106115691323553) (lf 106115691323553)) (lf 17114587351) (lf 70926889558125))) (node (node (node (lf 5167751197) (lf 141304358772929) (lf 5167751197) (lf 5167751197)) (node (lf 855780147877691534) (lf 7600896307069098344464) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6376005711) (lf 963870381587464246) (lf 6376005711) (lf 6376005711)) (lf 15638257865)) (node (node (lf 12080873618) (lf 3244331) (lf 12080873618) (lf 12080873618)) (node (lf 4228341803) (lf 1080976068271767576) (lf 4228341803) (lf 4228341803)) (node (lf 8855446076609906966672) (lf 9298276015816687157320) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 8657969233)) (node (node (lf 86441664234464075638292494) (lf 3162479) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 35738356146207) (lf 8265042151815214858270) (lf 35738356146207) (lf 35738356146207)) (node (lf 136354476007638) (lf 1540156) (lf 136354476007638) (lf 136354476007638)) (lf 140204444672183)) (node (node (lf 89464347826477860477239304) (lf 1008906383028650038) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 15369609417) (lf 7600878309163263246382) (lf 15369609417) (lf 15369609417)) (lf 106390194929471083827036192) (lf 141304224522429)))) (node (node (node (node (lf 1335431) (lf 141304358756543) (lf 1335431) (lf 1335431)) (node (lf 10994736881380184383498) (lf 1144037461594194016) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 118211393151111) (lf 8855364992568851546158) (lf 118211393151111) (lf 118211393151111)) (lf 9445746396616225063072)) (node (node (lf 87420906365063) (lf 3219847) (lf 87420906365063) (lf 87420906365063)) (node (lf 1378164161762459666) (lf 9371873810140984098832) (lf 1378164161762459666) (lf 1378164161762459666)) (node (lf 44535523155985) (lf 9371810782835944980538) (lf 44535523155985) (lf 44535523155985)) (lf 110016824881924623630630988)) (node (node (lf 84023517546408279781031942) (lf 3408193) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 68723570860085) (lf 6862972507520915324956) (lf 68723570860085) (lf 68723570860085)) (node (lf 119311441649815) (lf 1135020364117213262) (lf 119311441649815) (lf 119311441649815)) (lf 16443662547)) (node (node (lf 18144022437905) (lf 3424633) (lf 18144022437905) (lf 18144022437905)) (node (lf 140200551866543) (lf 9150368781461153497132) (lf 140200551866543) (lf 140200551866543)) (lf 2056347) (lf 70926621024345))) (node (node (node (lf 13355901063) (lf 70927023743073) (lf 13355901063) (lf 13355901063)) (node (lf 130304007577771) (lf 6420178585559972954128) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668906183) (lf 819754093865517108) (lf 128107668906183) (lf 128107668906183)) (lf 1892515)) (node (node (lf 7600842271574581174406) (lf 3326221) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 7986405399) (lf 9298275985030361579536) (lf 7986405399) (lf 7986405399)) (node (lf 62128917192721) (lf 9298086860234290741312) (lf 62128917192721) (lf 62128917192721)) (lf 132507057627309)) (node (node (lf 10330573028833030774806) (lf 3293521) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 95509714816837451367415836) (lf 8855446047466539712540) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 53332287348821) (lf 1144031961552699476) (lf 53332287348821) (lf 53332287348821)) (lf 112434676557187077582389332)) (node (node (lf 88521357631633) (lf 819744752043212816) (lf 88521357631633) (lf 88521357631633)) (node (lf 70922862567457) (lf 864785692092792876) (lf 70922862567457) (lf 70922862567457)) (lf 6510338135) (lf 9445854497302006923448))) (node (node (node (lf 13624500363) (lf 116061638510497148122693696) (lf 13624500363) (lf 13624500363)) (node (lf 4228243471) (lf 8855220860888101011472) (lf 4228243471) (lf 4228243471)) (node (lf 7315529805) (lf 7896044233139708969014) (lf 7315529805) (lf 7315529805)) (lf 843847)) (node (node (lf 936845489248256136) (lf 3408153) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 4362543129) (lf 1080962874132037656) (lf 4362543129) (lf 4362543129)) (node (lf 123709085556937) (lf 8265060189303468556360) (lf 123709085556937) (lf 123709085556937)) (lf 8523669551)) (node (node (lf 10478164998020239958042) (lf 3162467) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 9298023808194401697964) (lf 9371729702649489375262) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 66526963769417) (lf 9298240000213807661152) (lf 66526963769417) (lf 66526963769417)) (lf 66528440148023)) (node (node (lf 1400995) (lf 1008900885470511148) (lf 1400995) (lf 1400995)) (node (lf 141300197728441) (lf 9150548925446248644652) (lf 141300197728441) (lf 141300197728441)) (lf 17114587295) (lf 114852675792889672658419804))) (node (node (node (lf 9887797121271134814218) (lf 141304224686305) (lf 9887797121271134814218) (lf 9887797121271134814218)) (node (lf 7583703057) (lf 8855301925681393827856) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300615) (lf 8265105215404137693238) (lf 114912858300615) (lf 114912858300615)) (lf 16175145161)) (node (node (lf 1474716) (lf 3162419) (lf 1474716) (lf 1474716)) (node (lf 103916399583387) (lf 1117005965339246616) (lf 103916399583387) (lf 103916399583387)) (node (lf 14430134419) (lf 9150512914241415659596) (lf 14430134419) (lf 14430134419)) (lf 141303419347121)) (node (node (lf 88521357582479) (lf 3285391) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216705583) (lf 8855364983772758523934) (lf 69823216705583) (lf 69823216705583)) (node (lf 778333) (lf 1769560) (lf 778333) (lf 778333)) (lf 140204310421719)) (node (node (lf 1368201) (lf 1008908582051905594) (lf 1368201) (lf 1368201)) (node (lf 1867976) (lf 8264979110216524578862) (lf 1867976) (lf 1867976)) (lf 141302345490641) (lf 9445872513900345131196))))) (node (node (node (node (node (lf 155653) (lf 2089087) (lf 155653) (lf 155653)) (node (lf 1908901) (lf 1080977171206242382) (lf 1908901) (lf 1908901)) (node (lf 98531217821735768226848834) (lf 8855301942174068244526) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 123709890961569)) (node (node (lf 25840603766799) (lf 141303956119745) (lf 25840603766799) (lf 25840603766799)) (node (lf 12953460909) (lf 7600977371862391160848) (lf 12953460909) (lf 12953460909)) (node (lf 122609439662223) (lf 8855446061760190873654) (lf 122609439662223) (lf 122609439662223)) (lf 7315742763)) (node (node (lf 30238650343447) (lf 3326259) (lf 30238650343447) (lf 30238650343447)) (node (lf 1126004373065261210) (lf 1135024762163740696) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 48934106488855) (lf 9371909871923351961676) (lf 48934106488855) (lf 48934106488855)) (lf 1153054011597586608)) (node (node (lf 87421577519247) (lf 3228021) (lf 87421577519247) (lf 87421577519247)) (node (lf 96114251527134608588390430) (lf 8855446048566051340318) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 2056413) (lf 9372063017957968363734))) (node (node (node (lf 73733) (lf 9445881521099733975230) (lf 73733) (lf 73733)) (node (lf 6862972516324592599178) (lf 927820693310210064) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1035945575865442438) (lf 8265105211006091182126) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 876647)) (node (node (lf 113811198713999) (lf 3293443) (lf 113811198713999) (lf 113811198713999)) (node (lf 11363716799950966136868) (lf 8265105194513416765456) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 53331750412305) (lf 8855446063959214129210) (lf 53331750412305) (lf 53331750412305)) (lf 110016824881924623227781164)) (node (node (lf 118208171532423) (lf 3211591) (lf 118208171532423) (lf 118208171532423)) (node (lf 68723839311925) (lf 8855301932278463594524) (lf 68723839311925) (lf 68723839311925)) (node (lf 135804653068487) (lf 9371909873022863589454) (lf 135804653068487) (lf 135804653068487)) (lf 66528306159701)) (node (node (lf 18143888220177) (lf 3416479) (lf 18143888220177) (lf 18143888220177)) (node (lf 140200551768223) (lf 7896026213243641315372) (lf 140200551768223) (lf 140200551768223)) (lf 6510321693) (lf 136905775554777))) (node (node (node (lf 9731907719) (lf 70926889590849) (lf 9731907719) (lf 9731907719)) (node (lf 130304812884133) (lf 7084324422609508073488) (lf 130304812884133) (lf 130304812884133)) (node (lf 119311039013001) (lf 918833285667848244) (lf 119311039013001) (lf 119311039013001)) (lf 1876069)) (node (node (lf 44532435656719) (lf 3293455) (lf 44532435656719) (lf 44532435656719)) (node (lf 135802505322663) (lf 1008893184392282136) (lf 135802505322663) (lf 135802505322663)) (node (lf 101553901350691461298454544) (lf 9150548936441364922432) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 8855504637150434525356)) (node (node (lf 3959660571) (lf 3211609) (lf 3959660571) (lf 3959660571)) (node (lf 103916399665309) (lf 9150359766565317345310) (lf 103916399665309) (lf 103916399665309)) (node (lf 66526963769431) (lf 8855446079352376918102) (lf 66526963769431) (lf 66526963769431)) (lf 136905641320629)) (node (node (lf 123705863938193) (lf 94568939094040) (lf 123705863938193) (lf 123705863938193)) (node (lf 96718788228421268019740704) (lf 9298023798844391161900) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 8523604055) (lf 16980599019))) (node (node (node (lf 3020038149) (lf 141304359002337) (lf 3020038149) (lf 3020038149)) (node (lf 96218744414351) (lf 9150395787665754980368) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906513101) (lf 7896125297933001785398) (lf 15906513101) (lf 15906513101)) (lf 15503777959)) (node (node (lf 188435) (lf 3522847) (lf 188435) (lf 188435)) (node (lf 12953526453) (lf 1080963973643681816) (lf 12953526453) (lf 12953526453)) (node (lf 132505178579089) (lf 1117002666804412488) (lf 132505178579089) (lf 132505178579089)) (lf 13503521123394619293742)) (node (node (lf 14832607389) (lf 3342691) (lf 14832607389) (lf 14832607389)) (node (lf 1564735) (lf 8264961087021922041886) (lf 1564735) (lf 1564735)) (node (lf 103971162662587912732344344) (lf 9372063014101892137072) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 113039213253971785714155574)) (node (node (lf 11745419399) (lf 1008901984982138926) (lf 11745419399) (lf 11745419399)) (node (lf 7121298999747529801888) (lf 9150666019036560490540) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 70925010280529) (lf 141304224768189)))) (node (node (node (node (lf 548871) (lf 8523833463) (lf 548871) (lf 548871)) (node (lf 1515657) (lf 1008923975214694486) (lf 1515657) (lf 1515657)) (node (lf 98531217821735768159698950) (lf 8855337970971087274030) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 123709622460577)) (node (node (lf 81604190059559036492267526) (lf 9482770506747171569856) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16174817457) (lf 9371864802941729341456) (lf 16174817457) (lf 16174817457)) (node (lf 999913480378728590) (lf 9150666024534118629430) (lf 999913480378728590) (lf 999913480378728590)) (lf 15906726059)) (node (node (lf 30238650327047) (lf 3244349) (lf 30238650327047) (lf 30238650327047)) (node (lf 1548349) (lf 1135030259721961496) (lf 1548349) (lf 1548349)) (node (lf 103367511432038939215151174) (lf 9298239989218691383372) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 9445818463007429755056)) (node (node (lf 8191075032088930599054) (lf 3211639) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200686117051) (lf 9372026940224896368670) (lf 140200686117051) (lf 140200686117051)) (lf 2056415) (lf 9372063017957162926262))) (node (node (node (lf 4764917767) (lf 2105473) (lf 4764917767) (lf 4764917767)) (node (lf 8633913991695749628042) (lf 1080943082922508304) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12101532535098593320968) (lf 9371954891426951331886) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 13060808272824844976194)) (node (node (lf 96217938911367) (lf 3416479) (lf 96217938911367) (lf 96217938911367)) (node (lf 16443220149) (lf 8855446040869469945872) (lf 16443220149) (lf 16443220149)) (node (lf 44535388905489) (lf 8855355995265201438784) (lf 44535388905489) (lf 44535388905489)) (lf 139104127639757)) (node (node (lf 963870386419851410) (lf 3342663) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 68723570810925) (lf 9371864809538799108124) (lf 68723570810925) (lf 68723570810925)) (node (lf 9076798002144061571270) (lf 9150666037728258162766) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 68727597867061)) (node (node (lf 53330676293661) (lf 3408255) (lf 53330676293661) (lf 53330676293661)) (node (lf 9371810785588751483038) (lf 7084387488397454164012) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 15101305037) (lf 136905775325369))) (node (node (node (lf 122891) (lf 70926621089889) (lf 122891) (lf 122891)) (node (lf 1062952877763674276) (lf 9150359758868735950864) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772262603) (lf 7896134304032744914996) (lf 15772262603) (lf 15772262603)) (lf 1908965)) (node (node (lf 114908697059465) (lf 3162391) (lf 114908697059465) (lf 114908697059465)) (node (lf 1107989974287310998) (lf 963864884028997656) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 132505178595533) (lf 9371954901322555981888) (lf 132505178595533) (lf 132505178595533)) (lf 8523751531)) (node (node (lf 12550643867) (lf 3342681) (lf 12550643867) (lf 12550643867)) (node (lf 106115557138605) (lf 7600842271570151194654) (lf 106115557138605) (lf 106115557138605)) (node (lf 66526426882073) (lf 9150666042126304673878) (lf 66526426882073) (lf 66526426882073)) (lf 9298276040563618513076)) (node (node (lf 1008894837821505680) (lf 1008895937198424092) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 141300197744829) (lf 9371864818334892130348) (lf 141300197744829) (lf 141300197744829)) (lf 17114603743) (lf 17114816699))) (node (node (node (lf 5167751185) (lf 141304358969537) (lf 5167751185) (lf 5167751185)) (node (lf 792729753094504590) (lf 8264961079325340647440) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1695823) (lf 8265069186607118663734) (lf 1695823) (lf 1695823)) (lf 8121032777)) (node (node (lf 10403111059) (lf 3408169) (lf 10403111059) (lf 10403111059)) (node (lf 4228358203) (lf 1008911876090232856) (lf 4228358203) (lf 4228358203)) (node (lf 132506252353681) (lf 9371954905720602493000) (lf 132506252353681) (lf 132506252353681)) (lf 1974385)) (node (node (lf 34636831121431) (lf 3260781) (lf 34636831121431) (lf 34636831121431)) (node (lf 35738356211759) (lf 8265006123018195828766) (lf 35738356211759) (lf 35738356211759)) (node (lf 136903762043081) (lf 1228822) (lf 136903762043081) (lf 136903762043081)) (lf 136905775538359)) (node (node (lf 8486322024707295297670) (lf 837769597188259894) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9445602264933327044768) (lf 9372062976718496792620) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 106390194929471084095537232) (lf 141304224719069)))) (node (node (node (node (lf 9518817189505810874372) (lf 141304358985919) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 1400875) (lf 1117015863829921888) (lf 1400875) (lf 1400875)) (node (lf 127008023060679) (lf 927837186387722286) (lf 127008023060679) (lf 127008023060679)) (lf 8302034753247350751392)) (node (node (lf 81605370723245044590043142) (lf 3162371) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 7717969973) (lf 8855364976076177129488) (lf 7717969973) (lf 7717969973)) (node (lf 44535523156041) (lf 8265006138411358617658) (lf 44535523156041) (lf 44535523156041)) (lf 68727060930637)) (node (node (lf 84023517546408279848181778) (lf 3326271) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 68723839311931) (lf 7084324429206577840156) (lf 68723839311931) (lf 68723839311931)) (node (lf 135804653084887) (lf 963883575726997582) (lf 135804653084887) (lf 135804653084887)) (lf 974963)) (node (node (lf 1318945) (lf 3309943) (lf 1318945) (lf 1318945)) (node (lf 105015911309487) (lf 7600842279266732589100) (lf 105015911309487) (lf 105015911309487)) (lf 1728667) (lf 66528440393817))) (node (node (node (lf 10134610055) (lf 70927023808625) (lf 10134610055) (lf 10134610055)) (node (lf 7315234859) (lf 8264843985735028801552) (lf 7315234859) (lf 7315234859)) (node (lf 13490512009) (lf 9372062977818008420398) (lf 13490512009) (lf 13490512009)) (lf 1876131)) (node (node (lf 7600770206283894702214) (lf 3244301) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4228309015) (lf 9150666003643397701648) (lf 4228309015) (lf 4228309015)) (node (lf 62128917192777) (lf 8265069192104676802624) (lf 62128917192777) (lf 62128917192777)) (lf 132507057823917)) (node (node (lf 48930482233367) (lf 3211601) (lf 48930482233367) (lf 48930482233367)) (node (lf 95509714830349899919687724) (lf 8855401011470265925660) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 9076798002144061472918) (lf 9372062995410194464846) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 68727329300533)) (node (node (lf 87046200935750735069642768) (lf 3244417) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35738356260897) (lf 7379562415175108132908) (lf 35738356260897) (lf 35738356260897)) (lf 14832738461) (lf 9445854497302812360888))) (node (node (node (lf 11476787339) (lf 116061638510497148659695712) (lf 11476787339) (lf 11476787339)) (node (lf 34637770743823) (lf 7600842263873569800208) (lf 34637770743823) (lf 34637770743823)) (node (lf 1053955576194228362) (lf 8855446060660679245876) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1876133)) (node (node (lf 114910844690577) (lf 3293463) (lf 114910844690577) (lf 114910844690577)) (node (lf 3825655833) (lf 819754091852234776) (lf 3825655833) (lf 3825655833)) (node (lf 114912858284177) (lf 9372062987713613070400) (lf 114912858284177) (lf 114912858284177)) (lf 7583948847)) (node (node (lf 6862900449933387776138) (lf 3473761) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139100905971885) (lf 8855220868584682405918) (lf 139100905971885) (lf 139100905971885)) (node (lf 66526426865737) (lf 9372062999808240975958) (lf 66526426865737) (lf 66526426865737)) (lf 1135043461982748852)) (node (node (lf 1008911880453062800) (lf 864785697394393132) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 141300197744817) (lf 963864884029325356) (lf 141300197744817) (lf 141300197744817)) (lf 14967038111) (lf 70926889558077))) (node (node (node (lf 9887652997286160580612) (lf 141304224751857) (lf 9887652997286160580612) (lf 9887652997286160580612)) (node (lf 1450033) (lf 7600923328666862616592) (lf 1450033) (lf 1450033)) (node (lf 5436465167) (lf 1008906378532257846) (lf 5436465167) (lf 5436465167)) (lf 16175145189)) (node (node (lf 1278098) (lf 3260715) (lf 1278098) (lf 1278098)) (node (lf 105016045559979) (lf 963883575726948376) (lf 105016045559979) (lf 105016045559979)) (node (lf 8855446076609906933904) (lf 9372062992111659581512) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 7583965233)) (node (node (lf 86441664369572614550798358) (lf 3211631) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 69823350956079) (lf 8855355976573503766558) (lf 69823350956079) (lf 69823350956079)) (node (lf 136354006221000) (lf 1556542) (lf 136354006221000) (lf 136354006221000)) (lf 136905775440087)) (node (node (lf 1368229) (lf 1008906378532118582) (lf 1368229) (lf 1368229)) (node (lf 15302492360) (lf 7896026214343152943150) (lf 15302492360) (lf 15302492360)) (lf 106390194929469984315408416) (lf 139104664527069)))) (node (node (node (node (lf 1204363) (lf 140204578889919) (lf 1204363) (lf 1204363)) (node (lf 10994736881380318601226) (lf 1117024659922944112) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1035945575865450695) (lf 9150512897748741242926) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 843877)) (node (node (lf 96216999387271) (lf 3227907) (lf 96216999387271) (lf 96216999387271)) (node (lf 1378164162030895122) (lf 963849490866536464) (lf 1378164162030895122) (lf 1378164162030895122)) (node (lf 53331750412361) (lf 8265042167208377647162) (lf 53331750412361) (lf 53331750412361)) (lf 110016824881924623630630956)) (node (node (lf 100615985488019) (lf 3506497) (lf 100615985488019) (lf 100615985488019)) (node (lf 68723570860077) (lf 9371729701549977747484) (lf 68723570860077) (lf 68723570860077)) (node (lf 135804250415255) (lf 8265105228598277226574) (lf 135804250415255) (lf 135804250415255)) (lf 16846348531)) (node (node (lf 35736342749209) (lf 3449251) (lf 35736342749209) (lf 35736342749209)) (node (lf 140200551866527) (lf 9371729710346070769708) (lf 140200551866527) (lf 140200551866527)) (lf 9224371956932425629850) (lf 113643749955258445145505848))) (node (node (node (lf 13356032135) (lf 70927023743041) (lf 13356032135) (lf 13356032135)) (node (lf 103915460059301) (lf 7084261372214724771856) (lf 103915460059301) (lf 103915460059301)) (node (lf 119310502125705) (lf 7896026217641687826484) (lf 119310502125705) (lf 119310502125705)) (lf 1990891)) (node (node (lf 7600842271574514024582) (lf 3162383) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 65425170161687) (lf 9372062961325334003728) (lf 65425170161687) (lf 65425170161687)) (node (lf 101553901350691461298487368) (lf 9371873836529263165504) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 139104127590605)) (node (node (lf 10330573028832560988168) (lf 3342673) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 95509714830349899516968988) (lf 9150593952646429409308) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 48934106603593) (lf 1080987063388209236) (lf 48934106603593) (lf 48934106603593)) (lf 112434676557187077582389300)) (node (node (lf 123705863954589) (lf 927831143100301328) (lf 123705863954589) (lf 123705863954589)) (node (lf 96716463925156082222497824) (lf 7896071249239915102252) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 6510338127) (lf 9445854496202495295672))) (node (node (node (lf 909820593553129611) (lf 116061638510494949099438144) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 105015240155307) (lf 9150368766067990708240) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027432139) (lf 7896071254737473241142) (lf 14027432139) (lf 14027432139)) (lf 7986798663)) (node (node (lf 936845490254913678) (lf 3424537) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 8120639513) (lf 927841584031383576) (lf 8120639513) (lf 8120639513)) (node (lf 132505178579145) (lf 8855355999663247949896) (lf 132505178579145) (lf 132505178579145)) (lf 6912860207)) (node (node (lf 10805813403) (lf 3195235) (lf 10805813403) (lf 10805813403)) (node (lf 9298023808194401697948) (lf 7527082316872943042590) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332287234073) (lf 9372026976508780085344) (lf 53332287234073) (lf 53332287234073)) (lf 113039213253971786519593046)) (node (node (lf 3557072901) (lf 1008900880973979692) (lf 3557072901) (lf 3557072901)) (node (lf 106115557105825) (lf 8855446056262632734764) (lf 106115557105825) (lf 106115557105825)) (lf 9371954918370892693662) (lf 114852675792889672658288700))) (node (node (node (lf 9887797121271134765060) (lf 141304224686273) (lf 9887797121271134765060) (lf 9887797121271134765060)) (node (lf 11879702701) (lf 9298023783451228373008) (lf 11879702701) (lf 11879702701)) (node (lf 122609573945543) (lf 8855401025763917086774) (lf 122609573945543) (lf 122609573945543)) (lf 16712016073)) (node (node (lf 1237015) (lf 3195187) (lf 1237015) (lf 1237015)) (node (lf 138001394393259) (lf 117653516222488) (lf 138001394393259) (lf 138001394393259)) (node (lf 133055269986450) (lf 963882476215369804) (lf 133055269986450) (lf 133055269986450)) (lf 132507057660081)) (node (node (lf 105014166282391) (lf 3309935) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823216705567) (lf 963857187447930910) (lf 69823216705567) (lf 69823216705567)) (node (lf 104576584825608356753915930) (lf 1933420) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140204310421687)) (node (node (lf 1908903) (lf 1008911880586788928) (lf 1908903) (lf 1908903)) (node (lf 1867980) (lf 8855274920576303972398) (lf 1867980) (lf 1867980)) (lf 123710025113761) (lf 9445872513900345000124))))) (node (node (node (node (node (lf 548869) (lf 8658083959) (lf 548869) (lf 548869)) (node (lf 1515697) (lf 117653516222531) (lf 1515697) (lf 1515697)) (node (lf 98530627489893313900199942) (lf 9150449847353957941294) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 123709890896033)) (node (node (lf 43432789811215) (lf 141303419248833) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879686289) (lf 7896125277042280857616) (lf 11879686289) (lf 11879686289)) (node (lf 999913480378728646) (lf 9150593966940080570422) (lf 999913480378728646) (lf 999913480378728646)) (lf 876587)) (node (node (lf 47830836387863) (lf 3391797) (lf 47830836387863) (lf 47830836387863)) (node (lf 9224227824150619963546) (lf 1144031961552699416) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 65426915254295) (lf 8855446073854818779212) (lf 65426915254295) (lf 65426915254295)) (lf 1085497268139327664)) (node (node (lf 105014032031887) (lf 3277173) (lf 105014032031887) (lf 105014032031887)) (node (lf 96114251522628260181950494) (lf 9150593953745941037086) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1810587) (lf 9372063017957968363702))) (node (node (node (lf 1105927) (lf 1153061709118423230) (lf 1105927) (lf 1105927)) (node (lf 8633913991695816810658) (lf 79170474541072) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1646665) (lf 8855401021365870575662) (lf 1646665) (lf 1646665)) (lf 942183)) (node (node (lf 96217938911371) (lf 3318163) (lf 96217938911371) (lf 96217938911371)) (node (lf 12685090997) (lf 8855401004873196158992) (lf 12685090997) (lf 12685090997)) (node (lf 62127843434513) (lf 9372026955618059157562) (lf 62127843434513) (lf 62127843434513)) (lf 139104396091627)) (node (node (lf 118209782145159) (lf 3227975) (lf 118209782145159) (lf 118209782145159)) (node (lf 35738221912093) (lf 9298023790048298139676) (lf 35738221912093) (lf 35738221912093)) (node (lf 122609976533143) (lf 8855446074954330406990) (lf 122609976533143) (lf 122609976533143)) (lf 68727329415253)) (node (node (lf 35736342732825) (lf 3441021) (lf 35736342732825) (lf 35736342732825)) (node (lf 7084410014100092207262) (lf 8264961094718503436332) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 8389369941) (lf 141303956300009))) (node (node (node (lf 13490004103) (lf 70926889525345) (lf 13490004103) (lf 13490004103)) (node (lf 846773498580123812) (lf 7527046280379342618640) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8560262142083443769480) (lf 7896125296833490157620) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7852630117)) (node (node (lf 5436088337) (lf 3326223) (lf 5436088337) (lf 5436088337)) (node (lf 135802505322647) (lf 1116979577059786776) (lf 135802505322647) (lf 135802505322647)) (node (lf 101553901350691461164236816) (lf 9298122889031309770816) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 9298240007368015970476)) (node (node (lf 3959676955) (lf 3227993) (lf 3959676955) (lf 3959676955)) (node (lf 139100906021045) (lf 7084333437505344225310) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332287348761) (lf 9150593984532266614870) (lf 53332287348761) (lf 53332287348761)) (lf 139104933028069)) (node (node (lf 123708011454621) (lf 100066497314840) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691421881) (lf 9371810775139363586092) (lf 106115691421881) (lf 106115691421881)) (lf 6375989279) (lf 16980598971))) (node (node (node (lf 5167521797) (lf 141304359002305) (lf 5167521797) (lf 5167521797)) (node (lf 105015105904783) (lf 9371756716550672252944) (lf 105015105904783) (lf 105015105904783)) (node (lf 130306960662733) (lf 8855355989767643299894) (lf 130306960662733) (lf 130306960662733)) (lf 1108013067185733798)) (node (node (lf 1237139) (lf 3178785) (lf 1237139) (lf 1237139)) (node (lf 16711622837) (lf 1116992771199516696) (lf 16711622837) (lf 16711622837)) (node (lf 132506252353737) (lf 8855446071655795523656) (lf 132506252353737) (lf 132506252353737)) (lf 13503584177088205799470)) (node (node (lf 990895282853224602) (lf 3178861) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 35738356244527) (lf 9150404802561591132190) (lf 35738356244527) (lf 35738356244527)) (node (lf 103972048137830297584074776) (lf 9372081028500401651824) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 113039213249465437307715638)) (node (node (lf 15503581351) (lf 1144009973803499566) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545776) (lf 9298239971626505338924) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 53332287299617) (lf 139105067245805)))) (node (node (node (node (lf 155659) (lf 8523800639) (lf 155659) (lf 155659)) (node (lf 1908921) (lf 1008923970718318659) (lf 1908921) (lf 1908921)) (node (lf 118211393167559) (lf 9371846805035894243374) (lf 118211393167559) (lf 118211393167559)) (lf 141302345441441)) (node (node (lf 81605370651179753903570950) (lf 9482770506746634698944) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 16174686353) (lf 927820693713305616) (lf 16174686353) (lf 16174686353)) (node (lf 999913480378695822) (lf 9372026953419035902006) (lf 999913480378695822) (lf 999913480378695822)) (lf 16846250155)) (node (node (lf 47832447049751) (lf 3211583) (lf 47832447049751) (lf 47832447049751)) (node (lf 35738222026805) (lf 1144037459110920216) (lf 35738222026805) (lf 35738222026805)) (node (lf 103367511432038939215151126) (lf 9372026965513663807564) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1990771)) (node (node (lf 8191210140627843104918) (lf 3228023) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691372719) (lf 6862972516317008347180) (lf 106115691372719) (lf 106115691372719)) (lf 1826971) (lf 9372058511608756486326))) (node (node (node (lf 9597689991) (lf 70927023841393) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 1116971880478343184) (lf 1417261) (lf 1417261)) (node (lf 14027399367) (lf 9150666020136072118318) (lf 14027399367) (lf 14027399367)) (lf 1892581)) (node (node (lf 113810124955783) (lf 3514795) (lf 113810124955783) (lf 113810124955783)) (node (lf 16443154597) (lf 9150593946049359642640) (lf 16443154597) (lf 16443154597)) (node (lf 62128917192781) (lf 9371864829330008408128) (lf 62128917192781) (lf 62128917192781)) (lf 130307900154029)) (node (node (lf 963870385950048390) (lf 3424585) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723570810909) (lf 8855364982673246896156) (lf 68723570810909) (lf 68723570810909)) (node (lf 8191327264458147414166) (lf 9298239990318203011150) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 66528306045013)) (node (node (lf 35736342700049) (lf 3506559) (lf 35736342700049) (lf 35736342700049)) (node (lf 9371810785588483047582) (lf 8264979109117012951084) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 16980386013) (lf 141303956283609))) (node (node (node (lf 352267) (lf 70926621089857) (lf 352267) (lf 352267)) (node (lf 1062952877965025444) (lf 9371720687753653223440) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 13758980235) (lf 8265069185507607035956) (lf 13758980235) (lf 13758980235)) (lf 16443613413)) (node (node (lf 97317584773263) (lf 3211543) (lf 97317584773263) (lf 97317584773263)) (node (lf 1107986675685179542) (lf 1008900880973791256) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 114912858316945) (lf 9150666030031676768320) (lf 114912858316945) (lf 114912858316945)) (lf 8523751527)) (node (node (lf 10671579275) (lf 3490139) (lf 10671579275) (lf 10671579275)) (node (lf 139101174472885) (lf 783713202218582046) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332287332425) (lf 9298239994716249522262) (lf 53332287332425) (lf 53332287332425)) (lf 1135043461982863540)) (node (node (lf 1008911880453079196) (lf 1008895937332641822) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691389089) (lf 8265069181109560524844) (lf 106115691389089) (lf 106115691389089)) (lf 15101321375) (lf 9372081034555501134010))) (node (node (node (lf 3020136453) (lf 141304358904033) (lf 3020136453) (lf 3020136453)) (node (lf 855780697969082510) (lf 9371765723749927010320) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 5436465223) (lf 8855364996966898057270) (lf 5436465223) (lf 5436465223)) (lf 16175145191)) (node (node (lf 14161207443) (lf 3162411) (lf 14161207443) (lf 14161207443)) (node (lf 34638710399019) (lf 1080973869248479256) (lf 34638710399019) (lf 34638710399019)) (node (lf 8855446076609906966728) (lf 9298239987019668127816) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8657969261)) (node (node (lf 34636831121423) (lf 3309933) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738356211743) (lf 9371810767442782191646) (lf 35738356211743) (lf 35738356211743)) (node (lf 136904298930377) (lf 1310752) (lf 136904298930377) (lf 136904298930377)) (lf 140204444672231)) (node (node (lf 466993) (lf 100066497560630) (lf 466993) (lf 466993)) (node (lf 581699) (lf 9372080991117006307372) (lf 581699) (lf 581699)) (lf 106389051217826615441096736) (lf 141304224719037)))) (node (node (node (node (lf 1138823) (lf 141304358953183) (lf 1138823) (lf 1138823)) (node (lf 10994736881380318609451) (lf 1117015860944044099) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 118210990497927) (lf 7896134300734210031662) (lf 118210990497927) (lf 118210990497927)) (lf 9445746397716005126304)) (node (node (lf 81605370723245044522893318) (lf 3187075) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1378133375436881938) (lf 9150512881256066826256) (lf 1378133375436881938) (lf 1378133375436881938)) (node (lf 53331750412365) (lf 8855301948771138011194) (lf 53331750412365) (lf 53331750412365)) (lf 68726792429613)) (node (node (lf 84023517546404981246148614) (lf 3350935) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33539064504365) (lf 9150359765465805717532) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610110881943) (lf 1080977167783460942) (lf 122610110881943) (lf 122610110881943)) (lf 16577896691)) (node (node (lf 18144022470681) (lf 3342711) (lf 18144022470681) (lf 18144022470681)) (node (lf 105015911309471) (lf 8264925065921484406828) (lf 105015911309471) (lf 105015911309471)) (lf 2056395) (lf 70926621139033))) (node (node (node (lf 11208351879) (lf 70927023808609) (lf 11208351879) (lf 11208351879)) (node (lf 7315365933) (lf 8855139796094808195088) (lf 7315365933) (lf 7315365933)) (node (lf 119311039013063) (lf 9372080992216517935150) (lf 119311039013063) (lf 119311039013063)) (lf 1925351)) (node (node (lf 7600842263877932630150) (lf 3260685) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7986470967) (lf 9298239956233342550032) (lf 7986470967) (lf 7986470967)) (node (lf 53331750363153) (lf 8855365002464456196160) (lf 53331750363153) (lf 53331750363153)) (lf 139104396091597)) (node (node (lf 48932092846103) (lf 3244369) (lf 48932092846103) (lf 48932092846103)) (node (lf 95509714830349899919687708) (lf 9150548916650155622428) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 9076798001593970114710) (lf 1080981565829988436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68727329169461)) (node (node (lf 87046201075363972919787536) (lf 3277185) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 70922862583869) (lf 7527136367765052981292) (lf 70922862583869) (lf 70922862583869)) (lf 16980353181) (lf 9445854497302812229816))) (node (node (node (lf 13624270987) (lf 116061638510497148659695680) (lf 13624270987) (lf 13624270987)) (node (lf 4228243499) (lf 7895990169053459496976) (lf 4228243499) (lf 4228243499)) (node (lf 1679437) (lf 9298167918430513791028) (lf 1679437) (lf 1679437)) (lf 1892455)) (node (node (lf 792721505079378056) (lf 3326231) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 4362543157) (lf 918833285130780696) (lf 4362543157) (lf 4362543157)) (node (lf 123709085573265) (lf 9372081002112122585152) (lf 123709085573265) (lf 123709085573265)) (lf 8523702351)) (node (node (lf 1286173) (lf 3514795) (lf 1286173) (lf 1286173)) (node (lf 139100905971869) (lf 9150368773764572102686) (lf 139100905971869) (lf 139100905971869)) (node (lf 48933972287513) (lf 9372081014206750490710) (lf 48933972287513) (lf 48933972287513)) (lf 2023543)) (node (node (lf 1351843) (lf 864785690951942188) (lf 1351843) (lf 1351843)) (node (lf 141300197744801) (lf 8265105209906579554348) (lf 141300197744801) (lf 141300197744801)) (lf 17114587343) (lf 70926889492541))) (node (node (node (lf 9887797112474236436484) (lf 141304224751841) (lf 9887797112474236436484) (lf 9887797112474236436484)) (node (lf 3288719377) (lf 7896071233846752313360) (lf 3288719377) (lf 3288719377)) (node (lf 5302181903) (lf 1080963973643927606) (lf 5302181903) (lf 5302181903)) (lf 15638241481)) (node (node (lf 1474706) (lf 3309867) (lf 1474706) (lf 1474706)) (node (lf 105016045559963) (lf 1008919572671741976) (lf 105016045559963) (lf 105016045559963)) (node (lf 8855446076609772716176) (lf 7896134317226884448332) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 70926084186193)) (node (node (lf 86441664369572614550798350) (lf 3244399) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 69823350956063) (lf 7896134291938117009438) (lf 69823350956063) (lf 69823350956063)) (node (lf 1117015867454570696) (lf 1622086) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 136905775440055)) (node (node (lf 1450151) (lf 1080963977066709046) (lf 1450151) (lf 1450151)) (node (lf 1671368) (lf 8264961095818015064110) (lf 1671368) (lf 1671368)) (lf 123710025179345) (lf 139104664527037)))) (node (node (node (node (lf 1335435) (lf 140204310257855) (lf 1335435) (lf 1335435)) (node (lf 102816082665643) (lf 1117024657037197379) (lf 102816082665643) (lf 102816082665643)) (node (lf 963883583378350214) (lf 9298086850338686091310) (lf 963883583378350214) (lf 963883583378350214)) (lf 876645)) (node (node (lf 113809185431687) (lf 3252619) (lf 113809185431687) (lf 113809185431687)) (node (lf 1378164162030911506) (lf 1008885487811330064) (lf 1378164162030911506) (lf 1378164162030911506)) (node (lf 62127843434569) (lf 8855355991966666555450) (lf 62127843434569) (lf 62127843434569)) (lf 110016382146554406048989228)) (node (node (lf 118208171532435) (lf 3522881) (lf 118208171532435) (lf 118208171532435)) (node (lf 68723570860061) (lf 8264961085922410414108) (lf 68723570860061) (lf 68723570860061)) (node (lf 135804116164807) (lf 8855401038958056620110) (lf 135804116164807) (lf 135804116164807)) (lf 16577880275)) (node (node (lf 53328528793625) (lf 3187075) (lf 53328528793625) (lf 53328528793625)) (node (lf 105015642808479) (lf 7084360466799689891884) (lf 105015642808479) (lf 105015642808479)) (lf 6510321749) (lf 113643749955257345633878072))) (node (node (node (lf 7305658333200028598407) (lf 70927023611969) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739125925) (lf 7600770206279531741200) (lf 130303739125925) (lf 130303739125925)) (node (lf 14564335817) (lf 8264961099116549947444) (lf 14564335817) (lf 14564335817)) (lf 1925283)) (node (node (lf 1187857) (lf 3211535) (lf 1187857) (lf 1187857)) (node (lf 105015777091735) (lf 9372080975723843518480) (lf 105015777091735) (lf 105015777091735)) (node (lf 101553310987325458780586000) (lf 963875879145603136) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 139104127393965)) (node (node (lf 84628054252200188107210760) (lf 3391829) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106115557187765) (lf 9150666010240467468316) (lf 106115557187765) (lf 106115557187765)) (node (lf 66526426882133) (lf 1117015860944044116) (lf 66526426882133) (lf 66526426882133)) (lf 112434528969722038816768052)) (node (node (lf 106113677910161) (lf 927820693310562320) (lf 106113677910161) (lf 106113677910161)) (node (lf 96718788228421268288241712) (lf 8265006130714777223212) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 8523620447) (lf 8523849851))) (node (node (node (lf 1946296331) (lf 116061638501487749844697152) (lf 1946296331) (lf 1946296331)) (node (lf 97318524510351) (lf 9371729694952907980816) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323595) (lf 8265006136212335362102) (lf 130306155323595) (lf 130306155323595)) (lf 16577798375)) (node (node (lf 7674638256168252850312) (lf 3522841) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639157) (lf 100061195714584) (lf 12416639157) (lf 12416639157)) (node (lf 114912724066449) (lf 9150503904843137646664) (lf 114912724066449) (lf 114912724066449)) (lf 8523472943)) (node (node (lf 12684861595) (lf 3228003) (lf 12684861595) (lf 12684861595)) (node (lf 9298023808194401632412) (lf 8855247890182446678046) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 66526963769369) (lf 9298276029010826690656) (lf 66526963769369) (lf 66526963769369)) (lf 113039213253971786519593014)) (node (node (lf 12148121765) (lf 819750800632234030) (lf 12148121765) (lf 12148121765)) (node (lf 141300197728417) (lf 9150593961442522431532) (lf 141300197728417) (lf 141300197728417)) (lf 1843297) (lf 114852675792889672121417788))) (node (node (node (lf 9887797121271134814212) (lf 141304224555201) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12953460911) (lf 9371810759746200797200) (lf 12953460911) (lf 12953460911)) (node (lf 114912858267791) (lf 9150548930943806783542) (lf 114912858267791) (lf 114912858267791)) (lf 9150666052579048063176)) (node (node (lf 17044108140563) (lf 3227955) (lf 17044108140563) (lf 17044108140563)) (node (lf 105015911211163) (lf 131948912214040) (lf 105015911211163) (lf 105015911211163)) (node (lf 1531274456747122770) (lf 1080976068271833164) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 141303419314385)) (node (node (lf 105014166282383) (lf 3342703) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216672815) (lf 8265105202209998159902) (lf 69823216672815) (lf 69823216672815)) (node (lf 1827037) (lf 1998964) (lf 1827037) (lf 1827037)) (lf 135805995245751)) (node (node (lf 1450149) (lf 1008916278633300040) (lf 1450149) (lf 1450149)) (node (lf 1630279) (lf 9297996778346138517550) (lf 1630279) (lf 1630279)) (lf 141302345490593) (lf 9445872513899808129212))))))
set_option maxRecDepth 524288 in
private def p529136 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x258275ec0391ad53aee002800102d6031408884c712663ae64cf88cc9d6f16b43094eb584661a8a759c1350bd2159a6ceceb11afe1c546ce4eb18e221e543ae4eaf8e961e44756c7150ec537fe3888dfe9d57001407d82a10e2a0a6a754c65b08de1bcc6ef4ea782ae058403d82371ae53a9637886830dc138b634f86a10c8a191c3e887d71afe35cc38b8e2c9d471a343f882410d853a86001868704313a7e0028dbc9d3b076c35d86a904513a6e002800107020dfc08d40b98172005c05d4e998c8e1f6411b81590d4601ec4b78e9792a222e274ac005000204d40b681129d270bb47024e9180061a1c11882189d1f1fc41ef888e9d1b1a1400182190d3e3a2e4778e89933e259a743c2b5023533ae43e888719d53a1600e805701ea058c2354e838852179425f4e818fa61f646c18d7302c22b7273fce4b011d39f62f286f7097913ee27d80f49cf7196c34186f10dc910c621883f69cf339d46be4e77914e252a73ac6890c8539ce46a89511329390633185191c8139c64478d829c7722446c149279c76249a705ce0b1ae939be6dd895c9247267c4914e6d92f624e2735c0231cd303ac074859c8f4b1e946bd4e67926639964cf88bc95a719446be403b80762b4a731c92b0c5a229c4b14e618ca60ff2295c52b1aed04b6073812c9cbf19ec26984469cbb230472dc991124d396604886e7118b23144a8897c9caf0eac0b481129cab191c729c69f0d3608bc3e883629ca30bc47024e458e1e1c4c7224e4f80061a1c10e4e4d83b6190a725c8c11c9326444684e479156235a722ce351afd390e3c78d809c0b001470243cf85820f3c1d74e418862108a71fc99f130538f64c78e3b932225da71cc59d1c6f03ac27e4e058e26381271ac6530c8538ce150829a9c631f443e9835d079a360a717c63d0c6238b615687529c57191c6c644d989b235e2714c6a11c4f115c1fe4e258a16141c711cd771af610c41fd4e218e22191c70fc89b12ba18b270ec0050e2a0a7a70dc9a111f9386628085070a1635ec6bb84310839385e45388d49c2b22c4709c99f11dd383e70788f69c230bc46ea4e0f8122383645388c49c17187c30e880510321b843798d82847f08fc6b84dc39b8635c2704c6ad0c85381e17682989bfb18841768dfc9c0b0a8c14e4e03850e036a700c9a1117d37fe3ca87629bfb03946de4dfb885211c42044dc38036005c6e14df9804e0244046847102e237de6bb803b1ad900d601a8d6c9beb17943cb85629be708ac6b84df18c7a1d2a6f7c9a111e137b6310836306be37ae15082eb053937a617c87e906bd379e31082f1053937961758db28f530f5c6b7448f8f523602245c48b0b16123a6f1c169011d00d601a8d6a915322ac4544de182ae374a6efc409097a376e6ed89229b8b006c00b82891b89377614780da9bb7267c4994dd99bb2376c694884f1969376e4268853197137666968d2710a232da6ebc28f0516306c4298c009bab08c410d4dd3803203d26e8c7671b9f264c6e6c97b1251372e1148d709b930ebc6ba4dc78e9635fa6e2c2591ae2370e34682289b8335b46ba8d6f02fa074a307c60f1add02761408045013a036a6dfc88f0ade222a6dec2b5053d36ee4d089249b73030c0484db7809e086a6dac3b70faa0cd26d9c22d1ae136be02f8063002936b6213846d0a0210046bb8039083d22ee45588ba823300e423f81191b02198c5694ae9856a35d256ec61107be075237cc23700f9180637c8d7c89e31c5c3278642870b1a346be411982320aec6b64119807211fc08c863715a504666b686011aea203c6d780550232196401c847f15d22b7412884f1070a244444f898f1b5913c601c847f1ada36bc3008add04a210bc1328d7500aa046457487571b6635bc09a81b3077235ec6c1860b09e202841688b649b6700e423f8d6d1b5e180456e8251085e107c02a8d7502322ba43ab81db01a202d40c084f10c1a14c427d802289e3203c32c81db09ea13c43768db304560bac1c389111226227c451898f12f21d9c31586e29b67115c3768659045e1aec6be86830dc625cc4bb8897113e259c4c7869f0c421d9a6d8c009001e046a56ec47f007201540ed8d6d1b1202f411680d102a235bc0c781350baa2b726d7c0551ada18046ba81191ada00e423f8ae9022a235445389951aea19644078dad8e2a1d9a574c5010a0e2b7620f84371af5180623f803900aa099c6c480bd017e03440c3818b1ade1804569c42f084118060ed86370cae08a4116822f05d60c041ce82f5072e35cc38a80e502b20a7c47d88fd112e226c458898d00f6115c22a8ad3026a35ec21b841f0a0214443b1859d0f2218042bc4ad395d22b4c36f8adc823311fc01c816902da02d40688d6e822b045400581188ec31d8431387649b570fdc1fd85b30ca220026d4cd7d0fe235ca6d3c65307f5369632e84711b4700ac2044da1884e10bc21f8d771af60fbc32e802b0a06102a6cfc0390841367632983fb05761d9c28585071b3735dc2188d7a9b33187431286a29b2f1cf46cac2a101f1364e343825705de08c410b4d9183b6094412d822900aa35aa6c7c68704ae1baa6c6c7130c59362e0ed82fb00b208aa204c3ef0811362601c847f016d361e01a80d102f602d26c2c68303b635c4119807f84ae0bbc10b407b80f6000c03f409582de024e04980090129) (ReplayFast.packedGroup 6 0x24cc4b38f1311fa23fc44d889f119e2634479811b022e1d8c0b4855f097a131c2368475017e35ac01c8efb01753c4e38a80050536387418d83170d413c4618e821a9e0f37fc76e8f039c362632776c3cd0a0e1c5415d8eed1afe0ab43f786530eaa1e443b18ef19316263444b889b116223f47714eed85763b5628380071bfe263444d895d1da93b0610d8deb914623d2189cd7b0cc63b041598ecb1afe37ac6b98eed03072ba423484610ca2198c7658d7f000a35e438982a3164e35c40c18897117a23ec14e82eb062606e60018001018611d4778808f07ae05ac6b741838cc63b2c6bf846108d235e45938d711dde000c00088e703060bac17f83011c0a167447e8ef5113635ac45f80c308ea024404781b904a205a41d74b279ca2375418ec8ff132223ca0c1c46108d21944777866303060c4e6b580391dea3bfa0c1c6630ca21a340ed86430e3a239c4588d791d9635fc151871308d2118400284570102030c23a81b907520eac778825d117e226c47e829d03061afc115801700b2167429285d90849060e0c1807b06220c7453e8b27037603720c1c159063e0c4c6b78cbb030612326eac2f11ba93bb66b98d7d0fb208dc323800708ae3bb434186a29bd73b041598eef0cc635e415a8d75079a37ac23084690fe23be444b88bd11de3c3417582f505f20bdc7838d709df31fc41e68eef1af235ec4738ef91ae23c0c478889b117e3c3417c8f0f85ee167477a8d6b1dd7030c7754f0d87563c247858d6b01863bc2785cef5030e1672784c71d0d121f3a77cc1db0d1a0bd4120822b07560d7c02a816902ae05846b58d6f01863be2781ceef1e060bac17c82f71e0f393c2ce82591e0b3bd46b54f0387520eac12881691d4208bc032806f06be05846b78ef9826a179c0da4deb85660ad46ba8ecb1afe001c6be8deb1ddb259c44b895b1da937ae1598ecb1afe35f43238d7908ae1bc4341869f1bd608bc11a85b51ae211ac0ed82f5089a113c1154ee7846a0862760cd791af6115c7608d7d08c211a47698d7f1dda225c45e88cd11de23ec76f8ed31afe194433187f11dce35d475f8d6b00723bd477f8d7105e63bca773c663000a0f343898ef9053e0a6c45982eb0542226c1ae893502c235bc0638ec51d7a3b9a776c4571af635e47608d7d1da635fc234846111ce24cc7768d731d9235d47808d6b0186152a780c6510cc600e477a8eff1ae2364c479889f11fe3b7277fc1db0d1a015432180230e3a39a2764ced31afe3bbc76e88fd11fe226c44f88bf119e23cc76480bf0186031c6b58d6f007205fc1eb8efb075a02cc17580551baa35c2764c46908c21944331845703723bfc1758f011ad63bd46ea8ec91ae1375600186871ba93c06001800108ea3b14048808f1ade094412c8169075e35c40ed868d05fe0c04321859d0eda17fc44686b7112106e61d983d71ade04d42f3815903713bfe7788d6b00723b9c6b7817f1dfb0eb477dc25104ce3a446b84ef18006000423a8091011e09440b483ac9ddb22c422b8d7b1af23b046be8ed31afe11a423087f11dda35d477280c3018e35ac6b780391dea05841ef8efd06be3bec7784ee58fe224cc47388b11da635fc33181b70a9635ac01c8ef51dca3bf61758e6b1ae23bcc77dc8f3113e23fc77cc7131dc539ae0ed805505fa39aa772c9330a9635ac01c88b10ca21c4c77188fd11fe226c44f88cf11e63b9477bcef106bd3bd601c86630a4a12142124ef384ae393a778c22f048235c412b8ea08a97001400084751d7e05c4460889f11a2046c088854b0a8e12fa776cd7b1d8235f46bc83cd0bba02fc06180c71ad635bc0bf81610395177622b8d791162118423483cd0fe23b4c6bf87131dc623fc44f88f311fa226c46788bf126635ec3288eef0cc63bac6b580391dca3b9c7768d6f05f20bdc0bf859d0a4a17fc24285dc9ddf1c7c28f8e369dcf00140008ee69ddb0f343f8835f045e09047768d709dcb001400081611ade0fec09a85e71dc93bb61e687f108d2115c03d8ea102ae09441af83ad0d76062c0bf8615111d3bae001800108ea0244047825104b205a41d68ee985ea35c2773c1350bce3b1c772c117084e140425f846d08493b8e002829f05360bac1508ed706ba031c770c1611add3b0633180031af2115c34986f10d0636346bf87170ca61e843a58ecf0fa216cc6b9846b046e1134350864312ce076c44b8d7111de0bc410d4d8d8d061bc43238d8d1ae608dc34f8967112e23ec76e4ebf800600047604d8d800e3b3432388e712ce1a7c34d822f00ca08d43e88d711d7e35d40db8007000a1c4c6c689611146240414d829f05420bac1ad41b787be06dc0b68d6e9d7f191c0038005079a0bd41ad82a10e26363475f829a9dbf35cc76ec0050e260a8c14d4ed79dae0d720dbc3b307be35bc09a85e7036d3b6e0b080fa9db31c4c002800105361cfc47e85610a92226c46781169daf0d6c0ab822f00f53b0623a8ec09dab1a0c7154ed38e2e1e8432787eb0e9508a66b881db04513b4615080fa9d9f0ab43f7874e9d9b225c4ad8e2a9bd7191c34d87d91ae61a7c11787d1000e001415a87131c5635d44b083cd114639541af89011bd53b2e38b87a10f0d3b2617f83010b393b1e09a800500023b1408b8d6b0a0200e42114ec5800a000409a8ec382d60442760c17104b6025a75fc90112f6)) (q (ReplayFast.packedGroup 6 0x1ef410582110cf2036c3798aac9c1335e46b580c3040e083406d8a2b02162a92620c2b51aea35ec6bc8d830bca11a42308eb70b3a057c17b8c411c521afc35b8c598de62f740378b3a988335ec6c185e50fa20d8436186f31aba3294419829319960d3462a43618d7619e476a83609577198c6bd822d1b0635fc3cc89891af2179473a8d730faa2aec2928eb70ca22f846438c8913e61dac7044be18efe1de450a8e091abd2aee6bf822d1b0639d46b987d50cc626246bd8d790bca1944230846915761e3c3c6871d0ffa0a8c6448c410c26172c1738efb08392aee6bf8d831ae61f543318d7b0f3235e42f28be10f0a1c743fe82a31abe316430982df05623bd40ff82031ad6036c0618aba9ceb198c6bd822d1b0635fc3cc89891af2179477786511ce6149475b8f2d190e2c7c4f9876b1ce93cb675b86511af635e46c185e50efe1de47158a151ce939ce23484610ca23bbc3318d7b1b0635fc3cc8d791ce62f84796878e9ce711a477786631b0635e43c2870f0e3a39ca5f0c2e30eda1ef40fe8be09e573bbc6bd8d831afe1e6479585251e122c7c3bc8e2a9e130be43f48f089e5711a477786631b0635e4795878f0f1a3cb638e8b1f1dea3cbc3798f2c9e5f172c30d842502c2374a796cd791ad6030c6bd8d830bca29b464286791bba08343de4b1f88d211846bd8d791b06179475b859d1916057c58f806f174e1afc35d8c89105e3212795cd7f0e2611a423086511dde198c6bd8d830f3235e416082c517c21c743b68e739c563bd43798d791ad6030c6bd8d830bca001422b8f1f0b96186c20e842502c2109c00c84c701f224cc1508e729e3f35e46b580c3155e35646ee80330092108a715c46908c235ec6bc8d830bca3adc2ce8d6102be2cf40378bdf0d7e1aec6af882f1ab12f863318d7b1af2360c2f287850f7a082c33c867d083a108c00d80390c8635ac346848d04da35c437985cb04b230aa4c4cd7b1af208b46c185e51afa1bdc4c482b31c560aec6c086630e2e1e3c3c385250f463adc7948d730fae08dc3298f1f08d616cc6ad8be105121c32794c2bb1b021c5c15686531e3e1d4c793c5b308d53c9605a8d6a9d7b360c6be8d7f0fa635ec3cc8d790dee17947838ef11abe3af46ad4ed5854e1ef275ec6790e1a081c3de4e299a92042c5864989845a360c6bc8d7d0dee35ec2f28005000226246ba8e291b02141c3cb88090eca262c4c68995112e226c45389b111fa235442e811b06d23872714c9891aea08b46c18d791afa1bdc00284571daa194c3a382a1055a35cc3eb823705da38a414b8e899baa259a3a3c7170cc635ec6bc8d830bca1d4c3a885b308d6162c226844b1d6e190c74487170e8e3af276ac22d1da93bee21987bc9dab360c6be8d7f0fa635e437b8d7b0bca3c1c76a8ef18b5a184c2c5846a9dab35ec6c18d7f0f32357c6ad8c8905c63bc24c4c22d1b0635e46be86f71af6115c4c48d810a0e1e5c76a8d7f1e4a35cc15687150ec6262c6d380fb112e109c0b08efa9e4b1e5c2838d791afa1bdc2f280050fae1c543b1898b131a225c44d89b111fa217c14d830f1c393bee4a18eb31add3b566ff86470fa6262c44b89670d061a6a4c4cd7d1af635e41168d830bca198c4c48efb0e2e194c78f846b0b5a16cc3a982ad1ae61f5c76a8d489e3f360c6bc8d7d0dee35ec2f2858b089a3adc321870914253bee6c18d791afa1bdc6bd85e51afe1e643e98f071df6149475b8c890ef2357a783c5b308d6165c3fc4efb9af6360c6bf87991902354c6a782c11de319e43de4ed58e2e32243bc874a8e131c2410587029d7b190c3bc89f29313198c1168d831af235f437b8d7b0bca115c2808ed51ae61f5c4c482371afe369c32984271c5225a444d89351cfa131c23680c31d7a1092714c6a50c3e38a276ac5010cc638ac38b82ad0ca61d4c2d9846b089a112c74ac6431d13006c2124e2b845a360c6bc8d7d0dee001c22b8d7f0c8e1f4c3418e2b0d363a244ad4e738536375644b88fa93131f5c3238edd05461e643898313920a1cf44558988845b35e46bd83131b023b541168d75057a141c6ea8d7305da387447e889b131a203c6ce4dd5857a141c22b8ef11e2e0f7c6bf8d6f1bfe39cc74a422d9af60c4c76a8d811af20aec116417982f235ba116c5071e3e35cc00280010e2a3c1c6bf864f0fd611842348dd51ae21a3411682eb05fe0c0470e88fd1136233c4c681170ec63abc09a87910e3635bc2ce83d70bfe2232116cdd51ae2076c38a80051df61d8c3c8875505420a6c47e88ff1136227c45f88f304593bee0ed898d131e226c44f88f1118208b60dc8d6b1df601541164dd585e2375418e8e1c9e47264447f4f21817e131a78fc3cd1de31fc422b87151dda37fc3b18d7f0f22193c15687549ddb1c547784ed59b02141c22b8d7d1dda35d476a8f1b9e3635ca78ec25b1d7e05c41c388c3122725ec4894f1b857a1c541768e1d11fa226c4c68f19901e1d9a76acd811aea35e476a8d7f1e2f1fbc1568715057a141c32987550f221d8c4c5898d132a225c44d88a7116223f446a8ee31d2a3c561ef8d6e9dab0af476a4efd914625b2776c4571af235f47768d730a0e001400082bb1e0e35fc6d384271e2a225c45e88cd11de23ec08d81171c3a05a409a82eb1ade06e41eb8efd1ad53c5634186f105761c5428380050002) (ReplayFast.packedGroup 6 0x2f840e7886f10d621946a98d4d198a2cdc37a83c50b560cac0a1891d02b622bc4704be18b6a05742308e38862b00040028d810e22201428387950eba265445388d5022e04d408d898f113e25dc46084571af220bc6be83151aea3afc3288d6b0072109423685d71b1e20ac6b887c91c990c566b78169131a226c47e8d7908ae0f5c5f0886b10ca31fc6a98cc50732328c18a8eed1ae52f860e781611dbd2f6e29880eb0b2b38cc07b40bb9af600040028d810e22201428387950eba265445388d5022e04d46b7811b02d2263444d895d11fa23c44c588971162115c4178d7d000e03f4318863f0d021f2c346868b0c5a35c42348bdb0ba614c4734859518ae0fec0ab8161082e103c6b9802304623a4402e807b04a202fc05d4bdb88d21a346b886ad0d5e1a2c3e5863d0c6e20140028ef31c6e35d440d83d70b3a05746f681cf1ae621ac1188bda941308b440c8d75056a08b440c8d75102e198c22b8d7b1af235fc4178d7d100a2f846c685ad10de19445048ea31ae60bb478e8d6b08c200e477f4ef38d1a35c41798ef31e3a23c46b5889b007225d4212846d1b1d2f863318d7f0ef62f826c6cd79045a115c6bd882f1afa206440b88131b1a35d433188051daa3bec6b78f2f1ae63cc43208a0905da3c746b5803900aa1094011844b08d239a2798cd750cc619447984f3385c20b22798c64303b6273a797c6630fe205841ef88930dda1aec1af82eb1e3a1c4c4c48e9f1ad635c447e80391b22226c212897508da1ba277dc0050002115c09a85e702da044446688d1112e227c49988c11d7e35ac01c8425084611b421380c7097d3b566ba868d139d3abe1c188f11342243a6c6c6630ed22f8650481db0d1a2aee3288642941335d44e7cd7113131c4c1798e9f063a3bca417c805000e191c4178d810a0e1c443ca875d131a226c4ae86830c5920be40c8d75056a36323dbcd7d1af21bc440c8d750ee621a415a8d7b190a31f42a38ae4845b35e46bd80fd045a360c4c48abb0c9e35246b9838b1b02141c3cb82bb139e20bc2e585c914121edc5f084251d2a00643a280f697c336046c186610f760b8c4038c8294131aa437988071aa120be6bd8d831b021e5c32785e508ae20bc2e88be11d5e3bec35b874314113abe6bd8d831b021e5c76a8c591d5e190a77dc0050e1e1d8c4c5898d112e226c45889b111fa387414d830f06360c5c18c885f1a56129c03d4eaf9b02360c33087bb05c6201c6454c5983b227cc17182ce97c31aa43798a0d900e35724e7cd7b1b0636043cb864f1af2179475b882f0a6203ac41a86b7139e28263798d58939f1d2407b48358e3600146aa8eaf0542263444d871511fa0a6a417cd7b1b0636043cb864f1a8e31ec5068c5905c61ab43a187bb0cc2190a1c5c64f1af635e46c185e50cc61c5c1c587870f0a149475b882f0fa21ab435b8be109e2284c41a8a1a905f1c5c327874a87171c5c3318d490c9e35ec6bc8d830bca20bc292851f0ef23adc1c58a190d5a1adc27886f314250e2e6b98d83139a13c40ed89f3143635c415a883305e235d44fe89fb0716273c08289c8939b1a2c59d85b5139920be3318d491ae6360c6bc882f1dea35ac50485cb084a006c278868d0d5e1aa46b886f308ea08c45e84a098cc635ec6bc85e5141239d62c7858d1ae61a343548d7106121bcc1788ca4905f198c41786ad0e9213c401080f6905f3adc6a48d731af635e44178d8296771abc35486f316760cc45ee482f8bca198c327871714323bbc2308469105e2734504c4f1141227242a08a0c939b1a3434486af0d5235c42ce86f304620bc40a68bb0905f2d842788a1b139a20bc1988a130d76276a5b0c6a916c135266bd8d791b0617946298d810f2e352473a8ed5900e358273acd7b18a6360c6a48d790bca360415d8d7b055a369c07d843302c21eec6b782e31c5704d45714d558e361d4a6a4c2ad0b5a3b6c30d4c599b06352c63d8d49105e0b8c6a286790f75314e15687f70c9e1c5c3a94abb9af635e41168d830bca03f46bf87991576360428387b318a631642bf85810b5a14c46a34c599afe360c6b987d50f6635ec3cc8d790bca31646aa858d0b921ff46af4d559afe360c6b987d50f6635ec3cc8d790bca3adc2988d5f0b261ff262ccd7f1b0635cc3ea8d7b0f3235e42f28d471aa6184c2c687fc98a72aec6c082bb045a2aec3d98d7b1b02141c6c18d7f0f3235e42f28005000203f46ff8995114e235408b811b026a05a46b7816118a6315c29885c9039e35841e588091ae9315e07580f498a7360c3dbc8071aa91ece3d9820f0f6d2aee6bd822d1b0635fc3cc89891af217943318abb056611a43c78eef0ca2149475b8c411ae61f5462987871abe1c743fe4c539afe360c6b987d51af617943b58a190d5a190c70482a313d5286650c86430d521bcc6ad4c419d6e35ec6bc8d830bca35fc3cc865108d2118415a8d751e121674715815f05ee1dac6208c530d7e1ab432189cd00de276a629cd7b1b06179450c836116c2190a620cd7b1b0617943e8836116c2190c509882f14352d863578c588f1f35ec6bc8d830bca35fc23482b30cc61e3c3c6871d188235cc3fe87d50546382462b8c530c26173c0878b609c130b9c15882050f79310615986630f1e1c7c38e863d0c661e346bd8d791b0617942348c411dea3cbc6b580c31c12))) (q (q (ReplayFast.packedGroup 6 0x11b420e84210a02006408b85611b2d27b631386250c3a233444b896713061a6c37688910f221cf415089ec91d3055c0b08d6f026a05b44e680c711a206d444f88e8920f241c0dbc3df1ade2734466889711ce031c0db49078c4e18740028001111e223448386ed0f220a8414d88fb11fa225c44d89331306233c39f89cd1ade075405f84c70aae14f408b49cd800a000409a816d022122b66be80bb1af235ec45687d1166e189c312861d13992cde3e88d7d1af2115c0b08d6f018e1bc432b86250c3a1a6c4b38969112e226c46689351d8e109c26349cd88ae1bc44e64abb8c4e18740028a0986260a6a4fece3f11f527b631386250c3a001446688cf112e226c4b388fd0d460a7c11782eb06b12736002869b12ce225c47d88ed9da20a6a456c3cd1afa02ec6bc8d7b111e22343d388ad02c235bc09a88d7818e1c1c1478a2a915b0f3444786ed0c4e189430e800508ae20d442cc2a1053623ec44b89670d3e08bc1af82f5046a35c21c6cd7d0c4a1874002800111ae35d442c8d730fb222b44b3838d112e15142af88cd022d22b63ec845711d921666bc85e71ade177c6be86250c3a115c0b083df10b2164c45689078c4e189430e888f06ba1bb41758e5312ce225c47d8e9e8b270a842c948d79af2179c6b78d7d0c4a187422b83d710b2235c6b987d9071a23b611b86a291af115c6be8d790bce35bc1eb88590bbe189430e81610b260a8441a88ad8fa20e3442dc6f10d350e36313861d000a00044b3896b112e227c4668985071920d61ae88351dd121662ef86250c3a001400087910a8a157c448888d022e1bb43e888d70d3622ac4b8438d871a1cea41ac88f0dda0c3a2c9c6270c3a0014000829b11f623f444b889b1306233c39f838d8aa614ec08b430f8c4a1874001836306ba394c11782eb12e208b610d81f3915623e205dc005000235e46bd8457045a201405d8d830bca164c0f9838d1b02141c3cb82bb0ec226344ca889b114e23f446a8117026a35bc1878d7510b2058441a485985763aaa187c98d113623f44c588971362201400287151c3a0a6c42d8d73061e0c6c42c485b8fee0f2c776438d8b2607cc327822d01761df46bd8d791b06179407e86630e2e16ac15a8d75103e1bcc4568d73065a13c40ed8a131ae21aec35b82f113b628644fd8329071a27f2196c7170c9e1abc35686a910b62f7450c8771065a2cec4e68c5501e213f2456c59318a607ca2d5c7171b0616ac3cd8d73115a35d41db88ed09e207644f98f3313f923b63cd8d830f9639d441348ad8e2e16ac3cd8d7310b613c40ed89f31ae20e6417889fa90b7193c356874a8f37193c3fb82ad0e9916ae3c88773115e13c435482d38de632120f9c22d01761df46bd8d791b0617944028005000235f437b81f31b02141c3cb82bb0ec2262c4ca8897114e26c446a885510ba046c08b87d7076605a409a82a59ae62cdc6b741f38b2608b405d877d1af600960128d75056a360c6bc8d7d0dee1df46bd85e5100a0a946b987d7076e216c4d8889711f607cc15cc00505420bb414b42a59b0635e43be8d7b0bca0ab40f9c6530e2e07cc3c8875083e7360c6bc8d7d0dee1c240eec9ed190900966c18d791afa1bdc2f2881d0e1216ac64280251ae61f5c6ad85b30ffd009615c8723004a0c341568c5503ba0b4c14982a5194a241c1cd839d05ea22b46158b851ae223b4129810f03e635143cd87711ab116ae6bc85e51afa1bdc3c187731a8a356429f8d3c8b2708b405d877d1af635e46c185e501fa35fc3cc85ab1d7a28246c087b30a0e351c2e985310b262092504cd75056a198c3cc85e506c222bc76a8aba93db1dcc6ac48af942a1dcc4f945ab9af602ec6c18d7f0f3208b43be8d790bca03f42d58d810f66141c6a385d30a62164c410477d8b9a3ada2d5c22d01763af46bd8d831afe1e646bc85e50cc6207c40e8eb71dde194423084690b3a0c0c6b987fd0faa357c3b48a188607360c3798d7b1afe1e642f2815f05ee2d8418186430ed2356459e86bb00de2f7a1b0c7690efa321a181cd7b1b0635fc3cc8a13142a1adc1b040bb845a20146bc8d7b08ae02ec181864f0fd616ac6ba8ed31b02141c15d8f17106b35cc38a82ed0ece3c0c74f45ab900a00140008d7b01fa206440d8d810a0e0aec38a85ab0ece35cc4c689951136229c47e88d51c3a0a6c08b831b061e04d46b783d7198e20d42984303817608b46bd830308ae35e46be8d810a0e0aec4578d751e2e3c6a457c8050de21a0c2d58d730e2a1d9c4c5898d112e226c4b388fd1e2516ae1e687ef0e2a3bb43b34303845a20646ba82b5045a206440980bb0e2e198c2d588af0f061bd471a8d751ae60bb40ed830313d922be11688191aea02ec38b86631afa20146bc86f51ae6194c74a864308da3614752882f91e226844ba46f58f421c5c76745ab8f421c5c318844d08d60c562d9874a826f1e8438b82ad0fde1d3205dca091b020aec6bf8a091b021c4411688051af6141c3ca875d131a226c47e8d79000a03f405d81370ba62f6a09bc001000a360438888050a0e1e543ae8995114e235408b81351ade04dc08d8169131a226c47e88f108ae35e44178d7d062a18e42d58d750dea20ac2e688af17c30f7c59bc161039d1bd66ba87cd0f861bd4457ce931ae51bd61ef81611ded16ae6b78169105a0d9440a881b07ae) (ReplayFast.packedGroup 6 0xae43be802485731c5c05a8d7d017635e422b88190f4235d437a8d73056a1bc4312861d046e1a7c32989670ea2225c47d82b8816b35ec6bc81dd1afa02ec312861d000a000422b83af1ae60f5c6c185e50dee1f5c34d896712d2225c44d88cd126a251473e84c708da02fc2aa8d810a0e0aec3cb811b1d6605a40438d6f1ad600e474280b48aab35e46be83d71b061bdc6bd81dd08ae179405d86250c3a0ebc6b987d70d3625a444d89351cfa26cc32b87170aaa0acc3c387910db221522aacd7d1af2360c37b862508ae18746b987d70d36259c44b88fb0c4e00143298e330e8d0f5e05d81b91afa02ec32b8ecb05661e8438b8627000a35e422b86530ea21d2c15087d105363a2442d431b85360c6c14f43af8176195c1d782b3057636047658f28875f02ec0dc82ad0dea194c3a341dd884e369a0dbc6530ea501be1e68d74800735f46bb80bb1af635fc0018ebd00de35cc42c81b910322ba2037cebd100a35fc6bc8d7b08ae01bc6c085070f2a0aec3b08995114e23540db886510e63bb2037cebd103235d415a8d7d1af23af437888191aea35fc05d86270c4a18746bd845700de16b42d981dd075e1a6c4b3896f112e229c46688fb1172273478a8ee2875f00143db41dd903235d46bc83d70de20ebc0ee887110d222b469f81b70a822c2a1d7c5e70b2635bc1ef8b3a80df35ec6bc8ebd103235d41eb8d7d0de202ec32b86270c4a1874002845708d6112c037869b12ce225c45e88cd11f63afc4e6829b1d3e35ac6b782a105d600e41ef835d084a219428081b680df35ec6bc8ebd103235d41eb8d7d0de235fc05d86270c4a187400284570fa20ebc2ef886f10d621cc59d82a1053623ec44b893312ce260c34f806500de131c59f85551db10ebe6bd8d791d7a20646ba83d71afa1bc46bf80bb0c4e189430e800508ae0ebc3dbc72b0e5a0a6c47d88fd112e226c49989671306233c34f8ed9036e01942a284c687af058447485e71add0ebe6be8d791d7a1bc405d8d7b08ae0ebc28087830ee206dc646887111590ebe6be8d791d7a1bc46bf80bb0cae35ec21287b7003200e407c85931e3d000e6bb8003017606e632c8d80836f00140008117023604d40b48be11add000e75e8d7f1aee06dc0018d73037216b46be82b30176115c57487d91af235ec42d883507ae21fc1d7485b8c4a187442d48358546189c30e80050002259c4b58897113e233447d89851c0a1d0439e82eb0ab214fc72b43af9af635bc30a81351dea173c6b5816b159106e66be80bb1af20ebc2c1859710022ba422b81b8875f2ba46be80bb1af2115c23585b3037335fc6b982a30fb2189c312861d03720f5c447888d0dda1e4434d873d061f25ac17ac991130906e66bd8d6f026a179c5864003836e0acc6be8d770176195c312861d1af235ec22b82b51aea0f3417a83af0b5a000c3e888770f1a149430a846b0896113c378869b12ce25a444b889b117a24d47758d6b007205fc21088a30169000e2d680bb05660ad46ba8d7d1af220d42c5861502c20f34312861d08ae1bc418782a100060d7c1d5822f02fe1a7c6b589710372235e45588c6906b16b423543af9af635dc05d81b705660ad46ba82f5079a35f46bc83af02c220d43e885b308d6112c32b86250c3a115c378869b12ce25a444b889b117a24d47758d6b007205fc21081d11147109c790483582c20ad46ba83cd1afa115c447888d114620d21d7cd7b1aee02ec0db82b3056a35d417a83cd1afa195c312861d1af2115c6b783af0fa23c9c22580c70de21a6c4b38969112e226c45e89351dd6131c6b584271b3d0ebe6bd8d6f026a02ec15982b51aea0bd41e6888f111a1e9c6b788d71af10bd66be8d790de235e42f38d6f079a35f4312861d08ae26243e8869b12ce225c45e88ef1dd635ac0bf83ab075e0bac17a82511c9e35c24c4cd790bce35bc0b085df079a35f422b830f111e2234451c2a10f4e000c1af82890e0d000e3138625000a000c17582f5053a35c4448c901046a3b020dbcd7f1afa35dc05d8d7b036e35cc42cc7d90bff189c30e800500020a8c76e8abb11f623f444b889b1306233c3a085590a7e045a1c6c8a3118506de6bd8d7701760e346be86571af2115c0db85ad112205842ff87d110f61bc46be86250c3a001c00280011af2115c34d8967112e225446689ed166d17fe6bb838d10b235d46be8d790de217fa17dc2fd05f616722ffc3df0bfe05842d686570c4e189430e8d77000a115c59d82a1053623ec47e8897113624cc4b388bf0d3e08bc1af89891d7e35c46b5803900ca39ac263844b084e108259dc6270c4a39544b3896f112e229c47d88b91dc521662d68d7d1af20f3442c87d110f61bc40b08d7d0c4a18740038005000235e422b88ad0d362cdc4b38897112a27b6235844b1b5e2cbc36c8b4090b30f340b08d7d1af21bc442c49078c4e1894002800306c60d7411782eb05ea0a7c7888d7090b3189c312861d000a115c42c830f86ba0c3c77448ad8c4e189430e8005119a233c44b889b12ce23f47198e52912335e46bd8d6f0c2a04d42928ef50b9635ac20e84270de23aea0dbc0bb1af235ec4568d75036e115c6bc8d7d1aea23a448387d113da27346b781d5017e2cdc37688910f2203ec1508aba966f195c31386250c3a0014000869b12d225ac44d889f126a261426384c3084e)) (q (ReplayFast.packedGroup 6 0x1d546bf474f8e9e35fa1afc35f1ae50d761ae8d7286b70d6c6b946c38d8635f2364c6c91af926ce6f68d728d571aac6be46b98d7235f235fc6bf1af91aee35d8d7c931302042498e02843f087c6b8423d9ae608f46b8423f847e35f211dcd71047635f211ccd71047235ca122cd73048a35f2121cd7d048635ca158c723061a0ac21a3c3471ae50d561aa8d7286af0d5c6b94345868a35ca156cd7f055a35ca1a9c3531ae50a9e1538d7285530aa46b9434d869a35ca0bcc1791ae90f666b783d91ae506ee0dd8d6e92e33b846b946079af2181c6b746119b0635bc3088d788c1b35bc6bc860d1af503466b78d6b01a235e24a2cd6f1ada35ac6c38d788ae715cc6bd49079ae6360c6bc8add1add04a60948d6c825704ac6b64131826235b23dcc5390e461d5c3dc44478a72124c1ff8446883b10746bb48e9861a1c8c6d548e79b4e35fa2b8c5711af513d627a8d788af315e46bd45758aea35ea32fc65f1b01198e3318d768cc319846bb47179afe1c5c6c0451d9ada360428e8d7a8a5735b42958d80858f35b46ba82c71b011e966bf87a51b0114666bb85191af51b063608d7c87830f046be46c58d8a35f2279c4f31af11aa63548d7c8d5f1abc6be46ad8d5a35f2266c4cd1af1132e2658d78899f133c6bc44c9899235e2271c4e31af113862708d7889cb13946bc446988d235f2231c4631af111862308d7c88bb11746bc44659af211946be46b38d6635f2233cd7d08ce35e222fcd7908be35f235ec6bd1af9137e26f8d7888d71a4c249846a89bb13746bc44db89b635e2127c693061a093a126c693042a0c34126424b8d260c3410a824a905320b43ab83651051199e1ff87570ccd122e040849307fe122a01fc0fd01020ffc01f48d59ae6362c6b842419afa35cc1208d70919b35cc7748d748d1f1a3c6b842679aea099c6b84385870a35c208ccd7701fa35c46b581191af1088e1118d7080ab35ac02a8d7083b7076c6b846538ca635fa45cc80f1b1d22be32c880f0dc522b612880b3816635aa455c9fd0e81146628c8d80826704cc6b648899112360a453c8ab125915de2bb8d7a914705ac089489f8cb23a9244dc6b30e19225e2378e7a86c70d8c6b9488f85860afc109485b8d061bbc34d47878f0e36023c2c7851b01216634186ef0fae1a723c5c78b1b0120e632e8408906b35b40b4812a8fe3196c3f84425884a35da40ec7150c5904be0978d6c8fe311dc6d146cb9b0220746ba46c7805200521e1c05104b21a1c72c40dd81ba082406c43c18d9618c436341ef878207bc1e1478f8a0a1e3c6bb47b7803a03d23c6c6370c7a1e123c4c7890c721e323c7c5010a0e1094331c6631b011d2e11a869e8e8f112c2eb859c8deb16142bf88268443076c11086428d1b039c07b45dd8ade1772096c12d1ad919463288d65107e3562328c851107235722ffc169017235ac2fb8a5b01162a522fbc087010a306a2eec4d10c2516ae0b480b91ad616ac54b808b14b916ae04280871839164e0b4812d1ada041c0828c728aab26ac471454b85d60bc4115cd7103b608aa28bc0291d85099e1338d6a8a2705a40c4817d1ad635bc02680c1011d0f5e0f38666879b201c3ae43af9ad235844238d64871710fc6d343618c3e36da198c809065b0adc3af43038a261c6c27e42b99b5a35aa0dcc5f70a2e15c205dc7eb0f5e02d66f886c0800735dc00180bb016a06e20c1c74b0ea60b9c3dd40b59af635e405d80b5030635cc15c8d830bca193c0ee865701fa1c5c1c5877d0b560ad46ba881f103a1bcc19684f103b627fc5098d710d761adc33d82f113b6286438589fb06620ca41468309029a2c8a15cced30371060e6bd80b503ba02ec15681831b0635244028c531b02141c15d87970ec2262c44b89431d663b6c6b741838c9e04dc0dc40b5817602d40dc4161812222fc44d88f1043102d66bf80bb0cae189c30e8d791af602d46c185e50f3205846b987d50ca211a40c182a30bfe1cf44c1889711f639446b881db0c861c743fe82b90f1e1df43b48d5e857335ec6bc8d830bca14943b58eb71abd060e34686af0d5a1aa46b886f304622f9a0b0cd7f016a35e405d86570306194423084691dde0ad46ba82b90efa207c40e8160857335fc05a81831dde02ec32b878f0a4a31020c1cd7b1afe02d46c187991af2179405d86570306194415c877d06c23b544578642857335ec6bc80bb1afe02d46c185e5030635d447486510f32195c73985250a3e3adc7968b6113e62c7c38e86428307195c6bc8f2b0efa207c40e865108c211a477781618606167205ac0bb0cae35e46bd80b51032205c6ba81611ae60ad422b83d682c30ad422b865108c211a40b08d6b00720ae205acd7b016a0acc1d781831ae50ebe05a82b31af21fc415a8d75079a3c2423084691dde3be444b88bd1e1e3c3205acd791af6115c05a8d73075e35d41ebc46108d23c046b580c31d7e399c2a543af9af23b7447d889711ce24cc76440b58176195c6bc8d7b08ae02d46ba865108c211a40b08d6b00723bd415cceff139d05860618ebf1cca3b9205ac7f10176189c0028d791af60f34784846108d23bbc05a890705420a6c47d88970bba030c0638d6b1ade3bd40bf8e690b3a0bdc0298154816b3bbc0b0815f1ade167477a8d6b1dd6392c762402591562412001cd77000602ec0dc80b51af6) (q (ReplayFast.packedGroup 6 0x1ec629c87230eae20b43d9476b8ed636023b4c7691b0115be2b78d7a8adb15b46bd47198e3235fa38dc71b1afd1d263a48d7e8e8b1d146bf47ad9af61eb46c047ab9b021eac6c142af9afe1ec46c142ab9afe0aac6b9426b855e35fa10ac365042a09aa134c36501020854134470b905a124c385427181020d94138426d842a0204136426f86ca0854040826e82c7058c6b7415d82ba35ba0afc15f1ae50d261a48d7282cb05946b9486190c2360a43dc87b1b05218e4318d828fcb35cc3f28d828fc7360c3f18d7c8ffb20b4391830d0ff91f866c187e11afd1f9e6bf87e71af91fd66be87f51afd1d0e3a18d7e86970d2c6b947ef9ae6360c3f78d7e8fef35cc6be87f71afd1fa66b987e91af9047e08f8d6c81df03bc6b640ed81da35b2073c0e71ad90d661ac8d728ea31d446bf4191832a02041b2819084cb35c41328d6a858735d41618d6c8f4735fc3d18d80806300c46b644399aee10e46bc4433886635da268c4d11af113a62748d788887110c6bd44459af611146bc443b9aee10ec6bd4441888235ea273c4e71af12b266d08d7889e335f46bf84f11b011c7e38f8d808e3b1c746c046a78d4e35f235bc6b71af91c1641686930e091c26416869309261c22386c82d09261a4c38644d389a635e2358c6b11af9192e3258d7e8c9f35fc3278d7c8d6b1ad46be46498c9235f220ac4151aed105e20b8d768ccb19946bb451b9aee35b428d8d7a886b10d46bb443d9af610f46bb403d807a35da019c0331aed10862108d76886f35dc6bd84371af109ce1b28081042a09ca184c215061a0c2202ec2150102017255dcd911ae1098e6b882631ae910fe6bd843f1af129766bb8d6b1b1235e2381c82d0d26124c38147078d26124c38342498d26085412447f9905a1a4c39187f88ff720b418687230d261fea345c68b1af91a263448d7c8d231a446b8442f9af210bc6bb43ed905a06541b283ec9107220c6c14885910a360a1a7c34f1ae50cfe19f8d7287270e4c6ba43e7905a0d9418683e687a335d41e88d82878f35cc1e38d7490e721cc6c1486d90da360a1a1c3431ae50f960ca8365061a0f921f4c82d032a0d9418683e887d720b41b2830d032a0faa1a8c3511ae5071e0e38d6e879735cc6b783cb1ae907260e48d6e87b7360c1ed8d7286830d046b9487190e2360a433c8671b050f866c183e11add221e4438d8290ff21fc6c1487990f2360a1c8c3911ae9073e0e78d6e83a7074c6b741d183a235ba0eac1d51add07360e68d6e89ef13dc6bc44ef89de35e243ec87d1b05224e4498d828fe7360c3f98d7290d321a46c1460f9b06183c6bd487590ea360a1efcd831ade0f7c6b946ff9b061bfc6bc47a19b0636043d08d7e8fd7360c6be87eb1afd1ebe6c18d7b0f5e35fa3f6cd830fda35fa3d3cd830f4e360240ccd751b0620646c0448f9b06123c6bd47a99b061ea46ba406f9b0601bc6b94a199b52360a300cd830c0235e2305cd831af6182c6bc43a7874e35d205ec0bd1ad514566c085151af514966bb85251b01205e6c188171b01149e6bb85271ad914a66b685291b01207e6ba881f1b01062e6ba818b1ad5206e6ba881b1b0517f66b785fd1af106066b781811ad517ee6c185fb1af117e66c185f91af514ce07e87570a720ffc2994803905a1c8c186869310051ffe4168693061a1ffa400c693061a1c8c40041c3838635ba0e2c1c51add02860508d6a8137026c6b541bf837e35ba06bc081032a035a06fc1950926020406f40e18926065407040dd832a124c04080dc81b30204249819501b1036e040849301b527f604084931bb9135e26b8d78813b124c04e40cb9ade032c6b544d589aa35e2276c4ed1af113ae2758d78813302646b540cd9af203346b549ed9b0636fc6bd43ab875635d21d8c3b11ae9059e186819502cd0c1e1868365042a0c1a185c365042a0c2a390c7570e461c82182c365061a0c1220cc4191aed10462088d76816302c46b5448981020ffc249848889230ffc0408490891b0204249848c815f02bc6b5448787fe124c24340a3814635aa04fc09f1ad502a60548d6a814b02946b5441b883635da207c40f1aed104e2098d7688f735dc23d8d7888ff35dc6bc847f1ad511f66bb847d1af112166bb84851ad512066bc84811ad502de05b8d6a875b0eb46ba40b9817235aa112c2251ae1089e1138d70939f370c6be47898f123602211c4231aed1e0e3c18d808eff1dfc6c0476d8eda36023b9c7731b011dde3bb8d80859b1d5c07e836505990e8e1d18d748247048c6b64127824e35b2165c75706ca0b2a167c75701fa0b3a168c0fd06ca1d5c1684389871235d21ccc3991ae90b066c082c11ae90afe6ba82bf1ad90e5e1cb8d74858b36041628d74873f0e7c6ba4395872a35d21d0c3a11ae904860908d6c871f0e3c6ba488b9116360a0bfcd751ade05fc6b544839aee120c6b54037806e35aa017c02f1ad500e66b580391aed107e20f8d76859303f41b282c8848f0854186824687c7360c1f18d6e87ab360c1ea8d748e03360c3808d788df7360c37d8d7c939b37146be43d39ade0f4c6ba43dd9ae60f746b740cf9ade033c6b543c99ae60f246ba425d9aea09746b846fd9afa1bf46bc40d59ade03546bc40d39af2034c6b542619aea09846b5425f9ae2097c6b5488d911a360a3a6c74d1afd1d4e3a98d7e8eab) (ReplayFast.packedGroup 6 0x89c6e5805b003a005c36986d5178e2ee42eb839d073212445d18419057604ca1cdc28104da18dc4ea83d71782136423b8667177219c426b8bc3177e213471d85d7073612442298df289b30f5c5e086370c5e13645dc84190822135c2678bbd176a2efc5db86c50cd616ec2a185a10dde1d6226cc63713aa1b445e383a507360e846f98ba3002e007415d812887af19bc26c83d7177211e6332866308da11d42ad86cf148a13ac2768bbf08f22f1443187c3104620842ed85d316862ef420f808b1bee2e4408783a11745156e23a8663178e203c36f8b910ab629140438b43073e2e8c06082bb02f9156e27284eb0c5e0fe223cc5a30fa211e4332866f0c6e18bc3678a4509ca0a3c27586c90e0a2ed44348bc30ab619b43acc5ed12a62674497842b00862b2a367c089010e2e445a1828304e20e92334c28f01c1171601c84228a1b109c5da8acb0ade2f0c16e8569177a2eec27c89d70f3e2f0433486f30de220b443287eb178e1c9439785c50eb21b4436686cf0c5a1e744ae8999134226ac49289410a1e14340168408905b2f0c5dd8bc50e56193c361863d1b8d1e7e33d879f0e160a3c52281a503362c545a185b10b9e185a3cfcbc3177a2eec43d886f178a2f1c39587590e2e1e143178dc687ab2d0c2e5819b032e07fc5228b15178216c443d886f0f66064c5e28bc717861efc16e83d517761cac2d3879f0ad22ed23cfc66d105a1e7c3ed899b133a269a447c427107b115c56983f487ab2d0c1ea8bbc905b0a3c383821101c107fe2e58acb1686066c52280dd014a2e4436981ff178d0f56083875907930b1c09643bf84a20964246838508a6372a0ffc6ed032e067c58a8bbf0b62219426b86f103260f042258487034f2b4c71141759bee146c097415b82ea09d441681a703fe0f545e18ad105b60efc48c891d1356255c47188e1079225c40be8b17168a050c0ad43c987aa2f0c104819d036606bc5a28bdf149a0624147828101b22f945cd84d70daa2f4a0ffc20703fe0a8c1588ba0834f081c0fb82b705962eaa0bac20704161ed43c98ad1105a039c0ff817517560adc0d382b107922f0c07a835712e22fac0d78849149a0a3c5f241a795a203cc5d082a305260f244b88bb3178606741a58b4517d60e744198bec82eb081c10587b50f262b4441680e703ee0b2c0ba80f317420a8c1e48971178606740d78b45149a0e8c1478bed107a2f920bac275040e07fc15883c917860b6c4478b17034e05f41de8b45123224740a189ab12ae238c470815b82ea15ec0ad488f86ae25c45f5819d10662d141d18bec905b081c0fb82cf05762eaa3c6c9a511b51d5e3c68d80860735fc6bd83031ad906e66bc8d7b037235b2346c68d1ad90e2e6bd8d7f071635e237ace611afd0d9641683650de902d66bf80b51af9144e6b685131ae9124e6ba888f1ad90ffe4168493113502ee6c18d7f1afa02ec6bd4221844235c21ebc3ff0eae0f5a2eec82d0bb9352676b8d729a7f38b46c04ceb9d2a35da5f0cd6f1b062f846b94cc79afa3a746b84cc59b0635cc6be8ea31ae132966bb8d811ad63c2c6ba45399b023c146bb41b7836e35fa0c1c757105a35fc29c81828d2714e43498493105a3bc2391c4930d261c8c4168f06994735d46be8d731e1236023bec82d0a72124c3be4c598a7220b42498eb6862b0c546bf4c559aaa35fa629cd771dde360207ec75701fa3162620cd731b063b3c6bf479b9ae635fc3cd8d7c85f735c417d8d7297cf36046bf8d831da635f209bcd731afe360409b8d8297b73a9c6b740038a72124c00141dd83ba35fa186c5390e460c344168e0896c335bc7408d78886335ec2188d76879f36046ba83cf1add2cf61ff85391cbd2cee6bf8e2f1ae52cde7058d809647360c6b98d7d1d1e35ba58fcceb1b052ba66bd8d811c8235da56ece531ae5209672a8d728c3735d47188d72807735b46bc803b1aed065629c8195105a124c30d41bd837a35ba0e0c1c11add05f66b78d7502fa35b20c4cd6d1aea06246b5411d823a35b20bdcd6f1ada05ec6b54617905a124c0ca86168c2714e441684930c2518660ca8539105a124c30c4615905a1d5c1b28824831f065407e8365031d064e29c819509261852040c0fd06ca02040c9418d832a03f4040818c8c13360c3048d6e8c0b35ec3028d6e8c0735ec3018d828397072c6b7486f90de360a432c8651b05208e41683650eae208a415c3650eae20aa413c82d06ca209a410c82d0eae20821cec39d1ae906166b681851ad5061e6ba81871ad520566c188151ae9204e6c088131b0522066be8d751bd235ca02dc05b1ae1016602c8d7080af015c6b5405380a635aa180cd71060235d217fcd7505fe35c217bcd7505ee35ca17ccd7505f235ca17ecd7305fa35c2056c0ad1ad50e961d28d7487370e6c6ba40a7814e35aa055c0ab1ad5148e6c085231ad91e063c08d808ef71dec6c047718ee2360229bc3ff0eae03f429b456b8ad635ea2b4c5691af514866b685211aed04960928d6c8a5b14e41ff87570a5914c63ab853901fa14c2297c0fd0a720ffc29745119aee14446bd45358a720ffc07e87570a69147e6bb851f1b010ea61d48d748f7b14e4391882d0f791ed641687570e461ed23ddc82d0eae14e43dd486b90d6360a43bc8771b051ece4408d828eeb1dd46c047798ef236023b7c76f1b01))))) (q (q (q (ReplayFast.packedGroup 6 0x49c22343ff8de6183a1eac17b01660e8600e812a87372efc5e084af176e12ec52280ad15950ae635b8dc6824b177c06c81251771048e56581ff05722ee41cd8123177d0e6e56581ff057207140e085690b920e6c5a141278cfa049a1cdcacb177603d462b80e70a621b3a1ccc7b3024f049c5e142b9977200fc5da849f093a2f045df828f05721084330870b0f66183c2b08bc285732ed4214860f07f619d41ff41ff97722b2c01f84e309be065c0ff8277977a100420f41ff89c62efc56581970aba13945e080d501a2137c5dc803f08ee14642108665073209c41cd40d98bbe02b452281b103a6176422584b701b22ed20f8c7190b3902b605684ce833f01244fe40ad8bbe11b40cf8bbd007e02b42ec81e99686041c0d2c0e7025502b62ef846d0159067e5dc85d10159065e5da8bbf0992137c26e8bb9148a2f040d8804109ae16f45da8437032e26044aa83a0832f09ec4648477019105261d28089172104ee308886f09322f02093c559177504965df8bb502472eec2a9810188de366a056c0ad176a2efc5dc844b01b32eec2a980d7890e366a056c457177e02fc022803f0aba127425a8bb91782112c05680a3013202940e78b9102ae16d403d846b1162331c4cf804f12e623bc2438ae90cb2095c34386e104362014057c2eb075902b65df849d1772112c246409b8576046a022c0c7148a02b40248bb5008a2efc0cf849d16862ee405780a2808b031c522809b015e011204dc0c7148a02b40248bb5007e026c5dc8495176e16b406b82b9177a03642e4861681b300fc0638a45015a01245da809b177212545db85ad0106035c15c8bbd17761ecc43d8bc3178a1cac329889a81af2ee423884790841026e0638a45013602be06380dd148902b606e80ad177e067c5a180a31772128c3348bc0815b03743348044813701142e580a3014a2d0c5c88197162a16c430b83d510de0e045e34045807e2f0402285ad010614345da849f1772172c051861703fd020e09a819301ce17242e7812a808b2f045db855b093212ac2d78bb9176a172c0c9850c807f06945df8083008a2ed4023803f0362067c5228b4301b2026a01fc03f1bee020c01a847109162ee201fc045176a020c0d28bbf007e2e8c0858105177a2d0c2ea84171ba606ec52284a509622ee45db80af0896122201fc045176a011c04181a503d202b45a181d3020e2ef420b803f013e11bc5dc40ad83d201145da8083034a2efc0568bb9094a29140dd8dd2815b011c057803f0825011604181a5177e12dc24e84b5148a2ee45e0804513fa027a041c1270106048c5d182d5024a2ef441680d7034a2efc09d85bb11be24844ac83a08107049c41680d7034a2efc0a48bb50106034405780ad148a2ee45c8804104ee16f4465892112b217bc2d08bb70daa13745e04083905a05245da8445086e049c06b802713ae00fc0f481e517462e4408581011ba606ec522808901062ee420384c9124a2edc4d08067113200520a4c82d034a109c2b888db03e2010c093882d01ae06945df8bbb1ba6167c0a481bb148a23842f7895312aa26744c088dd119209dc29b877917460b540a045378baa020452285370b2225745c8839f123925760448491177109de05680c904ee2e42470c5d50b7e16f45e38bb90ee202bc040895c91b7109c41681a50af119c6470801483e306945df81f10b7a16ec33841f1905a035c0d28bbf03e20e862f7859f177507c6021882d01ae254c4ce88dd125e10ac0f88140824f035c0d28b4303a601140688127020e04140b88bbd174607a401f841b082e2ee40458b9107422f1c1fb84e50b831b445e04127834a035c0e980d1105a37dc093857109aa236a093c0d7034a2efc5a185c1105a049c5d182d51776167c2f78953133a237409d48e19b762262416c1a5177e135e2a98bba81af06945df819f1686035c09a8547024a2ef206bc1a5177e067c5a181b1148a026c02284d7099e13945dc80d717820a0436a8b9089af06945df81b1148a135c5dc84d507ed156e5e08bb7178a1a541e044d7834a2efc0cf8b430362291404d83f708ee10da0d2c1a509ae13a427183f689af135c0d280dd1059135e0d284d7177a00d404d8107168506964168a45034a2c540cd8b430292173c26b8bbd018200d405780ad0216063c5dc8b9117460e8c36f8bc689af20b42e484d70ad2374c5da83f70ab62384522819b168605240c680af015a2ee45c884a109c21b545e0495d8746247615d8ba291c3011427180e101ba0a3c04f8bc1093e2ee22adc4d70ad20fdc4168035024a2d0c0cd8a4501ba138a26bc5c9105a156c09a8035024a2d0c0cd8197148a2c542d8819309ae236e23b8bb8905b236c4168039006a23845de85c9123a14bc29a8c57177606f43678b42923b23845de88db148a18343028569176a128444d83f717722b4c471c44b08d5238646d882d006a041c5a181bd1ba5236e0e28dd2913715a41fd482d948a030c522860d0f3a2ee40438b43037a2c540358bb709b62ed43cfc55717751e7626584d107ed1b3e082855917461de45e1455b8ab600e46fb8acb026a374c0e281bd148a2d0c08380870ce32ef420d8bb88ab72efc2ad8bbd0a8e2b2a2adcbbf082e2ed4276c55d159513665e086370c5e20643b786f30dde2f0c362884d07af132c5df43999722096c12c863713aa) (ReplayFast.packedGroup 6 0x237c38a815712421d744ac89930bde25ec0d8839a829300fc13b8bb51776155c28e813901b2048c5dc80450f221e4c2bc860d0282138c522819b168605240c441418ca60fd209cc0d9027221944308bbf178605042af8aca8283036409c886310ca048c0228141087e13ba0a0c0d9027221845658865008a065c213857882732b2c02281410c162efc0918bb90b7a2f142d185ed12a62674497813917860e84336804308590e86022843f1769050609c8bc3008a2b2c2b0855f176a2efc26d84e70ab504e606c804510d221ac2ad814101b221a42ad845710d62efc3c8880502462ee4022842709ea02fc09c840108062ef43b884ed0f5e1c4456581ff0eba06a44c9897b073722dc03d4139978a2eec06c88691782048c5dc866b10d62efc2d185bd008a153c3ac40d982462ee40228bc702722efc06c8bb5159600fc2ae839b0742108431786d10af20fd45e087af09ca180443a8a45178a06c45b043a1873603645da8acb02722efc2ae812317722f1c2bc83a110ea17021d0c139177e0e6c06c8bb5159615740918bb9178e100c5dd85790f5e123c38889d7178a1ccc36f86d708ee203c5c8862d04ce257c4c888f3073b013c10c4277976a048c13b8bb887372f1c4038bc702722efc41b8bc301b22ed4565855d10622f1441d8bc10f4a0e741cd86b6873b03641fb439b978e04e45df8831178a20ec5e08acb008a13942d98a45100606c41ccc97103a90d5e06880b885ab162429a429383e608620b9c99f12b618b206cc04502462ee45e386d11782036409c8bbf09d6291456581b103a60a4c40781731786157c21f4173808a180443a817317890a4e0bf827b88ee10ba0b9ca45159606c40228b610f410366022812317722f1c3688bc109d6291436f8b91050619ec09c8bbf13aa20c441b880b100e1c145e28bc30d4e1ac406c8acb03a600fc0bf847708f210943b586428283065c5654139808a04e45e0813f89c2139c1fb4139978e048c3688bb8824701140918bc1027204fc5e3883b0f3a2efa09fc1730272048c5e085d70f86050409f8bbf109a2f0c410877282e704e40918bc1008a2f142ad884707ad05062eb81390f8604fc5df8141104e05cc09c87c3027e09ec14983f70b661fe435e4293962a2efc022829284f705cc58a813902462f043e1813f177e175c02289d504f61bbc41084d90c861ab41fa829389aa29140d581d4827f16bc09f427b8f86175c09c8123178221345e188210ed105ce3e18ba3027216dc09f8bbf02821ff41a58357175a0a4c5cf41418272048c5e0884d17861f0c2eb8bbb10421dc43d2853b177904fe09c8045099613445db8bb5111e0fd43fc8652827725943164139959604e45e1813b008a182c2bc8045159604e45e1843f027701142af8561177e13445da41398246011409c813b177e132c43b855a8277135c565413995960114305848f177e04ec5da819709aa10dc2b68bb7148a2ef42d081b1008216ec28585f1027e04e209dc0450c162efc56581231782010c09d84cf089629140d881d30bb205042fa857b0be5050613d866b12a625544ce8981125e23242158491019104ee5e0866b008a182c5df8bb70ab616844308bc70b7e17b44a9899d125e10b2092cbbf148a011456581b103a6049c5d1813b0ee22ef42dd81250bde04fe46f892112b104ee4ea882910420e740bf83a50f962e4412c8226824f0e8c4148772824b042c16a813e8247011426984cd07ed03fe280857081b306c456540d7805a103204fc09f0132008a056c71b03e101c631c8dc680c3039c07a4045959602b45dc8061176e01145df849d02490116565804500e2049c0388bbd015a2ee45658045007e291402080c309422ed45dd84f90a8215bc5e182dd01ae2c540de8b431e4a041c1d040d78b5213fc0a0878d127d01c60308bb7015a2ee456580450246172452284a1094e2ed45e083990ad101860568bb9159601144eb89d50936126424b849508b611645228bc1177e2ed45698049038a070433d89fd162a2d0c030807101ae17242b48447082a036407f8103020a13ec00a8ba30a6222743bf87831322190c5e388f30d020e1436f821881b312545da849b148a012424c8bc10cf6125c5df8569088e071458a81c11686050c2e3828f0a5605cc472892113521c2c09d887b0f662f1c5e28bc3101a1e543ed40d7959601145dc8497177e126c0938a44815b12ac56580d908962efc2d6846b15a60fec06c8bbf0b96112c0568bbd1776150406b439998b20e620f4c5d70919049e565803f177a07040f440ad8ba202b452281270736103c25c8bb7096612c4035845b17822efc58a8ad30b62184c43d86c908a2121a25cc39b081e12d62e883ff8896121a1cdc0ad148a030c0938bb5096e10a42568bbf09062edc2d6846b059f2b4c1fd4127815a049c1678bbf0c0a29142b48bb5095a2edc2258a450ad22ed42568bb709722f0423586b311350b3e0568a4509620ffa056c0ad024f011456540ad815a0e6c14784b50a3614640938bbf0382183c5a18acb0e1604140fe820f059e2e8a093c127176a12a41ffcbb701b22b2a1cdc4b517820ffc1cd44b5824e2ed43cf8aca824f103c056c127177e2b2c05684ab976e127e22d844595a60ff2093c127176a10a4307856b17762f0c473872b07ee0fec5e2872315a5049e56580490ad2)) (q (ReplayFast.packedGroup 6 0x135c3d483ab1b920c24111445988da39a407385d90a720ad422c87a909af179c09a849d82d62b1222cc0e901c60eac6e482eb0612087c14e826304ba23f410989a103c224d407881cf0bce031425f43a18f161e2422c86411032008c15a80e686231284188878b08b218cc32084e500450c462e584a110d6221472186330c820ff4272844b004616740a7815302660ad41d5419789ce103c20884d70742065c435888509420c442098023093a014c05580a900aa372412b830b05e62fc224ec31109ce104c01181970b96127421744e7881e10441d084a109ae065c4358e430c661392270c5cb09c113962e583fd09c3112c2d68e68832f0e8426b848f032e1384571853b15bd13862a0854718e913662f38e2a89af065c6cd84d715ce150463c44d78a9a14fc56f44d38e2e1e843c544b98d760d8a255c48d01511286409871d1c851276229848c892b0bac1d5447988a61214029859c88b3114c3c587890e3a175c2ce848d00a50e861d08d9a8877038c072812e887325c407d442d851a1c2a1d0c42f0bca0e840cb8ae30a8231d2215c5b107350e862e5842f074218cc1df8d9a87af1f4c68643bf98b20ff21d0c5cb085e1044207878b0ade177462c85b107410e96147828301650e8633e839b0f7a1bd21cdc2e701f50c4621781970822103c3208e430f160c441cd89f30ade27bc2a089c68737075c01085e50bd61e943d6837381ee03d415889708623076431a863f03b62064435886910c2095c4f989f713be1bc425d82150d860a1c4dd42778f56084a0cfc64f0d81065e208840f13e2067c0cb84d109a611fc21c847d086e31ec63e884d10761bbc429884718fe320c62e8c8105d21f0c3de882709e20e441c2825917e9065e0cf840f0822065c13b85e518f6172c62c86130b0a16bc6408311069f1f4c22243118e2e209c72142778876065c0cf840f08220d3c13b878b0ade0c443798c7c862331ec2f585d70e16209c1478289051a1f340ea8ba518ba316c1888970869f1e24641856f0f5a31ec41f8831107631746408c7d051a0f9c1a7835101f509de38e81a98bae209a0cfc411081e067c3c5878918fe1c5c40c842f07360dcc63e85d70352317443382768737218c13b437398f6219413bcc810e5631ca0cfc40f033e175c40c886b10da21a463d8c5d18fa10bc0d4c4af09763194535844b091a02940518bf506e62d8a0cfc7ab0f42123c33e8411081e390c641863d0c661c7438f842f032e06a42e5888510ee1ecc62e819f06d60ddc22585ad18b62d8c0a8859c8353320c63d85e7035209dc4418c5d06ea0dac1bb8bf518b62d8c14185d901621c1c246826f0896087c3644277990239c41ef82a30fb230f436181b983be0ac20d4c87910ea317463e836b06ee12bc62d8b6318ca17640a8844b0b6616720cfcc7d190218cc31e83a118c9065e13b840f13e2065c0cf82dd0de606e463e828f05121c241418a6b17ea0efc04285d916c5067e20782770736065c20881a9074a31ec2f185e10bca20643d48e4318ba1c740cf848d0b1e17646e483ab07ae31f425d8a6b08070124200c28101b50f5e40c8c8310ea0a0c64087070f7e20444d689a513461f7c1848329043e2e920cfc44b18ca12c42578a6b033e31f21d2c1a90b9612342c184510896184c632881910ee1ecc7218c8118fa18cc1d0c6950d810e6e1cd85e718f6172c0c982d98b06123213bc413081e09dc1cd82d9031204c21cdc19705ba1bcc0dc8c7d051a0a3c5708c5d035e29aa13bc40f032e104420982771b350b7624788190f1109de0bf827705ba04b213bc17f04ee0154029809914d60e6c40c85e50de606e463d8c7d0efa0a24632806d17490e6e7218dc907621c7418483ca85bb06a40bf825104c2099c0dc868710321e843d483ab0e260394175829f120225ec47a804f04390b6609a8ae084ef05fc05980cf037220640ffc7a91b9106e6379870b18f906a63c5878918fe1c5c0cdc7991031065e33e867b0f1231f43798818824f1a1c12b82f3043904961f78505005a101a091c6530ea1010e3448826807f04e406c80451776010c0918bbf007e174c0928bc30aa22134421851d17822f1456584eb0f86291430a81b11b81049601f8123177e010c5dd856d0aa62b2a01fc13901b204945e18acb007e049a0a4c17b03a5049e073812b025e176c093413d81ce04ba092cbbb02462efc5de853b0f2215ca091c043177603640918bb9008a173426d84e709d2156c52287c3024a15a4306856f177a2b2c5e185c309f201040cd82dd1686052428789411356236409e41498272036430a875b07462e8a092c043008a136c273855b01b22eec09c8acb0ab215045e18bbd0ee21ec43a4868c80872b2c5da8bbb0272011401f855704ee14740dc8149178a010c5e1857910821e4c5e084e10281010e5dd85a7007e09dc5da80430aae04e406c80450ad62efc4238bc10cf2065c0a084e50249065e09c87370f6a0b9c5cf4149807e09dc5da8bbb0aae146c28e865d0a0201140dc813901b2201409187d10f8618540a48bc30ad62efc0cb87110eba264c4c5897b133e22dc4d888570dda13d427780bf03fe115c0d4807a832f2eec5da8557007e09dc09c851d008a06e406c87c30c2a05245e1856b177e167c0918bb90b7a146c32e8501008620143a48141173e115c16c813d01f6) (ReplayFast.packedGroup 6 0x3c8c14f411181ca00a40b8811111a625ec46185a3809a16a2275c05d0ac2183407287130bda10cc6cd82b3082211b421384eb0906121430285f108b61bc4383866908d6058c2d685a301f60a8414d88fd134224d42608e7d017e156a334cd9b081e340c2a08cfe8c1b07dc10382c88be32b4c23c85f08c0b1c4c20985c10af60c7414d45f1804239a438e8e7889d703943898427005213ac0b8804d0186076c04788c1118e264448b88d111fe24f408d829b053e151c2e084bf003a116c25545a38c8e0a8c3ec85a30ab214da2f6c05d1b36158406381350bce10cc159846d01ca17b428b84850bc2064c2d685f08beb116c51145ed80ba0acc6cd856101ca109c2f68713018e04d42f3843308da05ac24184850be2115c25f8933133e23ec14d82a1054603ec07b81651cd211ac2f9c6cb194517c606384450de2116c5798a23051e1c1a2f6c0c7026a179c236816d0a2e12142f081930b0e16b40c783fd1586178e22d8ad28bc328ac0518ac48a2f00a40268e7f0a2d171e23686f1097915866cd805d058e171c209840f0ac2039c0a745618826103c06380e709f204ac12b80a3016226e42b045c78826103c2e385dd82f606922e3c0e70b8d091612182450425171e02e82c70566104c207812b0b8205a407a87130b8e0a6417689708b8f23f44d088bf08da030c2e1c25b0125170615082a30b7725c407945a98186023a2d1c6470e260bb43ec88ab0531053e2f3812b0bb2053c0c880230b0e05440ed819305e627ea2d0c5ad032515ee27c856b809e049a2b0c14f0045156e1ef83988a7f1f441e045378e2603ec07a82a101c6282229ac3851575143e3e9885a8a1b096c379880b09f71b9c31286e889f3076c02a8022832f065c4f044eb82e200a407282f300a2095414f80971c0223f2273c6f30bd61312270c17f03a5135602686c689570bcc1c284aa89a3062409942dd856a0b7225cc921123d12ae17582f305da09046f9447988d20ff222cc5b507f90c3648b897e832f1f34185405d832e104c207845900b9053e2ec80a9029e06420a9c5d908a612aa02ec42f02a6065c2088413081e0174721878b0bae206433e8d9b061a11e43de810a88f3179437982070e1604f425c842b8856184a085c6f5036e112c2d9846b0fed017602e88190ed2175c38b8633085e065c209840f027a366c3cc85e508f2184c585810b1a8d11e62f2879907fa1df42d984690fa6357a1c9c48308f239a41c9405d80ba366a24ec3cb02fe073a1c9cca50b3a0bdc0af815480bb103c3c4867d0c6610441c9842f02a60174273830d093a0ff225ccd4502162c2224ec44b073603dc0b284e11cd2176424e405d885e19040a9841300de12e402e802289731344225815300de103c3c4867d0e1e10441c9842f084e138426a83ab1b920bac24e84b90fe611ac50c44b988ae11b473886ed050613ac38384b8893b039c0b289711cd2179c09a849d0a7113ae07182a1053a2f8447e85e7134224d425e44d5881e10441c984d109c2039c07480e30896054c037842f0e2e1c3c21385d91cd205942d98e710dda1354246817e89ab176422b846d0bce063425e80b1126624d41d4899f13420bac46688fb12d21a1c14e82a1104a11a2269c04901b5134631983fc8157172c0c9405d8156114c246858f0bb20eac02e88cc815702a40558dc887271c743658e42861b0ab415387bc85d31fdc3a9422385d6233410bc68704b208720a9cd9b032e134c15a82230822103c23681530f161e24387871705461f542178799100a17943798855136226d44cf899112e6261459b873c82a70e4c0cb84d3056a03941118411081e11b421382e902a6390c2738dc9075618cc387871d0e2e0b9c17582a3053a23f44d0893501f610bc1fe814d0bca115c18484bf0186099a0a9c2e90cfa1e441c9819709a60ad407282230822104c2368427100a175c365876909d613442f286f302a6085c15187bd061a081c3858adb020a2d7a10bc4d509fd054e37982f10d0e054c42e8855064a0ca427d897b12020a7431386e112fa25d44a889a1127623c426284f9042d13ee3438979127223d437384c509f3086c1288259017e012c05941538d0e26c44db899f12f625cc49c86e7098a094412c80bf074e02cc0a9830889ab1bbc3eb84f910a9134626884d503a50ba633e82230822103c23683b305d2139c3de880509f610ba27fc1db0c9e0e1432144fb8f22109c2f286f310ba13e64db897b127212f4276c4570de90e4e0cb84d3056a088c208840f09da0e4c3c482e909cd13b62ec819709a60ad411184eb02fe13b426882d985b2184a276c4d3032e0ad411185d909d605fc207842f0bca12342cb858308961bd43ea87fd1c5113ae2f483bb026a2bb4274c61909a1139e3c48e430cfa1ef438b4223832e103c11182dd056a1396073817489af1bb437244d3881e104c09e44a182a20c12111c40f0822065c2098427085e10d421982230942135c3c444a189a60a8c3898791027a0ad440c8e430c660ff422b84690c8e1f6411b873d130e25ec4b686f10d490e863198e4286230a8c0eb82b113d5088e2698c5309420c441d082231c86135e40c8459856a04f2111c7ab18a60a8c38986330c821da41fe8457089611640118479044604cc2ec814f0b39088e15a82230b3a053c0a984d70f520eaa111c58f0bb2))) (q (q (ReplayFast.packedGroup 6 0x31c186818902661bd415982d109f2115c25f8933133e23bc47d839311021fdc07c81b702be02b20f8c65301de0b440f8430d8cb211b4073857b09f223e418688b883e303b446d81f08b531c5432c82b711720bcc2d4897691eb0f2c0e848c991921fac3d48e7091cb23942ec8413081e0692472c14f11c3123446fc44b0de9237637987970bca356246dc6890b39236614380e091a31ea471d48c98de6179450648c78f52074a45ec977115726444af4197832e076a31fcf23122106463f5819e82b7176424685990321053e02e8d9b0f2a10d4209840f01ce04f4349814f0fbe179c455848509f222f404f80e1051e0a1c31f8635142a056c0c985af046a1b0a45ec0c70bce2abc0c985ad093e2a2a455c5e7018a22ac2e588b381ba2aba3efc0e70fbd22ae2f3848d0b06114c0c98a150045053e02e8d9b081e104c09e82b301ce1e5438a865908da203c3af8993131a25ec4d0897911fa363c08884f9029e1e7a450c1db1b65065e12b82f3032e279a44dc9a1116522662da846a9123179c09a81931601220615088810559171e2f385c691030bc414c486382fa04b242ec2ad0fde310442dc6330ea9025606280948cdb19b42604841818a20ee0b5808e85a3193c23c42cd859a07e416841f1804203b407781f10c8520de0b382ac904b02b4321480d85420d623efc17d02551e7e4b880f48eb30adc072802902e2141c04786e79c96046a349c67d05c61ee2334c06f143227b22f0c251045e13a60ed822680bb017421742c184323a2c34e40f192e2074202ec0f10822103c23684270cd2120c3ac86e70de6366c02e845b0d061c2473e8935134225a416086930de90b0622d85e50ca61c5c5098d070c8634fc23582370b662cea02ec40f082203c43ac86e71b3619a402e82c7090a13a42768669082203c438b84ff0d0e103c3ac86e71b3617943298433086a1bcc02e82c1058a104c2368427097a24cc4cf88ef0d2a09143fb879f074a2cec36143a5874a1c2a274c5e502d205fc06384e9026a17823cfc0f108221c5c27f868708da103c3ac86e71b36179421386f3097a24cc4cf88ef0d2a1fdc00f8b3b09e11d663348485090603c438b8411081e11b421385ed1b36194c3cf845b0de21d643d0878b03b6190c3ef880d104a20b618a846a904b340c2a28d0a901b19a4236840f082203c42f684270e2e1e7c2428d9b0ca6116c3ac87a10f0a218c6e347df8de21a0c22d84bd126624d44cf89a112e625a4752861d0d3e1a6c11b87d116751e2e0278257024e20bc27d47598de21794384875904ae076c321868f104e1e2a3cfc71709fe013c12b812711e226844ba84fb0f3b1bcc5f345ed8e2e201440585ec8cd303c438b805d0822103c2368427009a030c33482c70dce00a43798d9b0ca617942628933133e22f4048825903b613fc321845b0e121144246857f0b9611ac6834669818603c438b805d05661044207846d084e096c334845b0de21304499899f12e6143427d87a1100a1e123c6c99f12e51e2e6878c591ab91d6627d86c709791c163f58dc68dd30a0c38546e78e2e1e8440c87848cd734f42a0866a8d9f172c62c46c792fa1ac64a8893a8cd31c5c32784ff00a20bcc09388f111e626844c8897511fe14343d087eb0f0a1d3440282a11b1e189c14c45ed8f421e122b0c7f7078103c6078842e82231c4c1518e06820f05bc060809281e317b42b0805d05661044209871301ca04440788483090a05fc083897105460a6c480897b11ea22dc1c9826700aa02cc05f84f90be2116c5ed43938d0e1a52083c05d0bda0444078817f0ac2039438982b308da109c08386470d061bc422d839305461f6411b829b1d121a721c9c3cb0726130425e80bf0bbe07421c9c933126a267c4d088fb12d20a6c1508adc820f01742f68111058a0b04078856101ca10cc21a82b3020e24044bd88f515a61214241805d05820b1421984350822104c62985f109f21a1c34a83cb048a220423c8485072503c633480f10d4f112c235861b8afe123226ac71305360a7c15082a305d60f2c1ae40f18cd210d407884d513fa116c27545c185d6233414f8685112113ae3788af289ab03c433480c30be9041e389829b053e0a8415182eb079609141ac40f180ba044416082c50ac203942f68433086a366c1598411081e11b421381070906121426a85f108b61a0c37884eb12e2058c07882a308d631142a08c4689d7191c38984eb126624d44cf89a111f625a414d829f0d360a8415182eb0c3513560bf8713082613e42e08687053624044bd88f509aa1a54352c3cb12e2072a34ac04f1c211356067809f03ae084a083c5611b36039438985ed086a0174159840f08da109c02680c30cd2116c08386950896000c23584d502c623b226ac04d0186041c07288fd120226844bd8935114212fc26a8553140d1a5622d80c3150e27f43788d02820f00a42a38107097e19b6733808e8cd3030c02685611b36039438985ed00ba0acc569866902ae25c4151829b120225ec45b83fd08ae000c03b4669822217b421a8445089612342e585d9039a073c1e980da89d7130425e80bf0bbe17943d481d4822311b402e82b31b3610cc2b084eb02221214241860d01ca1c4c2088413081e19a42f8845b0de21c1c579846b0b5a19ae57f8b030a762c22334c4f90af60bcc302c8f30b53) (ReplayFast.packedGroup 6 0x174212496d846a25b2412c0571049207632e881c871f06241c745178182145a4e6c5071b391d9632c876485bb0acc16e48e991d2239a05ac64f01690c3632c830c92a719744a948bd81ca22f2286c4750a19143e323850e8bdb203c2f640d787de035a03fc68700fd22e632c88b888930a0c4e643f187e21122206c3ef0819102e1f7840a93ab00ac6fd440787de101a202c3ef0809085e0288216938f095c55d422583b608920f0c1d703c107b60ec81ec844f076c11349bb9c8e046a4dcc047025526de15b8762935b076c02c8db293570edc1c149a78a3a15ca4cec5d10bae1e124cdc67d0f752666060807493170aec14d48f1924a26844788694930b194c38b87a51b8d26060b481a492e71f9c3fa859c92db1a1402782f31e220a7a4b4c6410045209600f80531049259602782f104620a7403e8901116f25ec45b48fd80c21c5432e80e5057600b42048925134223f4476495f82b2031c03d430d8d061bbc186495d82d604523b2c797100e1d92489c05d0322122c489482d903220b24adc6ef0dc12556289812c92a71c5428582bb0ecd1046208862c85d3193c17448a9915200524a5c9a112d122ae455862c927336ec47e481d87de140c40e8e6f080924a61f7802d0ce204920c8c1911227132437a49059cd213f4076859c91f70a740ed838500aa099c6f248c98cb60fbc38a8797100e140c3ae8dcf080922f617682b5052d229e28085728177193c05d482d858e1e22076c035030a03b40954703920a229c2044411917a1b8215ccd5d1aca210c6b3419180ba104438b8191057219ec38187070f42082422386531b8e21ec37a844b090e17442b942b988220ae43d0865303221c5c37a866b889620b215cc05d05720644209866b0de2179402e84130ba2121c22587ed88b6341a209c5cb090e160c30942b980ba1fb420887a500ba232437a4191882201740c8867b05722cf4104870b17cd0ae620887a50322193c38b82b90de90646208805d11f61fb402e81910dea112c24385d70cd61e84209466b8de6179433585c691f701743f684110f4a193c38b805d11be371c3f387eb0fee1bcc37a844b0d7e121c2c785d70f0a18ec47d8055123e0c146f948fb84620bc41848bb091c324cc26248df88a21d5c2eb848691bb121c2cb882691b70acc3b148c98896121c2e585728823104402e86f51187112c24388918afe11aa0c8c5cb090e160c228844b0c2606422e3c6f30bca3512208c41100ba171c3f6c5d10cdb237c24345c7806a1bd422585c7090d0f563f587af11110e3e01a886307aa0e3c0e945c78bb20692209c7eb11111046327871500ba196c1f7846d0a16039415d80d7124a24a44d0897b11fa264c14d87630ece0a843c88807081f1fac3aa405d80ba10ba18dc991131e1d7a113c055070a097c11d8dca829f20543e7410b933e262a057c387122625e202ec05d0cb211b42138715029e039415d810b0d061bc46cd82270052116c061804d11b6145c260866d126605a44cf897311f63a9448886e5053e20143d48251015d089e02e814f084e039415d810b1b36141c21986f10d061c5432c8413081e11b422d88db11de089c6ff8993131a25ec4d08979127223f475289110b8e0a7c40287a902fe02ba113c46d0cb21bc422d88db11de1214241850701ca0aec38a822702fe0c6c1e586f508d616d42d681d1017e033c2608707126634dc6a2899f0aa2262c3b1431b88b61bc43028055016602fc06784c10e0e24cc681899f08d616cc47d831b1a9d089e07282bb0ca6141c34187150cb211b444885c71266267c4b9898b11f624443b1829b0fda1e441508754821701740a782bb01ca1c5432c8411081e11b40858029018601346cd84350a0e23246ff8993131a25ec4d088c311fa024414d829f04a2096415182eb03b60e141208226919311b407282bb0186145c02687590a0e23741e588df091a172c2ec85d7119227f40e948dd81861c5430284ff11c2172c2eb88c913fa2a942f287eb0f5222345548a770e8a0c94531451782d604d428b410b80ba053c15d80e50e2a1964207846d1b36141c0858dff131a268447e829f11ba0b342d489f1127f015425548dd80ba053c15d810b1b361c5407285070cb237fc4c689a111fa0a6c15184270f2a26544a8894b127625c414f82eb05422b4c24283cb09aa0d6450c86b90f620efc46e493b8bce04d42b3410b80ba053c6cd8507090a0aec0728411081e11b4085880f059a16a464184ff0e3220aa085c14f1b36120c242840f00ba0aec283893b08221c5449f810a92831c546e387530f220a843b182f79e060a6a085c3cb0fee0ab44b882d102160d7417b80ac927f039430281db070a13fc02a82671b660bfc16880ac92770b44448492f855a10e2302c39305e2181248fc1db04ce0e1402a8dca923b0bdc0aa49118cb21bcc186c8070dc1053e02e8413081e11b42138d9b061a116c0a788db0fbd23fe1e583ac91f3007405948ef8d06094413386e5009e239611a8293852625fa46dc6f10e2a196440782b7113e25dc4be899112a2263c49d87670ebe151425e414f861a116c4728483029e194c6cd8413084e171c499899f11de1bd4235845901ce03e427c8393055915ee0378e70861b23942428483029e366c02e84110826103c21381f1061a05ec095430d890a120c38a846d0bce)) (q (ReplayFast.packedGroup 6 0x640138033007a1d641aa86e701821e7a1aac8cd01ee0a8415482a712ba2064037835504560894318825d04261bfc3d3867e86ab08e41aa82130dfe1e9c445495d8d06191c3e987990e7a261c77e850f1746115c11783f90c6208aa3acc03b0cc6107429580e5084200cc01380170a022a1c277804d059e033406184750de2116c3ac800317661b9c4668c4704551b9e072825b056a05c4373808c8eb3030c54289fd19f11c8e22d86f10fa61c24697872319f100ee277804d059e1a0c32387130cb200ec20f83fb0862039401482bb0c5e115c2108e19003203d40ab8971018205ac08d88d3116e18b4003807680771964277875912ba0be401d495d95960aec5618ba10542265470b895d08711d6632c84ef059e1a0c06184750de2116c380804d059e191c07282bb15861d6428b8ba1054225c41e589931dfa2b72652c58b08d5328e17283e699032f1449c88bc98f305c47434c7581c636f407349ab901626aa62dc65b07de142c4c589011c363734316898d01ae1b5c4a94c41806a0154133818901792f16016850508152ece061804d045e262403c89bf112a22c2561c71315961e544c582bb1c3626343b14abb919a13a41158017073f04f41cf81a494c7039c58a497b84a2096c406c8cd09d117063f2814e84db0a7c14d82eb10190336027826d059e08d422d86850c8e09b406686f10d3e259c709821904b213be01c85c082ab05e40aa4357863a0a72136cadb0c8e1a1413687d90d2a384c4b38ba5157509b62778adb046a1a14323804f019a09b453183570e0337dc2e0c42105f318bc1fd414f85f2053a1abc6590e26039415d8ba1132626546f5862d1c2e0864006811b022e094412c8169026a0d5a136c4ef15b608d4342804f019a1c4c331841d084214042958019004e00f401c80e504b2086447988f71c263c8c7068967177e2e8c40c806f0b820acc5d989710e0209b41d482eb18b517060378235009e1a1412c821911e639242e0895d02361c040b4826d0759233e09a811289df2b6c3428713119e0a8c17886951c2613ba467c0cd150e107c15d80e515b608d4342804f07f618bc2108e190032009c01c80f504b225c410c816b11e6392408d449381ca0aec30240cd8e260b3c0668647046a31e2066c2cf0d0a0fbc3898647119e197409d81f312f626345e2804f046a086410d825105d603345658ba113463ac41598805076209640c440cd859e1a1402783ef0e26191c467865d027607cc11a82191586259c4bd898d178a0fec326865507ee115c351869f0fa61bb430582590da613d44a980d3019a039c2498c40909f01bc63a44ef84661f6434286471212259c4c1833515761a7439e84570dda213c2774c7f8a0204ba5d5c51d025d233e16786850c8e0fbc389823518fe233c3ec869511e6384c4558967175531fe16782350c8e1c4c63cc45b0d0a0fbc32d86f11586259c34f48cf859e08d40278bc50d0a191c1f7871318f2196c4b08ac30276233c4b381f31746086c10c881900de0bac12883a9075a0acc163816901ca00b4282811a98f30b3c11a8bc50d0a191c1f7871307ee115c32d8ac312ce1a8c5d187d1103201bc3058c75891e2232639c65b02e53196004899098bb046c280857498b7365414e4bc5859e191c5e24c478c620fea083c107012225c405f89069883062401a8128987b14040964bf582de02325f8cdeb07252fae4808dcd08152f96343817291b7140446d4bdf82be05942ce4bdb925a235c0484bc7858e00d40c480230266014c294859c978b013c3898bc387de196c3438adf024d2efe07282b505e60a7a5dec25f01792eee01c84f88e030354308870109e92ee61448228976f01e470a8218976b22ec4cb4bb382d603040464bab9b322e9622b83f69747191c3e986ef0d392e865658dfe973f08d410d4b9b8c0233125b1c5e51d512d863d2875096bf123c3078578968b15c43bc8578968716342c78306967b013c342807d1c2a086a58bc17b02512c5601a84f895c711bc2044ae184fa093a56fc1f302752b6e569846507f12b462068e5d011d257609a895c9597140c5314ac58a3a20b2561c68502e52aee3428eb49553166c4134a878cc62a1a545ce5d0fe12a1e28c841c883f37dc28d841e94d7373c20544ef8c1613ba401c60b0af11fee40185850ff5298e28085071bee107a526c42908de2642522c17b025925e602680c112f128361e981d290770134060883a9413005c450499f8e260a8c4cf4a078b3a1c7c48249fb845e08a24fbc38500aa27c613388a0931703944c549ef8a0210124f5c02b0a0a228e09a88a293cf140409e47418e260a8c3ec8740934b1f4473849a38a0a197415d8dfe93431a0c375415182a2063a4cfc7d50e79264632d8683131f0fbc73184088e0703940168703053925ee3428e1e92c7203c4b1497982de023a4b1c2bd0ecd25863438e1e92af0adc088495180ea01dc117891788ae1b1248ac917122923ae48b88ea802b254400a492b92a224aa316c97b0c59253e4bd8978913b264444e49479322251a490c991131d242e4d0890a912b267c44a43f1933e0fc2465c921119515f64ab857c926326944d1462d92c218b2452c9630c5915f64a7857c87e324c41f84015914a005244ec89d0029225644a801493c308bc120804f0c3e08624efcdf70845275e33184238846) (q (ReplayFast.packedGroup 6 0x13844078d249c4f11bc2b68af50cfa295c32d8427080a37344c98791017e01240708e270de61ebc24787110ec61d74159880f10c605fc0828b769c4f11bc5068ad30cb6101449189331c4e130252bc4d31c9d283637887071a3d139e32d842708de10146e68993125a235c2b6879109ce00ac2458db91a3e1bcc369848f0e2a1d72273c65b084e11bc2028dcd1326248c499856d0f22283405f80cf05160a0427387af091e1c443b1875d056620144078dc90146347c3698c16941b196c213846f080a396c4bb8dcd132624944a5856f0ada295c0638e530de6347c6a289130962143c681822708c21a1c24386e10302202c5064e538f221ebc24783e30e2226dc2704a578ada1e445488aa712261bc43798227091e22e438882610eba1b4c52b4e518cb6109c23784051cb625dc49189330de61c2c216828f1c9e089c34386e11016138406384e69c9f11bc24580c3152139360ed8023089e11aa720c1350d2a24ba295c52b13ad38fe16381289c6b196c2064e33820e2f6e238802b17b516e63f985b89c63055c19d4df180ba37c206fc04901be082c2234e2f8a02141c28289d69c5b00a40664e2b9b9a264c4a94e298ca2333a70aca1900de0d6a708c2bb1d59382e243805c9b3f19643ca82bb1276367c6ff4af9826a2be21e8c2bf07a23722704c67b0e0e08242234e078d0a3882639c3ef18e5256e341895a9c07198c700c039084537ee32d87f1124e1baa454c0e511512aa623b87f1124e13ea0cbc805032e163c5544df3848208a26f8c6630a5637dc212427384e607dc1374db9809a36e26f6c385048225ea6f4c7131155305634186591b012d3e5a7808718293796026868304b23b9a6eec5b50b660d7a6e9c6450ca61f643514dd18b821672210c8070841372e1c288cd1b8b09041154da19b421b9244ec091113a3834314897d0dc92276048889d1181370e12084e89b8309644bd4dbf846601fc12b8def12ea225a6dec5d50a6136ee143824e93171c544c54db7817e031c5af4db385da36726d7c7d112120cea6d6c1cf014207526d5c22f0462247a526c68310162932414c2571816334c1418214904720a42c688229b5305a40e84da78b9a209a6d1c17b0179368630e869e9b3f042c4a1422d8d0a013c116813a9b3b1c5415b829e8c7f18fc14f48db8256236c0944d9985e624fe0ed893e9ae7202c3778d729b2f19e438544219abe10842874d9584820e143644d918b62064a160c04f046a0b026c6c59d05f61a3c450453590161bcc6c784fb048214d26c5c65b08de035c4938ea49ae7095c6b94d898e16081c3dd4d87845e271a6c2c68304ae08d45db4ae38cb62b8a6c1c6390c6e17026c0c71502e535fe70a8074976f013c5db4d7d8c6e18bc30084650d8135ee2ce846307f135c632d846f1ae2225a6bcc251100e29326bbc6470d3535d632283fa9ae708d40278cc69ae3249c06b4d6f858e14744314d6d9bb613126b5c241123d35a6280812a9acf115c1fc4d5f8f261c443ae4d55856638ca6a9c2b310c5351e150835c998f1a1c14986e298f309446e443eb8b5e1ffa1f4c3e9040e0faa42cc23710b12e8615d8ba098b700ec4734bf58f6e08a25f5c40d1767373c3ae4ba59ba210325d0c71501ca00b42858beb053d2d7e0bf80b890071ebc40145dd806a1772467c169119e05fa565c287048d27ee32e871505da27ea561c17d0251266602681591331124e38a8492879b1e5c1e648c5918a025a4f8c055119a27c255dc04d02ae25c40608076949b1bbc37149fb856e203c3b3895d932626346e68e1b12b9268e33184f089a300d416384d092bb0a7c483c00b08151e7e31e867e8eb30ab407d472d8052039406688a307951c061e382e3075519fe3fb864f055a1d4a2ddc16917c1108677e8992883b01340608bf4861f039c2dd4107805610a42388406819b039463c403b80760fbc16786830e26191c32d8e1f124a18b446988ab12ee23040b98967019a0c3c08383fb0c620fdc22b850f0cfe00b42108b5f083a11dc41d441d891e00b402a86e7083a182c37fc5010aed1b9e34186f1112e1a7c12889fa8cff196c0738a6300c200ac23b80f712e210341a989790a022aea210c3ef0d061c4c323865b1c3e2494316899302e6259c62d850b0576254c06b87630da21cb434d430f8c8e1f6411b84ee820f1c4c167803b07de1a0c323865b02e6259c20f830f1c3e249445588c1019a1084531802b08ee01344ea867f04b6041a33fc2c71032144c1aa442180760fbc16786830e26191c32d8e1f124a18b446980cd005a1414526840d08ee107220fcba50a1d1076072841d119a099c40c806f07520eb415981690235107607282b5023605b44b880d1120d0d56466806f07550c3e01d83ef059e1a0c38986470cb6387c492862d1326033456589a314c600ac23b840c83371f6415180e50c8e1c4c4b3896b0842375417a88bd03361cf201dc2cf0d06191c389803b05461f6411b830f083e2a1c218898b08ae240477e86a2861f0b3c01d823705461a0c1aa8663083a14ac072830f0cfe259c2108dd5117a206233fc7d90c8e13be5d286a288431f6415186470e26259c4b58dd505ea0a6c39e82b30f220fec3198786861f1a0c3238799133e0c3c5d143558cb22b0c380403b89de013416780cd0e2600ec5438663083a1084280852b002e) (ReplayFast.packedGroup 6 0x6ce2e884890b22114c225852f01ce008c31a83fc80c7017c33e838912260174223820d0f721de402382030916174403180e7025206ec0bd40638ba214bc2c080eb03260dca02fc389084e017c031846d122601742e581b303aa00b4243844b07fa1c4c322899115a507562ee80e70377364407a41b380c606be245805c8107071407a40638cfa0e240318049088e017c21381af08ea380c04186f31336201c103870b1aa2173441085850c25020e1c4867d0092111c23a80390846199431b862f1c06017c43b888510d61ecc0d98cc91aa22c1c6ab84990de21b5468286c3185216b40508083170607141e98b3919060cac171824483671ecc4428877009219f436886df101e353c6618b03184e09840508b8107a6067463e81c505c61a4c1ca8b3504260cac155835c835f177c0d9887710d61ecc6928d1f0d9a1b4c3788c17013a0a0456980bf0846275c31b880f0d821b0c22b822f097e036c49982671c263a845db406380c606ec0ea81ae83df16b423541af8ca610d402f83890cfa11d47018279133621dc442886b0f6606bc25386d1155506be01c84230c721d4c3328e03154e330c5818d4f1aa234dc0d785a70dbe203c0f78c2704c20ca410981df17b109e610382af0e161bcc4038aa71aa2126c3be8d0283ab06ec03183890cfa11d401c8e030f720e6c1c4869300be109c09e81d5003a3c946cf81bc83ab13e46cf849312e106ee0318a910376017c1c4867d036621dc6918d1501861cdc7018c4d05ce1ee20ddcaf500be0e2433e81b310ee221443587b30f42348c6598d251a3e203c3df82db035e09e437883c5123624c468a85a70fb506ce3798d1f0e161c2410382830f76305c4eb84491c05018e02f83890cfa111c104806308de06cc67b84b31a3e1c2c3d941b388de2bd45018063071219f42238047041a082402f842707e616b404181b303761eec62c87170b9e2ddc1e98c6b0eee190c0ea86a9095d075638686f71a3d06ee68a8877110a21ac3d08d23196634942d382db04f21efc506880f0fb6164c1e241b39a2a0fbc3de887710d61ecc32d8d231a4a347c20287330e4e1b34731406388de2a4202fc3890cfa017c0d98447009207540dd84a500c507561c4867d0366111c024805f0bca179c4898063097612c4192844b097234dc434888303aa074c65f85d9091213840588375184512e62a98b030ab621d44418b0515d61f6419486bb159907be3df87dd135212e440781ee8b2712e44d4434d93121b0a0d9c1b300ba0e2402f81bb95ea154c68a41b380be06ec0d9432595e2154c67e41d5960e154c69d41bb80be128c25283890bca179c019804913ae2a9c23a8869110613844078aaa83670e2424b84a3094a018c33e83890bca179c0d9855316062bc443a888303aa2c1457581bb0f7224bc192832915b22b34135834c83770b9c157873715b106ce33e83890bca179c69b8cfd15fa21d44418d39197e07540d987b90d260e6c2c981bb16f906ce49781b306522f541a6cdbb0d7507564fe8e02836709ac497832518a1018e51485531539017e1c4867d0366111c0248aa501860e2433e81b3088e012455280c7071219f40d9844700922a9450785c7166607540e6805f00c601a40bd817f17ae03d407d802d01c60a841a68015056a0bb448182968b8f0e2433e844700920834580842708de347448987bd0bba25c409289251c36171c5bf81d307a604443d445c782fe139e15a811083672c041c4879100ba34742738d45094e12645528d0100920fcc3b4842313ae171c23a86f10da21b5431b8d4b184a21b4430828101421b0c0d98b7f039e08bc1e9815700f62ed43b04769803200e406e80f5037602745bf808b1849139e21a87690072030c2734769886a017468e83890cfa108c4eb862f0c7219946c4847516020e2433e888310d221d46a5880f0dbe30941418267036605fc5bf83d318f60b8c349839504261d4c65082f10555139e4fe8aa487130e246cd44af8de6347a1e9c2b302d20414096439d8b6e1fe21c4c56f0ada19f41e9838907390f4e25787ae87130e2432d842708de101472d89770ade15b433e83d31ca2139a1e9c5eb0de63a94384883f10160f4c66144af8cb6109c2378405124a0fbc24784af0d063882257c3890df6139a1cec6f31a8a1c2472843898cb6109c23784051cb625dc6e68993124a37bc2b7856d0cfa1e4452b8a77122620c42218769071212bc37886f3091e1c443ae88050da61b343348c251b560e7413347698f2223f424786f3101628443b448fd8e2226da257ca77088620c4489867d0ada15bc52b865b084e11bc2028e5b12ee37344c98925113637bc3c883890de21bcc25784bb091e1c443ae88050cd236ac03d815711f929de237856f0ada389c68e48318cfa1c2c247865b084e11bc2028dcd13261e443d787110eba203c376856d0ade295c72d8977124a37bc22183898f220e2424787110ec61d7415988051062220c0d9817f09c202946e441b381c2031c5148aa5036629da418cb03106203840638aa690630acc0bf8863020a2e021c4c70b1a8a2c0c50885eb0712357c3b4c6e11aa2256c340876f0ed22b4c321438982fe2e044038831107e35bc6a78cc3020a0f2c63e87fb07120e4c4fb4e1f8e26387a713c67d0ada15bc52b846f1c4e2a4406384bb1a3e1c2c4418869091e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39b445b88eb036a17240f084470a4a1bd415d84570ec212fc36884c6836b04d42f381b50b0214c43d086190402194c22c8ac0836b075c0da41e1809228aa0ebc67d0396111c297804901d6075a0dac6f508ae04d406385e70cfa072c20a800303c2080403b81b5009e05a40b68267017908060ab81590eb1078637a84570ca6031c0258057104a01dc23581590f3d05360e28389002a017c073867d162a179c0e580f503c236440eb804901c20a1c329845901ee0ab411882f102ce05345d741e181ce15fc2c7816703b30ab407b41c5802a0e24031805f0f22109c0e280dd03b2149c2e481b283b319f406e80e70396075e32980c70bce03d407b84591b220ab44e081670296008a0e2c93b01ca00a44a18eb9114506ce23881b28377013c34381270756372417582510439053e23a80510d0e383c10e40a784b611d45a6408d87be03c2041c213048a0aa40f040158cfa0e2402f80150f621ee434981bb05ce020c04680a70a62172415d82a3187e30ec2a98ad4814f03ac07b408d8712005433e87b905ce1a32041c2e70d1a020c2e481930a6225c462b4083857613644b88be118ae36f200ac67d0712018c02f87910ed61de43b880a7010607143d580150bce053c04681d903ae076c10083df07320124109828f019e0a1c1408b2304b208d44e8420183ae008415880f6829f179c155814f0c8a1c4c07282a305e22b4c14e87d90625053e318897117c21c4c07285d515a60fcc07a801d08aa08043f2814f056a25b2155c6310bce2b4c1f9865508b60c441558be105460ac461c8b5d020a2b5a155c5d505560c9415182b1188a154c56b43258fca0bf43e742ab85560802188c05b08a90aae3ec82a30562312c07d8163100108064b880f50b7239a2046c389002a179c0e28083014e017c3b887750ef21dac33e8791084e190c34082ab07be0e6405f8049088e02341c286470de208047368efd08b6130434d84750fa2033c3838e708403179c5f0816907be0e64389890104021bc44b88399093a2eec06782b518ea1c1c647836b18c108064c388d301ca179c01489fd0226154c100408d81060e2400a85e7038a1e4402f87750ee2029c3b586430ef20aac1ef8399009225c407287130d0202344808bbf1da225c424e83df07320124389829d05d610041d4408d97c205a44b883df073237ac1c68efd009e0234093849c811b02fc1ef802913fa036c046808f164639c4140825b0946125c3238add068e0ea2155c0e505461c4c34082ab070a191c37887d90e7a261c77e82db846e1a72155c2f1053a09864808deb0d2900560e287ab0106029c02f87710eea1de43b5838900c6005443a888304c20c4416d8475064a2c341558c88864b0dc43ec83250d561ad4321437195da317c155c135056a0aaa192c32917c62e9c5678371026a0aaa16dc2a31a5632d4627832903722f3a155c2a302fe09e46e4890117e2099a130c0a7084e1e441c4805f00c61dac3bc87750ee2020c0e2801510ea220c072871305560ad413081351276272457b8b0f1396250c23a846f0dbe1b5c36c8e131baa14e428f81730c8a191c4f086430be626cc3458bde84c30e644b88049051e0982155cc6d09b2322c23a839917c21b7c0508bf684c3036c24e40158106017c3b88063002a2bdc58486d1161d005638981c50f56020c053805f0ee21dd43bc876b0712018c3c88135002a191c13083df073225c45f08e71017e03ec0b487d1068e0a8439e853713060ad4732849d0752094423a809284c3191c09a80e50e260a8c3ec873d13063ae46ea88bd05361ea40848279119e11d43788d26802b03943898b2315a60c441fe8643070a1abc1c982310c0a013c59388f713ba042400a42018e26191c3a0873b07be26920e2c08300be1dd43b5867d071217943de8207041a0b9c2238525037603dc01081c507fa190c2268e690be21f1437b870d0fa6356a0e2c3f315a61bdc22d870d1a0d06ee1008207073611640b285b70555020e02f83890cfa1724041842b0f79020e1c4805f0b9219f40e581bb038a080c0c98082840716c407a41c5838a0e2402f80a70b921ecc43b87750406098422d8609026a13aa0e2c05f071219f40e585c9037616b40c981c504c203d20e5c417008e111a0ddc05f0b92029c3ba83890376072c304826180421ecc442887700be17243b887750ef21dac031826107e6190c226846b0be1098600e820308b6098473483fd0c621bc46868d0f195a319c3ec8371029d098622a863107f9080e56985f10d161b020e5c1350326160c2d680c70bea17c20ddc05f0b920e240dd88850f56017c05387710ef219f41c482610396055c4b880f705421c4c07282b104f2080c0eb86551202111c01183fd116e000c025845700ee25940618bba85570fcc569845b0fb208dc1278bca84f31c4c072829d117a1252130c05f0b9209841c440a780be1dc43bc867d0712018c6f8852901ce111c10481fb008e012409480a704c303d40eacd910379029e0b480a70056041c238892d11ae168a0d9c5e7018a2a4a053c17b0312179c0d980a7018e29b452c837f156506ce27c8215016d018e02f83890cfa1e44213891300ba111c101820d008e1ee43bc877100c606cc0ea80e7025202a4058817b0312008c2f389f314360dfc4f241d58ba211b4092852f124603ac4a1893b06e5) (ReplayFast.packedGroup 6 0x35c4968e470137039404d440f8a1610da203c45b10790ffe15d829e87b70bac6ce43d38cba142c20543c58996136c62d430384fe0fb2077c0ef06050efe2808405080e1974016851c876b193c20743738546262a184c035077d025618488e6807717e430583730076316c038c3ff07ed00ee2ef860f0c1601c41b9803b0cb611bc04a84270ad20ed449989230812009c01683bf831206921dac42708de031c1da403b88de0314245803b084e1fc44918933076b12fc26284570de211121b9c0710c16180c1b94389856604ca1b9cd9b06110dc607382b302e90b76072898b0536146416e40ed82d205ac076436b9bee146c09540ed9bee146c0d240bb891e2b12038c36b0cb6182c237860f018e1ebc2fc86030bbe19b462d84270ad201c4378845b0986377c49a80010012226c03b815910b901c632987af0fd602ec4c280711b8e1d54499863d0542248c6ea8da513162094076846108a9056e3f580708177131425f86ed08ae02ea057c64f0e09025605787af012a2172076c0ed015a371c3f08904812b183c1da80af0bf2182c04a898510f61fac43f86f106e2366c22d815a86e311bc3368cb6812b02bc2fc860b0c1e203c1b5846f0cda316c213809506e620e46e68e5b132625dc4a9837086e711bc005802d06e225dc7918db286e322e4531409588de096c3f88e5d01290dae6cd88e682b702bc3d785f90c16183c38b81010a32198c543878502de12340ad886f08962dd2057c0af0c16180c18443478dc20dfc372433f85660ad415b80350a3a04f2184c309059d0c4e2368c5a861300ec47183f684db0fbc32e8e20849b1c4c072829a8203146470140af8c16183c21380af08ea096c04a88c11cb61fc46cd40af8ade15a42fc860b0c1e180c2ef80af1c060404136824d06120c4c18b83fd08ae118434180c71d310c5e31786330f090c4e2b4860b0bf215bc0578e0304da09343c482b30bbe180c30781010612196c213846f062600b420489251c360442184c7890eae380c32d846f084e0cfc189802d0612102437686f1124a286470d89ed062e0f6c3c281eb05910cfe1598e030cb611bc213833f06121bb43788a190683118418c424d88de21bc4398865049a121c46f844b06321bc46678cd10e56330218ccad30d8109b62ef86030c1e182c2fc84270ad202bc080826d00ae0ed41d98e030cb611bc18c833f02da00b418484090dda1bc44968e5b14321a2c48a897713da20146c781db048212ac4e38386867f380c38980e7067e240453182f305320a8407b433f9bd637345718009024e298a18cc56905660ad401a813c84db0ed4701865b08de0c4c0168409124a386c18b82b51c06196c237802d0812249470d83b507660c243788e6909fa2f7c38980e5177e090413643178e1e1c7c16e80e517be23b2189c0ed140d0c260168409124624cc06384c4820315a40578e030cb6182c237856f0bf2183c2cb88130e3a382c3ab87890f0a0acc317830902020ed419287e50d0e095c4f687cf0dda0bac372871312ee25d47918def053e003c093430988de221c43f82e10f9e0c241a0833f01f50c261f2828504fe1b0c4e387d9183d0406126887b0fc61bc465b40af8ade17e4305860f0c0602bc437887310ca20ac2cb87cd0f96382c080880f0cb209341da82d51b1e25d46f78127001e16a216ac05504560904378845b08d633e2155c055045502be2b785690c16183c4078659055600d416a846f056e298c0d282571b1e0bcc0b480ae85ab00d4407843d13be199409e82cb040e0b7c06380e115462af43988a668557203c38884271b360aa632e802d0a160af45358766849b32c465c872b197501c631780708403146c4ef41d7850e116c1e041cb8d1611520a6c6530ea61904056844f004503f622c8609039d018e32983be80bf0e2433e805f0396018c3c88427002a053407e80e701ea058c4b8815d0ca61bd407b82e70e8a1d2413581d708c2093410085230a42197438a82a902fa04a446d82b3132625046e6890685531c5432e82b705da25743b1426182fa231a126c67d0396149c2ea85c90a52111c094899b03f6012416588c6840319f40e5859d0d12098427f86430462007c1008247159609f405b80c308ea26f2100c6c304020932130c7750a5a1052126c9d9138a154c4ed420198b21eca0ebc46b046e39342cb844f05e2093418489d300450716150898a836b162c2c8853081fb00541c4805f084e1bd422b80fd086a00b40da8b630f4106d616a853281fb005437a814d0cfa0e24031805f0f22109c2238415036a03f43d0876b0ef21dc428f85e518b2071437b81d70e1232146938d5d056a11d436f82671855075e37a84570d0a08d469f896712d6384c4a38e410acd071637a84610be213fc0e281b701f205744b941c5855a08c40e284f113b61bcc35d8a12838b1abc35486f317b903f637a86530a620aec2c085910e3611ac27f80e50e2a03f462a8941055a2204312826081fb1fac35685e50c2603f432141b5802a1bd41c4800300be053433e81cb00c617542e48525036a02fc0618f25003a015407287150dea115c49780f7039a0a840ab8964836b0aec37a84570f22196407287151c22264c4c688b71c36262c14f892f062e0c6403d414d802a018c02f83890cfa1e4421385e7018e07140a681351276250c4a4894d0216)) (q (ReplayFast.packedGroup 6 0x11042a686f30d56171402f848f0a16199c0bd81eb0259153662d842708de1532355c61f0cef00ec2b9461f98b6032c06884470cfa109c23780bf0c3e138425f461f8c3e14ec2a28d188c3f34842a88d148b8b380406880bf0b8a00ec62d857300be123c70c85dc8b8b316c213846f0de61536260893312462b8c01685dc8a4f0efc2b944e18cb611bc4998923024a1384202445985e63262173c4df18b50a9e42d874e8407174c30a877083c3078453c8a7b108e29f20f0c1e110a6212c55b41e1955a212455841b39566214c55c419d832600ea0b3c01501ce080a0a5c4470cee0ff2023c0470296017c33e844700ba11d454785411449052e00a804702ce111c238867707fa16b40c985cb0b92052a0b3c01500ba059c0ce81930b5a1bd20cec5c908ea052a0b3cdf70a561e540a6c475152d052e54b8a910a9a2892023c0470092179c0a58135033a05340b3419d808e052c717805f026a012407a801d033a06cc2e585cf0b923c940628a28836703d407581350c32064c2d685af018e28a45118a27145e28c4298845b0e562f9a0cec1350bce059e06381e0829b38bc09a8d910b92031c514414b81ce005407a8d910b9e17244dc4015802a037401a804901c2082c223852b013e0a2c143828f0502039c58a85e7029a059c5cb814b1855059e0738b1504ae062436a8ccb170a0674584414d979e349c0a5c23504621bcc5698a1911261b0c30f8b3a802b031c07385e71382052c00a80231bee00d424581b28297179c62d8a810852027a00ac0e70bce05340b38aaf0cfa111c0f0814b002a2a7a0b3c5e7153e156451540158ab2150400a8aae8297194c07a80f708b2052c41b414d802e039c04f852b18b6171437a80e7002e0b9c295809f18b617142f38a9308ea014c02b83f3054e11641f9801701ce11ac0b382ad0fee1d4c0a686390a4e108a2e2c5e70f2a2abc02f869318fd0a9e51a80f902b20a9c15687950f722aba173c09f0866316a04fc6ab0b8a01746fb852b01ce179c04f81dd0f720b9c07b409f818e27fc54080dd013d1aae326805d07f5187e103820b0f71183e15683628b8b179c6fb852b00ba1714073860f0c3e0314459461f813e031c557460f80ba039c6fb852b0bce1e540ee860f013e185e0638a808c1f017406280dd1501171650a89ff0f2a07722dcc7710ae1168e0ee8bc48adf10bc62d456992e20f7c3f7835c8a5b2b4c288c46507f913f62138ada8933187c4cf4495884e10a456d44258cb2203c12d89a08843144427e43d799e2223c68741a78c72159c70041918cf61c2a01dc4990322101c0c888e70076183c0d381010cb206441eb850108420b3a1ebc60f034e064417cc2f90b89069e2b78191834e0944307803b0932177c2138569084a1a1c12b81911b6e366c379846f0cb6131449989230f1a1024488802d0b71064630784990076172c0c88e0b0b2e160c22583d7088910960d382510c1e126401d84250b96064470584410b2e160c22586910dd20f5c18c87fd0a59109630780550ad2069c12884990076110437482d5092a00e421280bd016e18dc0e088d90451125616a84270de6177c237865b0b46009c24a8dde8b4702f405b85cf0382185c07085af0b5a075c67c42d5808e012405b41a78d56069c307849900761b5c23784410dd20b542e581911c16165c2c1844b0d220f5c56983190d8a1ff412042d58076126430786e90de6306c133880b09f616544bb85cd1046209c3e687c30f963c8c2c28597130a168c16a46e98e12089c38546d79b361aae0d3860f0076126437985df18b611b42b78101100e13ec4bb878d124226c435588e68da301540bf826701651b362558d9c8d57201c32c87110f2619543af87d50fa60adc6b5456f98b6172c038849887af1bcc384845b0ff20f5a0d3c03b09321bcc2ef8687009e15bc10c8235034e11bc32d86e512fa1ac435586ad884e0b3a355c4bd00da131232ac8070f2621520d3c04f0d0e15bc10c8235034d15be307803b09321bcc47981f31e4625fc32a846d08de316c080856f0cb21b8a32ac60f0076126437989110dca196c080460f8caa183c16746558c1e00ec24c86f30e1219540a087d30d561ab42e5848d0b061ad63fc86af88b63432356c03b093211d439146ab88ea16342cb848d0e4519562d684990c1e195423546a98b96123232ac44b18b5190636283c10ffa193a312c48d18b5183e3078d9a8b2b1bcc69886e9184115be02e856f0ad200ec40288070f121d5c18b89d70cc637c407282b319d6006438785948c1f109c24c847500761bcc2ef87f1124624cc06184c4872b0e5411543c98a3a0f22305c43f07ed180e01580908603233418087fc8bf30bfc4d6430382de202c1dc825b16de2d6c181827f03f209c22fac43f028117563e688268b8f006447c45b983120f222d3c7c3104d168e19f81108b2709041e04581805a142c5f545679c560f4a29fcbb307a7142c016865d07a6128c06b4537817e130a299c51d0bb914b602a8df289d705fc47f44e18a02177226cc65d0a16035c25dcdcf1c2112e63278dc6895f1974016850b05760f4c6e78762894f1e4442f42a9805a142c15482bd174a128e2138312893f0a8c6da449d87de197438a88a4866f0ccc19b822f046e14fa24cc43f07ee132c62d449588ae127a22ac46d08e2112621f8c5a8857) (ReplayFast.packedGroup 6 0x6b434d87d10fb20f7c446401f8142109c00f80fd0c8e11bc3898c65037d03f600f86470142002401d846f0cb60fbc01b84270d061c4c452892b077e06b41c7401f9226028401b8427035a007a004c0a10012244c704846f0cb600dc21386f108b606b468b801f005a14146ef805f0aa234b200fc683006a05ec05c8f2504a2012c02a88e5112d002600f80a1084e03f40928ae3001206fe32387131786298a092c0a101fa007c237865b0de21a0c09241ad818e1532092ce5b12ee1b9412b8a6281fb007c23783ef084e04940168505125a362c6b88e4706fe0e0474d8db11151007e237842701fa244c00f802d0c8e1c4c4c8401f88de1bc432d8683014203f44898647035a1b941288e09006e00d40c480b30b8e007c02b8e0b08b615fc2c4858d0ba211ac5e385031a0506b632d83ef1c3e25d207ece09014211bc32d80370de223bc05c817f15f20622050c46f0de2109c3f889231266030c07e4037884e1bc405f803708ea02843f88923126603f622d84c0814300dc23a805d035a1bc405082590806306a050c03708ea06b4378805d0142116c67c40a1806e11d437881ad00ba012405f842708ae13044998e131312013406d8bd105020a2c11b8c1b04b625ec11186911bba11aa022c1710b8500de01b80fd0142115c05f84270de2047c53140378072017407e8055035a0124022803701c2099c0bf80bc82ef1f446bb87ee81fb028422b81ad009202fc21386f10d06011401b8235009e05dc070865902fe06fc26084c708da11bc2ef80391b36179407e80bd04a22edc10c8cc71d1a23cc40280030c42248446880e703871e4446d40fd809203846cd85e50f5205fc1f9805701fa11aa0dfc04f046a24cc49a8e131136252c10d807b0d3e1a84175831f0c8e1f441e582ad1a9106b61478440828f08bc0a3409d88da02720bbc049008a038401b817f0142115c05f84270de21a0c11a804f02ee191c34f896712de384c3588e970432130403c86dd000e1c4c5f2417781420fcc02480bf084e244c38b81770cfa017c3d28501088e380a0bbc04f046a115c3788683062a371c23587d1089e1a844b3896f1c261ac410c84c104a202762378039017900de05083f308ae02fc3788683006e02746c282571d423a3470981f30c3a191c4b3897f1ae61a8445787a10fa2048638b8dc6813b298c34186f1014202740d683f308ae02fc213811f059a047208fc46f005a13046ed8ae2823b076c3788e0307b2198c3bc877f0c861a4423585ad0b66222440582b8813b115c05f8427013a0ad415b8df0813b196c23784c10d8e0d1a01bc049008a03840508457017e109c378822f046e08d401b8251013a029413284f9023a06b415a82b70a5611bc44b86c70981047605084570de21a0c08e80e300aa04840f58e011be218dc457822b12ee3c8c1ed411d85920b7c21c4037846a015411b822f0092011407080a108ae02fc3788229044a18dc34882eb08d615fc2da85ad0b66382c08e80e5056a06b4166811f05c206fc16480370179047e213836305420a5c4808e6d0982131c2378d9b1c020f642f287791c75047601a8da2808b028422b80bf084e1bc414382810516033c08e854d035a017401c8d9b0bce131c49a889b1296011411a814700aa2ef411484f90c6e380415a811e808b1bc4341804500f61a7c350832b02ae191c3e8860e828f08dc11a88cd0287015411240a18de2116c0508287051e0a041458bc9023a30446568237046a06b402a822506da2332050c441009202fc378868308b603841d182af1792050c12880a116ea051c10f8267193e0df41b483791a1e32b40d681c316560f6441183df10ce0c7c6864147976e3a3432386f48287116c22086f1009203841578bc90746017467c8473007230442e2817f017a2dd402a8253049609241e581df195a312416b83bd123215540bb81470286327c1a48b2a8b8b1bc402e8cf918221b7c687803904ae015405e8181037e32b41b68367035a327c3e6882b07b31e0c70142af88b61bc41d1805d19f200e41178237046a015415783d9182208a411280bd0dbe18dc34788cd0302343c70082b510561e0c0d643d988b60e8c11b8235055e1bc4050826504ce2dd42e28e03056a06b43c182c91a1e0f641bb8cac8b8b0af416681ac855f015401c805d0de2280405f84270d0605ec6208df1017a2dd432c880f04a2099468788af104625f44ba83df0d62388465684c70fde0dbc2ef8893035a0abc16543a38de2116c50080bf084e1a0c32d846f098233e44998ecd122505463898172823b02fc21386f103ee081c143828108b604745e48237046a015411288cd0c1a0b2c01a854d0a55047606780bf084e1bc42a6805d1b3600e42f3811d0b5a32942d0411d85020a1c6938bdd18561b7c11a8d5d00aa2ef427c83a30bb6054408e454d88b61bc432d846f098224cc49a8923113610240008009005a01e411a8a62835b1bc42a68287051e0a041458ba918c21714067845b046a319c02a82290d2211ac2da85ad164206b464245c588ea06bc637454d80921bc422085c500ba31bc23a854c8b43168401d45c58de21104024846f18de122c2a6c0e10de2033c220845b18ce31dc2a68d9b08de31bc22588911c15153657285590a82017c64644418cf61c1a0a8c055050e033c0a8822483d7034405f8c5b0c3e))) (q (q (ReplayFast.packedGroup 6 0x546004811d05f104e63ec89f0824b0024473411d88b6002407e8c5b0de21a0c09c811d024a1a6c3e88985024a002407e801f18b604e408e83ef08b6015434187130a1e22ac24789770dce18dc31e8691028b267424341258012316c09c896701fa04741f7868302e61c3c38981410ca61e94335411d87de045622d800918b611b437886830e2a3604455896712ee1a7c3728ea504a2203c0a340a180aa2284175871501ca0ffa038c15112cd007e00f803907de002462d80fd0de21a0c22d823502721a7c4b381730e26239a00fc00901fa316c378868300e202fc052845b0142095c11a801f023a013c11a800918b611b4378868312ce25bc3c68e130d623a9410d84c3100a0bac2f5869509d5007e08a804f046a028412b800918b601c422d80a5014602fc07e846d0de21a0c09281390d3e259c4b7801f12461e34709817307e21ac474b848f158a3a9410d84c300f6035c28485bf0f8220440a285a50afa26ba09cc0090c8e0504225846b0afe19b2092c04f046a002462d807108b60294051846d0de21a0c080801f023b35d434f4115809e08d40048c5b00e2116c05280a308da1bc4341862307de1a7c00f81008143002462d845b08da1bc405040718012316c23686f100e2094422d80a081fb196c32c810081431a0c11a804f0432384c0f9896712fe3682038c0091aea1a0c378845b0e96028422d80b3046a00240388d7512de3a5c4b3878d12d6002462d846d0d06040432c88b902fe239c38888ab0022001c063807880e3002462d85d900e102860048c5b08da1bc4341804b08a602a422d82351aea1a7c00f8101090e15fc04a401f846a116c341896712de1e347098e97061a227c45c821b100a0bac1d6806f12be1ea2004c0091b360284061801e806f1e84090401f8142002402e8037007203f4220801f051202dc02a805708b636dc11a825717262e540f784a5172d03f600480a100ba1bc407e84a5037e345a07ec0090072017401b86f1022a349c22d8cf901fa07bc2278f24822b028408a849b0de2341c08e800900720174063817b0f1e34f402f8d590ab22c2208ec0090072017401b86f11e4a02e4063805500ae08d42358bdd0b6a09f412481d1049607d410a83ca822b028424d80090072045402e803701fa3c9402b81ef0de903f62e780090072028408a805d006e1bc407e80b700aa015c03180c71b6e182412b846b182103f6063817b02fe1e3c37a805f0b9e07542d68c5908d6165c42e80fb05da08dc250826b15c22ec2050c009006e1bc405080fd08ea047422d8aad00ba00e40928f250b9e2a242d0817b0f1e28b402f8ab50ab22a82092c05708b607bc544411d801200e402e80370882007c14480b9016e015422d811d046a05fc0c58a470b42292a07ec0a1022a002402e8037084e1bc43418a95098a26fc54987090882007c358886f0f6621ec329828914aa2a6c54c8a490db61a5c452870f1b8d028608a800900ba00dc37885e5014211d454a8441051a007c1448a551492096c12c845b046e2a143f780fc8143179c004805d006e1bc4050801f023a2d7a050ca9501422a8208ec0090072017401b8441003e0a2405b8055046a095c52141158012017401b84270de21a0c3238d9b08b6049401c81150e121104146801f051202e405b804b00aa08d434f813912ce25bc70986b1043608641b38db702fe179c263411582ee0024092803908b6366c323805d006e109c3788683022a2a244e18aa101422ab426385ad126624d42358dd51296162c227869b0b423c9401187370e4e05ec0bf80e3056a0a6a08ac009024a00e422d8d9b00ba00dc37880c7022a08dc11a806900aa1b44792817b0f1e017c4b88b2b167e0ad41f98795023a2c8208ac1150d06191c22d86f10d3e25ac4a380c702ee129400481250072366c02e8037084e06b42b187951be2380c3318cff07e6282c69e85ad08d6113c2268f250c8605fc3bf82b518ed0456341864708b61bc434f8967018e05dc2528009024a00e46cd805d035a017c08a8d0b1402341c3cc872b0e4a05cc68686d910ca343a0d6c5010f1e177208ac0091b361a0c323845b0de21a7c4b38e131d72031c0bb84a5024a00e402e8037035a1e542ac8df1022a012c02a821b04320bcc1288db6822b3c940b4817f056a04520d6c05f07e605dc00486470de21a0c6ac8a1f143a35342d6841508d6165c2c8844d0c863914390877b02e61b646b2417788b600246cd864700ba00dc21386f10d0605dc54a80c71a2e06b434f896f0d6212f40dfc5510a76017c69641ad846e01a44b88b2e82ef0024092803900ba00dc220801f051202dc02a8235172a292412b8db6824b116c004805d006e109c378868308ea030c3918a9509822a14220828d003e24d41448a551296096c12c812502ee03f64bd88cd0d2222641af40a1894a154429d805f1569007e1418440801311bc378865b0d06109c00f802d15c6396c4bb86e504a200dc05080fd122602e475289251296242c004845b035a05fc12b880f06ea202c1bd8055130a02dc3e881771bc208dc19c40fd88de1bc432d8683084e007c0168ae31cb625dc3728251124a252c050864701fa116c0a3869e81fb196c2378427003e00b45718e5b12ee3a9440289251296002401d80a1101e202c24780fc824b191c3ec82da81fb191c378868308b6) (ReplayFast.packedGroup 6 0x9fc3e384e8828300ec11d82270416081c06183c50ac202c63de87991a2201b45f640a990160edc06c80a9018201a40de8b288153202c1db8cd30de603645b78087197a132c0368cae81471f346d3408b9016089c12d823b070a021413f828b09d229645a98c2d010e1f340d48c18810b0edc1138385047602140518b6c810b05c40428281101629e46668087104632d409c85d7104e165c248408582e205bc60184e90452022c1c0808500b632d46668a790bae1f3406a84890c2a04e2051c3b7101633342ed88270f9a0bb464a409988e2180a04acb8b1a5e022c618408d84da2492040c50b0cba10aa00fc57f0b061222004c01f012a023404c803d0cca108c2e880a3001207b4054848d010206d41624009814602340fb81fd0e0e00240a0845b012a0264332803d0846174437881e302a20674246844b18ce030c54481c116ea041457940a38012177c22d8099012a11b437886830272196405182510dca25f435884c3018602a604a800901320542051c00901320234332803d012a07b4161808102a1002605186f1003e02340fb81fd0e0e002469e85571611028e00f80090aba153c378808d03ee07f43838afe8013116c04a808d03ee07f4383801f00121bc466e844b03de339c671855315dd026604681f703fa1c1c04a801f00121bc4214845b0161023604a846d003e1bc4046848b0852026405f845b0982138400f808d0cb602542368429013202fc37880090916116c26089331246101428185010f1a3a9444b811f014605242f38173090e172c6738b73051e0e043838679105902660468149003e10a404a8009013202a42f38173090e17642e58b73150206846554173803e179c04a80090b16160c225819d08b6336a0a4c01f0852025420981728153007c21480950cb611b400480a90292177c2e5886f0f66121c225818f03ea10142808503062e0fd20c7c01f08520254245865b08da1bc422d8ddf097a00b4499817b124627bc0c74149803e10a404a848b0cb611b400481eb090e164422580570292116c66d8205080a336472d852f12ee00d40bd88ad112d081628185450f42337a0a4c095003e10a4245865b03ea2f140a441f58c8e0254245805708a21bc434189251cb6252c4bb845b0e961b9a0f5c0950bb2074a0c7c01f0852002422d8ca919c22dc466c83770a0614143d0882c8153007c214809500121bc454180a919ce12c4058c8c319b902a600f8429012a002437885cb090e112c0544099803e0234214809500121bc404c85cb090e160c2258613110e02a622d8cdc8133007c046842900121bc4054817307c60f7c3d4818f016202641f087a907be0f8c00f808d0852196c04a846d00121bc4341888310e221f438382050cea19bc0f586e119ea25dc2a28e5b080907ae0468dbf03b6007c21480950916002440781eb090e17443c482c90bb907ae22886430e2e0a8c15887d91885063e00f842902e6025400486f119ce21c43838b1f19da19bc3ec845b0bda12d466d4173803e002437887090bca339a058c01f0bca1ea41ef8429012a196c23680090de2154c2af8547080a396c4bb8ea5101e33943d0887911061f6467740a9803e10a400485e70c2d029628f8e02813328b425b8aee811b05cc0f5800908b6025400f86f10d06239c323808d013e02643ec869b12ce37541b986630335026604a801f013e0024473864708b6121400f85e7012a11b400486f10d06031c1fd84c30c6224d44a5869f045e08d446a805513e208a40b6818f014a2902046c09912e2023204cc1730012239c323845b003e1bc434187d90d36259c4b58e1305ea0fec317871305461a5439e8a630f2a066a046c17303d60254058808d07be002447386470072116c2418485003e1bc434181f50d3e259c7098dd507f618bc31a8e01004603ac318821b0fe61f94734408d813202a4046421b87be008c38980e301ce14c410d817f103213544f882b30375086e07380e3056a31d414d82eb1a8d07d6117823500aa0fec3188dad045107ae0b9809502a3120c0f78150828300242d683f681630254242801f0de21c240588c590c2616bc0a081bf8fa61aba0a0c009028102c600f87090bca1bc40048ce703ba007c2f286f10e1202543e980b11ab616cc3f640b194261e643e98d591ab61ec43fc87fb1c06198c3b8871d0f8e1f143bc8d5d0c86202c32687bd078e1c0405883a88317172c16c4173812a1a9c0a8c00907ed020612d809500121bc40a88c0d0102203c09c817102ee2d52040c25b08da13ec619897d0bae0494706848d027201142cc844b02e212b40408b7482a3096c04a846d00121a0c0a88659084a203c092897513d2388447341518e12096c04a801f001204e40b88151083605cc0bbc5d901021664246417396a22d242a4854316ae1ecc5a94151827205c412d809513ae174424685990896020422d8b4a827337dc295412b9bee277c31d802302a604aa092c5d71056165c24640958012316a00fc009003e316c2458431012a112c30d411d92fa38346dc411584b611d40148db881fb0c6c4bb401f801235d40048c47001203f408e8101022a116c00f8c5b08da1bc434181250fa21a6c4b3878d1baa1b9412880a114c50496092811d0202007c02a86f102a2146c0b9864d02721c1c1418bb882730aec4fc8a21059a04e20b9c00907f5)) (q (ReplayFast.packedGroup 6 0x3632051c80b010a002437780a31866029e26e84cd18b5028e0428009078a202c04286ef050609f45f480a7046a0a0c14080a304bd029e40580850dde115c004846d099213ec4ba894b0a1e239a051c6ef001234c413d84f4810b07dc042880b04ae028c37980a901e202c42c6858f014e09fc141827310520ee40c08b8d06d20c2c65340a79016021412b80a3015203c405886f30416081c0fb8c33085a1adc4148c37109621146168c350076172c2e787bb014d03c605480f101461bcc0428257101605245ce8c3318260a3c0a8c06d14bd052605480f101461bcc405828102830a0c55c8d0f00da2fa2058c20b0de605042ca81b30896052470580b1096e05420a0c1410366052425281519aba0a0c616414182820a041418ab90936343a0a0cc3318260a3c24d8a5e8163303c1418cf0815303c405480b10086209c3e18ad30d9103c6042820b0412081c0fb8245050a09f40de40b18152208c05186f3010a095c2ed85cd0bae029c058828104fa09cc29c846f17a22a540368cf8814f028c379808504ae202c05340a99046028c379808504ae202c05485db0bae03c4053c283051e02e462d80a702e2109c554813881e302a42eb85db0146063c41186f3010a095c058827f04e614e42378b7b196e37641b7877318dd02c63798c2b16aa306c2f585ff08ea033a054c0a3031e175402188270f8602a4058827d034102c605186f3010a095c5fe8c2b18620bbc2f5884b07ba3012054c8270f861f242cb80430146063c411808504ae082c21682830d66065c05486430cc61dbc243846f183a214460c40a99806302432188430ede301a051c6fd0152028c12180b102de0502058c0a9078a028c12180a900761bf404282571016082c103856101620542051c0a9010a0edc17780f104fe09f411880a282df17342d340a381b2028c5d640f1810a0bbc0548257101606f414283e90bfa08c45c785d5173902a637e808504ae202c054827f050a03c40a48c2d173a30cc4238c37046209fc1ee835103562c72078c0a9051609fc37e808504ae03c41ee819d0baa176c2eb80b9018205bc51d419d85e62fec5fe8a51108e06ac5ff8351163503c6054828504fe021412b82ef036a08c45c740a99016021405480f1076e0bbc66681b5192903c6054846504861bf4042825710160f0407887e9104e176c2eb84f301a60a0406a816f16a502a604280a9033a1f342ea858f061506760ce808504ae202c23280f1829202fc12186fd0ac213dc0d4843e8153021440580a901e20bcc64d40f1810a202c37e885305e6329a054c19d04861bf404281e10bb602a41dc80d501e102a604286fd033a090c0f085db04ae0bcc5fc8b69050229c40d180a883c3209c3e1835f03c207ae1dc897083c307841798c9683c3211c22c419d810a0edc17781bd04fa06741db8b430baa08c406c41bd85de0edc12b880b18162fe40dacb430ba9065601d81950afe18620d9cc59007506761188bac831f1df401d4173886e2a1a054c27f0502074a045c6cf00750216113820b04b6202c0548173017e063c0da808501161194279408b88ea1652042c173036a063c054880b044e096c0ce85d9060606cc04581eb010a0f74669884d199906ce0c78227033a17641818173017e02a41d981d28117063c113819d0bb20c0c0b980bf0152022c1ee81d2811706742c6857f031e202c113825b01161ff43ea8c3704fe335a045c19d0bb202a4045857f0b1a0e1411d8173036a19042e8891303661e942f284648367082c10387bb0ae106760b981b5031e02a4405822704b608ec1c281db0416081c0d980c3037a112c264849103c21b0c0ce87f7076e02140f587430f76190c20c8570810b05cc0da818f0152202c113825b010a09fc616884d186502161db8173036a063c054880b010a213466941eb99aa09fc61a419d8416081c3da87930339078610582070c9e1af43da8793075d06f656986c4836b089c06186fc8367063c0b980bf0152202c113825b04760e140ed81b3035206f433181b4837b122c248845f087e13da0dac22704b6202c054818f03b60e1411d81b30352081c0fb813915d2146400b822b036a18cc1648e42836b0e140ed86c50d86190c22585b30f8e1ff438f82fa8367193c362844b0922268a0d4c20b040e1e643de819d9aca358461a885304fe33520c7c227031e175c4138597091a14b20c7c18f050608ec1c2819d104e1f0c0d0cad30d8506760c7828304fe208c0548227033a11d4296419d8ba6176c6ec8773033a2dac5bc885316f5067611381710259063e0b980bf044e08ec1c284e90452030406187cd00b21bf4148830507b905ce054880b044e096c11d83850292208c0b989cf09d21f3441385d70ba6275c23b8c191bae29520b9c25b10160524411828104fe0a0c0f087c3104e176c2eb85d302e60ee41db81d1069608ac00b89d708ee28fc1b48a7282e728f453a817108ee04e20a4c149050209fc14181b314fd05266168a5f051e0a2c6198853181502a6405822704b608ec1c2803b029202a40a8864f02e6297c14786c518661bcc271417384760e14140828315721b1437983c482a3082c10387bd0f322af41408c34829300ec11d83850b9a209c05185850f8613a4309828302830f141e040a9901608ec1c282270182030c30386fd078a05041e080a90c82) (q (ReplayFast.packedGroup 6 0xbc01c80cb027238bc06a805d00be34d41ec82b518e1035600f85391c06198c3cc85e5008203540a087711b2e02c20a0c6f30012010450a8d611ab21dec021870b0cea190a06ac6f30012316c020808b0c26161441383d70e1619d41fe40cb8f3200bc2f287b100d601744118d610153022c1fb406b8bca34a40548d34805f0104017806b0f3210a42f286f3019633a46cb8ce681971bcc3cc85e501aa06446ac406b8bca10a4017804100d61bcc3858ce71226349a035c02f0852179403586790cfa1bcc673406b8852179403587971a52244c674406b8c9610a42f287170cbe01ac62d89ff0c8611440a2406b8bca244c33d86f31a4d00be00f804101fe104c62d8653005e111c33e867300d61e5c38b80cb0c2616bc6e340cb8b9a17243c2402f803e010407f8413032a07ec01780cb00c6060405c8f25042a015209fc7170c961e8c6e340ff81fe03542098c5a81ab19f406a40ff8f3210a4035808b0b96184c2d780ff069e33ca07fc799029608441fe8ad30dee1c343e98d6280d7316c03584470cf61bcc696406b832a032c54b8afb01fe33ec259845b00da01ac6968bd316621ae42d881c71a66184c65c88330b9a34d207fc1b31a3217242a08d2081ab1ef41068446803f0354245801e81e30bac17982ed1b8503be28e867681a700ec07f4049807615c200fc01f00821c2c00f80d50092112c0f480d3027207f41078679056a0b2407785190f1103be069813901aa012404581710bca05dc5b240d5803e010405140d39012012400f804100121c2c12d80a3024a1adc0fe8679011609c461a8c2d108630da024c041003e064402440a98b9a184c2c2861480930fd42f18041003e0124051c19118b5012600f804100121c2c405825b03fa192433082711826278c2eb88230086190c38e8826803f02a41fb804908b602a405180d30de6007c2f2804101a9007e02486f30152244c02e87d3003e03c435a40498de602a402080ef15a6030c0248a8881df06bc07740f18b1a165c24440ef8146034c24b84b10de6010406cc4d31529035667c8471094a10f406d8a8881471bcc06a803b0146184c2d78195015203642c981bf125d036606a803b0146184c2d785b10b0a065405480d901de03c441980c306ca2ae2089c18b007503c66868ab7093612b46978cef003e0172077c255007601040e080ef1a8230c458882690ab21d640fe81f90f7a358a077c255108a20cc0788b55185e30cc07787590f621dca078c845008209a40fe81f903c603bc5c487bd0eb103be419884502e20dbc0968c8f0406323206cc041032a036412a8c0504d207ec06d80c314f5036612a81c904de030c52d40d58076028c30985af0b0e16140548041076e1bcc06c825505de0c1c5fe80d5192d036606c8385063103663eb86ae814717342e580a281ab09a40fc83e681a71bcc05480411a0e116c0618ad3155a012606d804907f1032616487ad0aed02a6054808b0896010440586f304b6122c24685d70bb202c46198b8d0bca09c40b881e7040102a602080a901461bcc23a825b0a1a208c6938c1b12fa17941388e0d03ca2ba40158db881670ad407287130c7e0e1a058c80b0de63572054c18f0147202c37984751a6102162e481b280d31f0c1f54041810a1bbc0208069050e0a2413e80a3076e02a411c85d504ae0bcc5fe40a380d209f41428289008202143778c0504ae08e43eb8cd10f861ffc2bf882680d3010404280090dde01a405180b10bb6175c059825b01a602e2059c0b305160a342ff8b54816730145a38c01051e02e40438a528163028c0348041010a1bbc2ea88270f96271c27480b1051a08d45c840b189d208d45cc40a380d20104042800907660ee41db80d5015225c405140a987720ecc411858d0bb617342eb85d303a202e412d80a910a2212c0588a3b16b22d5c5a8839d0f4a14ec5a740b184b60dbc0b885ab02721dcc23b8bf2815302e452c8b53010e3062034c041050209fc03483b9076e02a403483b703d501a6042828104fe0a0c3778bc114f608d4034823704be2c9406089708153028c2ed85cd03a1028e2ea88270f860d7a020c80b010a1bbc02080a3050209f40a040a38146202c04286ef05120a146198cd304ae0edc11c40a3815202143778009101602cc064825b04ae015411280a3149e1a6403982370161028e405808500121bbc036806b17d22c64146813f01462f8c1db884b06962fba064c151173902ce069828f04b630ca058cabf14be28e412d834b028502a6020880b010a00243778c131a1e096c12b828d05120a3c09f8055195e2f345468d09044a0edc42580691a260d2c59640a381b201b453f40419016021400486ef04ea028c128825b04ae034c1e280a9099213746988ab91aba16f40588b131a8606c4020859f019217bc4658958816300240698055099202dc01a80270dde0f1426e8d5d0bfe109c52e865b178a14144968d431c8e154c07281128153021400480a304b6034c128825700aa297432d83c508ae202c377868318b611b426686e11aba33c44ba894b016202a42a78d428163015415c86510fa2334c3508285044a08dc1a140a988ae002402a8a5d0cb61a0c40586ef08da1b844ba894b0a1e1e344d889771cb60f142668d5d1572112c24087910f4a0f4c01a80ef016605ec0c283b90356215c5a087d70b6a) (ReplayFast.packedGroup 6 0x964376822f05261b920dac6570cba08020d7c68704ae08720c9c50313bd059e6ff8e07131904ce01a8085002a037c2e785c90265037e00a81670325011e06f8046831f03140234183818611d412c8a970806307209fc05f0d26279a095c48d0ba204aa07ec66113bd01ae199833905421f443a6403f8d062e8a00fc03f003e01ac56d8c5b00fe11b4377803f0c8e202c07e84fb0c52096c0d7407f92ea252c20f406b8306007c217865b07de10fc213880b007e01ac3238683027e01fc4528a6312562f120a5c43f15b500fe01f82b501ca01ac00f880b030625b4341814b1182063c08c804d005205c412d809708da15ba0c7c01f00d600fc15a880b01ca060c341814b12ee1bbc016865b149a256c07e825108da109c1c586f50a0a2f140a284dd125a17fc4dd414b81ca3c8c72d892105360a8406583ef0cb6254c45587170c8a168c5b040cb885e239a058c2ad061d00fe0ce803f04b6202c03581830d0602c44bb8921036a0adc32c814b0ece063c06541b58272050c03f41b18d0631ca0d7c06b003e11b423f880b0d061bbc32d8410807f298c01f80e703b1051626782e681632934058814483571074150830e835312ac01480cd002e38bc57441a388ee025a0d0c1390a0213f4205419d9226239a0cbc71700761e945b089a7054222f20c7c7910a0219da0c5c4370aed06162b5831d177d060e00f852c830324e414f417b83ce09c20b7c47b0c72106471c40fb8d0e2b7c2b5406b80d61c4c0b74087870a076c4d1407f84b611dc6fd4073810e2542035c06b007e189c310801f00fe2162035c7130c4e18ac310801f00e635cc37780fb0d3e259c491878d149a03f4128825b084e244c21f842f00aa2f1401a806b09be02da07dc71309d901ce389870f00e61f44044c2ad036d01ce38986ef003e022403988e70dea0e2c26e84db09be2ab451b85e912e101ce37782350c4e18ac310801f00e61a6c03fc96712461e3452680fd04b601fa044c6ef101608d4313862b0c42007c05f806d0d36259c491878d12b6293407e846d01120944213843f085e015405b8bc5006901fe213843f085e2f14531406b8e261bd2020c055128900fe118803f1212384c03f403f876e013c1768041007e202c6c9817b04ae2f0c6f78139121e01aa01fc62b0d2a37bc487870f0c4e08c4176849f076e013c4058d7302f6095c327803f13561d4c07d82950fa2055c19e414b90120adc3cb875e80830edc11882ed093e0d844798f231bfa00fc31089210c8a187407d815706721f443a987550e2e1e44198403f84620edc020814b04d6091c01f417b84ae0ad41798eaf024d05de1c282aa82df007c0a8c4650de9052e0208ca2829300ec28e8570828b196c09c4143884e316a0a0cd93105e363a09fc65b1ae504b634482fd1b8903f6405831312b5032e38a82b71012096c32c80fd01631964526406b856e0e0a021c02b005204e2017ca8b012d007e017801f00d60404021802d007602c43d2800910161bcc237865b0f16076c02a80e5056a12ac06582a1052e24046e68ae301ae035621386fe8197002432787a50e2e1d42058c02f003e01ac08080430012202c379846f0cb602c407282b50e261e2c0ed805509560a7c4808dd5129e242427d85351b0e127a05ac009005a1ab457140b18f160e12021c02f003e01ac021853280d7010c00f806b016205ec0968501056e032a035c06b1012159c15980b50a02032e035846f00d6197440487150ece263470d8993129e2e940058d9d05da002429a40b5803e010c2ee406b80d6010c017801f016208040bd851b0cca0b2c09640b180120b3415e8809005e00ec02086f31046322c647870b032219e46318c910952210c63486b7192501ae404806b0ace02c416f868c816301ac0218809003e159c05140a981ce04a2051c0e7010b00d458b406b841e01ac1718809008600bc00f80410de61c2c4118c8f057a146c2ee406b841e2024017803b008201ac379870b10461944669406b841e0b84404802f00821bcc3858823191e359415e875b0a363542021c0430bd60ee4017803b003e010440581910e16316c10783ed199a208c2eb88dd0201010e2f583b9005e00ec020804307da01aa021c043077200bc01d85eb00d71bcc66540438bd600bc01d82e105a600bc00f833e805f002400f802f08da1794020880b0de611bc051804300d6198c7018539010a209c2c2861302821e6406a4085803e00bc23786f3008211b4051804300d614e440585e50162359430981b30f3216bc05a406b90161e5c4118d648087007c017846f0072010423680a318b6179402f85011c5e380c411899b01620b8c0ca8a44805f00240218143101600bc2f28823010a01ac6b0805d0151021602188230de6202c065802f0bca007c020813f0e1602140588d310fea1214309413f8de6007c33086790cfa38040588d3107ae17440d940858086208c065864f005e179400f804103061c2c31c863d0162380404286c08087202c065801f005e00e402081390e2e380c29c80431c5e184c0d985af027e002425c805f0ee21bcc38583d68287032c017801f0f221e5c38b85390086184c2d780090971010e00f802f0a72032c38b866310161794020800909fe095c06a870b03fa085461689e5008503563798009142602c4021c04309e1032e4058799003e))))) (q (q (q (ReplayFast.packedGroup 6 0x396c4bf865b0fe207940f1868309f9006640c820703de0ad400d886510e6006401682030a0a24944968e1b1c8e03ae38980e505360a7c08d82a105d605b44b8835c80372064103801b003102ce0fc8bbb001239a450c8ad308c2365200dc2b5005a080c282892d1c8e03940fd811a803303ac40c81ef1026201470189d718a6096c0b880170032006c05984ab001203d4217816502be316c3a383f681d7206415a820703de204c40b85010e260394075820d04b6010c02681711c5a234c1c6809703da0c4a106c1f900122b4c6cc83fd053e11a423089011cd237ac2b58bba81d70394280802d040614bc49680eb1c8e03d408d816d12e1081e01d848f134e0ad40ad820701ca08344698dcd041e316c2bb846d0a0238d428c420f9b3602d421f420d8076229c08d4207807607ee0b4816d17c107d624780ee83df01ac40c41ed84b610bc23a8db883c7096c0e0c4770dd5065e01d848f111105ee01d83cb054905de01d87d10fa62064427416180a205820a4c427019b00ec5a283fb07ee316c0a480cd0a3214540f6414998b60fdc1fd862f0c66052401d85b8829300ec2bb899d03da1462092c3cb12e20e640e780bf1bc503c607884270291045e49688d712a903c609c8427085203c42808adb02720fbc38980430c8e11dc32d86831cc61032078c0f102720b1c213849518b611b41fd80cd100a196c03f895a81e30b1c213881907f6033631783a080e7105c20d8c5a80d701cc07880cd007601ac00f87a10ae50336078801f0f42217403580cd022e177401b80f1003e0bb4531815902f5045e01b80f1003e00243d0871701ca0ad4282802d040624b4723811b02d205b43088be105da045a035c501003e03c43d0806b0a3a21740ad865b03ce249470d8653032d01ae03582f303ba007c0788037024a05dc07380f502ae05ee34287a10e2e08d4027865302462e7c09b8dc7054207d20bbc0e5056a2f14313896c824b01ac179801f01e21e8438b8037124a049415a8116824b242c3d0871701ce194c09181371b8e03d415082330fa238c208bc9251c36039414b82a1024501ae28080cd003e03c43d08717006e049407282b5005a00241018925125a242c7238117023604d40b4861101a22f840e981cd05da08dc32983b302ae01aa092ca63019b03c40218121125a391c0928501019a007c0f54125806e04844928e5b12ee24b446b890b01e2010c00f87a10e2e1a0c32d847704b61bac4028317026e0bb40268237012e048c1bb8dc705421f4419a412183ba1fc208cc2b70e2a1d9c4c98995131a373408c40f1856e1c5401b801f01e200244078659024237340928767132a263408cce171c3638b41e98bbf0231049628085070a1600ec3d7818a8243196440780f101ca0adc38a801f1202264c6ce875f05da1e4442e40f181ce0adc38a880f0cb201cc07889931bd6373447381e10ad62c52078c7670ebe140428187910ced01ce01b80458012032a01bc01f0fd600dc4808121008a07bc38a82b700e50116327801f05d60bcc1768207008a076c1c28b9b198a05dc07886fb018605ec13884f103f6078c40782b701b629a40928a6e82b7009c0168ae8824300dc4c9801f0f221e8440786590e2a0cb2039c29905420a9a022c2f305da0902020c1c5054d00de6f5856b003e00dc3d787eb0c9e04840228dcd00e60f4c113801f006e1ebc01d87eb0c9e056c236846f0c022e6c020889307ca0b94153415b9b9a01cc00f80370f5e00ec0ad84270a4d056e00f87af01ab00ec2bc4073806e193c7114045806e007c039808704b60e1401b838d009a035423a80c3008a37e4049851b1301035600f80370f5e00ec3f5864f0c0210dc1ea86c118b607042eb845f08ce02b46e340738f5e00ec6e6802b08ee1fc432d80d5081900de00f87eb0c9e01cc01b80f3856a039432c87150a0e258c4ca898d1c2e386c7168bbf127e0a7a039c01f0c9e07bc40786590e2a0adc079815b040e0adc38a880f116e37ac00f898d132e386c48a829f053238740078127070a0834531825b08ea0e0c1c38601064601ca106c0e7173611d458a4207803e0bac17982ed1736090423a817681e707bc15b87150cb2203c00f80f302b71d9c3af81930f22056a079c64f129e07bc40788b9040a0bb41c2801f0fd60adc38a88b7131a386c6ce82991c3a039c00782a1040e1b043618457045e01f40ab80f2840f253c0f788b9101e1bb427d825b14c508161c2801f198a090437689c709f5080e32d8505005a079a0f7c717003e07ba100c42708da244c323881c83fb19641868e3d079907e623f856e83ef194c00e85c7017a051448983f8810b1c5c3d081eb015e1c5c3d086830ca6039c042812314c604dc15082350d2a0bc46e3815903eb384c6d741ef8f4202ba0f6c44b092107ae09c80430cb611dc280840d124a039c44d87a10a4614a438b865317ce04dc37a8009046e115c22e84631b8e1f842ce80f502ae0574060807a83d311fc62d41e7881a128c20541e58cb62752062c16902fa031404741e1884e3694564412f809a00ac094812f02d205f428080c115a1076602684770056122c0618c5b084e1fc4492892d1136235c03a85e10121072623684770add071e27b891309e507062c7859b105506fe05f804d0121064e2808192837b28645698d9506321b2423a86590d0e) (ReplayFast.packedGroup 6 0x191c3a041c780320f3a0e0c4e700d5065e00c8196836711d40e440ab815600ea0cac68b0681064e16a8c5a8323075401d418b846e36aa0b9c95700d50446088806a82db0064721414780321e1a0a0c0190f09047628381928117022c26541038d220c42031c0190f11008609c8477058e010c00c851d022e1e243f880f10f4900660a080630e2e008400c8805028e00240b6879b0f221dc4081811d1c0505b603187170042198c00c801f028e002427f814103ba1794379881f0d960e4c47b86b118a60b4447386f500ba115c23084bd098e167423a80bf030e014c01c8f24828f018c01080ca8283018c38b80210272198c00c88050076040428c87a502b605cc0c580090de6030c1e184fe80c700840318101021b366c0664063821a00643cc81410206018c00f880508ea04743ea8121136226d43c682f5166e267a086c0190282179400f879900c6008409c881f07b2380c3b8814702fe05b40868c87020a2e1a0b6c5e50f322c2c086c1b30889042656984788207006400f80210272009c02189d707b21dc40a3817f02062b1c0868ae6820704240818b66828f17940ca81351615047637980c308ea0f0c1c2824112f604740f1414180c6008406c41218de6179442a40d9885e2b6a031c01900c6013402186ef001220140e480d909f625f44ba8e0d12960244287806d007d036600c801f001200842178c5b08f61bbc32387d300c601a440f86cb04a2314c1fd86310bf21674038c46307ed01a634182590581018e00481f90043018c06c80630042006400f80690d0e201423b825901e237ea031c0690d0e2014031847704b237ec0e6814880c700840348063003201c409089751296052c11a803e824300640318071087e316c236865b100a256c0a54071804201a40318019003e196c1f78799040614140b689251246250c38989610c8e13f475980d102fe1a92010c06900c6006400f881f0d96201438b80710f221e943b881470042080c28289231cb6250c4bb86f503ba239c71b814108ba136c0a28eb317be05fc47a4021838225dc72d8121038225d46f780710ede1dc4329871700d2013c00c801f0d0e018c40f81c709a2094401082190c8608d40c841c180e21dbc3b886530e2e006400f80690d0e018c32d881f100a05040e384d104a2008437186430dde064634581f0828f01c43b887a50032007c034868700c6196c402816d0d2a07cc4bf8141038e09440a3416d80d21a1c0e0407180d21a1c038816d032207064788202832301c4329871700c6006400f86cb0bea261423283150ffd05b603480710032007c34380630cb62014163869503e625fc0a08189006a051c12881f70251051e37186ef02a105063438259038101c638b82ad024501a600c801f0d9601c438b816d00d2051c32981230282371c3ff82ac828f006400f819102da099c0a386ef0d0601c403187a50ee2071c10189250dea252c22b8d3e838f062401a81f709a101a60c8816d00e2194c38b81db00c6006400f86cb0c861dbc034419182da01c400c865b100a010c23b895b12ee396c0ee840880d3194c00f826700aa27c411487511b8e077c03487ff0b66093c6dd8289038d05b6031815100e3018c00c801f100a01c40b68d6b15a611941c282410d8a25ec37684fd155105b600c801f0cb60fbc40286830dde191c6f4896b12ee00fc4ad86e308ee09440a340718032196c1f7816d0d06191c038885882db018c29640ff85fe27da06cc0350032007c0c482c70151018e0318019003e207c243844b00121112031c019003e11bc62d8063032219ec1048283051e111c01d80d91b6e02e454985eb02fd036600c801f18b6018c0c882090cf6111c01d828d051e0a24141842708de1bcc00488050086030c5548a930786292453a838512f60ca4193832110a213a454c8a3314c22a5c2db83010e91018e00c801f00122b4c62d842708de1bcc40280630412082c223803b02da349c02180c30bd62a541e18d6f050e0e1448b811e80c7006462d846f0de6018c06180d880c7006400f846f0de6207c0b685e51a4e03fc031416d8032007c23786f3140a00245698c5b084e196c402803b1a4e17ac6b7817f005a2dec57189251cb6386c4bb86e10d0218ac343816d13ee347c07282eb021e0a7a0f1c6f308ea13ea0e6c1c1124e080a0b9c46d08ea05ca0e0c65b038105b63c0877b0c85059628e84d0803724e405a4019903207bc00c801b02ca073412d8043009a05c4213802f085e11d40b641cd903207bc00c801b02ca05c4026804304b6316c236816d812e05b4460402f88ee00ba0dfc46d08de11220b2c1650202196c00d815b091e00640f788190076139c4808dcd114e079a0b2c01b003207bc409881702ca20620b6cf2309cd059638980e5056a139c4808dcd040608320a0c631070a0ff40048462803700640f78819100a04e438983ef0cb6006c53180fb028219143238164803704e423b80431032096c32d81ef00320a8c389880502da006c0fa416d809a0bb420e8db9012e18440df816903a607341d9887102ae05b44868337066608dc232416d9e46396c14c81e7056630f200cc819100a081c00c813902da298c12d804308ee006c20e8db90c2206fc2ad416d803204e432d83ef03de1c4c40288190ad603ec0f986450c8e25fc6c7816588de144200dc8c111ae)) (q (ReplayFast.packedGroup 6 0x373406980b3884e36946cd40958086006c38880e5007a2b4c712404380360aec0218901004a37344cb83d30cb201cc6cd80d30036010c4808dcd07a60aec01289970cb201cc6cd808b82ba3842039c5071bfd010e02a80e5070a076c36680a08063006c296801f0f2600c405f80c3018e099c36881ed007200d423684d88063006c3c9801f008602ec1518031131637540128983132e267c30e86451c4a3842018ca63003e010c05d801b0a5a0e1401840638cba1ab420440318faa1e4c00f871108ea196440386f300e6215c32a812107660eec2ef817d03a6073c0ab8063000a002c071836b02c6122c11c81d9043607c401889fd0129018e3c984750cb2201c379807305461c44059808b005608e4159850100c502ee1c28241101902ce37988070cb21e4c00f871105461f54039885702420eec045851b1aa5022e17b875e80e726c44da878d05ea126437040638de6007c3ea88570776218a021c01b0f26007c388852d04a2099c23a8659100e078c4bb897d124238343af875d1b72024c15982bb0a02009c0b48130807b00a40b882bd0236391c4cb820a803714b400d847500e60434296803d0bca1bcc039866300c6039400d804d018602cc1c281db01762b4c213864318b60fe46b3808b0006130c49980431cca22540478a170ed61db4507810f13e902ee00d8063009a14b401e85e500e60394061804301660e142228457000612fc4998937126a399444a82f5113636e43118079133e08bc6e04073807a14b400d80c308e201cc21487f1124624cc7418457088901ce00d80630a5a2b4c01e80c302920ff422b86f3023d018e01e801b0a5a03ac078813908e2030c37987f10042248c2f288e0807b14b400d80c301d6010c00c8475007a04e416380bb0916079462d892d008e235c0be87a918f236e201ec0eb020614b400d8475009a030c3898043016600641c281db15a6018c05a8663007a190c4608db9039a023c12887a902d237241d681c70efe1db446689d70066273c4c481b914c9018e072804d018624944968e1b11ae0a6c14e8db9039a023c15982eb04a21ea40b483a6807b03ac00d852d01ca1c4c7918103053a0bac0ea829b0566392456980b3070a076c33182dd0c86041400b803d006608ac11f807300c61e9c13b410581ca11d4061801913ae38bc3b582150f520ea4167843500ba100454b410385420a8c12540eb8e26006c021852d03b6096c075813901ca0ad423a8db911823c8c72481a9053d03ae296801b08e2096c0218db91182396c245814315c5006e081801b01d601541518dca81d714b43898d9914c60ad405a80e50301006e075801b01ce0594077c01f03e9006e296801b016a249470d82b50499006e02a801b0a5903ae02a852d14c603ac00dcdcb0e26006c0c840eb8166298c282802d0a5a10a432d8203124a24b44918e1b1c8e250c49d8c81003e28641ef82b501d5035e32d820301ae123c2808062816703bc02a8179070a27c46cc8713020a039415a829f1202373400f8a19025a14b405a8ad31c0614946ca8469016505e60778179020700e470185250cc601541c281db15a6190c4b485f109061184081419181ca22f447d4179820a03bc296817908de196c38982a31b321ab43814179820a03bc29689f70e26039415182eb00360a72082ca6301df14b4082813908e2010c3c880190186013424580ef04a2096c07882c70042316c3f88799125a235c02380c503fd03be09c8471008636e44608e5b03ca03ba082c04d01ca1c4c29684750f220064061817904820a8c0828191016a10a432d8505124a1c0c64089291c6608cc70d82eb1dba09440b482b3076106463cc852d018611d43c88019032210d402e8989144a1564547419195a6316c1fc844b0d761afc3548888820b0a8c56987131c46006c245865b0186039423a829b18b60acc2218063131214041198105144905e6296847500861e441088db911823c8c7248e5b02f202d41c28ae91b36146400b89cf01920e54031417981ca1c4c3c8838504061e640bc801704560bac14e829f05420a8c15a824a82f3076c1c28ad30cc6190c38f871d01ca00642968e2f13ae38b410a85250efe1ea40bc88cd14320d54446819106bd05e656980e50e260e141518243053a05e42a5805b08f21672108c52d08ea2b4c06180e50e26010c00c838503b609444e38dc1139e13a415182eb053a24046e6838d0422023c0b480b50cc62ba44eb86430f321dfc0ff424b8482233470a424981a6079a0eac3850476097427440c9803e04e42478ae90a3200f4064806282ab0adc0aa815d8f2203520aac65d01a61d8a057c05902ba0552056c7eb006e0e1401d81d50f5e224c40d80af072217e40564247900e159a122c4370093146c02441eb8f4207ac416407f80fe239a099c0e70265032601d80c8837700640dd4243854609e2062c0c5031108b611a822c847319745f5423380562b42017c02b005d028613380a083af0a3c0eb42258cba16020a7c259029d087e6e98ad2843b19641e6421b8a1635a210ac029114508460148840841b08d459e420b8cb2258a104c0e71585081e156856883f719644078d8f0d0e25dc45580130b510206016808083ef1a3c19241f1803e0c020d3c1a70e2d07be38a84ae83db030c6db41df8cba2e820eac03b07a90736014883a8393) (ReplayFast.packedGroup 6 0x1544798f231cb6009c6f381110fe211bc00582b3006a068421d405580d615ac021404b8a0627ea013c61d1e46396c6f3800b0811009603582b70a0637fa002c047000a0bcc07782b70d1a0a8414c80251201003e6ce800f035d00966f5856a800b007c00281f4802f09b44ba4005856e039c002801b03b601ac531868d01ea008c0138df708aa005c0888971068a0d4c11589790d0209b445f4017808e24040128dcd132e0262002c06b0086006c023801f002e007402a806102ae012c00280070d1a0a8414d890103ea06d4341862c813307840aa405585660adc5d5404b80aa012c00d8061015a22c404c845708b6182a056c68d0542011c6ea8e6502220a6c4b8800b0153096c20e40998df22aea04ac507081d024e31e816c81171e84035882c810f017c08e87a080ef239c32c808700ee07e402dc05b07a5021e62d861104c201e626783f680ef0134473879518b611b430886590a0e01d60148e11132626341c68e1b13160a8c092405b8a0e1e5425d403d924600a40f3803d0a0a142c0a4403d805210245e2845480731bd4473842f0006366a018c17d11b5006e00d805b00ea14b401e805504ce089c4fb82eb006201dc01c807900ba239a03bc71703be298a02dc07700b600c403a803d13ee0bac133852d003613b40f68c41023e077c3ce40778036067202dc075007a27dc113891f04ce0154296805b0072088403c841900ee01d400d8e37007a016c0438659007203fc241848512e613e407180e70576141c4a04077803600f4113807504ce015429688e70072244c21e80bd00ee02da01ec52d00ea030c026801b09da016c1c2803d08ea122c0158c5b084e2b8c492892d1246226c46b8933011e12fc26081690bbe1bb437987eb0d8608bc11d807b02ae06643d484d303a101e605b8193017a01de070817e80eb006c01b405b8036193a023c71300d5010e323801a807b016c490852d003613b401e80870cb211d406180370c9e0e1447384271b3610d40238043117624f426084bf0dda1bcc36985df0bce1fac4e6834d04c1011e00d88e71b36109c37a805b1e46021c01b87150a5a11d40028001000637dc02389331cca144c0548d550d19018e06e818e808f14b400d84ed08ea030c023405b8a5a006c2768475018622d449b804311ce109c023c4c1097e1bb4379805a808714b400d84ed070a00f4128804d018601e403b822f02ae2fd201ec52d08ea006c061864f070a00f437686f30fd61b0c0cf822f08ae011c02688b51182010a023c52d018611d400d864f007a1bb41c286f30fd61b0c117819f08ae011c03181dd097d018e00d8087006e1c541c287eb033e115c32786c3045e19642968475009a030c2ef805b00f222c47328093012205a4013802901ce018c2f380ec80c724843d481c31125016e2ef801b070a1fac0cf864f0d8600dc29682d1032a239c05684350bce000c4c48260808f013449989351cca226c021c091000201e201ec01b0a5a11d402680c303b600c427684c1126624d4732889b0122009c000802900ee039c0ab87b7004500c60ee801b803600f4531401b8a5a011c01e80430a02006c6fb87df01ba11d4018810301860e1409e81a5073e0afc1cb80bb114213a40a981b914c1006e01880470206010c280804d0a5a030c01e801b0e220e14015847100c6249449681171c36235c159829901320314175825114120692023c043007a00c400d82b70a02013429680c3008e00ac23880630a062494496803b1c36235c088808f12f216ea023c2b70a5a030c6fb89df08ea096c407862f008e230446b8f2312fe0444102404781ce20d4049404380361964026852d018600f400d83850086016c4028475008e0acc04a808b0466249449681691c36226c46b80e7013204a41288ded002e08a403088a1045e055c1758e0500e90256296801b007a010c02d880506e2011e38880470ecd016e296803d00860254159805b0116139202dc095056600c4296801b007a010c02d8385125a235c02680c301ce05d40158471025e0264062801704a20d5407b822907a206e204ac0310a5a006c01e804300b6040c02680c30e220e1402387630f22025414c829b05d6001400580b308e2022c1198925125a05a444d88d71b72094405d84e9075a08bc4cc87a88167146c33b409592023734059808b0a3615d2045c02b08e2103202dc711056e3c64023c9931b9a02cc1674043803614b402182b71bfe264c4c6894f1c3604445698475101e0812021c01b0f2a00f4388852d00861d8c159804700b637dc62d820900e7027c35485830155016e023852d0916316a023c01b0e221e54021875d100a1d8c159804d0a5a030c01e803100be016c2388e3304660944023816903fd016e29680c3007a37dc02e8475152e037410440438062040c00d87950a5a030c01e8711132626346e68e1b020e022c1598043053a0bac0ea8073059d010e6fb852d03b6038c104802301ba016c0c78042811700f429689931b9a041c6fb898d1c3600c4081801b0f2a030c38881db0532039c175802303aa016c021807380be10d402e80db0299010e073812b18b500f6018801b0e220aec07280430116141c01e81030cb2262c78180728117010c018801b0a5a0254081898b120200946e680b301d619644cb808a81d714b400d804300620254081898b1202))) (q (q (ReplayFast.packedGroup 6 0xf2438a803501ce04a4159800d0076196c3b388db100a201c3c8806f14322232006c65b07261814479800b1cb6079a000c0310022196c1f78005000e062400980270d06002400a801d058e00343898647027607cc531800100de06ea00ec0070026009c00480150062039c00880050e2a298c000806f003a0ab43f786f5036e03e4053845d0e321c6c00b8bde803b00140098007002200c40138009002a1c54531800100de1a0c32d83ef031209b43238167131a08b41598eb105d60072000c65b07de0e4c178815911e608b472d864703ce1bd400084570419009e00980310022196c00280070312006c24a86870a5a11bc20289251bde1a540378027058e06ea013c01300361a1c008865b0a5a11bc24a8031080a24946f78695143200146e6899301ce001c01a81890e2a009c3ca88da804f009c473403181ce004400380050a02140c2684017903617ec738401381ce001c01a8005031238fc01880090d06039c008865b07de001400381890026005c2368993131a298c62d894f1c0e35e437a84df017100c607380110cb6001c00284950a5a11bc2f286f311920b1c26880a30a02031c6b684048043014c48e400d800a0b1c006401d900a0eaa009c7150a0607f2008c007000a004428d8308802300840048139000e00d40028ad3003a0fec21a8433002201bc50c8013004e04fc09980df057e0b0c40d80830df6222a013c08910ba18e40434013800a06240518013057e0b0c06780828023001c010800900361a1c569801d07f6017409c8659000a062c34a88f71d2e009c0638159002201ec59384ec804f006c34a88f312423c8c0738715006a00140c480a3035a236c159805f0f2a00c200ec02100122b4c00d804f01ce04e400380050312179437988070f2e005c00e8993021609446f58e6d1362009c1c98121084e017421a84330fa202e40f684c70266115c0eb82bf0586020a018c881076900ae23081ca803b0084004801b0d0e04e432c8715000e00d400281890bca1bcc40387970dc6331c4bb878d045e24844d88017043a215400e8501023a1f4407e8637074a1b0a013c0271266008437985e50012006c3438139000a001c0c48313122225dc49080170b8e101c29b402782161e34010800900361a1c09c8005000e06244888017003a0272012c2f106ad008600381f8802f196438a8007006a00140c488070f2e08743af85010711005600280d10c220982008c04f000a062c34a81591afd001e00880090036014412c8007084e030c00a8bdb0fe1005600a8d9b000d005600880c30012006c0288259002a2f6c0f240158022030c004801b08ea001c00281391bee017438a806304121f7c15985010062017c0c1879501610046003843f002211dc32d80170d06001400a8027002a005c003842700221fc4492804d1b9a264c49688d708ee00ac32d8683000a1c54100850304da1bd41e284df014e09840608a951526024454786d30aa21d7200ac01108ee001400384270fe224b446b802b0a26005c72d89770cb61a0c37780150dca009412889130dea137c0538a950bee2dea00bc007084e006c12c8051002200ac23b87f1005e249449681691bde235c10b809105e202fc0608013800a1a92008c42f000d0036042808a800f316c003800d09160122006c007000a316c23682450cb600ac0108adb0d060034401826d124a0922006c683061a005c1c54007809a001462d846d000e002424580c3003604e46fb8715001a004c10487df0566174431280110063096434382310c0a002c0b04013891601ca006c48b0272196438a800900361a1c6fb80e708da001448881130f2e25dc04f89210061001e0028c5b08da004c003865b00562b6c341800d004f00940f5400d8d06196c62d846d0a06103404688e6800f004c0028c5b08da04e438a865901b21a0c03b80cb01821e543238007004e379412c823511e6058400688aa804f01c4002806f18b611f423d8df701ce076c0118059004e011c290804b0c6618c46e8404b87f2003c1e280a7102a39c2023c0e71bee076c011800513be18bc31c8d831c6e003a013c47d08f61f943f9859d0a4205bc4ef40078c8e1c5411b87d905461cf44c18987182a22dc00389988027316c23680130cb600ac00a8adb0d06239c012c02b000a03c43898647131d005638a88070f2e140c11c401398b611b409c80d900fe0c32008c44b08a206f2007c0591af50016008865b07de003c02380fb0022196c1f7800f000a011c035801b14c61a0c0d8825b005611dc6f488a513062644460892b03ce14f42a481c903561cfa008c00f000a011c0358139056e1e5432c880f0ebe264c4c68deb071a386c088801500260034008829b024e0a8418780a914c5005631689610d06006a007c06b00860bcc3238645000a005462d8adb07f2118400784950916121c2c6858f0b96174418585dd0bce3272007c06b001e001200ac06b000a0054007c1390f2a0adc035804305e61874023880f0ebe264c4c68deb1c36003a00ac06b00860054479856a802b007c0358647084e009c50c861d000a3c8c72d8921004a012c15087350e720c3c02a846908ca11bc00a80ab1a35015632283fc809701ac02182f30c8e191430e8047003e0a6414e82b30016079c57185010c0211946be80930d81009e03580430c8e187400282a30096) (ReplayFast.packedGroup 6 0x1cb4011801b004a1c4c00c4025801a25c415686f5040e0d6422b822f002d008e000804d00521a1c12c821900ca024200cc01b008600d2007c03b0002003400c80d90d0606cc026802900de003c11a8de504b2058447b80bf018238344b886111b52025a007c007001600343d387ab00de10bc62d847b08fa01c462980250cc62334011863d0c661c743b6876b001e0ea4211822b04c60974019823d0425008e006800b0002001c46681db0cc603940fb8e690b3a02bc02c851700460acc20d816c8077002c0068001003200942178c5b08fa032c06c86470fa61bbc1fd80690c9a23343de8701073625c40af818c8033001c0008025085e032c0d980d90cc603941fd8633028e0acc28b8019000200343418029046a379412c81611c2602fc4b3803f007318442ad4019800e0004006800b004a10bc62d847b08fa01c40d980cb01b2198c0728141028e0acc28b83cb003207dc3cc86ef07ee0f140538e28803300344668e69015e006201bc115000100d6341801c806300041f786710405009e003843701910046000800708ee007c7248e5b0fe2035c21382b30021004e000802d009a096c0b881a2801b0004005800d003e0bb40e0806b1202375415187131dfa24244c180130036010c11b80090d061f6439e869d06760cd43c886ed02b20ecc3088e3a803b00740004019800e147c292859c801b003415187130026006c021823700121a0c3ec8019004a06c44b3843f09dd00960038101086e033200cc001001a0a8c389801300361a0c0218019003b0fbc32d8e63040500660038001001a0a8c389801300361a0c3ec8009046e010c331842f033613ba009c00101ca00941c9400d801a00241c58001000e002c0068683001208dc0728013005a080c2828925125a239c37a8def1296391c4898457014e137c26d8695002a27ac00b87a111a1005e00386830dde34fa00ac00104ce233c05c4013808a003600380010e2e006c1c988f31cb600343d284b90fce083c474400d8002006c1c988f31cb6080c01c8001000e006c1c988f31cb6080c70989b10e2e004c150800d06460cbc06c812317ce179437984a68027001c000801b072623cc72d82030cc63c8c178871701ca0a5c159814702da140406c805f11cd003600d839311ee3a5c118804f09da01f2005c019000f0004006800b005a142c32e81e71256001c34180130c8e1272009c001001600b4285865d03ce37344c982ad048e38443f78791054d0036000800b005a142c32e81e7124a386c0b98001000e1a0c009800b005a142c32e81e71b9a264c4928e1b12560aec38a800d1316384424e826d01420a843c886450c7a1d42009c001001600b4285865d03ce396c4bb892d11ae001c004868308ee10940e6830d0f521844000800b005a142c32e81e7124a001c040826d02d21bd447384df03a5002e003800903f20004005880f000e002432c804d002a11b400940158002096c0b88029000e2314212400b800e002400a800b03d100560038009085d002e62d846d000e005c0058015001211f423d801d004e0fec03886310c66170473480f508422f7a013c00118b611b4003800b002a00ec02686830cb208dc1fd83f708ae087c4b38e65039a03543c88074803b316c2368007002e002c06980158002316c2368029000e0024283807702d600540e64017808a001a009cc5b012a0462003c001000e00dc3888659101e0aa40008013000e03cc6cd4013800e00dc388801b062635d40fd40078002007400387110cb2006c00b83d3124a0fbc4b086451b9a264c2858027029606fc1fe8461002600c4394872f1a72346c2e88e0a804f0004003865900b6005a00ec001000e1c4432c801b002e0f4c49283ef1aea258200bc01b000e1964167842701b2366c00980010f2a141c07282bb092638444ca898d1cee386c49d897109a9004e000801b003a124c50c4007800200743f580270a0e239c00383d3124a1bd470d846500be0102003c0010036004c00e87eb004e239c283801700be124c037879b0c72001c700881b0b92223200bc001003a180400980270a0e006c32c87eb0c9e0aec072849300de005c0038940804f000400d87af0926217200ec2cf004e0072018c2bb0ec5009e00087930e22109c32c8807004e00c46cd846f044900c600088070cb21e4c2838eb1132a26340858e771c3626c46fa81210e6e262a013c0010e22025429f80d8803b000416789130576109c009801b0d0e201c00e84ed004e124c00087f7055a0ba4153856d034d009e00086f3100e196428387650bca264c4a78e6d0dc6131c12881ec803b03641238000802b392c04d40138002004c061801b00a200a423a868704b2053c0b0809105d608bc11888c111ae3c8c4bf891100de28640e2835a8027000406c815115b6109c0a5879503dd0046000817100523172005c001009a196438880290f260c34403897712fa25d44908e0d1296357c3af850f007e043c036808e800f000431c871b0a623802002ca190af500060028007031200041e48007006a039c002818900021c5400580090d06004432d801304da263446d8791087e0352009c001001600241c5400b8002004432d8007006a00140c480e706120f24280871502520acc0098993131a373470d81e700160a6c150868c8027001c008801b000a000418485010312)) (q (ReplayFast.packedGroup 4 0x2e0018005001207e2002c00700060004006800b000a052c00780c715a60ff422b82cf084e040408f86ed0de619a2007c003001a00140bf817a800b0034000852d0026001438984290a0a00b400d804f01ca1a1c05a8031003a24944918e1b1bde24cc4a180111432003c09a85e712761cbc2b24011800211bc214802d0bca00440338ea88027003400380190be60424009401980060034074815f030e0082009c007000614e405282cf0b3a017402b802a801f00040068003000e006c07283cb12e205fc0dd82b309a9000e001800f001200dc00d88bf1bde15aa001c0010006003c014800908ea006c12c8db911820b3c72d820e80070034000800f018600a400484750032006c12c814f0d0e36e417581611cca08bc4998003084e0174008806f14320d7c4b8813501ba2892008c5e50de61312002c007001a1c5c33f400380020034005800f001201340148475003609645698687003203940618c5b07f2118400186a9113a1bb43798004801f0004003800f003e008c247802700262304072801080470004026800f02e2096c0118427005e10ba011cc5b00f20034007801f0072000462d846d056a039428b400f800e003c00c843f01990066006800108ee196c02680e5005200c41018505007a249449689671bde235c7238223039a) (q (ReplayFast.packedGroup 3 0x4001800d000a001c005800f0202196c0ad8013084e00242378ae30036286472d82570d0e065c4bb84d6801f00040088003000a005410189251c360ad4072800f0e26366414f4015802200140008003002a07e2009c0070016004c24780d480270044002800100260056004801b0e260612009c00300222b6c00781f8802301ac002400b803e0016003800d0006002c08083ef000a0024341865b071610fc6ba83f707f605dc6f484570c6225ac4f882350d45002e000800d000e000c0058505005a0014072800904062494496894b1c8e003c47386f50ca604dc4898457028a005c11a8014801f1a0c32387130039) (ReplayFast.packedGroup 0 0x9800f087e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529136 : (runProg 6 (evenMask 217) (s529136,get4 s529136 0) p529136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1004 := (m.upC 19 0 [27, 51] (by decide))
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
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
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
  have Z5324 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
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
  have Z5469 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [6] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [9] [] 0 0 (by decide))
  have Z5876 := (m.poolC false [10] [] 0 0 (by decide))
  have Z5877 := (m.poolC false [15] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [20] [] 0 0 (by decide))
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
  intro h6 h10 h25 h34 h55 h76 h106
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u20 := Z989
  have u84 := Z990
  have u89 := (R u25 Z1235 25)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u119 := (R u55 Z2787 55)
  have u74 := (R Z5875 u10 10)
  have u98 := (R Z5882 u34 34)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s529136 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3209,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1013 84),Z4607,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1770,Z5456,Z1770,Z1770⟩,Z2472⟩,⟨⟨Z300,Z3307,Z300,Z300⟩,⟨(R u84 Z1214 84),Z4863,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z2012,Z5641,Z2012,Z2012⟩,Z2681⟩,⟨⟨Z515,Z3559,Z515,Z515⟩,⟨Z1488,(R Z5042 u76 76),Z1488,Z1488⟩,⟨Z2189,Z5802,Z2189,Z2189⟩,Z2886⟩,⟨⟨Z759,Z3830,Z759,Z759⟩,⟨Z1573,Z5299,Z1573,Z1573⟩,⟨(R u109 Z2314 109),Z5889,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3042⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3258 u119 119),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1058,Z4715,Z1058,Z1058⟩,⟨(R Z1814 u97 97),Z5487,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u49 Z2492 49)⟩,⟨⟨Z334,Z3323,Z334,Z334⟩,⟨Z1288,(R Z4885 u106 106),Z1288,Z1288⟩,⟨Z2037,Z5693,Z2037,Z2037⟩,Z2758⟩,⟨⟨Z554,Z3620,Z554,Z554⟩,⟨Z1511,Z5123,Z1511,Z1511⟩,⟨Z2230,Z5825,Z2230,Z2230⟩,(R Z2942 u89 89)⟩,⟨⟨Z785,Z3868,Z785,Z785⟩,⟨Z1597,Z5337,Z1597,Z1597⟩,(R u45 Z2331 45),Z3079⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3275,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1111,Z4779,Z1111,Z1111⟩,⟨(R u98 Z1858 98),Z5519,(R u98 Z1858 98),(R u98 Z1858 98)⟩,(R u113 Z2519 113)⟩,⟨⟨(R u6 Z355 6),Z3385,(R u6 Z355 6),(R u6 Z355 6)⟩,⟨Z1374,(R Z4916 u76 76),Z1374,Z1374⟩,⟨Z2053,(R Z5734 u106 106),Z2053,Z2053⟩,Z2781⟩,⟨⟨(R Z591 u10 10),Z3716,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1529,Z5189,Z1529,Z1529⟩,⟨Z2246,(R Z5848 u106 106),Z2246,Z2246⟩,Z2971⟩,⟨⟨Z812,Z4030,Z812,Z812⟩,⟨Z1629,Z5369,Z1629,Z1629⟩,(R u45 Z2386 45),(R u45 Z3117 45)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3291,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1163,Z4818,Z1163,Z1163⟩,⟨(R u98 Z1956 98),Z5604,(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R u113 Z2604 113)⟩,⟨⟨(R Z405 u70 70),Z3456,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u84 Z1425 84),(R Z4985 u76 76),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2070,Z5760,Z2070,Z2070⟩,(R u55 Z2808 55)⟩,⟨⟨(R u74 Z709 74),Z3771,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1551,Z5233,Z1551,Z1551⟩,⟨Z2262,Z5867,Z2262,Z2262⟩,Z3022⟩,⟨⟨(R Z934 u66 66),Z4322,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1651,Z5410,Z1651,Z1651⟩,Z2440,Z3185⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3218,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1017 84),(R Z4654 u106 106),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1788,Z5462,Z1788,Z1788⟩,Z2477⟩,⟨⟨Z310,Z3311,Z310,Z310⟩,⟨(R u84 Z1221 84),Z4872,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2025,Z5645,Z2025,Z2025⟩,(R u113 Z2712 113)⟩,⟨⟨Z520,Z3598,Z520,Z520⟩,⟨(R Z1498 u89 89),(R Z5047 u76 76),(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨Z2204,Z5810,Z2204,Z2204⟩,(R Z2890 u119 119)⟩,⟨⟨Z767,Z3849,Z767,Z767⟩,⟨Z1580,Z5307,Z1580,Z1580⟩,(R u109 Z2318 109),Z3048⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3262 u119 119),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1072,(R Z4745 u76 76),Z1072,Z1072⟩,⟨Z1823,Z5498,Z1823,Z1823⟩,(R u49 Z2497 49)⟩,⟨⟨Z341,Z3327,Z341,Z341⟩,⟨(R u74 Z1331 74),Z4892,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2041,Z5708,Z2041,Z2041⟩,Z2763⟩,⟨⟨(R Z559 u76 76),Z3647,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1515,Z5147,Z1515,Z1515⟩,⟨Z2234,Z5829,Z2234,Z2234⟩,Z2957⟩,⟨⟨Z790,Z3879,Z790,Z790⟩,⟨Z1601,Z5348,Z1601,Z1601⟩,(R u45 Z2336 45),Z3084⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3279,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1125 u70 70),Z4791,(R Z1125 u70 70),(R Z1125 u70 70)⟩,⟨Z1894,Z5555,Z1894,Z1894⟩,(R u113 Z2549 113)⟩,⟨⟨Z378,Z3395,Z378,Z378⟩,⟨(R Z1388 u89 89),(R Z4935 u76 76),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2057,Z5742,Z2057,Z2057⟩,Z2785⟩,⟨⟨(R u109 Z648 109),Z3729,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1534,Z5212,Z1534,Z1534⟩,⟨Z2250,Z5855,Z2250,Z2250⟩,Z2985⟩,⟨⟨Z823,(R Z4102 u76 76),Z823,Z823⟩,⟨Z1634,Z5386,Z1634,Z1634⟩,(R u109 Z2409 109),(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3295,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1176,Z4830,Z1176,Z1176⟩,⟨(R u98 Z1967 98),Z5624,(R u98 Z1967 98),(R u98 Z1967 98)⟩,(R u20 Z2646 20)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3471,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u84 Z1438 84),(R Z4990 u76 76),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2074,Z5780,Z2074,Z2074⟩,(R u55 Z2812 55)⟩,⟨⟨Z724,Z3811,Z724,Z724⟩,⟨Z1556,Z5247,Z1556,Z1556⟩,⟨Z2273,Z5872,Z2273,Z2273⟩,Z3026⟩,⟨⟨(R u84 Z970 84),Z4367,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1655,Z5414,Z1655,Z1655⟩,Z2454,Z3193⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3234,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1021 84),Z4678,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1797,Z5477,Z1797,Z1797⟩,Z2481⟩,⟨⟨Z323,Z3315,Z323,Z323⟩,⟨Z1232,Z4877,Z1232,Z1232⟩,⟨(R Z2029 u119 119),Z5651,(R Z2029 u119 119),(R Z2029 u119 119)⟩,(R u113 Z2726 113)⟩,⟨⟨Z533,Z3609,Z533,Z533⟩,⟨Z1502,(R Z5052 u76 76),Z1502,Z1502⟩,⟨Z2217,Z5815,Z2217,Z2217⟩,(R u49 Z2895 49)⟩,⟨⟨Z774,Z3854,Z774,Z774⟩,⟨Z1588,Z5316,Z1588,Z1588⟩,(R u109 Z2322 109),Z3052⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3267,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u6 Z1084 6),(R Z4749 u76 76),(R u6 Z1084 6),(R u6 Z1084 6)⟩,⟨(R u98 Z1846 98),Z5504,(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R u113 Z2507 113)⟩,⟨⟨Z346,Z3372,Z346,Z346⟩,⟨(R Z1336 u89 89),Z4896,(R Z1336 u89 89),(R Z1336 u89 89)⟩,⟨Z2045,(R Z5725 u106 106),Z2045,Z2045⟩,Z2771⟩,⟨⟨(R Z563 u76 76),Z3661,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1520,Z5169,Z1520,Z1520⟩,⟨Z2238,Z5834,Z2238,Z2238⟩,Z2962⟩,⟨⟨Z795,Z3887,Z795,Z795⟩,⟨Z1605,Z5359,Z1605,Z1605⟩,(R u109 Z2359 109),Z3091⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3283,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1129,Z4801,Z1129,Z1129⟩,⟨(R u109 Z1911 109),(R Z5566 u106 106),(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u113 (R u98 Z2554 98) 113)⟩,⟨⟨Z388,Z3425,Z388,Z388⟩,⟨(R Z1393 u89 89),(R Z4949 u76 76),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2061,Z5748,Z2061,Z2061⟩,(R u55 Z2795 55)⟩,⟨⟨(R u109 Z660 109),Z3756,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1542,Z5216,Z1542,Z1542⟩,⟨Z2254,Z5859,Z2254,Z2254⟩,(R Z2996 u106 106)⟩,⟨⟨Z827,Z4254,Z827,Z827⟩,⟨Z1639,Z5393,Z1639,Z1639⟩,(R u109 Z2419 109),Z3158⟩⟩,⟨⟨⟨(R u6 Z265 6),Z3299,(R u6 Z265 6),(R u6 Z265 6)⟩,⟨(R Z1180 u119 119),Z4838,(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨Z1984,Z5629,Z1984,Z1984⟩,(R u84 Z2663 84)⟩,⟨⟨(R u74 Z491 74),Z3519,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u25 Z1452 25),(R Z5023 u76 76),(R u25 Z1452 25),(R u25 Z1452 25)⟩,⟨Z2078,Z5785,Z2078,Z2078⟩,(R u55 Z2843 55)⟩,⟨⟨Z741,Z3817,Z741,Z741⟩,⟨Z1560,Z5268,Z1560,Z1560⟩,⟨(R (R Z2290 u76 76) u106 106),Z5878,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3031⟩,⟨⟨(R u20 Z1004 20),Z4446,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5431,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2458,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3244,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1046 u17 17),Z4702,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1808,Z5483,Z1808,Z1808⟩,Z2486⟩,⟨⟨Z330,Z3319,Z330,Z330⟩,⟨(R u25 (R Z1257 u17 17) 25),Z4881,(R u25 (R Z1257 u17 17) 25),(R u25 (R Z1257 u17 17) 25)⟩,⟨Z2033,Z5661,Z2033,Z2033⟩,Z2754⟩,⟨⟨Z537,Z3614,Z537,Z537⟩,⟨Z1506,Z5087,Z1506,Z1506⟩,⟨Z2223,(R Z5820 u106 106),Z2223,Z2223⟩,(R u113 Z2924 113)⟩,⟨⟨Z781,Z3858,Z781,Z781⟩,⟨Z1592,Z5323,Z1592,Z1592⟩,(R u109 Z2326 109),Z3064⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3271,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1104,Z4767,Z1104,Z1104⟩,⟨Z1850,Z5512,Z1850,Z1850⟩,(R u113 Z2512 113)⟩,⟨⟨Z350,Z3378,Z350,Z350⟩,⟨(R u25 Z1355 25),Z4900,(R u25 Z1355 25),(R u25 Z1355 25)⟩,⟨Z2049,Z5729,Z2049,Z2049⟩,Z2775⟩,⟨⟨(R Z587 u10 10),Z3692,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨Z1524,Z5182,Z1524,Z1524⟩,⟨Z2242,(R Z5841 u106 106),Z2242,Z2242⟩,Z2966⟩,⟨⟨Z803,Z3990,Z803,Z803⟩,⟨Z1616,Z5365,Z1616,Z1616⟩,(R Z2381 u106 106),Z3102⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3287,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u55 Z1145 55),Z4808,(R u55 Z1145 55),(R u55 Z1145 55)⟩,⟨(R u6 Z1939 6),Z5584,(R u6 Z1939 6),(R u6 Z1939 6)⟩,(R u55 (R u49 Z2586 49) 55)⟩,⟨⟨(R Z401 u70 70),Z3432,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u20 Z1408 20),(R Z4973 u76 76),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2066,Z5755,Z2066,Z2066⟩,(R u55 Z2804 55)⟩,⟨⟨(R u6 Z685 6),Z3764,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1547,Z5220,Z1547,Z1547⟩,⟨Z2258,Z5863,Z2258,Z2258⟩,Z3005⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4286 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1644,Z5404,Z1644,Z1644⟩,(R u109 Z2423 109),Z3176⟩⟩,⟨⟨⟨(R u6 Z270 6),Z3303,(R u6 Z270 6),(R u6 Z270 6)⟩,⟨(R u20 Z1199 20),Z4854,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u55 Z1997 55),(R Z5635 u106 106),(R u55 Z1997 55),(R u55 Z1997 55)⟩,(R u84 Z2672 84)⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u106 106),Z3525,(R (R u74 (R Z510 u66 66) 74) u106 106),(R (R u74 (R Z510 u66 66) 74) u106 106)⟩,⟨Z1477,(R Z5032 u76 76),Z1477,Z1477⟩,⟨(R u45 Z2084 45),Z5792,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2880⟩,⟨⟨Z753,Z3822,Z753,Z753⟩,⟨Z1565,Z5287,Z1565,Z1565⟩,⟨(R (R Z2294 u76 76) u106 106),Z5884,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3035⟩,⟨⟨(R u84 Z1009 84),Z4455,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z5443,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,Z2467,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3210,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1014 84),Z4626,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1771,Z5459,Z1771,Z1771⟩,Z2473⟩,⟨⟨Z303,Z3308,Z303,Z303⟩,⟨(R u84 Z1215 84),Z4864,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2016,Z5642,Z2016,Z2016⟩,(R u55 (R u49 Z2682 49) 55)⟩,⟨⟨Z517,Z3560,Z517,Z517⟩,⟨(R Z1495 u89 89),(R Z5043 u76 76),(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨Z2197,Z5803,Z2197,Z2197⟩,(R Z2887 u119 119)⟩,⟨⟨Z760,Z3842,Z760,Z760⟩,⟨Z1575,Z5302,Z1575,Z1575⟩,⟨(R u109 Z2315 109),Z5890,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3044⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3259 u119 119),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1063,(R Z4742 u76 76),Z1063,Z1063⟩,⟨(R Z1815 u97 97),(R Z5488 u106 106),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u49 Z2493 49)⟩,⟨⟨Z335,Z3324,Z335,Z335⟩,⟨(R u25 Z1295 25),(R Z4888 u106 106),(R u25 Z1295 25),(R u25 Z1295 25)⟩,⟨Z2038,Z5695,Z2038,Z2038⟩,Z2759⟩,⟨⟨Z555,Z3642,Z555,Z555⟩,⟨Z1512,Z5143,Z1512,Z1512⟩,⟨Z2231,Z5826,Z2231,Z2231⟩,Z2946⟩,⟨⟨Z786,Z3874,Z786,Z786⟩,⟨Z1598,Z5341,Z1598,Z1598⟩,(R u45 Z2332 45),Z3080⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3276,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1117,Z4784,Z1117,Z1117⟩,⟨(R u98 Z1859 98),Z5549,(R u98 Z1859 98),(R u98 Z1859 98)⟩,(R u113 (R Z2521 u97 97) 113)⟩,⟨⟨(R u6 Z357 6),Z3386,(R u6 Z357 6),(R u6 Z357 6)⟩,⟨Z1384,(R Z4928 u76 76),Z1384,Z1384⟩,⟨Z2054,Z5739,Z2054,Z2054⟩,Z2782⟩,⟨⟨(R u45 Z622 45),Z3725,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1530,Z5197,Z1530,Z1530⟩,⟨Z2247,(R Z5849 u106 106),Z2247,Z2247⟩,Z2973⟩,⟨⟨Z817,Z4034,Z817,Z817⟩,⟨Z1630,Z5370,Z1630,Z1630⟩,(R u45 Z2393 45),(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3292,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1166,Z4820,Z1166,Z1166⟩,⟨(R u98 Z1961 98),Z5616,(R u98 Z1961 98),(R u98 Z1961 98)⟩,(R u113 Z2615 113)⟩,⟨⟨Z406,Z3460,Z406,Z406⟩,⟨(R u84 Z1429 84),(R Z4986 u76 76),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2071,(R Z5770 u106 106),Z2071,Z2071⟩,(R u55 Z2809 55)⟩,⟨⟨(R u74 Z710 74),Z3773,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1552,Z5241,Z1552,Z1552⟩,⟨Z2263,Z5869,Z2263,Z2263⟩,Z3023⟩,⟨⟨(R u84 Z967 84),Z4334,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1652,Z5411,Z1652,Z1652⟩,Z2446,Z3186⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u55 Z3220 55),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1018 84),(R Z4658 u106 106),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1789,Z5463,Z1789,Z1789⟩,Z2478⟩,⟨⟨Z320,Z3312,Z320,Z320⟩,⟨(R u84 Z1225 84),Z4873,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2026 u119 119),Z5646,(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R u113 Z2713 113)⟩,⟨⟨Z522,Z3599,Z522,Z522⟩,⟨(R Z1499 u89 89),(R Z5048 u76 76),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨Z2209,Z5811,Z2209,Z2209⟩,(R Z2891 u119 119)⟩,⟨⟨Z770,Z3850,Z770,Z770⟩,⟨Z1582,Z5308,Z1582,Z1582⟩,(R u109 Z2319 109),Z3049⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3263 u119 119),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1074,(R Z4746 u76 76),Z1074,Z1074⟩,⟨Z1843,Z5499,Z1843,Z1843⟩,(R u49 Z2499 49)⟩,⟨⟨Z342,Z3328,Z342,Z342⟩,⟨Z1332,Z4893,Z1332,Z1332⟩,⟨Z2042,Z5712,Z2042,Z2042⟩,Z2764⟩,⟨⟨(R Z560 u76 76),Z3649,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1516,Z5161,Z1516,Z1516⟩,⟨Z2235,Z5830,Z2235,Z2235⟩,Z2958⟩,⟨⟨Z792,Z3881,Z792,Z792⟩,⟨Z1602,Z5349,Z1602,Z1602⟩,(R u45 Z2339 45),Z3085⟩⟩,⟨⟨⟨Z194,Z3280,Z194,Z194⟩,⟨(R Z1126 u70 70),Z4794,(R Z1126 u70 70),(R Z1126 u70 70)⟩,⟨(R u109 Z1899 109),Z5557,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u113 Z2550 113)⟩,⟨⟨Z384,Z3399,Z384,Z384⟩,⟨(R Z1389 u89 89),(R Z4941 u76 76),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2058,Z5743,Z2058,Z2058⟩,Z2786⟩,⟨⟨(R u109 Z653 109),Z3730,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1536,Z5213,Z1536,Z1536⟩,⟨Z2251,Z5856,Z2251,Z2251⟩,(R Z2993 u106 106)⟩,⟨⟨(R Z824 u76 76),(R Z4103 u76 76),(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1635,Z5388,Z1635,Z1635⟩,(R u109 Z2410 109),(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3296,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1177 u119 119),Z4832,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R Z1974 u70 70),Z5626,(R Z1974 u70 70),(R Z1974 u70 70)⟩,(R u20 Z2647 20)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3475,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1447,(R Z5006 u76 76),Z1447,Z1447⟩,⟨Z2075,Z5781,Z2075,Z2075⟩,(R u55 Z2813 55)⟩,⟨⟨Z729,Z3813,Z729,Z729⟩,⟨Z1557,Z5260,Z1557,Z1557⟩,⟨Z2274,Z5874,Z2274,Z2274⟩,Z3028⟩,⟨⟨(R u84 Z971 84),Z4402,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1656,Z5415,Z1656,Z1656⟩,Z2455,Z3195⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3238,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1022 84),Z4694,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1798,Z5480,Z1798,Z1798⟩,Z2482⟩,⟨⟨Z324,Z3316,Z324,Z324⟩,⟨(R u25 Z1236 25),Z4878,(R u25 Z1236 25),(R u25 Z1236 25)⟩,⟨Z2030,Z5652,Z2030,Z2030⟩,Z2734⟩,⟨⟨Z534,Z3610,Z534,Z534⟩,⟨Z1503,(R Z5053 u76 76),Z1503,Z1503⟩,⟨Z2219,Z5816,Z2219,Z2219⟩,(R u49 (R u25 Z2902 25) 49)⟩,⟨⟨Z776,Z3855,Z776,Z776⟩,⟨Z1589,Z5318,Z1589,Z1589⟩,(R u109 Z2323 109),Z3053⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3268,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1085,Z4760,Z1085,Z1085⟩,⟨(R u98 Z1847 98),Z5505,(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u113 Z2508 113)⟩,⟨⟨Z347,Z3373,Z347,Z347⟩,⟨Z1341,Z4897,Z1341,Z1341⟩,⟨Z2046,Z5726,Z2046,Z2046⟩,Z2772⟩,⟨⟨Z564,Z3689,Z564,Z564⟩,⟨Z1521,Z5178,Z1521,Z1521⟩,⟨Z2239,Z5835,Z2239,Z2239⟩,Z2963⟩,⟨⟨Z796,Z3888,Z796,Z796⟩,⟨Z1606,Z5360,Z1606,Z1606⟩,(R u109 Z2363 109),Z3099⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3284,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u55 Z1133 55),Z4802,(R u55 Z1133 55),(R u55 Z1133 55)⟩,⟨(R u109 Z1912 109),Z5575,(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u113 (R u98 Z2556 98) 113)⟩,⟨⟨Z389,Z3427,Z389,Z389⟩,⟨(R u20 Z1396 20),(R Z4953 u76 76),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2062,Z5749,Z2062,Z2062⟩,(R u55 Z2796 55)⟩,⟨⟨(R u109 Z664 109),Z3760,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1543,Z5217,Z1543,Z1543⟩,⟨Z2255,Z5860,Z2255,Z2255⟩,(R Z2997 u106 106)⟩,⟨⟨(R Z828 u76 76),Z4266,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1640,Z5394,Z1640,Z1640⟩,(R u109 Z2420 109),Z3169⟩⟩,⟨⟨⟨(R u6 Z267 6),Z3300,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨(R Z1181 u119 119),Z4841,(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨(R u55 Z1985 55),(R Z5632 u106 106),(R u55 Z1985 55),(R u55 Z1985 55)⟩,(R u84 Z2664 84)⟩,⟨⟨(R (R u74 (R Z506 u66 66) 74) u76 76),Z3521,(R (R u74 (R Z506 u66 66) 74) u76 76),(R (R u74 (R Z506 u66 66) 74) u76 76)⟩,⟨(R u25 Z1458 25),(R Z5025 u76 76),(R u25 Z1458 25),(R u25 Z1458 25)⟩,⟨Z2080,Z5786,Z2080,Z2080⟩,(R u55 Z2848 55)⟩,⟨⟨Z746,Z3818,Z746,Z746⟩,⟨Z1561,Z5272,Z1561,Z1561⟩,⟨(R (R Z2291 u76 76) u106 106),Z5880,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3032⟩,⟨⟨(R u20 Z1006 20),Z4450,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u98 Z1750 98),Z5435,(R u98 Z1750 98),(R u98 Z1750 98)⟩,Z2460,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3247,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1048 u17 17),Z4706,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1809,Z5484,Z1809,Z1809⟩,Z2487⟩,⟨⟨Z331,Z3320,Z331,Z331⟩,⟨(R u25 (R Z1259 u17 17) 25),Z4882,(R u25 (R Z1259 u17 17) 25),(R u25 (R Z1259 u17 17) 25)⟩,⟨Z2034,Z5662,Z2034,Z2034⟩,Z2755⟩,⟨⟨Z538,Z3615,Z538,Z538⟩,⟨Z1507,Z5090,Z1507,Z1507⟩,⟨Z2224,(R Z5821 u106 106),Z2224,Z2224⟩,(R u113 Z2927 113)⟩,⟨⟨Z782,Z3860,Z782,Z782⟩,⟨Z1594,Z5324,Z1594,Z1594⟩,(R u109 Z2327 109),Z3069⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3272,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1106,Z4769,Z1106,Z1106⟩,⟨Z1852,(R Z5514 u106 106),Z1852,Z1852⟩,(R u113 Z2514 113)⟩,⟨⟨Z351,Z3380,Z351,Z351⟩,⟨(R u25 Z1357 25),Z4901,(R u25 Z1357 25),(R u25 Z1357 25)⟩,⟨Z2050,Z5730,Z2050,Z2050⟩,Z2776⟩,⟨⟨(R Z588 u10 10),Z3694,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1525,Z5183,Z1525,Z1525⟩,⟨Z2243,(R Z5842 u106 106),Z2243,Z2243⟩,Z2967⟩,⟨⟨Z805,Z3998,Z805,Z805⟩,⟨Z1622,(R Z5366 u106 106),Z1622,Z1622⟩,(R u45 Z2383 45),Z3103⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3288,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u55 Z1149 55),Z4809,(R u55 Z1149 55),(R u55 Z1149 55)⟩,⟨(R u6 Z1940 6),Z5592,(R u6 Z1940 6),(R u6 Z1940 6)⟩,(R u55 (R u49 Z2587 49) 55)⟩,⟨⟨(R Z402 u70 70),Z3433,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u20 Z1411 20),(R Z4975 u76 76),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2067,Z5756,Z2067,Z2067⟩,(R u55 Z2805 55)⟩,⟨⟨(R Z694 u10 10),Z3765,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1548,Z5221,Z1548,Z1548⟩,⟨Z2259,Z5864,Z2259,Z2259⟩,Z3009⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4294,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1645,Z5405,Z1645,Z1645⟩,(R u109 Z2424 109),Z3179⟩⟩,⟨⟨⟨(R u6 Z271 6),Z3304,(R u6 Z271 6),(R u6 Z271 6)⟩,⟨(R u20 Z1201 20),Z4855,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2004,Z5638,Z2004,Z2004⟩,(R u84 Z2673 84)⟩,⟨⟨(R (R (R u74 (R Z511 u66 66) 74) u76 76) u106 106),Z3553,(R (R (R u74 (R Z511 u66 66) 74) u76 76) u106 106),(R (R (R u74 (R Z511 u66 66) 74) u76 76) u106 106)⟩,⟨Z1481,(R Z5033 u76 76),Z1481,Z1481⟩,⟨(R u109 Z2122 109),Z5793,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2881⟩,⟨⟨Z755,Z3823,Z755,Z755⟩,⟨Z1568,Z5288,Z1568,Z1568⟩,⟨(R u45 Z2297 45),Z5885,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3037⟩,⟨⟨(R u84 Z1010 84),Z4494,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u106 106),Z5449,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u106 106),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u106 106)⟩,Z2469,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3211,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1015 84),Z4634,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1786,Z5460,Z1786,Z1786⟩,Z2474⟩,⟨⟨Z308,Z3309,Z308,Z308⟩,⟨(R u84 Z1219 84),Z4868,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2021,Z5643,Z2021,Z2021⟩,(R u49 Z2688 49)⟩,⟨⟨Z518,Z3561,Z518,Z518⟩,⟨(R Z1496 u89 89),(R Z5045 u76 76),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2198,Z5806,Z2198,Z2198⟩,(R Z2888 u119 119)⟩,⟨⟨Z761,Z3845,Z761,Z761⟩,⟨Z1578,Z5303,Z1578,Z1578⟩,(R u109 Z2316 109),Z3046⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3260,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1070,(R Z4743 u76 76),Z1070,Z1070⟩,⟨(R Z1817 u97 97),Z5494,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u49 Z2495 49)⟩,⟨⟨Z336,Z3325,Z336,Z336⟩,⟨(R Z1314 u10 10),Z4889,(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2039,Z5698,Z2039,Z2039⟩,Z2760⟩,⟨⟨Z556,Z3644,Z556,Z556⟩,⟨Z1513,Z5144,Z1513,Z1513⟩,⟨Z2232,Z5827,Z2232,Z2232⟩,Z2949⟩,⟨⟨Z788,Z3875,Z788,Z788⟩,⟨Z1599,Z5346,Z1599,Z1599⟩,(R u45 Z2333 45),Z3081⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3277,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1120,Z4788,Z1120,Z1120⟩,⟨Z1862,(R Z5552 u106 106),Z1862,Z1862⟩,Z2522⟩,⟨⟨Z362,Z3388,Z362,Z362⟩,⟨Z1385,(R Z4932 u76 76),Z1385,Z1385⟩,⟨Z2055,Z5740,Z2055,Z2055⟩,Z2783⟩,⟨⟨(R u45 Z628 45),Z3726,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1532,Z5205,Z1532,Z1532⟩,⟨Z2248,Z5853,Z2248,Z2248⟩,Z2976⟩,⟨⟨Z818,(R Z4058 u76 76),Z818,Z818⟩,⟨Z1631,Z5371,Z1631,Z1631⟩,(R u45 Z2394 45),(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3293,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1167,Z4823,Z1167,Z1167⟩,⟨(R u98 Z1962 98),Z5619,(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u25 (R u1 Z420 1) 25),Z3467,(R u25 (R u1 Z420 1) 25),(R u25 (R u1 Z420 1) 25)⟩,⟨(R u84 Z1431 84),(R Z4987 u76 76),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2072,(R Z5771 u106 106),Z2072,Z2072⟩,(R u55 Z2810 55)⟩,⟨⟨(R u74 Z716 74),Z3774,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1553,Z5242,Z1553,Z1553⟩,⟨Z2264,Z5870,Z2264,Z2264⟩,Z3024⟩,⟨⟨(R u84 Z968 84),Z4350,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1653,Z5412,Z1653,Z1653⟩,Z2452,Z3188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u55 Z3222 55),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1019 84),Z4674,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1791,Z5469,Z1791,Z1791⟩,Z2479⟩,⟨⟨Z321,Z3313,Z321,Z321⟩,⟨(R u84 Z1226 84),Z4875,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2027 u119 119),Z5647,(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R u113 Z2714 113)⟩,⟨⟨Z529,Z3601,Z529,Z529⟩,⟨Z1500,(R Z5049 u76 76),Z1500,Z1500⟩,⟨Z2210,Z5812,Z2210,Z2210⟩,Z2892⟩,⟨⟨Z772,Z3852,Z772,Z772⟩,⟨Z1583,Z5309,Z1583,Z1583⟩,(R u109 Z2320 109),Z3050⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3264,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1075,(R Z4747 u76 76),Z1075,Z1075⟩,⟨(R Z1844 u34 34),Z5502,(R Z1844 u34 34),(R Z1844 u34 34)⟩,(R u49 (R Z2505 u17 17) 49)⟩,⟨⟨Z343,Z3331,Z343,Z343⟩,⟨(R u74 Z1333 74),Z4894,(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨Z2043,Z5721,Z2043,Z2043⟩,Z2768⟩,⟨⟨(R Z561 u76 76),Z3651,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1518,Z5164,Z1518,Z1518⟩,⟨Z2236,Z5832,Z2236,Z2236⟩,Z2959⟩,⟨⟨Z793,Z3882,Z793,Z793⟩,⟨Z1603,Z5352,Z1603,Z1603⟩,(R u109 Z2357 109),Z3088⟩⟩,⟨⟨⟨(R u6 (R u1 Z195 1) 6),Z3281,(R u6 (R u1 Z195 1) 6),(R u6 (R u1 Z195 1) 6)⟩,⟨(R Z1127 u70 70),Z4796,(R Z1127 u70 70),(R Z1127 u70 70)⟩,⟨(R u109 Z1905 109),Z5560,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 (R u98 Z2551 98) 113)⟩,⟨⟨Z386,Z3422,Z386,Z386⟩,⟨(R Z1390 u89 89),(R Z4946 u76 76),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2059,Z5746,Z2059,Z2059⟩,(R u55 Z2789 55)⟩,⟨⟨(R u109 Z654 109),Z3732,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1537,Z5214,Z1537,Z1537⟩,⟨Z2252,Z5857,Z2252,Z2252⟩,Z2994⟩,⟨⟨(R Z825 u76 76),Z4170,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1636,Z5389,Z1636,Z1636⟩,(R u109 Z2411 109),(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3297,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1178 u119 119),Z4833,(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨Z1977,Z5627,Z1977,Z1977⟩,(R u20 Z2648 20)⟩,⟨⟨(R u65 Z443 65),Z3509,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u25 Z1448 25),(R Z5007 u76 76),(R u25 Z1448 25),(R u25 Z1448 25)⟩,⟨Z2076,Z5782,Z2076,Z2076⟩,Z2840⟩,⟨⟨Z730,Z3814,Z730,Z730⟩,⟨Z1558,Z5263,Z1558,Z1558⟩,⟨Z2276,Z5876,Z2276,Z2276⟩,Z3029⟩,⟨⟨Z988,Z4422,Z988,Z988⟩,⟨Z1657,Z5416,Z1657,Z1657⟩,Z2456,Z3196⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3241,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1023,Z4698,Z1023,Z1023⟩,⟨Z1799,(R Z5481 u106 106),Z1799,Z1799⟩,Z2483⟩,⟨⟨Z325,Z3317,Z325,Z325⟩,⟨(R u25 Z1239 25),Z4879,(R u25 Z1239 25),(R u25 Z1239 25)⟩,⟨Z2031,Z5658,Z2031,Z2031⟩,Z2748⟩,⟨⟨Z535,Z3612,Z535,Z535⟩,⟨Z1504,Z5077,Z1504,Z1504⟩,⟨Z2221,(R Z5817 u106 106),Z2221,Z2221⟩,(R u49 (R u25 Z2908 25) 49)⟩,⟨⟨Z777,Z3856,Z777,Z777⟩,⟨Z1590,Z5319,Z1590,Z1590⟩,(R u109 Z2324 109),Z3055⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3269,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u6 Z1086 6),Z4763,(R u6 Z1086 6),(R u6 Z1086 6)⟩,⟨(R u98 Z1848 98),Z5507,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u113 Z2510 113)⟩,⟨⟨Z348,Z3375,Z348,Z348⟩,⟨(R u25 Z1353 25),Z4898,(R u25 Z1353 25),(R u25 Z1353 25)⟩,⟨Z2047,Z5727,Z2047,Z2047⟩,Z2773⟩,⟨⟨Z572,Z3690,Z572,Z572⟩,⟨Z1522,Z5179,Z1522,Z1522⟩,⟨Z2240,Z5836,Z2240,Z2240⟩,Z2964⟩,⟨⟨Z799,Z3889,Z799,Z799⟩,⟨Z1609,Z5363,Z1609,Z1609⟩,(R u109 Z2364 109),Z3100⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3285,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1143,Z4805,Z1143,Z1143⟩,⟨(R Z1920 u97 97),Z5577,(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u113 (R u98 Z2558 98) 113)⟩,⟨⟨Z399,Z3428,Z399,Z399⟩,⟨(R u20 Z1402 20),(R Z4966 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2063,Z5751,Z2063,Z2063⟩,(R u55 Z2797 55)⟩,⟨⟨Z665,Z3761,Z665,Z665⟩,⟨Z1544,Z5218,Z1544,Z1544⟩,⟨Z2256,Z5861,Z2256,Z2256⟩,(R Z2998 u106 106)⟩,⟨⟨(R Z829 u76 76),Z4270,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1641,(R Z5397 u106 106),Z1641,Z1641⟩,(R u109 Z2421 109),Z3171⟩⟩,⟨⟨⟨(R u6 Z268 6),Z3301,(R u6 Z268 6),(R u6 Z268 6)⟩,⟨Z1182,Z4851,Z1182,Z1182⟩,⟨(R u55 Z1987 55),(R Z5633 u106 106),(R u55 Z1987 55),(R u55 Z1987 55)⟩,(R u84 Z2667 84)⟩,⟨⟨(R (R (R u74 (R Z507 u66 66) 74) u76 76) u106 106),Z3522,(R (R (R u74 (R Z507 u66 66) 74) u76 76) u106 106),(R (R (R u74 (R Z507 u66 66) 74) u76 76) u106 106)⟩,⟨Z1475,(R Z5030 u76 76),Z1475,Z1475⟩,⟨Z2081,Z5787,Z2081,Z2081⟩,(R u55 Z2850 55)⟩,⟨⟨Z747,Z3820,Z747,Z747⟩,⟨Z1562,Z5281,Z1562,Z1562⟩,⟨(R (R Z2292 u76 76) u106 106),Z5881,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3033⟩,⟨⟨(R u84 Z1007 84),Z4451,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),Z5437,(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,Z2461,Z3201⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3250,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1049 u17 17),Z4710,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨(R Z1812 u97 97),Z5485,(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u49 Z2490 49)⟩,⟨⟨Z332,Z3321,Z332,Z332⟩,⟨(R u25 (R Z1260 u17 17) 25),(R Z4883 u106 106),(R u25 (R Z1260 u17 17) 25),(R u25 (R Z1260 u17 17) 25)⟩,⟨Z2035,Z5667,Z2035,Z2035⟩,Z2756⟩,⟨⟨Z550,Z3618,Z550,Z550⟩,⟨Z1509,Z5101,Z1509,Z1509⟩,⟨Z2225,Z5823,Z2225,Z2225⟩,(R u113 Z2930 113)⟩,⟨⟨Z783,Z3861,Z783,Z783⟩,⟨Z1595,Z5326,Z1595,Z1595⟩,(R u109 Z2328 109),Z3077⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3273,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1107,Z4773,Z1107,Z1107⟩,⟨Z1853,Z5515,Z1853,Z1853⟩,(R u113 Z2515 113)⟩,⟨⟨Z352,Z3382,Z352,Z352⟩,⟨Z1360,Z4902,Z1360,Z1360⟩,⟨Z2051,Z5731,Z2051,Z2051⟩,Z2777⟩,⟨⟨(R Z589 u10 10),Z3696,(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1526,Z5184,Z1526,Z1526⟩,⟨Z2244,(R Z5843 u106 106),Z2244,Z2244⟩,Z2968⟩,⟨⟨Z807,Z4018,Z807,Z807⟩,⟨Z1627,Z5367,Z1627,Z1627⟩,(R u45 Z2384 45),Z3104⟩⟩,⟨⟨⟨(R Z244 u70 70),Z3289,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1157,Z4810,Z1157,Z1157⟩,⟨(R u98 Z1951 98),Z5602,(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u49 Z2589 49)⟩,⟨⟨(R Z403 u70 70),Z3434,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u20 Z1414 20),(R Z4983 u76 76),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2068,Z5757,Z2068,Z2068⟩,(R u55 Z2806 55)⟩,⟨⟨(R u74 Z698 74),Z3767,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1549,Z5226,Z1549,Z1549⟩,⟨Z2260,Z5865,Z2260,Z2260⟩,Z3020⟩,⟨⟨(R u20 Z897 20),Z4295,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1646,Z5408,Z1646,Z1646⟩,Z2433,Z3181⟩⟩,⟨⟨⟨(R u6 Z272 6),Z3305,(R u6 Z272 6),(R u6 Z272 6)⟩,⟨(R u84 Z1209 84),Z4857,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2008,Z5639,Z2008,Z2008⟩,(R u84 Z2674 84)⟩,⟨⟨Z512,Z3555,Z512,Z512⟩,⟨Z1482,(R (R Z5036 u76 76) u106 106),Z1482,Z1482⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z5796 u106 106),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z2882⟩,⟨⟨Z756,Z3824,Z756,Z756⟩,⟨Z1569,(R Z5292 u106 106),Z1569,Z1569⟩,⟨(R u45 Z2312 45),Z5886,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3038⟩,⟨⟨(R u84 Z1011 84),Z4534,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u106 106),Z5450,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u106 106),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u106 106)⟩,Z2470,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u55 Z3216 55),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1016 84),(R Z4651 u106 106),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1787,Z5461,Z1787,Z1787⟩,Z2476⟩,⟨⟨Z309,Z3310,Z309,Z309⟩,⟨(R u84 Z1220 84),Z4870,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2024 u119 119),Z5644,(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R u55 (R u49 Z2694 49) 55)⟩,⟨⟨Z519,Z3564,Z519,Z519⟩,⟨Z1497,(R Z5046 u76 76),Z1497,Z1497⟩,⟨Z2199,Z5807,Z2199,Z2199⟩,(R Z2889 u119 119)⟩,⟨⟨Z764,Z3847,Z764,Z764⟩,⟨Z1579,Z5304,Z1579,Z1579⟩,(R u109 Z2317 109),Z3047⟩⟩,⟨⟨⟨Z88,(R Z3261 u119 119),Z88,Z88⟩,⟨Z1071,(R (R Z4744 u76 76) u106 106),Z1071,Z1071⟩,⟨Z1818,Z5495,Z1818,Z1818⟩,(R u49 Z2496 49)⟩,⟨⟨Z340,Z3326,Z340,Z340⟩,⟨(R u74 Z1326 74),Z4890,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2040,Z5704,Z2040,Z2040⟩,Z2762⟩,⟨⟨Z558,Z3645,Z558,Z558⟩,⟨Z1514,Z5146,Z1514,Z1514⟩,⟨Z2233,Z5828,Z2233,Z2233⟩,Z2952⟩,⟨⟨Z789,Z3876,Z789,Z789⟩,⟨Z1600,Z5347,Z1600,Z1600⟩,(R u45 Z2335 45),Z3083⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3278,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1123 u70 70),Z4790,(R Z1123 u70 70),(R Z1123 u70 70)⟩,⟨Z1869,Z5553,Z1869,Z1869⟩,(R u49 Z2527 49)⟩,⟨⟨(R u6 Z368 6),Z3390,(R u6 Z368 6),(R u6 Z368 6)⟩,⟨Z1386,(R Z4934 u76 76),Z1386,Z1386⟩,⟨Z2056,Z5741,Z2056,Z2056⟩,Z2784⟩,⟨⟨(R u45 Z634 45),Z3727,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1533,Z5211,Z1533,Z1533⟩,⟨Z2249,Z5854,Z2249,Z2249⟩,Z2983⟩,⟨⟨Z819,(R Z4070 u76 76),Z819,Z819⟩,⟨Z1633,Z5372,Z1633,Z1633⟩,(R u45 Z2397 45),(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3294,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1169,Z4825,Z1169,Z1169⟩,⟨Z1964,Z5621,Z1964,Z1964⟩,(R Z2626 u119 119)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3469,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u84 Z1435 84),(R Z4988 u76 76),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2073,Z5779,Z2073,Z2073⟩,(R u55 Z2811 55)⟩,⟨⟨(R Z721 u70 70),Z3810,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1555,Z5244,Z1555,Z1555⟩,⟨Z2267,Z5871,Z2267,Z2267⟩,Z3025⟩,⟨⟨(R u84 Z969 84),Z4366,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1654,Z5413,Z1654,Z1654⟩,Z2453,Z3189⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u55 Z3229 55),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1020 84),Z4675,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1796,Z5472,Z1796,Z1796⟩,Z2480⟩,⟨⟨Z322,Z3314,Z322,Z322⟩,⟨(R u84 Z1227 84),(R Z4876 u106 106),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2028 u119 119),Z5649,(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R u113 Z2725 113)⟩,⟨⟨Z531,Z3608,Z531,Z531⟩,⟨Z1501,(R Z5050 u76 76),Z1501,Z1501⟩,⟨Z2212,Z5813,Z2212,Z2212⟩,Z2893⟩,⟨⟨Z773,Z3853,Z773,Z773⟩,⟨Z1584,Z5315,Z1584,Z1584⟩,(R u109 Z2321 109),Z3051⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3266,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1076,(R Z4748 u76 76),Z1076,Z1076⟩,⟨(R u98 Z1845 98),Z5503,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u113 Z2506 113)⟩,⟨⟨Z344,Z3337,Z344,Z344⟩,⟨(R u74 Z1334 74),Z4895,(R u74 Z1334 74),(R u74 Z1334 74)⟩,⟨Z2044,Z5724,Z2044,Z2044⟩,Z2770⟩,⟨⟨(R Z562 u76 76),Z3654,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1519,Z5168,Z1519,Z1519⟩,⟨Z2237,Z5833,Z2237,Z2237⟩,Z2960⟩,⟨⟨Z794,Z3885,Z794,Z794⟩,⟨Z1604,Z5358,Z1604,Z1604⟩,(R u109 Z2358 109),Z3090⟩⟩,⟨⟨⟨(R u6 (R u1 Z200 1) 6),Z3282,(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,⟨(R Z1128 u70 70),Z4798,(R Z1128 u70 70),(R Z1128 u70 70)⟩,⟨(R u109 Z1906 109),Z5561,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2553 113)⟩,⟨⟨Z387,Z3424,Z387,Z387⟩,⟨(R Z1391 u89 89),(R Z4947 u76 76),(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2060,Z5747,Z2060,Z2060⟩,(R u55 Z2792 55)⟩,⟨⟨(R u109 Z659 109),Z3739,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1539,(R Z5215 u106 106),Z1539,Z1539⟩,⟨Z2253,Z5858,Z2253,Z2253⟩,(R Z2995 u106 106)⟩,⟨⟨(R Z826 u76 76),Z4234,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1638,Z5392,Z1638,Z1638⟩,(R u109 Z2412 109),Z3153⟩⟩,⟨⟨⟨(R u6 Z264 6),Z3298,(R u6 Z264 6),(R u6 Z264 6)⟩,⟨(R Z1179 u119 119),Z4837,(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨(R u55 Z1983 55),Z5628,(R u55 Z1983 55),(R u55 Z1983 55)⟩,(R u84 Z2661 84)⟩,⟨⟨(R u65 Z447 65),Z3517,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1449,(R Z5017 u76 76),Z1449,Z1449⟩,⟨Z2077,Z5784,Z2077,Z2077⟩,(R u55 Z2842 55)⟩,⟨⟨Z732,Z3816,Z732,Z732⟩,⟨Z1559,Z5267,Z1559,Z1559⟩,⟨Z2285,Z5877,Z2285,Z2285⟩,Z3030⟩,⟨⟨(R u20 Z1000 20),(R Z4442 u106 106),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5417,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2457,Z3197⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3243,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1045 u17 17),Z4699,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z1800,Z5482,Z1800,Z1800⟩,Z2485⟩,⟨⟨Z326,Z3318,Z326,Z326⟩,⟨(R u25 (R Z1256 u17 17) 25),Z4880,(R u25 (R Z1256 u17 17) 25),(R u25 (R Z1256 u17 17) 25)⟩,⟨Z2032,Z5659,Z2032,Z2032⟩,Z2752⟩,⟨⟨Z536,Z3613,Z536,Z536⟩,⟨Z1505,Z5085,Z1505,Z1505⟩,⟨Z2222,(R Z5819 u106 106),Z2222,Z2222⟩,(R u113 Z2921 113)⟩,⟨⟨Z778,Z3857,Z778,Z778⟩,⟨Z1591,Z5322,Z1591,Z1591⟩,(R u109 Z2325 109),Z3058⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3270,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u6 Z1096 6),Z4764,(R u6 Z1096 6),(R u6 Z1096 6)⟩,⟨Z1849,Z5508,Z1849,Z1849⟩,(R u113 Z2511 113)⟩,⟨⟨Z349,Z3376,Z349,Z349⟩,⟨(R u25 Z1354 25),Z4899,(R u25 Z1354 25),(R u25 Z1354 25)⟩,⟨Z2048,Z5728,Z2048,Z2048⟩,Z2774⟩,⟨⟨Z575,Z3691,Z575,Z575⟩,⟨Z1523,Z5180,Z1523,Z1523⟩,⟨Z2241,(R Z5839 u106 106),Z2241,Z2241⟩,Z2965⟩,⟨⟨Z802,Z3890,Z802,Z802⟩,⟨Z1610,Z5364,Z1610,Z1610⟩,(R u109 Z2365 109),Z3101⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3286,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u55 Z1144 55),Z4807,(R u55 Z1144 55),(R u55 Z1144 55)⟩,⟨Z1924,Z5579,Z1924,Z1924⟩,Z2575⟩,⟨⟨(R Z400 u70 70),Z3430,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u20 Z1405 20),(R Z4970 u76 76),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2065,Z5752,Z2065,Z2065⟩,(R u55 Z2801 55)⟩,⟨⟨Z671,Z3763,Z671,Z671⟩,⟨Z1545,Z5219,Z1545,Z1545⟩,⟨Z2257,Z5862,Z2257,Z2257⟩,Z2999⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4271,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1642,Z5403,Z1642,Z1642⟩,(R u109 Z2422 109),Z3173⟩⟩,⟨⟨⟨(R u6 Z269 6),Z3302,(R u6 Z269 6),(R u6 Z269 6)⟩,⟨(R u20 Z1188 20),Z4853,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨(R u55 Z1996 55),(R Z5634 u106 106),(R u55 Z1996 55),(R u55 Z1996 55)⟩,(R u84 Z2670 84)⟩,⟨⟨(R (R (R u74 (R Z509 u66 66) 74) u76 76) u106 106),Z3524,(R (R (R u74 (R Z509 u66 66) 74) u76 76) u106 106),(R (R (R u74 (R Z509 u66 66) 74) u76 76) u106 106)⟩,⟨Z1476,(R Z5031 u76 76),Z1476,Z1476⟩,⟨Z2082,Z5790,Z2082,Z2082⟩,Z2854⟩,⟨⟨Z748,Z3821,Z748,Z748⟩,⟨Z1563,Z5286,Z1563,Z1563⟩,⟨(R Z2293 u76 76),Z5883,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3034⟩,⟨⟨(R u84 Z1008 84),Z4454,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u106 106),Z5438,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u106 106),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u106 106)⟩,Z2466,Z3202⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3256,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1051,Z4711,Z1051,Z1051⟩,⟨(R Z1813 u97 97),Z5486,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u49 Z2491 49)⟩,⟨⟨Z333,Z3322,Z333,Z333⟩,⟨(R u25 (R Z1261 u17 17) 25),(R Z4884 u106 106),(R u25 (R Z1261 u17 17) 25),(R u25 (R Z1261 u17 17) 25)⟩,⟨Z2036,Z5676,Z2036,Z2036⟩,Z2757⟩,⟨⟨Z551,Z3619,Z551,Z551⟩,⟨Z1510,Z5122,Z1510,Z1510⟩,⟨Z2229,Z5824,Z2229,Z2229⟩,(R u113 Z2933 113)⟩,⟨⟨Z784,Z3866,Z784,Z784⟩,⟨Z1596,Z5329,Z1596,Z1596⟩,(R u45 Z2330 45),Z3078⟩⟩,⟨⟨⟨Z139,Z3274,Z139,Z139⟩,⟨Z1109,Z4776,Z1109,Z1109⟩,⟨(R u98 Z1855 98),Z5516,(R u98 Z1855 98),(R u98 Z1855 98)⟩,(R u113 Z2517 113)⟩,⟨⟨Z353,Z3384,Z353,Z353⟩,⟨Z1373,Z4903,Z1373,Z1373⟩,⟨Z2052,(R Z5732 u106 106),Z2052,Z2052⟩,Z2780⟩,⟨⟨Z590,Z3708,Z590,Z590⟩,⟨Z1527,Z5187,Z1527,Z1527⟩,⟨Z2245,(R Z5844 u106 106),Z2245,Z2245⟩,Z2970⟩,⟨⟨Z811,Z4019,Z811,Z811⟩,⟨Z1628,Z5368,Z1628,Z1628⟩,(R u45 Z2385 45),(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u6 Z249 6),Z3290,(R u6 Z249 6),(R u6 Z249 6)⟩,⟨Z1158,Z4812,Z1158,Z1158⟩,⟨Z1953,Z5603,Z1953,Z1953⟩,(R u113 Z2603 113)⟩,⟨⟨Z404,Z3439,Z404,Z404⟩,⟨(R u84 Z1422 84),(R (R Z4984 u76 76) u106 106),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2069,Z5758,Z2069,Z2069⟩,(R u55 Z2807 55)⟩,⟨⟨(R u74 Z703 74),Z3769,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1550,Z5231,Z1550,Z1550⟩,⟨Z2261,Z5866,Z2261,Z2261⟩,Z3021⟩,⟨⟨(R u84 Z920 84),Z4318,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1648,Z5409,Z1648,Z1648⟩,Z2435,Z3182⟩⟩,⟨⟨⟨(R u6 Z273 6),Z3306,(R u6 Z273 6),(R u6 Z273 6)⟩,⟨(R u84 Z1213 84),Z4858,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2010,Z5640,Z2010,Z2010⟩,Z2675⟩,⟨⟨Z513,Z3557,Z513,Z513⟩,⟨Z1487,(R (R Z5038 u76 76) u106 106),Z1487,Z1487⟩,⟨(R (R Z2158 u10 10) u34 34),(R Z5798 u106 106),(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,Z2883⟩,⟨⟨Z758,Z3825,Z758,Z758⟩,⟨Z1571,Z5298,Z1571,Z1571⟩,⟨(R u109 Z2313 109),Z5888,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3041⟩,⟨⟨(R u84 Z1012 84),Z4570,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1765,Z5452,Z1765,Z1765⟩,Z2471,Z3208⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529136 ok529136)
