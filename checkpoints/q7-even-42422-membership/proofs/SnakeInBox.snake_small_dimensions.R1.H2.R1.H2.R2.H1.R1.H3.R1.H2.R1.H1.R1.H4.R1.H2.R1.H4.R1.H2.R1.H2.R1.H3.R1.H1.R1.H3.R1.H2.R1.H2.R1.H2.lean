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
private def s529135 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 140204444672215) (lf 90119) (lf 90119)) (node (lf 15369412773) (lf 3318163) (lf 15369412773) (lf 15369412773)) (node (lf 9371810785588751483038) (lf 138546787287064) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1827037) (lf 7600977398250670227520) (lf 1827037) (lf 1827037))) (node (node (lf 1207006483456327690) (lf 139105067180221) (lf 1207006483456327690) (lf 1207006483456327690)) (node (lf 3154468879) (lf 864785697394393132) (lf 3154468879) (lf 3154468879)) (node (lf 8486430125394151096454) (lf 864777995511398430) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 141302345474257) (lf 9150666036628746534988) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 98966516678788) (lf 141304358969585) (lf 98966516678788) (lf 98966516678788)) (node (lf 105015642742935) (lf 7084333429808762830864) (lf 105015642742935) (lf 105015642742935)) (node (lf 936862535504150670) (lf 9150593961442522431532) (lf 936862535504150670) (lf 936862535504150670)) (lf 16712016073)) (node (node (lf 34636831121431) (lf 3293473) (lf 34636831121431) (lf 34636831121431)) (node (lf 106115557187765) (lf 9372026932528314974224) (lf 106115557187765) (lf 106115557187765)) (node (lf 12544308438262711230546) (lf 9150593965840568942644) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 8657969201))) (node (node (node (lf 1335443) (lf 70926621139061) (lf 1335443) (lf 1335443)) (node (lf 1368201) (lf 3309933) (lf 1368201) (lf 1368201)) (node (lf 106115691389089) (lf 9371657643955939688476) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510321749) (lf 1080969471202066496) (lf 6510321749) (lf 6510321749))) (node (node (lf 87420906365067) (lf 2089087) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288719377) (lf 918844286085726280) (lf 3288719377) (lf 3288719377)) (node (lf 128107668906183) (lf 1144001175227105310) (lf 128107668906183) (lf 128107668906183)) (node (lf 876647) (lf 9371954909019137376334) (lf 876647) (lf 876647))) (node (node (lf 30238650327047) (lf 9482770506747171700960) (lf 30238650327047) (lf 30238650327047)) (node (lf 12953526455) (lf 819734302656217104) (lf 12953526455) (lf 12953526455)) (node (lf 62127843418185) (lf 7600923345159537033262) (lf 62127843418185) (lf 62127843418185)) (lf 110016382146554406048989228)) (node (node (lf 105014031999119) (lf 3326259) (lf 105014031999119) (lf 105014031999119)) (node (lf 103915996946589) (lf 95663149137944) (lf 103915996946589) (lf 103915996946589)) (node (lf 135804116164807) (lf 7896125297933001785398) (lf 135804116164807) (lf 135804116164807)) (lf 7986913395))) (node (node (node (lf 13355901063) (lf 141303956283625) (lf 13355901063) (lf 13355901063)) (node (lf 10994736881380184383498) (lf 3162487) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 9445602264933327044768) (lf 8855301932278463594524) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6376054863) (lf 7896125307828606435400) (lf 6376054863) (lf 6376054863))) (node (node (lf 7600842271574581174410) (lf 1153061709118423230) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 3691421715) (lf 918813493921251344) (lf 3691421715) (lf 3691421715)) (node (lf 630859) (lf 6715425585324827770924) (lf 630859) (lf 630859)) (node (lf 1876069) (lf 1144050653250650196) (lf 1876069) (lf 1876069))) (node (node (lf 963870385950048390) (lf 3326211) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399583387) (lf 9371810759746200797200) (lf 103916399583387) (lf 103916399583387)) (node (lf 132505178595533) (lf 9150512897748741242926) (lf 132505178595533) (lf 132505178595533)) (lf 139104127590573)) (node (node (lf 53328528793625) (lf 3547567) (lf 53328528793625) (lf 53328528793625)) (node (lf 69823350956087) (lf 918836583665713176) (lf 69823350956087) (lf 69823350956087)) (node (lf 48934106603545) (lf 8265105215404137693238) (lf 48934106603545) (lf 48934106603545)) (lf 66528306045013))) (node (node (node (lf 2885804043) (lf 16980598971) (lf 2885804043) (lf 2885804043)) (node (lf 7315365933) (lf 3539325) (lf 7315365933) (lf 7315365933)) (node (lf 56630151028807) (lf 8264925058224903012382) (lf 56630151028807) (lf 56630151028807)) (node (lf 53332287299617) (lf 9298167929425630068808) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 792721505079378056) (lf 70926889525345) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 12685090997) (lf 6420178585559972954128) (lf 12685090997) (lf 12685090997)) (node (lf 44535523106831) (lf 9298023798844391161900) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577798375) (lf 1310752) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671579275) (lf 3457297) (lf 10671579275) (lf 10671579275)) (node (lf 68723570860077) (lf 8265069165716397735952) (lf 68723570860077) (lf 68723570860077)) (node (lf 132505178546321) (lf 9150404814656219037748) (lf 132505178546321) (lf 132505178546321)) (lf 7583948847)) (node (node (lf 106113677910161) (lf 3244369) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115691372719) (lf 1144024264971190296) (lf 106115691372719) (lf 106115691372719)) (node (lf 103972048137830297584173128) (lf 8855301948771138011194) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 1117027414004498612)))) (node (node (node (node (lf 1106053) (lf 140204310421719) (lf 1106053) (lf 1106053)) (node (lf 11745419399) (lf 3514795) (lf 11745419399) (lf 11745419399)) (node (lf 35738356260897) (lf 1135024762163740696) (lf 35738356260897) (lf 35738356260897)) (node (lf 1810587) (lf 8855355995265201438784) (lf 1810587) (lf 1810587))) (node (node (lf 1171471) (lf 141304224653533) (lf 1171471) (lf 1171471)) (node (lf 105015240155279) (lf 918829992434565166) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436416071) (lf 9298023791147809767454) (lf 5436416071) (lf 5436416071)) (node (lf 123709622460577) (lf 9372081008709192351820) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 98966516678788) (lf 141304358904001) (lf 98966516678788) (lf 98966516678788)) (node (lf 855785096552431766) (lf 8264925050528321617936) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1712209) (lf 9372080991117006307372) (lf 1712209) (lf 1712209)) (lf 7315742763)) (node (node (lf 86441664369572614550798350) (lf 3506473) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 103916399665325) (lf 819741997224149016) (lf 103916399665325) (lf 103916399665325)) (node (lf 65426915254295) (lf 9371783759039157452854) (lf 65426915254295) (lf 65426915254295)) (lf 132507057856721))) (node (node (node (lf 1351813) (lf 66528305946681) (lf 1351813) (lf 1351813)) (node (lf 1908901) (lf 3244399) (lf 1908901) (lf 1908901)) (node (lf 141300197744801) (lf 7084333436405832597532) (lf 141300197744801) (lf 141300197744801)) (node (lf 8389369941) (lf 8265105220901695832128) (lf 8389369941) (lf 8389369941))) (node (node (lf 96217938927759) (lf 8523800639) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702701) (lf 1008916280780783688) (lf 11879702701) (lf 11879702701)) (node (lf 1044953874766045382) (lf 8855446048566051340318) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1892581) (lf 9372062995410194464846) (lf 1892581) (lf 1892581))) (node (node (lf 84023517438318590189256710) (lf 9482770504547611443392) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16711688377) (lf 9371765723749927010320) (lf 16711688377) (lf 16711688377)) (node (lf 62127843418129) (lf 9371810776238875213870) (lf 62127843418129) (lf 62127843418129)) (lf 139104396091627)) (node (node (lf 7010483411371519295630) (lf 3244349) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 7084401006900703232156) (lf 1008905279020367896) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 122609976533143) (lf 9298077847537477845046) (lf 122609976533143) (lf 122609976533143)) (lf 942163))) (node (node (node (lf 1677860873) (lf 136905641107641) (lf 1677860873) (lf 1677860873)) (node (lf 129205167038635) (lf 3277175) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728707) (lf 8855355975473992138780) (lf 1728707) (lf 1728707)) (node (lf 17114603743) (lf 9298077857433082495048) (lf 17114603743) (lf 17114603743))) (node (node (lf 2214731791) (lf 70927023841401) (lf 2214731791) (lf 2214731791)) (node (lf 3959873555) (lf 1008885487810838544) (lf 3959873555) (lf 3959873555)) (node (lf 761933) (lf 7896026213243641315372) (lf 761933) (lf 761933)) (node (lf 958565) (lf 9298239994716249522262) (lf 958565) (lf 958565))) (node (node (lf 48932092911641) (lf 3178765) (lf 48932092911641) (lf 48932092911641)) (node (lf 1126004373065261210) (lf 8265042144118633463824) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 114912858284177) (lf 1116988373153251374) (lf 114912858284177) (lf 114912858284177)) (lf 9298240007368016167084)) (node (node (lf 35736342732825) (lf 3260741) (lf 35736342732825) (lf 35736342732825)) (node (lf 34638576148511) (lf 918839882200645656) (lf 34638576148511) (lf 34638576148511)) (node (lf 66526426882121) (lf 9371909859828724056118) (lf 66526426882121) (lf 66526426882121)) (lf 112434676557187077582389332))) (node (node (node (lf 11476885643) (lf 16846315707) (lf 11476885643) (lf 11476885643)) (node (lf 130303739125925) (lf 3211649) (lf 130303739125925) (lf 130303739125925)) (node (lf 12027736546106405347334) (lf 9371729702649489375262) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 106389051217826615441096736) (lf 9372062992111659581512) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 7674638256168252850312) (lf 70926621089857) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16443220149) (lf 7526983229984559317008) (lf 16443220149) (lf 16443220149)) (node (lf 6375989319) (lf 8265042159511796252716) (lf 6375989319) (lf 6375989319)) (node (lf 15503777959) (lf 1622086) (lf 15503777959) (lf 15503777959))) (node (node (lf 1286173) (lf 3227927) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 1080943082922999824) (lf 68723839311925) (lf 68723839311925)) (node (lf 8855378520966094717072) (lf 9371810779537410097204) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8523669583)) (node (node (lf 123708011454609) (lf 3277139) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200686117023) (lf 1008918473160097816) (lf 140200686117023) (lf 140200686117023)) (node (lf 103972048137830297449857048) (lf 7600959380553625829434) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 69827109511255)))) (node (node (node (node (lf 1597573) (lf 135805189939383) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 3228003) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 70922862567457) (lf 1135030259721961496) (lf 70922862567457) (lf 70922862567457)) (node (lf 1728715) (lf 7896134310629814681664) (lf 1728715) (lf 1728715))) (node (node (lf 43433863553039) (lf 139104664527037) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015105872015) (lf 1008905283517022260) (lf 105015105872015) (lf 105015105872015)) (node (lf 48933703852103) (lf 8265042151815214858270) (lf 48933703852103) (lf 48933703852103)) (node (lf 8302034753247350751392) (lf 1144027563506171982) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 47830433718291) (lf 141304224751809) (lf 47830433718291) (lf 47830433718291)) (node (lf 9076653869361651826838) (lf 9371729694952907980816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 44535523155985) (lf 7896026214343152943150) (lf 44535523155985) (lf 44535523155985)) (lf 15906726059)) (node (node (lf 88521357582479) (lf 3260715) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100906021037) (lf 864785690750451736) (lf 139100906021037) (lf 139100906021037)) (node (lf 119311441748167) (lf 8265006136212335362102) (lf 119311441748167) (lf 119311441748167)) (lf 141303419117745))) (node (node (node (lf 4764917767) (lf 113643749955257345633878072) (lf 4764917767) (lf 4764917767)) (node (lf 1515657) (lf 3342703) (lf 1515657) (lf 1515657)) (node (lf 141300197728433) (lf 7896026204447548293148) (lf 141300197728433) (lf 141300197728433)) (node (lf 16980353229) (lf 9150593972437638709312) (lf 16980353229) (lf 16980353229))) (node (node (lf 113810124955787) (lf 141304358953183) (lf 113810124955787) (lf 113810124955787)) (node (lf 12953460909) (lf 1117005970372755534) (lf 12953460909) (lf 12953460909)) (node (lf 8560262142083443769480) (lf 9372062969021915398174) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1876131) (lf 1144031961552699476) (lf 1876131) (lf 1876131))) (node (node (lf 84023517546408279781031942) (lf 3195139) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638710399019) (lf 7379562399781945344016) (lf 34638710399019) (lf 34638710399019)) (node (lf 101553901350691461298487368) (lf 9371846805035894243374) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 139104127639725)) (node (node (lf 8191210140627843072142) (lf 3162431) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9298010295745849426076) (lf 927841584031383576) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8191327264458147414166) (lf 8855364996966898057270) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16846348531))) (node (node (node (lf 9731907717) (lf 9445854497302812229816) (lf 9731907717) (lf 9731907717)) (node (lf 8633913990596238000266) (lf 3424633) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6778691661) (lf 9371954881531346681884) (lf 6778691661) (lf 6778691661)) (node (lf 14967038111) (lf 9150512912042392404040) (lf 14967038111) (lf 14967038111))) (node (node (lf 82209907429036952849072136) (lf 70927023808625) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1378164161762459666) (lf 7084252365015470014480) (lf 1378164161762459666) (lf 1378164161762459666)) (node (lf 1062970472298815690) (lf 7379562415175108132908) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16443613413) (lf 9372026976508780085344) (lf 16443613413) (lf 16443613413))) (node (node (lf 84628054252200188107210760) (lf 3293453) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548349) (lf 918813494458548240) (lf 1548349) (lf 1548349)) (node (lf 123709085556937) (lf 9371954891426951331886) (lf 123709085556937) (lf 123709085556937)) (lf 9298240007367613317292)) (node (node (lf 35736342700049) (lf 3211591) (lf 35736342700049) (lf 35736342700049)) (node (lf 96114251527134608856891438) (lf 1008911876090232856) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 53332287332377) (lf 9150666024534118629430) (lf 53332287332377) (lf 53332287332377)) (lf 112434676543674628493180980))) (node (node (node (lf 5167521803) (lf 70926889558077) (lf 5167521803) (lf 5167521803)) (node (lf 846773498580123812) (lf 819744752043212816) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 127007486189767) (lf 7896026205547059920926) (lf 127007486189767) (lf 127007486189767)) (node (lf 123710025179345) (lf 1080976068271833164) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 679955) (lf 116061638510497148659695680) (lf 679955) (lf 679955)) (node (lf 7986421815) (lf 7084324422609508073488) (lf 7986421815) (lf 7986421815)) (node (lf 114912858300559) (lf 8855355984270085161004) (lf 114912858300559) (lf 114912858300559)) (node (lf 8121032777) (lf 1998964) (lf 8121032777) (lf 8121032777))) (node (node (lf 12684861595) (lf 3375385) (lf 12684861595) (lf 12684861595)) (node (lf 68723570810925) (lf 8855401004873196158992) (lf 68723570810925) (lf 68723570810925)) (node (lf 5839167571) (lf 9371846808334429126708) (lf 5839167571) (lf 5839167571)) (lf 13503521123394619293742)) (node (node (lf 8265006124671624773776) (lf 3490135) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 140200551866527) (lf 113255335444504) (lf 140200551866527) (lf 140200551866527)) (node (lf 136904298930377) (lf 1080966172667183162) (lf 136904298930377) (lf 136904298930377)) (lf 113039213253971786519593014)))) (node (node (node (node (lf 1597575) (lf 9150697582724241866934) (lf 1597575) (lf 1597575)) (node (lf 89464347826477860477239304) (lf 3178861) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 106115691421881) (lf 1144046255204073496) (lf 106115691421881) (lf 106115691421881)) (node (lf 1663131) (lf 9298086860234290741312) (lf 1663131) (lf 1663131))) (node (node (lf 81605370723237347941498886) (lf 9445872513900345000124) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 855780697969082510) (lf 1080963977066709046) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 99135754527527676485877768) (lf 8265069173412979130398) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9445746396616225063072) (lf 9371909873022863589454) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 30238247673863) (lf 141303956250849) (lf 30238247673863) (lf 30238247673863)) (node (lf 3825639449) (lf 8855247882485865283600) (lf 3825639449) (lf 3825639449)) (node (lf 62128917192783) (lf 7896044228741662457902) (lf 62128917192783) (lf 62128917192783)) (lf 68727060930637)) (node (node (lf 122606352326799) (lf 3195187) (lf 122606352326799) (lf 122606352326799)) (node (lf 139101174472885) (lf 819750793317302296) (lf 139101174472885) (lf 139101174472885)) (node (lf 122610110881943) (lf 7600959378354602573878) (lf 122610110881943) (lf 122610110881943)) (lf 1153054011597390000))) (node (node (node (lf 10134610055) (lf 136905775554745) (lf 10134610055) (lf 10134610055)) (node (lf 1400875) (lf 3195253) (lf 1400875) (lf 1400875)) (node (lf 7121298999747529801888) (lf 7084387479601361141788) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 6510338135) (lf 9372026958916594040896) (lf 6510338135) (lf 6510338135))) (node (node (lf 113811198828687) (lf 140204310257855) (lf 113811198828687) (lf 113811198828687)) (node (lf 16174817457) (lf 1117015863829921888) (lf 16174817457) (lf 16174817457)) (node (lf 15772278987) (lf 7600842279266732589100) (lf 15772278987) (lf 15772278987)) (node (lf 1925283) (lf 1144037459110920276) (lf 1925283) (lf 1925283))) (node (node (lf 118209782145159) (lf 3260675) (lf 118209782145159) (lf 118209782145159)) (node (lf 8254873643) (lf 7896071233846752313360) (lf 8254873643) (lf 8254873643)) (node (lf 101553901350691461298454544) (lf 9371864819434403758126) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 139104396091597)) (node (node (lf 35736342749213) (lf 3326271) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356244511) (lf 1080963973643681816) (lf 35738356244511) (lf 35738356244511)) (node (lf 1777753) (lf 1008906378532257846) (lf 1777753) (lf 1777753)) (lf 66528306159701))) (node (node (node (lf 1138699) (lf 8523849851) (lf 1138699) (lf 1138699)) (node (lf 3020251173) (lf 3219847) (lf 3020251173) (lf 3020251173)) (node (lf 178127595274312) (lf 7084333437505344225310) (lf 178127595274312) (lf 178127595274312)) (node (lf 1843297) (lf 1117002666804412488) (lf 1843297) (lf 1843297))) (node (node (lf 114909770817679) (lf 70927023611969) (lf 114909770817679) (lf 114909770817679)) (node (lf 7852204085) (lf 8855139796094808195088) (lf 7852204085) (lf 7852204085)) (node (lf 129757137707210) (lf 7896071249239915102252) (lf 129757137707210) (lf 129757137707210)) (node (lf 974951) (lf 9372081028500401651824) (lf 974951) (lf 974951))) (node (node (lf 10671595675) (lf 3244303) (lf 10671595675) (lf 10671595675)) (node (lf 68723839311931) (lf 9150503874056812068880) (lf 68723839311931) (lf 68723839311931)) (node (lf 123709085556881) (lf 9372062977818008420398) (lf 123709085556881) (lf 123709085556881)) (lf 8523751527)) (node (node (lf 87046201075363972785569808) (lf 3342663) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 96114251522628260181950494) (lf 1144019866924613656) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 66526963769417) (lf 9372080996614564446262) (lf 66526963769417) (lf 66526963769417)) (lf 139104933028021))) (node (node (node (lf 5167620113) (lf 114852675792889672121417788) (lf 5167620113) (lf 5167620113)) (node (lf 1433647) (lf 100066497314840) (lf 1433647) (lf 1433647)) (node (lf 127008023109831) (lf 9371765731446508404766) (lf 127008023109831) (lf 127008023109831)) (node (lf 123710025113761) (lf 9371909871923351961676) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 10403111059) (lf 141304359002361) (lf 10403111059) (lf 10403111059)) (node (lf 65425170161687) (lf 8855211853688846254096) (lf 65425170161687) (lf 65425170161687)) (node (lf 113813078204559) (lf 8855364991469339918380) (lf 113813078204559) (lf 113813078204559)) (lf 16175145189)) (node (node (lf 14832607389) (lf 3522841) (lf 14832607389) (lf 14832607389)) (node (lf 95509714830349899919687708) (lf 9298167898639304491024) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1089988771729391762) (lf 8265069185507607035956) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1974385)) (node (node (lf 1368227) (lf 3293529) (lf 1368227) (lf 1368227)) (node (lf 140200551768223) (lf 117653516222488) (lf 140200551768223) (lf 140200551768223)) (node (lf 1117015867454570696) (lf 7600959383852160712768) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 113039213249465437307715638))))) (node (node (node (node (node (lf 155655) (lf 140204444672183) (lf 155655) (lf 155655)) (node (lf 8412526040113556504708) (lf 3375457) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9371810785588483047582) (lf 139646433132568) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1810643) (lf 918839882737614912) (lf 1810643) (lf 1810643))) (node (node (lf 1207006484530069514) (lf 141304224719085) (lf 1207006484530069514) (lf 1207006484530069514)) (node (lf 4228243471) (lf 878307491996762156) (lf 4228243471) (lf 4228243471)) (node (lf 8486466154191170060422) (lf 8265006123018195828766) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123709890896033) (lf 9298239989218691383372) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 10470178948) (lf 141304358969569) (lf 10470178948) (lf 10470178948)) (node (lf 135802505322663) (lf 7527055287578597376016) (lf 135802505322663) (lf 135802505322663)) (node (lf 999913480378728590) (lf 9371954890327439704108) (lf 999913480378728590) (lf 999913480378728590)) (lf 9150666052579048063176)) (node (node (lf 34636831121423) (lf 3326241) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557187757) (lf 9298275985030361579536) (lf 106115557187757) (lf 106115557187757)) (node (lf 1761367) (lf 9372080995515052818484) (lf 1761367) (lf 1761367)) (lf 70926084186193))) (node (node (node (lf 1597587) (lf 66528440393817) (lf 1597587) (lf 1597587)) (node (lf 1908903) (lf 3342701) (lf 1908903) (lf 1908903)) (node (lf 141300197744825) (lf 7084324429206577840156) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510321741) (lf 1116998268757901376) (lf 6510321741) (lf 6510321741))) (node (node (lf 113809185431691) (lf 8658083959) (lf 113809185431691) (lf 113809185431691)) (node (lf 4362477613) (lf 918844288233209928) (lf 4362477613) (lf 4362477613)) (node (lf 119310502125705) (lf 8265105202209998159902) (lf 119310502125705) (lf 119310502125705)) (node (lf 942183) (lf 9150666037728258162766) (lf 942183) (lf 942183))) (node (node (lf 47832447049751) (lf 9482770506747171700928) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622839) (lf 7896026197850478526480) (lf 16711622839) (lf 16711622839)) (node (lf 44535388905489) (lf 8265006131814288850990) (lf 44535388905489) (lf 44535388905489)) (lf 110016824881924623630434348)) (node (node (lf 122606218043535) (lf 3522869) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100905971885) (lf 1080959575597105176) (lf 139100905971885) (lf 139100905971885)) (node (lf 118211661586583) (lf 8265060179407863906358) (lf 118211661586583) (lf 118211661586583)) (lf 958579))) (node (node (node (lf 13356032135) (lf 141303956283609) (lf 13356032135) (lf 13356032135)) (node (lf 10994736881380318601226) (lf 3211639) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 9445602263833815416992) (lf 9371810766343270563868) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8523604055) (lf 8265060189303468556360) (lf 8523604055) (lf 8523604055))) (node (node (lf 7600842271574581174406) (lf 1153061708849987774) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 7717969973) (lf 927820693310210064) (lf 7717969973) (lf 7717969973)) (node (lf 7315529805) (lf 7084360466799689891884) (lf 7315529805) (lf 7315529805)) (node (lf 860261) (lf 1144052852273938516) (lf 860261) (lf 860261))) (node (node (lf 963870386419851398) (lf 3350935) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 138001394393259) (lf 7527172381168909221904) (lf 138001394393259) (lf 138001394393259)) (node (lf 114912858316945) (lf 9298086850338686091310) (lf 114912858316945) (lf 114912858316945)) (lf 130307497500845)) (node (node (lf 35736342749201) (lf 3178821) (lf 35736342749201) (lf 35736342749201)) (node (lf 35738356146207) (lf 102260219002904) (lf 35738356146207) (lf 35738356146207)) (node (lf 53332287348809) (lf 8855401025763917086774) (lf 53332287348809) (lf 53332287348809)) (lf 66528305913909))) (node (node (node (lf 10403045515) (lf 17114816755) (lf 10403045515) (lf 10403045515)) (node (lf 103915728511147) (lf 3383707) (lf 103915728511147) (lf 103915728511147)) (node (lf 43435608825863) (lf 8855220868584682405918) (lf 43435608825863) (lf 43435608825863)) (node (lf 70925010280481) (lf 9371954905720602493000) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 936836693155233928) (lf 70926889525313) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 134702859493557) (lf 6862900443329807499280) (lf 134702859493557) (lf 134702859493557)) (node (lf 6376005711) (lf 9371810775139363586092) (lf 6376005711) (lf 6376005711)) (node (lf 15638257863) (lf 1392682) (lf 15638257863) (lf 15638257863))) (node (node (lf 12550660251) (lf 3522833) (lf 12550660251) (lf 12550660251)) (node (lf 68723570860061) (lf 8855364976076177129488) (lf 68723570860061) (lf 68723570860061)) (node (lf 132506252353681) (lf 7379535397975390371892) (lf 132506252353681) (lf 132506252353681)) (lf 8523702351)) (node (node (lf 123705863954577) (lf 3260753) (lf 123705863954577) (lf 123705863954577)) (node (lf 140200686117047) (lf 927853678659469336) (lf 140200686117047) (lf 140200686117047)) (node (lf 103971162662587912732344344) (lf 9150449853951027707962) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 1135041812513980596)))) (node (node (node (node (lf 1138821) (lf 140204310421687) (lf 1138821) (lf 1138821)) (node (lf 15503581351) (lf 3539297) (lf 15503581351) (lf 15503581351)) (node (lf 70922862583869) (lf 1144031961552699416) (lf 70922862583869) (lf 70922862583869)) (node (lf 1827019) (lf 9150503900445091135552) (lf 1827019) (lf 1827019))) (node (node (lf 25839664226315) (lf 141304224653501) (lf 25839664226315) (lf 25839664226315)) (node (lf 105015105904807) (lf 95668451049518) (lf 105015105904807) (lf 105015105904807)) (node (lf 5973286983) (lf 9371810767442782191646) (lf 5973286983) (lf 5973286983)) (node (lf 141302345441441) (lf 963883575726997582) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 12080873604) (lf 141304358772929) (lf 12080873604) (lf 12080873604)) (node (lf 1107989974287311014) (lf 8855220860888101011472) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 44535523156041) (lf 7527091332868290822190) (lf 44535523156041) (lf 44535523156041)) (lf 876587)) (node (node (lf 88521357615255) (lf 3162411) (lf 88521357615255) (lf 88521357615255)) (node (lf 103916399665309) (lf 864777994168942616) (lf 103916399665309) (lf 103916399665309)) (node (lf 65426780905495) (lf 7527136373262611120182) (lf 65426780905495) (lf 65426780905495)) (lf 141303419347153))) (node (node (node (lf 1105927) (lf 113643749955258445950812216) (lf 1105927) (lf 1105927)) (node (lf 1515697) (lf 3260783) (lf 1515697) (lf 1515697)) (node (lf 106115557171361) (lf 9371729701549977747484) (lf 106115557171361) (lf 106115557171361)) (node (lf 15101305037) (lf 8855401031261475225664) (lf 15101305037) (lf 15101305037))) (node (node (lf 113810124972175) (lf 115457138711704186634616894) (lf 113810124972175) (lf 113810124972175)) (node (lf 12953460911) (lf 1080976071694614604) (lf 12953460911) (lf 12953460911)) (node (lf 972891882211819656) (lf 9150666011339979096094) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1925349) (lf 9372081009808703979598) (lf 1925349) (lf 1925349))) (node (node (lf 84023517546408279848181778) (lf 9482761497348356702400) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 1116998273120780468) (lf 7084387473004291375120) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 62128917192777) (lf 7527172397661583638574) (lf 62128917192777) (lf 62128917192777)) (lf 132507057873101)) (node (node (lf 8191075032088930599054) (lf 3277117) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9298023808194401697964) (lf 1080962874132037656) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 135804653068439) (lf 9371864823832450269238) (lf 135804653068439) (lf 135804653068439)) (lf 16577896691))) (node (node (node (lf 4899151881) (lf 141303956054201) (lf 4899151881) (lf 4899151881)) (node (lf 6862972516324592599178) (lf 3309943) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5704884297) (lf 9371864809538799108124) (lf 5704884297) (lf 5704884297)) (node (lf 15101321375) (lf 9371864833728054919240) (lf 15101321375) (lf 15101321375))) (node (node (lf 5435957263) (lf 70927023841393) (lf 5435957263) (lf 5435957263)) (node (lf 7718002743) (lf 1080943082922508304) (lf 7718002743) (lf 7718002743)) (node (lf 893005) (lf 8264961094718503436332) (lf 893005) (lf 893005)) (node (lf 827429) (lf 9372026971011221946454) (lf 827429) (lf 827429))) (node (node (lf 10330573015638421454856) (lf 3195149) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 9224227824150619963546) (lf 8855337954478412857360) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 132506252353743) (lf 1144009971320127534) (lf 132506252353743) (lf 132506252353743)) (lf 8855504637150434525356)) (node (node (lf 53328528777241) (lf 3293509) (lf 53328528777241) (lf 53328528777241)) (node (lf 69823216705567) (lf 927847081589604376) (lf 69823216705567) (lf 69823216705567)) (node (lf 66526426882073) (lf 8855446061760190873654) (lf 66526426882073) (lf 66526426882073)) (lf 112434676557187077582389300))) (node (node (node (lf 13624500363) (lf 9372081034555501134010) (lf 13624500363) (lf 13624500363)) (node (lf 130304812884139) (lf 3244417) (lf 130304812884139) (lf 130304812884139)) (node (lf 12027736550504451858438) (lf 8855247890182446678046) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 106390194929471084095537184) (lf 927853679062138956) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 936845490254913672) (lf 70926620958785) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 16443154597) (lf 7600770206279531741200) (lf 16443154597) (lf 16443154597)) (node (lf 5302181903) (lf 7600977387255553949740) (lf 5302181903) (lf 5302181903)) (node (lf 1108013067185733798) (lf 1704016) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 4093911069) (lf 3277079) (lf 4093911069) (lf 4093911069)) (node (lf 68723839311917) (lf 1116971880478834704) (lf 68723839311917) (lf 68723839311917)) (node (lf 8855446076609906966672) (lf 7600959377255090946100) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 8523472943)) (node (node (lf 864779649745649808) (lf 3391829) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 105015911309471) (lf 1080976068271767576) (lf 105015911309471) (lf 105015911309471)) (node (lf 123709622509769) (lf 7896125300132025040954) (lf 123709622509769) (lf 123709622509769)) (lf 66528440148023)))) (node (node (node (node (lf 1138823) (lf 9372063017957968363734) (lf 1138823) (lf 1138823)) (node (lf 401417) (lf 3260771) (lf 401417) (lf 401417)) (node (lf 96716463925156082222497824) (lf 1144037459110920216) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 2056403) (lf 8265069192104676802624) (lf 2056403) (lf 2056403))) (node (node (lf 43433863667727) (lf 139104127525053) (lf 43433863667727) (lf 43433863667727)) (node (lf 7010555477762724118670) (lf 100066497560630) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5973352521) (lf 8855337962174994251806) (lf 5973352521) (lf 5973352521)) (node (lf 9445746397716005191840) (lf 8265105228598277226574) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 17044108140551) (lf 141304224686305) (lf 17044108140551) (lf 17044108140551)) (node (lf 1107989974220062870) (lf 7600869285471334072336) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53331750412361) (lf 8264961095818015064110) (lf 53331750412361) (lf 53331750412361)) (lf 16846250155)) (node (node (lf 105014166282391) (lf 3309867) (lf 105014166282391) (lf 105014166282391)) (node (lf 139100906021021) (lf 918828887084204056) (lf 139100906021021) (lf 139100906021021)) (node (lf 135804250415315) (lf 8855301946572114755638) (lf 135804250415315) (lf 135804250415315)) (lf 1153054011597586640))) (node (node (node (lf 9597689991) (lf 141303956300021) (lf 9597689991) (lf 9597689991)) (node (lf 1908921) (lf 3457393) (lf 1908921) (lf 1908921)) (node (lf 141300197728417) (lf 8855256896282189807644) (lf 141300197728417) (lf 141300197728417)) (node (lf 14832738461) (lf 9371954901322555981888) (lf 14832738461) (lf 14832738461))) (node (node (lf 113811198697611) (lf 141304358953151) (lf 113811198697611) (lf 113811198697611)) (node (lf 11879686289) (lf 139648916504660) (lf 11879686289) (lf 11879686289)) (node (lf 1044953874766045320) (lf 6862972516317008347180) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1925351) (lf 1080987063388209236) (lf 1925351) (lf 1925351))) (node (node (lf 100615985488007) (lf 3219847) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094124075) (lf 7527136352371890192400) (lf 4094124075) (lf 4094124075)) (node (lf 101553310987325458780586000) (lf 7600977388355065577518) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 139104396091621)) (node (node (lf 8191210140077751713934) (lf 3211583) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808193998979228) (lf 100061195714584) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9076798002144061571222) (lf 9150512902146787754038) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16577880275))) (node (node (node (lf 13490004101) (lf 9187586568371679461560) (lf 13490004101) (lf 13490004101)) (node (lf 8633913991695749628042) (lf 3449251) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1459221260487196744) (lf 9372026939125384740892) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 17114587343) (lf 9298086864632337252424) (lf 17114587343) (lf 17114587343))) (node (node (lf 88520417992841) (lf 70927023808609) (lf 88520417992841) (lf 88520417992841)) (node (lf 1378164162030895122) (lf 7526974222785304559632) (lf 1378164162030895122) (lf 1378164162030895122)) (node (lf 120960239378634) (lf 7527136367765052981292) (lf 120960239378634) (lf 120960239378634)) (node (lf 15906676901) (lf 9372063005305799114848) (lf 15906676901) (lf 15906676901))) (node (node (lf 10330573028833030774792) (lf 3326221) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 35738222026805) (lf 7896125277042280857616) (lf 35738222026805) (lf 35738222026805)) (node (lf 132505178579145) (lf 9150666020136072118318) (lf 132505178579145) (lf 132505178579145)) (lf 8523751531)) (node (node (lf 53328528744465) (lf 3227975) (lf 53328528744465) (lf 53328528744465)) (node (lf 96114251527134608856891422) (lf 1080969471201902616) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 66526426865737) (lf 9298239977124063477814) (lf 66526426865737) (lf 66526426865737)) (lf 139104933028083))) (node (node (node (lf 5167620107) (lf 70926889492541) (lf 5167620107) (lf 5167620107)) (node (lf 1062946280693907620) (lf 918823943845543952) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 113812943986823) (lf 8264961087021922041886) (lf 113812943986823) (lf 113812943986823)) (node (lf 141302345490649) (lf 1144026463994544204) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1237139) (lf 116061638510497148659564608) (lf 1237139) (lf 1237139)) (node (lf 4228309015) (lf 7379472327789397770256) (lf 4228309015) (lf 4228309015)) (node (lf 122609573945543) (lf 9150503889449974857772) (lf 122609573945543) (lf 122609573945543)) (node (lf 16175145191) (lf 2015350) (lf 16175145191) (lf 16175145191))) (node (node (lf 12684894365) (lf 3408153) (lf 12684894365) (lf 12684894365)) (node (lf 68723570810909) (lf 9371909838938003128336) (lf 68723570810909) (lf 68723570810909)) (node (lf 12470512451469814947858) (lf 918833285667848244) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 13503584177088205799470)) (node (node (lf 1008911880453079184) (lf 3178841) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 105015642808479) (lf 963883575726948376) (lf 105015642808479) (lf 105015642808479)) (node (lf 123159866687688) (lf 9150593969139103825978) (lf 123159866687688) (lf 123159866687688)) (lf 113039213253971786519461942)))) (node (node (node (node (lf 1204363) (lf 9372063017957162926262) (lf 1204363) (lf 1204363)) (node (lf 1368229) (lf 3195245) (lf 1368229) (lf 1368229)) (node (lf 106115691421873) (lf 1144050653250650136) (lf 106115691421873) (lf 106115691421873)) (node (lf 2056347) (lf 9371873836529263165504) (lf 2056347) (lf 2056347))) (node (node (lf 81605370723245044590043146) (lf 9445872513899808129212) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 855780697969049742) (lf 878307492936286266) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 119311039013063) (lf 8855364983772758523934) (lf 119311039013063) (lf 119311039013063)) (node (lf 843877) (lf 8855446074954330406990) (lf 843877) (lf 843877))) (node (node (lf 47832447000599) (lf 141303956250817) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362543129) (lf 9371756716550672252944) (lf 4362543129) (lf 4362543129)) (node (lf 53331750412305) (lf 8264979110216524578862) (lf 53331750412305) (lf 53331750412305)) (lf 68726792233005)) (node (node (lf 87421577519247) (lf 3227955) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557073053) (lf 864786790262095896) (lf 106115557073053) (lf 106115557073053)) (node (lf 135804250415303) (lf 8855337975369133785142) (lf 135804250415303) (lf 135804250415303)) (lf 1153054011328954544))) (node (node (node (lf 11208351879) (lf 141303956299993) (lf 11208351879) (lf 11208351879)) (node (lf 32438747504683) (lf 3228021) (lf 32438747504683) (lf 32438747504683)) (node (lf 9445602264933595545776) (lf 7379562406379015110684) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6510338127) (lf 9372062987713613070400) (lf 6510338127) (lf 6510338127))) (node (node (lf 6420178585566483398790) (lf 1153061709118619870) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16174686353) (lf 702640708586242064) (lf 16174686353) (lf 16174686353)) (node (lf 13893197963) (lf 8264925065921484406828) (lf 13893197963) (lf 13893197963)) (node (lf 1990851) (lf 1117024657037197396) (lf 1990851) (lf 1990851))) (node (node (lf 819742003734659206) (lf 3285391) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105016045559979) (lf 8265006115321614434320) (lf 105016045559979) (lf 105016045559979)) (node (lf 101553901350691461164236816) (lf 927837186387722286) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 139104396091565)) (node (node (lf 53328528793629) (lf 3350935) (lf 53328528793629) (lf 53328528793629)) (node (lf 69823350956091) (lf 1116992771199516696) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332287348821) (lf 1080963973643927606) (lf 53332287348821) (lf 53332287348821)) (lf 68727329415253))) (node (node (node (lf 122891) (lf 17114833147) (lf 122891) (lf 122891)) (node (lf 4094009387) (lf 3391869) (lf 4094009387) (lf 4094009387)) (node (lf 178127595274316) (lf 7600842271570151194654) (lf 178127595274316) (lf 178127595274316)) (node (lf 53332690018385) (lf 1144024264971288648) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 114910844559503) (lf 70926889590897) (lf 114910844559503) (lf 114910844559503)) (node (lf 7852236853) (lf 9150287701274697891856) (lf 7852236853) (lf 7852236853)) (node (lf 129757137731789) (lf 8265006130714777223212) (lf 129757137731789) (lf 129757137731789)) (node (lf 843847) (lf 9372081032898448162936) (lf 843847) (lf 843847))) (node (node (lf 10537361547) (lf 3260687) (lf 10537361547) (lf 10537361547)) (node (lf 33539064504365) (lf 9371864802941729341456) (lf 33539064504365) (lf 33539064504365)) (node (lf 132505178579089) (lf 9372080992216517935150) (lf 132505178579089) (lf 132505178579089)) (lf 7584145455)) (node (node (lf 88521357631633) (lf 3424585) (lf 88521357631633) (lf 88521357631633)) (node (lf 106115691405487) (lf 927851479636181016) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332287234073) (lf 7527136375461634375738) (lf 53332287234073) (lf 53332287234073)) (lf 1135043461982863588))) (node (node (node (lf 5167751185) (lf 141304224768237) (lf 5167751185) (lf 5167751185)) (node (lf 3288719403) (lf 123156241842200) (lf 3288719403) (lf 3288719403)) (node (lf 118211393151111) (lf 7084387480700872769566) (lf 118211393151111) (lf 118211393151111)) (node (lf 123709890961617) (lf 8855446073854818779212) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 14161207443) (lf 141304359002353) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 9371720687753653223440) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609439662223) (lf 963864884029325356) (lf 122609439662223) (lf 122609439662223)) (lf 15638241481)) (node (node (lf 990895282853224602) (lf 3359007) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 95509714830349899919622172) (lf 9371954874934276915216) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 5973385299) (lf 963869282075836468) (lf 5973385299) (lf 5973385299)) (lf 8657969261)) (node (node (lf 1400995) (lf 3391835) (lf 1400995) (lf 1400995)) (node (lf 7084410014100092207262) (lf 123151745450008) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 136354476007624) (lf 900825484228100160) (lf 136354476007624) (lf 136354476007624)) (lf 140204444672243))))) (node (node (node (node (node (lf 155659) (lf 136905775440087) (lf 155659) (lf 155659)) (node (lf 10847144912193109417990) (lf 3440993) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 9371806279240076607646) (lf 1008923970718318616) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1810635) (lf 7896125303430559924288) (lf 1810635) (lf 1810635))) (node (node (lf 1207006484530167818) (lf 141304224719069) (lf 1207006484530167818) (lf 1207006484530167818)) (node (lf 105015240155307) (lf 819750800632234030) (lf 105015240155307) (lf 105015240155307)) (node (lf 8486466157489704943750) (lf 8855301933377975222302) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 141302345474209) (lf 9372026965513663807564) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 12080873618) (lf 141304358969537) (lf 12080873618) (lf 12080873618)) (node (lf 135802505322647) (lf 7600842263873569800208) (lf 135802505322647) (lf 135802505322647)) (node (lf 999913480378695822) (lf 9372026947921477763116) (lf 999913480378695822) (lf 999913480378695822)) (lf 1925227)) (node (node (lf 34636696838159) (lf 3309863) (lf 34636696838159) (lf 34636696838159)) (node (lf 106115557187741) (lf 9372062961325334003728) (lf 106115557187741) (lf 106115557187741)) (node (lf 65426915254343) (lf 7896044233139708969014) (lf 65426915254343) (lf 65426915254343)) (lf 111225898279994892218925104))) (node (node (node (lf 7158066364012550996100) (lf 70926621139033) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1515685) (lf 3162479) (lf 1515685) (lf 1515685)) (node (lf 106115691323553) (lf 9371720694350722990108) (lf 106115691323553) (lf 106115691323553)) (node (lf 8389402717) (lf 1135012667535818816) (lf 8389402717) (lf 8389402717))) (node (node (lf 87420906365063) (lf 70927023792191) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362477585) (lf 927851487487967304) (lf 4362477585) (lf 4362477585)) (node (lf 128107668971721) (lf 8855401012569777553438) (lf 128107668971721) (lf 128107668971721)) (node (lf 942187) (lf 9298239990318203011150) (lf 942187) (lf 942187))) (node (node (lf 47832446984199) (lf 9482770506747171569856) (lf 47832446984199) (lf 47832446984199)) (node (lf 12953526453) (lf 8264961079325340647440) (lf 12953526453) (lf 12953526453)) (node (lf 62128917192781) (lf 8855301942174068244526) (lf 62128917192781) (lf 62128917192781)) (lf 110016824868412175078228012)) (node (node (lf 122608365592727) (lf 3178813) (lf 122608365592727) (lf 122608365592727)) (node (lf 139100905971869) (lf 1144009971319816216) (lf 139100905971869) (lf 139100905971869)) (node (lf 135804116164759) (lf 8855355989767643299894) (lf 135804116164759) (lf 135804116164759)) (lf 974963))) (node (node (node (lf 7305658333200028598407) (lf 141303956283577) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816082665643) (lf 3228023) (lf 102816082665643) (lf 102816082665643)) (node (lf 1630403) (lf 7527172387765978988572) (lf 1630403) (lf 1630403)) (node (lf 15101321431) (lf 8855355999663247949896) (lf 15101321431) (lf 15101321431))) (node (node (lf 7600842271574514024582) (lf 1148555360443547838) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3959857171) (lf 79170474541072) (lf 3959857171) (lf 3959857171)) (node (lf 663629) (lf 7084369473998944649260) (lf 663629) (lf 663629)) (node (lf 7852630117) (lf 8855446079352376918102) (lf 7852630117) (lf 7852630117))) (node (node (lf 7896026205551422750854) (lf 3514795) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015911211163) (lf 7600959357463881646096) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709085573321) (lf 9371873826633658515502) (lf 123709085573321) (lf 123709085573321)) (lf 139104127393965)) (node (node (lf 53328528793617) (lf 3195205) (lf 53328528793617) (lf 53328528793617)) (node (lf 69823350956079) (lf 1080966172666970136) (lf 69823350956079) (lf 69823350956079)) (node (lf 66526963769431) (lf 9150548930943806783542) (lf 66526963769431) (lf 66526963769431)) (lf 68727329300565))) (node (node (node (lf 11476787339) (lf 17114816747) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577771) (lf 3408255) (lf 130304007577771) (lf 130304007577771)) (node (lf 12027736550504854519879) (lf 9150368773764572102686) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 70925010214945) (lf 9298239987019668127816) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 936845489248256136) (lf 70926889394241) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 16443187381) (lf 7084261372214724771856) (lf 16443187381) (lf 16443187381)) (node (lf 5436465167) (lf 7527172396562072010796) (lf 5436465167) (lf 5436465167)) (node (lf 16577781959) (lf 1540156) (lf 16577781959) (lf 16577781959))) (node (node (lf 12550627467) (lf 3162391) (lf 12550627467) (lf 12550627467)) (node (lf 35738221977645) (lf 9150512881256066826256) (lf 35738221977645) (lf 35738221977645)) (node (lf 8855446076609906966728) (lf 7896044232040197341236) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8523702319)) (node (node (lf 106113677893777) (lf 3293521) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691307167) (lf 112155823800344) (lf 106115691307167) (lf 106115691307167)) (node (lf 103972048106303450790821912) (lf 9298023806540972556346) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 1135043461982748852)))) (node (node (node (node (lf 1204357) (lf 140204310323415) (lf 1204357) (lf 1204357)) (node (lf 12282290311) (lf 3162467) (lf 12282290311) (lf 12282290311)) (node (lf 70922862583865) (lf 1080987063388209176) (lf 70922862583865) (lf 70922862583865)) (node (lf 2056415) (lf 9371864829330008408128) (lf 2056415) (lf 2056415))) (node (node (lf 25840603766799) (lf 141304224522429) (lf 25840603766799) (lf 25840603766799)) (node (lf 96218744414351) (lf 1008901984982138926) (lf 96218744414351) (lf 96218744414351)) (node (lf 7047028807) (lf 7527172388865490616350) (lf 7047028807) (lf 7047028807)) (node (lf 141302345375905) (lf 1080977167783460942) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1237015) (lf 141304224751857) (lf 1237015) (lf 1237015)) (node (lf 1107989974287310998) (lf 9150368766067990708240) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 53331750412365) (lf 7600878309163263246382) (lf 53331750412365) (lf 53331750412365)) (lf 16846266603)) (node (node (lf 88521357615247) (lf 3195179) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100906021045) (lf 1008893184392282136) (lf 139100906021045) (lf 139100906021045)) (node (lf 103367511432038939215151174) (lf 864791189650931766) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141303419347121))) (node (node (node (lf 1543626759) (lf 113643491687329514818043960) (lf 1543626759) (lf 1543626759)) (node (lf 1450121) (lf 3285391) (lf 1450121) (lf 1450121)) (node (lf 141300197728441) (lf 8264952078723155656732) (lf 141300197728441) (lf 141300197728441)) (node (lf 16980386013) (lf 9371909865326282195008) (lf 16980386013) (lf 16980386013))) (node (node (lf 113811198713999) (lf 141304358985975) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879702673) (lf 1080976073842098252) (lf 11879702673) (lf 11879702673)) (node (lf 1044949476249747592) (lf 9298239963929923944478) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1990885) (lf 1080981565829988436) (lf 1990885) (lf 1990885))) (node (node (lf 84023517546404981246148614) (lf 3162371) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1531963) (lf 7600896307069098344464) (lf 1531963) (lf 1531963)) (node (lf 53331750363153) (lf 7600959373956556062766) (lf 53331750363153) (lf 53331750363153)) (lf 132507057873069)) (node (node (lf 8191210140627843104918) (lf 3309885) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298023808194401697948) (lf 864791188308672536) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 135804116066455) (lf 7896134305132256542774) (lf 135804116066455) (lf 135804116066455)) (lf 16846332147))) (node (node (node (lf 9731907719) (lf 9445854497302812360920) (lf 9731907719) (lf 9731907719)) (node (lf 8633913991695816810658) (lf 3342711) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 6778626121) (lf 1144000075715477532) (lf 6778626121) (lf 6778626121)) (node (lf 14967038159) (lf 927851480038883400) (lf 14967038159) (lf 14967038159))) (node (node (lf 44532435656719) (lf 70927023841377) (lf 44532435656719) (lf 44532435656719)) (node (lf 1378133375436881938) (lf 6346382602065745772560) (lf 1378133375436881938) (lf 1378133375436881938)) (node (lf 130306155323595) (lf 8855256905078282829868) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906709733) (lf 9372062999808240975958) (lf 15906709733) (lf 15906709733))) (node (node (lf 10330573028833030774806) (lf 3244301) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1126003273486385306) (lf 9371846788543219826704) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 123709085573265) (lf 8265105211006091182126) (lf 123709085573265) (lf 123709085573265)) (lf 9298240007368015970476)) (node (node (lf 53328528777233) (lf 3342661) (lf 53328528777233) (lf 53328528777233)) (node (lf 69823216607263) (lf 105558753935384) (lf 69823216607263) (lf 69823216607263)) (node (lf 53332287332425) (lf 9298167919530025418806) (lf 53332287332425) (lf 53332287332425)) (lf 112434676557187077582258228))) (node (node (node (lf 909820593553129611) (lf 2072701) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 130304812916909) (lf 3277185) (lf 130304812916909) (lf 130304812916909)) (node (lf 12027736550504854511622) (lf 7527091324072197799966) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 106390194929471083827036192) (lf 8855365009061525962828) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 1204243) (lf 70926084087873) (lf 1204243) (lf 1204243)) (node (lf 1098981675520925860) (lf 711647911599128592) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 6375989263) (lf 918828887621337132) (lf 6375989263) (lf 6375989263)) (node (lf 8121098345) (lf 1769560) (lf 8121098345) (lf 8121098345))) (node (node (lf 10805813403) (lf 3293463) (lf 10805813403) (lf 10805813403)) (node (lf 68723839311901) (lf 1143993478645710864) (lf 68723839311901) (lf 68723839311901)) (node (lf 8855446076609906933904) (lf 900818887158333492) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 13503584177088205996110)) (node (node (lf 1008894837821505680) (lf 3359063) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 140200551866551) (lf 1117004865827602456) (lf 140200551866551) (lf 140200551866551)) (node (lf 136904298930391) (lf 8855355991966666555450) (lf 136904298930391) (lf 136904298930391)) (lf 69826975031351)))) (node (node (node (node (lf 1204359) (lf 9372063017957968363702) (lf 1204359) (lf 1204359)) (node (lf 860217) (lf 3309923) (lf 860217) (lf 860217)) (node (lf 96718788228421268019740704) (lf 1117024657037197336) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1728667) (lf 8855365002464456196160) (lf 1728667) (lf 1728667))) (node (node (lf 81604190059559036492267526) (lf 9445872513900345131228) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 855780697969082534) (lf 963870386754863158) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 7047159881) (lf 8855355976573503766558) (lf 7047159881) (lf 7047159881)) (node (lf 9445746397716005126304) (lf 8855401038958056620110) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 30238650343447) (lf 141304224686273) (lf 30238650343447) (lf 30238650343447)) (node (lf 3825655833) (lf 810727103401459728) (lf 3825655833) (lf 3825655833)) (node (lf 62127843434569) (lf 9150404811357684154414) (lf 62127843434569) (lf 62127843434569)) (lf 15772246187)) (node (node (lf 122606352326807) (lf 3326251) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557138605) (lf 963864884028997656) (lf 106115557138605) (lf 106115557138605)) (node (lf 119311441748119) (lf 9150449851752004452406) (lf 119311441748119) (lf 119311441748119)) (lf 1153054011597586608))) (node (node (node (lf 10134560903) (lf 136905775554793) (lf 10134560903) (lf 10134560903)) (node (lf 1908873) (lf 3482023) (lf 1908873) (lf 1908873)) (node (lf 141300197695649) (lf 9150404801462079504412) (lf 141300197695649) (lf 141300197695649)) (node (lf 16980353181) (lf 9150666030031676768320) (lf 16980353181) (lf 16980353181))) (node (node (lf 96217938911367) (lf 141304358756543) (lf 96217938911367) (lf 96217938911367)) (node (lf 16174686381) (lf 139651063988308) (lf 16174686381) (lf 16174686381)) (node (lf 13893214411) (lf 7084333445201925619756) (lf 13893214411) (lf 13893214411)) (node (lf 1990887) (lf 1117015860944044116) (lf 1990887) (lf 1990887))) (node (node (lf 118208171532423) (lf 3227907) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228341803) (lf 7600923328666862616592) (lf 4228341803) (lf 4228341803)) (node (lf 101553901283135817486237712) (lf 7896125293534955274286) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 132507057823949)) (node (node (lf 1318945) (lf 3244351) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 963870381587218456) (lf 1564735) (lf 1564735)) (node (lf 9076798002144061472918) (lf 9371873831031705026614) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1126035163149394130))) (node (node (node (lf 13490069641) (lf 9445854497302006923448) (lf 13490069641) (lf 13490069641)) (node (lf 1417261) (lf 3506553) (lf 1417261) (lf 1417261)) (node (lf 178126521466952) (lf 7084324430306089467934) (lf 178126521466952) (lf 178126521466952)) (node (lf 14966972575) (lf 9371873840927309676616) (lf 14966972575) (lf 14966972575))) (node (node (lf 114908697059465) (lf 70927023808577) (lf 114908697059465) (lf 114908697059465)) (node (lf 1378164162030911506) (lf 702640712344371216) (lf 1378164162030911506) (lf 1378164162030911506)) (node (lf 129756332400842) (lf 7600923344060025405484) (lf 129756332400842) (lf 129756332400842)) (node (lf 16443547813) (lf 9298276037806919712880) (lf 16443547813) (lf 16443547813))) (node (node (lf 2080612379) (lf 3162383) (lf 2080612379) (lf 2080612379)) (node (lf 35738222026797) (lf 8265060158517142978576) (lf 35738222026797) (lf 35738222026797)) (node (lf 114912724066449) (lf 9298239972726016966702) (lf 114912724066449) (lf 114912724066449)) (lf 7584178255)) (node (node (lf 53330676293657) (lf 3260743) (lf 53330676293657) (lf 53330676293657)) (node (lf 96114251527134608856825886) (lf 1116998268757737496) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 48933972287513) (lf 9372026953419035902006) (lf 48933972287513) (lf 48933972287513)) (lf 136905641320629))) (node (node (node (lf 5167751179) (lf 68727329366077) (lf 5167751179) (lf 5167751179)) (node (lf 1062952877965025450) (lf 1008895936393117712) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 127008023060679) (lf 9150404802561591132190) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025179297) (lf 8855401037858544992332) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1269907) (lf 116061638510497148122693696) (lf 1269907) (lf 1269907)) (node (lf 7986470967) (lf 7527046280379342618640) (lf 7986470967) (lf 7986470967)) (node (lf 114912858267791) (lf 9371864818334892130348) (lf 114912858267791) (lf 114912858267791)) (node (lf 16712016103) (lf 2097280) (lf 16712016103) (lf 16712016103))) (node (node (lf 14832378013) (lf 3424537) (lf 14832378013) (lf 14832378013)) (node (lf 95507501207548606221221916) (lf 8855446040869469945872) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16309215443) (lf 8855355988668131672116) (lf 16309215443) (lf 16309215443)) (lf 13503584177087937364014)) (node (node (lf 1008911880453062800) (lf 3211609) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 140200551833775) (lf 1008919572671741976) (lf 140200551833775) (lf 140200551833775)) (node (lf 136354476007638) (lf 9372026955618059157562) (lf 136354476007638) (lf 136354476007638)) (lf 113038991888536552793096246)))) (node (node (node (node (lf 1335435) (lf 9372058511608756486326) (lf 1335435) (lf 1335435)) (node (lf 1450151) (lf 3244397) (lf 1450151) (lf 1450151)) (node (lf 106115691421857) (lf 6420178592157042720796) (lf 106115691421857) (lf 106115691421857)) (node (lf 9224371956932425629850) (lf 963875879145603136) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 81605370723245044590043142) (lf 9335178535360133824700) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 855780147877691534) (lf 1008913531800387648) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 128107132035271) (lf 963857187447930910) (lf 128107132035271) (lf 128107132035271)) (node (lf 876645) (lf 9150593980134220103758) (lf 876645) (lf 876645))) (node (node (lf 30238650327059) (lf 141303956119745) (lf 30238650327059) (lf 30238650327059)) (node (lf 8120639513) (lf 7527091316375616405520) (lf 8120639513) (lf 8120639513)) (node (lf 62127843434513) (lf 8855274920576303972398) (lf 62127843434513) (lf 62127843434513)) (lf 110016824881924623630630988)) (node (node (lf 105014032031895) (lf 3277107) (lf 105014032031895) (lf 105014032031895)) (node (lf 139101174472877) (lf 900815587817930776) (lf 139101174472877) (lf 139101174472877)) (node (lf 119311441649815) (lf 9371846809433940754486) (lf 119311441649815) (lf 119311441649815)) (lf 9445818463007429755056))) (node (node (node (lf 13355835527) (lf 141303956299961) (lf 13355835527) (lf 13355835527)) (node (lf 10994736881380318609451) (lf 3277173) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 9445602264933595545760) (lf 7527136358968959959068) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8523620447) (lf 9372081002112122585152) (lf 8523620447) (lf 8523620447))) (node (node (lf 7600770206283894702214) (lf 1153061709118619838) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8855301943827497320592) (lf 810727101253746704) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8634004080183119200394) (lf 8855220876281263800364) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1990819) (lf 1135039055815114836) (lf 1990819) (lf 1990819))) (node (node (lf 963857191810515078) (lf 3293443) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105016045559963) (lf 8855301925681393827856) (lf 105016045559963) (lf 105016045559963)) (node (lf 114912858317001) (lf 8265069182209072152622) (lf 114912858317001) (lf 114912858317001)) (lf 132507057627309)) (node (node (lf 18144022437905) (lf 3375425) (lf 18144022437905) (lf 18144022437905)) (node (lf 35738356211759) (lf 1135007169977434136) (lf 35738356211759) (lf 35738356211759)) (node (lf 48934106603593) (lf 1116992771199762486) (lf 48934106603593) (lf 48934106603593)) (lf 68727597867093))) (node (node (node (lf 221195) (lf 16980599027) (lf 221195) (lf 221195)) (node (lf 59927477723179) (lf 3416479) (lf 59927477723179) (lf 59927477723179)) (node (lf 1630279) (lf 783713202218582046) (lf 1630279) (lf 1630279)) (node (lf 53332555800657) (lf 8855446071655795523656) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 114909770817673) (lf 70926889590881) (lf 114909770817673) (lf 114909770817673)) (node (lf 7852171301) (lf 9297861653864642740240) (lf 7852171301) (lf 7852171301)) (node (lf 1695823) (lf 8855301941074556616748) (lf 1695823) (lf 1695823)) (node (lf 843815) (lf 1163278) (lf 843815) (lf 843815))) (node (node (lf 12550643867) (lf 3293455) (lf 12550643867) (lf 12550643867)) (node (lf 33539064504349) (lf 927820693713305616) (lf 33539064504349) (lf 33539064504349)) (node (lf 132506252353737) (lf 819754093865517108) (lf 132506252353737) (lf 132506252353737)) (lf 8523751503)) (node (node (lf 106113677910173) (lf 3178833) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691405471) (lf 963880277192015896) (lf 106115691405471) (lf 106115691405471)) (node (lf 66526963769369) (lf 864793388674187322) (lf 66526963769369) (lf 66526963769369)) (lf 9298276040563618513076))) (node (node (node (lf 5167751197) (lf 139105067245805) (lf 5167751197) (lf 5167751197)) (node (lf 34637770743823) (lf 123158389325848) (lf 34637770743823) (lf 34637770743823)) (node (lf 8486466157489772093634) (lf 8855274911780210950174) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 141302345474265) (lf 9150593979034708475980) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 12147990675) (lf 141304359002337) (lf 12147990675) (lf 12147990675)) (node (lf 135802505339063) (lf 6641611572038928285712) (lf 135802505339063) (lf 135802505339063)) (node (lf 999913480378728646) (lf 8265105209906579554348) (lf 999913480378728646) (lf 999913480378728646)) (lf 16712081641)) (node (node (lf 1302559) (lf 3178785) (lf 1302559) (lf 1302559)) (node (lf 95509714816837451367415836) (lf 9150666003643397701648) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 6241853525) (lf 8855401024664405458996) (lf 6241853525) (lf 6241853525)) (lf 7584194641)) (node (node (lf 12148121765) (lf 3473755) (lf 12148121765) (lf 12148121765)) (node (lf 9371810785588751548590) (lf 131948912214040) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 778333) (lf 8265042170506912530496) (lf 778333) (lf 778333)) (lf 136905775538391))))) (node (node (node (node (node (lf 141838208024582) (lf 136905775308983) (lf 141838208024582) (lf 141838208024582)) (node (lf 12282355879) (lf 3473761) (lf 12282355879) (lf 12282355879)) (node (lf 1581121) (lf 1080981565829988376) (lf 1581121) (lf 1581121)) (node (lf 2056413) (lf 8265060184905422045248) (lf 2056413) (lf 2056413))) (node (node (lf 1207006484530167824) (lf 141304224719037) (lf 1207006484530167824) (lf 1207006484530167824)) (node (lf 97318524510351) (lf 837765199141748782) (lf 97318524510351) (lf 97318524510351)) (node (lf 1646665) (lf 9150449838557864919070) (lf 1646665) (lf 1646665)) (node (lf 141302345441489) (lf 9372062994310682837068) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 12080791684) (lf 141304358904033) (lf 12080791684) (lf 12080791684)) (node (lf 135801968320663) (lf 783705505637187600) (lf 135801968320663) (lf 135801968320663)) (node (lf 999912930287337614) (lf 9372062976718496792620) (lf 999912930287337614) (lf 999912930287337614)) (lf 893035)) (node (node (lf 52231030431759) (lf 3457321) (lf 52231030431759) (lf 52231030431759)) (node (lf 139101174472891) (lf 9372080975723843518480) (lf 139101174472891) (lf 139101174472891)) (node (lf 48934106488855) (lf 8264979114614571089974) (lf 48934106488855) (lf 48934106488855)) (lf 141303419347177))) (node (node (node (lf 1122437) (lf 70926621122649) (lf 1122437) (lf 1122437)) (node (lf 1351817) (lf 3211631) (lf 1351817) (lf 1351817)) (node (lf 141300197744817) (lf 6862972507520915324956) (lf 141300197744817) (lf 141300197744817)) (node (lf 6241820749) (lf 1144019866924777536) (lf 6241820749) (lf 6241820749))) (node (node (lf 113809185431687) (lf 8658083903) (lf 113809185431687) (lf 113809185431687)) (node (lf 7583703057) (lf 1008916278633300040) (lf 7583703057) (lf 7583703057)) (node (lf 119311039013001) (lf 9371909846634584522782) (lf 119311039013001) (lf 119311039013001)) (node (lf 1594336947366314084) (lf 9372026966613175435342) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 84022336846697872777953286) (lf 9482770506746634698944) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16711622837) (lf 9297978747454954586128) (lf 16711622837) (lf 16711622837)) (node (lf 53331750395921) (lf 9150449847353957941294) (lf 53331750395921) (lf 53331750395921)) (lf 110016824881924623227781164)) (node (node (lf 122608365592719) (lf 3195197) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100905906333) (lf 963869282075574296) (lf 139100905906333) (lf 139100905906333)) (node (lf 135804653068487) (lf 9150503894947532996662) (lf 135804653068487) (lf 135804653068487)) (lf 1007731))) (node (node (node (lf 1122313) (lf 136905641238745) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 3252619) (lf 129204361732267) (lf 129204361732267)) (node (lf 1663171) (lf 9371846795140289593372) (lf 1663171) (lf 1663171)) (node (lf 15101321423) (lf 9150503904843137646664) (lf 15101321423) (lf 15101321423))) (node (node (lf 1187857) (lf 2105473) (lf 1187857) (lf 1187857)) (node (lf 7718002741) (lf 963849490866044944) (lf 7718002741) (lf 7718002741)) (node (lf 7315529805) (lf 7527091331768779194412) (lf 7315529805) (lf 7315529805)) (node (lf 893029) (lf 9371954913417183887446) (lf 893029) (lf 893029))) (node (node (lf 48930482233367) (lf 3383707) (lf 48930482233367) (lf 48930482233367)) (node (lf 138001528610987) (lf 7896107262643771342864) (lf 138001528610987) (lf 138001528610987)) (node (lf 132505178595529) (lf 963865983540953134) (lf 132505178595529) (lf 132505178595529)) (lf 9298240007368016167116)) (node (node (lf 18143888220177) (lf 3227973) (lf 18143888220177) (lf 18143888220177)) (node (lf 69823350956063) (lf 900825483422728216) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332287348761) (lf 9298122883533751631926) (lf 53332287348761) (lf 53332287348761)) (lf 68727329169461))) (node (node (node (lf 13624270987) (lf 17114816699) (lf 13624270987) (lf 13624270987)) (node (lf 103915460059301) (lf 3178881) (lf 103915460059301) (lf 103915460059301)) (node (lf 12027664488512367419398) (lf 9297942726354516951070) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 106390194929471084095537232) (lf 9372026963314640552008) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 936845490254913678) (lf 70926621089889) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12685058213) (lf 7379409277394614468624) (lf 12685058213) (lf 12685058213)) (node (lf 5302214727) (lf 7600959372857044434988) (lf 5302214727) (lf 5302214727)) (node (lf 16577781927) (lf 1556542) (lf 16577781927) (lf 16577781927))) (node (node (lf 6862900449933387776138) (lf 3211543) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738221977629) (lf 963849490866536464) (lf 35738221977629) (lf 35738221977629)) (node (lf 8265082710607389065360) (lf 8264979113515059462196) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 7181295663)) (node (node (lf 123705863938193) (lf 3342673) (lf 123705863938193) (lf 123705863938193)) (node (lf 140200686117039) (lf 963882476215304216) (lf 140200686117039) (lf 140200686117039)) (node (lf 103972048137830297584074776) (lf 9371810782835944980538) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2023543)))) (node (node (node (node (lf 1335429) (lf 140204310192311) (lf 1335429) (lf 1335429)) (node (lf 15503646887) (lf 3195235) (lf 15503646887) (lf 15503646887)) (node (lf 70922862583841) (lf 1117015860944044056) (lf 70922862583841) (lf 70922862583841)) (node (lf 1826971) (lf 927847081992372288) (lf 1826971) (lf 1826971))) (node (node (lf 43432789811215) (lf 139104664527069) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015105904783) (lf 1144009973803499566) (lf 105015105904783) (lf 105015105904783)) (node (lf 4899528713) (lf 7600959365160463040542) (lf 4899528713) (lf 4899528713)) (node (lf 9445746397716005191888) (lf 1117005965339295822) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 30238247673875) (lf 141304224751841) (lf 30238247673875) (lf 30238247673875)) (node (lf 1107986675685179542) (lf 9297942718657935556624) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 62127843434573) (lf 819750795330633774) (lf 62127843434573) (lf 62127843434573)) (lf 15906726091)) (node (node (lf 105014166282395) (lf 3244331) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399599773) (lf 1116979577059786776) (lf 103916399599773) (lf 103916399599773)) (node (lf 103367511432038939215151126) (lf 7896071254737473241142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 132507057660081))) (node (node (node (lf 4764852231) (lf 113643749955258445145505848) (lf 4764852231) (lf 4764852231)) (node (lf 1908913) (lf 3309935) (lf 1908913) (lf 1908913)) (node (lf 106115557105825) (lf 7084369465202851627036) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101304989) (lf 8855446067257749012544) (lf 15101304989) (lf 15101304989))) (node (node (lf 96217938911371) (lf 141304358985919) (lf 96217938911371) (lf 96217938911371)) (node (lf 16174686383) (lf 1080977173353726030) (lf 16174686383) (lf 16174686383)) (node (lf 1044953874296258696) (lf 9372026940224896368670) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1876163) (lf 1135024762163740756) (lf 1876163) (lf 1876163))) (node (node (lf 84023517546408279848181766) (lf 3187075) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4228358203) (lf 8264979093723850162192) (lf 4228358203) (lf 4228358203)) (node (lf 62128917192721) (lf 8265042160611307880494) (lf 62128917192721) (lf 62128917192721)) (lf 139104127639757)) (node (node (lf 8191210140627843104910) (lf 3326269) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9298023808194401632412) (lf 918834384642424856) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9076798002144061571270) (lf 8265069186607118663734) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16443662547))) (node (node (node (lf 13490004103) (lf 9445854497302812360888) (lf 13490004103) (lf 13490004103)) (node (lf 8633859947400709554314) (lf 3375481) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6778691657) (lf 8265105201110486532124) (lf 6778691657) (lf 6778691657)) (node (lf 17114587351) (lf 8855365006862502707272) (lf 17114587351) (lf 17114587351))) (node (node (lf 5436088337) (lf 70927023841345) (lf 5436088337) (lf 5436088337)) (node (lf 1378164162030911540) (lf 6420169578360718196752) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 130306960662733) (lf 7084387488397454164012) (lf 130306960662733) (lf 130306960662733)) (node (lf 16443580645) (lf 9150666047623862812768) (lf 16443580645) (lf 16443580645))) (node (node (lf 10330573028832560988168) (lf 3260685) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1126004372998013082) (lf 7600977371862391160848) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 132505178595473) (lf 8855446057362144362542) (lf 132505178595473) (lf 132505178595473)) (lf 9298226494919463764140)) (node (node (lf 53330676293661) (lf 3162439) (lf 53330676293661) (lf 53330676293661)) (node (lf 96111964126363120197550110) (lf 963875879145439256) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66526963769429) (lf 9371954895824997842998) (lf 66526963769429) (lf 66526963769429)) (lf 112434528969722038816768052))) (node (node (node (lf 1946296331) (lf 70926889558125) (lf 1946296331) (lf 1946296331)) (node (lf 130304812884133) (lf 783715955024183312) (lf 130304812884133) (lf 130304812884133)) (node (lf 118211393167559) (lf 7600878300367170224158) (lf 118211393167559) (lf 118211393167559)) (node (lf 106390194929469984315408416) (lf 963882476215369804) (lf 106390194929469984315408416) (lf 106390194929469984315408416))) (node (node (lf 188435) (lf 116061638510497148659695712) (lf 188435) (lf 188435)) (node (lf 1499191) (lf 6420241635954756255760) (lf 1499191) (lf 1499191)) (node (lf 114912858300615) (lf 8265060173910305767468) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584161865) (lf 1933420) (lf 7584161865) (lf 7584161865))) (node (node (lf 103914654638235) (lf 3326231) (lf 103914654638235) (lf 103914654638235)) (node (lf 33538661785629) (lf 8265105194513416765456) (lf 33538661785629) (lf 33538661785629)) (node (lf 8855446076609772716176) (lf 9298059832039456702516) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 13503584177088205996078)) (node (node (lf 1008911880453079196) (lf 3408215) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 140200551866543) (lf 1144026463994478616) (lf 140200551866543) (lf 140200551866543)) (node (lf 136903762043081) (lf 9150503897146556252218) (lf 136903762043081) (lf 136903762043081)) (lf 113039213253971786519593046)))) (node (node (node (node (lf 1335431) (lf 9372063017957968232630) (lf 1335431) (lf 1335431)) (node (lf 860169) (lf 3342691) (lf 860169) (lf 860169)) (node (lf 96718788228420168508112928) (lf 1135039055815114776) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 2056395) (lf 9150512907644345892928) (lf 2056395) (lf 2056395))) (node (node (lf 81605370651179753903570950) (lf 9445872513900345131196) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 792729753094504590) (lf 1008906383028650038) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 5973286921) (lf 9150503881753393463326) (lf 5973286921) (lf 5973286921)) (node (lf 9445746397715736690848) (lf 9298122896727891165262) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 47830836387863) (lf 141304224555201) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362543157) (lf 8264952072126085890064) (lf 4362543157) (lf 4362543157)) (node (lf 44535523123217) (lf 7084387489496965791790) (lf 44535523123217) (lf 44535523123217)) (lf 1941613)) (node (node (lf 105014166282383) (lf 3162419) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557138589) (lf 1008900880973791256) (lf 106115557138589) (lf 106115557138589)) (node (lf 135804653084887) (lf 9371810780636921724982) (lf 135804653084887) (lf 135804653084887)) (lf 1085497268139327664))) (node (node (node (lf 13355786375) (lf 136905775554777) (lf 13355786375) (lf 13355786375)) (node (lf 8560118009300832780424) (lf 3178869) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 141300197630113) (lf 9297978754052024352796) (lf 141300197630113) (lf 141300197630113)) (node (lf 1135030266232406172) (lf 9298239982621621616704) (lf 1135030266232406172) (lf 1135030266232406172))) (node (node (lf 113810124955783) (lf 140204578889919) (lf 113810124955783) (lf 113810124955783)) (node (lf 12953460881) (lf 1080987066810892384) (lf 12953460881) (lf 12953460881)) (node (lf 13758980235) (lf 7527055302971760164908) (lf 13758980235) (lf 13758980235)) (node (lf 1990891) (lf 1135030259721961556) (lf 1990891) (lf 1990891))) (node (node (lf 118209782210711) (lf 3252619) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959775259) (lf 864770298930003984) (lf 3959775259) (lf 3959775259)) (node (lf 101553901350691461298487312) (lf 8855355985369596788782) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 132507057823917)) (node (node (lf 18144022470681) (lf 3277119) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738356244527) (lf 1008906378532012056) (lf 35738356244527) (lf 35738356244527)) (node (lf 9076798001593970114710) (lf 963870381587464246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2007157))) (node (node (node (lf 900799099506311300) (lf 9445854496202495295672) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288703019) (lf 3187075) (lf 3288703019) (lf 3288703019)) (node (lf 178127595208776) (lf 6862972508620426952734) (lf 178127595208776) (lf 178127595208776)) (node (lf 17114587295) (lf 1080973869248577608) (lf 17114587295) (lf 17114587295))) (node (node (lf 97317584773263) (lf 70927023743073) (lf 97317584773263) (lf 97317584773263)) (node (lf 1482805) (lf 8264843985735028801552) (lf 1482805) (lf 1482805)) (node (lf 1062970472298815690) (lf 864785692092792876) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1892455) (lf 9372063014101892137072) (lf 1892455) (lf 1892455))) (node (node (lf 3959676955) (lf 3211535) (lf 3959676955) (lf 3959676955)) (node (lf 35738222026781) (lf 8855355968876922372112) (lf 35738222026781) (lf 35738222026781)) (node (lf 132506252353741) (lf 9372026949020989390894) (lf 132506252353741) (lf 132506252353741)) (lf 7584178223)) (node (node (lf 87046201075363972919820304) (lf 3293511) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 96114251527134608588390430) (lf 1135012667535654936) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 66526426865689) (lf 9372062982216054931510) (lf 66526426865689) (lf 66526426865689)) (lf 139104664576181))) (node (node (node (lf 3020136465) (lf 114852675792889672658419804) (lf 3020136465) (lf 3020136465)) (node (lf 1062952877965025444) (lf 1008913528579162128) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 118210990497927) (lf 9297978755151535980574) (lf 118210990497927) (lf 118210990497927)) (node (lf 141302345490641) (lf 9150548943038434689100) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1728659) (lf 116061638510494949099438144) (lf 1728659) (lf 1728659)) (node (lf 7986405399) (lf 8264916043329066860560) (lf 7986405399) (lf 7986405399)) (node (lf 122609573945487) (lf 8265069181109560524844) (lf 122609573945487) (lf 122609573945487)) (lf 15638257865)) (node (node (lf 121508719763613) (lf 3490073) (lf 121508719763613) (lf 121508719763613)) (node (lf 95509714830349899919687724) (lf 9150593946049359642640) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 14430134419) (lf 7896134304032744914996) (lf 14430134419) (lf 14430134419)) (lf 13503584173789402480686)) (node (node (lf 1351843) (lf 3227993) (lf 1351843) (lf 1351843)) (node (lf 140200551833759) (lf 1144027563506122776) (lf 140200551833759) (lf 140200551833759)) (node (lf 136354006221000) (lf 7527172407557188288576) (lf 136354006221000) (lf 136354006221000)) (lf 113039213253971785714155574)))) (node (node (node (node (lf 1597579) (lf 2039929) (lf 1597579) (lf 1597579)) (node (lf 1515687) (lf 3260781) (lf 1515687) (lf 1515687)) (node (lf 141300197744829) (lf 7084261378811794538524) (lf 141300197744829) (lf 141300197744829)) (node (lf 1810525) (lf 1008911876090396736) (lf 1810525) (lf 1810525))) (node (node (lf 81605370723245044522893318) (lf 9445872510601273245884) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1450033) (lf 1144021520621748288) (lf 1450033) (lf 1450033)) (node (lf 114912455614601) (lf 1116979577060229150) (lf 114912455614601) (lf 114912455614601)) (node (lf 942181) (lf 9298167932724164952142) (lf 942181) (lf 942181))) (node (node (lf 47832446984211) (lf 141303419248833) (lf 47832446984211) (lf 47832446984211)) (node (lf 12416639157) (lf 7600878292670588829712) (lf 12416639157) (lf 12416639157)) (node (lf 53331750395977) (lf 9297996778346138517550) (lf 53331750395977) (lf 53331750395977)) (lf 110016824881924623630630956)) (node (node (lf 105014032031887) (lf 3309875) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472861) (lf 918829986595848216) (lf 139101174472861) (lf 139101174472861)) (node (lf 135804250415255) (lf 918834385179476022) (lf 135804250415255) (lf 135804250415255)) (lf 1990771))) (node (node (node (lf 11208417415) (lf 136905775325369) (lf 11208417415) (lf 11208417415)) (node (lf 10994736874783114616842) (lf 3342709) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 9445602264933595480224) (lf 864776895999770652) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6510338079) (lf 7600977402648716738632) (lf 6510338079) (lf 6510338079))) (node (node (lf 7600842263877932630150) (lf 9445881521099733975230) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3959873589) (lf 864770297587499024) (lf 3959873589) (lf 3959873589)) (node (lf 1679437) (lf 9371729710346070769708) (lf 1679437) (lf 1679437)) (node (lf 8929278100447367282850) (lf 1144046255204073556) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 963870386419851410) (lf 3318163) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 138001528627387) (lf 9298023783451228373008) (lf 138001528627387) (lf 138001528627387)) (node (lf 123709085573325) (lf 8855364992568851546158) (lf 123709085573325) (lf 123709085573325)) (lf 139104127590605)) (node (node (lf 35736342749209) (lf 3522881) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738356211743) (lf 1144014369366392856) (lf 35738356211743) (lf 35738356211743)) (node (lf 66526426882133) (lf 1144014369366638646) (lf 66526426882133) (lf 66526426882133)) (lf 68727597867061))) (node (node (node (lf 352267) (lf 16980599019) (lf 352267) (lf 352267)) (node (lf 7315234859) (lf 3441021) (lf 7315234859) (lf 7315234859)) (node (lf 47834058006599) (lf 7895990176750040891422) (lf 47834058006599) (lf 47834058006599)) (node (lf 70925010280529) (lf 9150593976835685220424) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 114910844690577) (lf 70926889590849) (lf 114910844690577) (lf 114910844690577)) (node (lf 11363716799950966136868) (lf 9371648630159615164432) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436465223) (lf 9150449846254446313516) (lf 5436465223) (lf 5436465223)) (node (lf 7986798663) (lf 1228822) (lf 7986798663) (lf 7986798663))) (node (node (lf 10671579283) (lf 3326223) (lf 10671579283) (lf 10671579283)) (node (lf 33539064438813) (lf 7896134284241535614992) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709085524113) (lf 8264961099116549947444) (lf 123709085524113) (lf 123709085524113)) (lf 8523751471)) (node (node (lf 123705863954589) (lf 3211601) (lf 123705863954589) (lf 123705863954589)) (node (lf 140200686117051) (lf 1080973869248479256) (lf 140200686117051) (lf 140200686117051)) (node (lf 66526426767385) (lf 8265006138411358617658) (lf 66526426767385) (lf 66526426767385)) (lf 1135043461982863540))) (node (node (node (lf 1206988891270283274) (lf 139105067245757) (lf 1206988891270283274) (lf 1206988891270283274)) (node (lf 4228243499) (lf 837764099630121004) (lf 4228243499) (lf 4228243499)) (node (lf 7896134315035445444742) (lf 7600923336363444011038) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123709890961569) (lf 9371954907919625748556) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 12147990661) (lf 141304359002305) (lf 12147990661) (lf 12147990661)) (node (lf 135802102669463) (lf 6862972500923845558288) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191291231262545068174) (lf 8855446056262632734764) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16175145161)) (node (node (lf 18144022421519) (lf 3277089) (lf 18144022421519) (lf 18144022421519)) (node (lf 95509714830349899516968988) (lf 9298239956233342550032) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7852466261) (lf 8855446060660679245876) (lf 7852466261) (lf 7852466261)) (lf 8657969233)) (node (node (lf 15369347237) (lf 3539291) (lf 15369347237) (lf 15369347237)) (node (lf 9371810785588751548574) (lf 136347495596056) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 104576584825608356753915930) (lf 9371846814931498893376) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140204444672231))))))
set_option maxRecDepth 524288 in
private def p529135 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d1600b80131e893de60158099012a13840c28f779dd2010476f4f699ed23b7a7bac2511dc53dce35b87da9ee329644c64f6f8d3e0ecc1d782d7065a0b4a7b6c69f06660b4a41dc32d1e4d10a62148ee08a0b20ec77945018a02182c2824f6b82fa025a7b4c0391db93d9e4a189409ecb11a42988f5f9ebe273a7b1c2bb01c93d864968f5f94ae27727aecf5d1ebe3a744748e129ebf239c4768e169ebb3a8c74d88eb1c293d6e15d82b71a7e23b46904f5984b609027abc24f04fe3b8a7aac0150012040a7a9c7f91ea329247a7ca2d13a93d361278ee29e97100c7734f498fb63bc27a3c03f1dbd3d16388824e9e873b7c7738ee1032607ca345c68b1dc13d0617982d49e7f263479eca5913a13cee06580989e6f1a7412a8f3380be0902795c40b10e20dda793c2531dc53c8e037800692a7121c26e858308be3ba4222803d08fd15de78a84cb139a0214123c94312a50776368878b11061d22097c06503f63b7c222803d09ea15dc77986e5090a12042c1859b0b4e3bb409781dd048e3bf406380d91dc2051c5d889c3138e24bc49b8965129a3c8c127825304aa3c9c19d8ee501de05ac094800100fd3c8e0fd87111dde132c07782f302523b9c0008081010605ac12a8ee50676092a5d8c48703f63c5477f8f30848f0a3c1798ee683bb3b7c09785771de600f427a84450dca12142cd8eed0b06120403281fb17623b9c799812b1e56051c77080d91dfa02f4143828d031a077479189b083bb09e422286e5090207ec12381dd1dca05cc1338ef5114e0f641eb832d080e09441d481f5075e1c4438982e90d062252133c68d086607d20eec4450dca12042428f351dea1a340ee8f3703e9077634685a10b4e05a40ee817504ce1c4c38a861c84cf1b9422281fb1e6209444e3832d126e0f644a688a104ce3bbc26582610109099e3c5856b1252249c39f87fd0d7d091e13c849d093e07ec12a8247048a3cc44e38937129a28741338ee51e6a3bd43468f3703ea05a404284bf099615ac79cc78b1ddd3cde203832f079d3cd6453840b07ad099e12a817304ce09ac11b8eef05c210ac38384cb0d8e0eb443687249e6700f422284f50aee3bcc372848103f62594791c92f13863c8c798c4870dca111478a8eef1e5e3bc43648f009e5f1eac36886be9e4700f422284f50aee3bcc3728481090e1c447914bb19dbe04bc01e844509ea15dc77986e5090212142cd8eed090e160c03281fb051e3bf406280d917623b82097c4f5007a01940be812f018a0a3c7734f2984d23c8a793c4f5007a3bf406280d902c606b2792c26b1e473c547774f1f83f61b0436386bf1dff1c4477745778aee0bdc76f45779dbe00f427a87e7088a019477f8ee71e4e22a42bb86b30e221c4c38a848509023bbc24d8eed028e3b8406c8efd017a0a340cc88c50b66180c26c84cb062636aa2bbcedf1dfe3b9c4548f2700ca04bc36c803d09ea3c8478f82790aee0f5c4da8937148a3c922bbc03d09ea3b7c7938eff1e3e09e4791828d1dce01940978f210fce15dc770814703aa103c7768ef50d0e3ca4054831318e515de01e844509ea3b7c7938eff1e3e09e41438f2309021b8c23f828d00ca3b9c0978f210fce07ec06c80bd03323ca4346868903be3bd42d9840b0aee3b94082802505ce0b84796c027046d3ca645486d903f615b42b387791e52094419683d9136a26dc49b893b148a28ac3fc86a50edd3ca625f87790db2095439e8eef0e0e1dbc5128a29125e24dc50c8a450e421a7c3fc4f239dfe3b9c4548065025e00f427a8f2103f6121c24d8eed028e3b8406c80bd03323ca41ec83d7065a101c1288f230aba07d40b9832f1dc93c8e2038ee711521b6479187f71482292c497893f1292270c4b68f2b1e2a0d5c77784bf04d615ac772868d08163bd21abc2551e2a0214777835704d63b92795c001000a04c2791c7e7103e209477a868d1e453ca636c89b1136a26dc49789371276270c5228a2b0ff21fcc34f86a50bae20943b784531dea1de425f868d0ad53c7e27a803d088a01940fd8edf1dfa031412980d902c63b840d681470ca23c7a793c0651dbe3bfc773812f1dbe00f427a8f21025625b449f8a4b1dce1b644548f258f4a1fe2791c9291256216c4624f21888a160c2c48f1f88fe126c7764eff89ea00f4222806503f60a3c77e80c5018e03640be819f034e3b8478f8eff0902160c243849b1dda2ec60a3812b12ca24bc4e18f151dde1c4412983f107d62ec278fc44503f61acc36b824f04a60954196834707e20cec1f58ee50f4a03bc0b582d5132e266449789331292290c04384bf097a2ec40a38eed093611fc2c185910fea187440f867b0bf52ec65df8b990ed62ec2097c4f5007a05f40c080bd01b23b82095c12b000604ba78ec70b0d4d1fce3f986a30fed3c6e777888b1dc93c6636f84e11e2f00bc2344f1589961b1c22b4f138d3e1a943924f118d9215fc26284529e1f1c2c13f833104b608f277bc7070efa3bda786c1fb04f20a0c12780651db93c2e385827f0eed3c263d186a69e0f07ec1a0806904a13c16243849b08a615fc7764f0380561b942228f010902120c27a85ad1dba00b476f4f01890e126c776857f08b13bfe22284850a92120a77ec03d09ea02fa77dc03901b2064405e4ef984fe0cc411e409d8306026e04d800101393bde36384c30e39) (ReplayFast.packedGroup 6 0xfa41f1813a81871a7434d876f0eda09e426e84eb1dba0684061855b01b2251a107c8a30fce2ad45598d4b1d8621ac35f859d0bda1bac1078eb9007e36fc472813b05ea389c1eec3dd1dcd2d3e77a88a30a9e133426787e701e60bac1728ee51176352c2ca861d189a17ec75c88470fb23b0c4708ebf0ab62d3a626c6890ab23b845b6816b037a31340ac8ca09a97396c2f98eb10d12156429f8ee116da3a44064895392a63b722a7c6710b3217ca0cac7e705ca3b9436081950d8e3bbc2a78ee11a92325c77a841116d6110c158874b0ea21c343ec85f71146352c2cc88ba9a9739cc2268e5a9a933b843638eef1dca1e2c3c78ef5088610445b5cdfb089a380a2a7c6c71dde03cc17582e50d1217cc2fd859d108e1f64774854f0ade2d3e5a78b53804e00d402b454f8d8e3bbc36080d901be3b745a9854f09d639342268e6a96a71d1c3a8871104e1065607982eb05ca3b9436084a5094e1b1c77781950abe158464b8ef5128e2dac06f8237007e25142058b531dcd251e77a8ee51dc2104441689459c3e388447388e11c461f64712482d856e110a0cac4a7094a126c3f380f305d60b94772882d169e15ac64b8ef5032a3b844a38411128a0ac43a587510d6e1c3438787d9114617d43ed85990b2a223c28388bb0c3a018c01c819b1c4e0aac05d4c979106210c583cf730e8d06563f38ee51dea2dac0f9819503263b9c4528b0696d73bd43f38b59043a0ac4212874b1dce0c2c38688a505ea22f46df4b59846e10ec01f8b52969f1f9c772878b0f1e3bd411b88a3007e251c5a7843b16a7064c180813a969f3bd40f9819503263b9c583c8c30816389a4a3cef51dca3b842218411128b2cdc0e98e1e905b1f9c77286890d0e17ac33885f10a8a15747708ef5082220b44a28b371c4238740de88d111b61fac6408e271c4a363442d83f7117d251677a87e708860aac158874b0e1a22ec4518d4b1d221d8475f482d9dea3b9477084111c463aec747844305561d846a446c39dbe16e43db8ee51de61eac41b859f0bea17dc34486870aa2157c2a2855d1dc23bd420886c3128a11447118b6b087a06f4182882d193d251677a8ee51dc210447058b59087a06f41828c97105b0fa440b46c38d860c744168a4f14aa251c4a289ed12ee053c0248b0708a22d3c5a94b079dea3b94770841116ba2cdc5b4844305561d845834b4f88a215c45a786410b1d416e3ed87e3064e215282cc09912ae24cc4c6823ea0af250c4d050558bc2271452c89f4883f107c7735053a04e270a828ca471475257e4a1895ea027267412f9012a09f40b43e7495b9276256a1a0c343068218727d6cfad132d400680082d0a09b0984392504b92862652824c6d111220ba43ee50478efe372a822cdcb10063b3a821c6491fed41064c68a59144d40fe41987ab05d2221c3ee4173886605cc0f74fa79f4e041a81ec4dd1e1540ee1e8898d14b226ca81cc5c7177140a62229028a06f051c5db50358f5e1f8a428c0f702052136426823310a140ce19382ed0452215a806c33f11024032818cfb105a102f605e8edca05f1f24816c9c9145a28f2815c44504420834259848289af18ac347860b09ad1e663cc822f0f2540a635f801709093f7e7ef8a0ca04f24bc4cb5025828e3032811c9a10f96250c51f418f831e3b82810ca4114ae270a80fca47133540764ad901b945a26da80cc8a90ff1287e49d8a1ea02f403c12050159f32290a809c241202324ec4c8500f9336291c4c75009a012067c30e500d8f621c34435500b9dba402601e86e5088a169c27d848486770cec771500782e63b82802c3330481400e1d683ab02d20954043424f9dc607ec127500185ae042a7ffc2e9110e1f7a7d2c92f141a3e927fec7ab106620527fdc17f024d3fe6141809e92cb295c4b24ff78c561a3a7fac25d0e493fce0a386630bcd3fc62bf86c908a53fbe3d088230fdd3fb63d287f49eff1e847bf4feb8db6137c3bf8f649fd31df4383876c91171c44445826b0e913f9e385823e9fcb07ec39e872b049d0306060801301853f8e0438a2112a328044a84fe18e16096c11f4927911610cc4934fdf94ae28627eec2f30261398648a891f1cc1099e43788751dea3b940b982669f5f3ebc04b4fdb8f0614c24fcc6db0e0e1df43b8493f927e27e27eccef1103e1f927ebc9271de924a64948ef49f533ea44e94f8f9f1e3b9a7eacf3d141d3f4e52b89ce9fa328b44f14fcf834204ea7e6c0f701ea18727e5c8371dd93f2652b89549f8f229477a4fc593ae1a9c49f8a149f871b6c23445ad8b5a3ba27e0c0f3027d3efe2a780e89f7b25647ddca4713a53ee63f78fab9f561dda7dbc0990ee63ed64ae8a01145d3ece390871d04aa21b41d94fb185ae04027d7c95912d3291c4b4496f928625ba40ec81d1de5100e17e842108053eb652b8a369f5729147d4ca4714513e9e16b82d09f4b1b147844fa38a9e3baa7d0c7a10d8a3e7e4998a0f0d4d3e7616a8f9b92ce3e6652c899892db24fc4b64f9792923e5652b898a9f273e4c4c94f5986663d627c9c0991f2324fc4ae4f8f8d3a1a6c45088b30eda1dfc77a426984d23b8a7a2cf451dc53e3634e869b11520a0c3bb4f8b865e0b3a7c4c69f0d3616143fc4f878d3e0cbc7be4f85856603927c1c98d1f0329644ab4f7f90461fd27bec0ef1e813dee24884e108d1)) (q (ReplayFast.packedGroup 6 0x167c72d8ef2832b06545e48bd30aa22f4447088e717ae1f645ea4195881610447738ee10d12064c0f9855517d623b45f440c38d8e3bbc772878b0f1e154c2ae85470ac23bd4020819508a22f8c5e484eb081610440618edc832b2fc42758edd179a102c20880c39dce3b840d081f280832d64221403981e61b1c77782e51dca00e42f985fb0b3e167442187d50fb23bcc7748ef5126e113c2268c0117f62f9446688e118062ff439580c280731b1c77782e51dca1a243438ee11dea104402084430f1e00e2020cbcd089e2f1a01cc6c71dde0b9407980390ab22d4c29f84cd097e1a1c77a86891dc219ec2a78b4f05d60b5c360843d0886251415580410e921f6443e85f70c3a160c2cf859d033a3bcc77480c115663b7422780c9158901063438689088608bc21e8ef50d8e3bbc36086b70e5e1f6c40f88370bda352c77940398d0e3bd477286891dc2104433d854f169e1b1c77786c1008204fc4a2874b0ea21c343ec85f70b3e20b477980390ad104fe5e4844d178d00e63f38ef51dca3b84208870f0a0e22ec30e88a30072018c0cd8bd9027602ec1f0843c80831114020859d090617dc359820e807f3b7c3638eef05ca1b043618195007e04fc77484450082167423f84830be617dc2a586b30a7e083e3ec8746827f114422780f30d8e3bbc17582e51dca0b5c09f84cf126e1a2434385591dea2d4c55985831c06083c40f88470fb2352a559cee51dc205ac208869f0d3624ec55988a30ff20bbc17a813b1dce0674712817b128e30ea559c69b005600e42358edd139e032402d892f1292020249bc2d70d3e1a6c2f985fb0b06207c421893b0fde228c77a413f88a2113c07986c71dde0b9477282d70d3e1a6c09f8e41127610942fd8e43103e210c3ec87ef1dea233472444259dca1a2434385ed1dc23bd472384111bee10f4416844316861e3c0de8e45191a23441f48e4a807f0654228844f01e61b1c77782eb05ca3b9416b86c1093612942538ee91b1604fc49d803f192e3bd421286890bd619ec2f88ee11cee380c73a8ddb082223446f58e0507be39e2212c6c10d8e3bbc07984a5094e126c7748ee5127600fc64b8ef51ce60bbc17a8ee7084a129c25289370326037c559813a926f3bd47728ee1105a10447028e071c1217bc4738e0a807f3b9434f869b0f161e3c2a38ef5046e228c01f87f905de0bd409d8ee70342064c76e8ee1088613ac2088e00884b03cc49d86c71dde1b0434d8c970ad63bd426e846513a2274c4998937133225646268e7305de0bd47738e6b084939ce34f869b0fea1fe446988d11cf539ae0be81a103263b74770805b0192025a6c5c49b1dd2129c252819508a2113c07986c71dde0bac1728ee505ae133c2a885550aa6362c2c1893b156a396e16b8ee501e624ec17582e50d3e1a6c77a88a30ff20bbc17a8ee7084a06740d081931dba3b840bd841102d6032456883e91c491096079869b027600240158039007e040c2358edd046e05a44e7805b125e252404080c91dc210940f94e259dca06740d081931dba3b840bd816b01922b7a711c20b0dd537ee45187ee92771a6c5218a49126624ec4cc89d5189a11aa6f7cedb1da6238476b4d8b894e12943638eef05d60b9416b8e03041e207c42187d91dea352e77286c1099e352c1778301034a362c1998ee3046e09943c787489b171a7c34d82cf0fdb26644998a431bf50d5e34e8f32834b1a7c34d8356827f0b5c17285831c060bac772869f0d36362c40f8843108e1f6477a813f0d8e113c7778451034a0d5e3888ee311460ccc3f89015059d06963638eef0d821a7c34d87470e9e1de445187f11482290c49789331292270c5338999059e0b4419980051dc609541ab88f106c6021209fcef50b061f9c07986c105de1fb40a0813f006a00fc0d28193046e3b8420886c708a23bbc3c787470ea21c3415888bb1c19362e2c180f30d8217dc2fa84a5094e1a2434386710cf6157c2ae86c708a23bbc6ed8d8b05de1fb43f5813f1bde0fc47434d8b9dea1f9c360869f059e265c49789a51146362a6edcee50666352c77183010e2208dc132874a9b173bd47728ee10822362c22182b10e961d44386886d11760de40e38b5a9b17362c70683ed1bb5380e772869f1dce0bd419782cf133224cc4d98a431c0617dc2fa820f0d121a1c2af8ee1087a3bd42288411114a0f4c0de8b329c071a7c34d881f10863f1c3f8420f8bee15442fa419581e60bac1728ee505ae1a7c34d8195097e083c243849b094a15442a98ee90d8e3bbc2678455138624bc4cb89cf14822ad477a8c4d08d6160c2fa881f1c063b9c710c8a51c3f0bd43f84e038d3e1a6c6a582ef1bf7228c3f84d4b81e6050409f8009033a064c650c17b0205313634f8003005600bc16982d11dba0cbc1778fcf1dcd2ad6360869f0d36220c421892b12421f6c2fa88a10d6e160c0ee87f9156a30fe17a8ee6841f083c34388430bf5083e1078194969f11242ca87af0af12ad64a382b1006a2ace01f8236841f3bd43638eef099e03cc1728ee50d822d3c30d87ad10fa1c343ed8847041e030c34485571dc205ec3a4816b082230fc4a2c2b10885030e3f3854f11861b043ed8847103e3bd4451869f0d3617cc2c1859d0fde3ba452289371452030c00b8019007e1bac35f40c39dea030c3bc8947128a23b44718eb6928f) (q (ReplayFast.packedGroup 6 0x3b7477d8eea8beb17d4776413b82763b7a09ec13d1dbd050e0a18ede90a716e43db87e710a512c62dc850908ba12c2256c45d0a1212b2257c5b908ba12ba254c5b90a12117425444b38b721424259447d88fa3ba22f9c5f31dd915b62b68eea8bf717ec77645f78bee3bb2370c6e11de51b9e3738ef28dcb1b9477446e38dc63ba2712cef31dd23c0c77547ab9de21eac779459f9dbe3bcc2cf8eec8b5b3b7c2d68ef2860b3b7c77383051de5382e7788fcb1de5166e774859b1dd91d1e3a38eee8217042c777474b8e963bba2b5c56b1dd515a62b48eea8e571cac777472f8e5e3bba2a0c5411dd514fe29f8eea8a87150c775453d8a7a3baa2acc5591dd5155e2ab8eea8ab7156c77547358e6a3bba267ceef099e3baa266ceeb099a3bba3a1c7431ddd1cfe39f8eee8aab155477544db8e2e142426d44d18e2e142426845538aa63baa2a8c5511dd509de38b835104ed09d638b8351047209d2461c8c70fce0ed446146eb88ba1f9c37545018112142422e8500808b0434044845d008912ae2dc845d0a1212aa703cee51e0e3b8a135ceef1dca09ac771433b9dca0cec77347138e263b8a020cee700823b8a702cf291dc5380e77f8ee2825f3ba40868ee31dba04bc77540659dba019477141fb83f63b8a700c031183d37ae4548f0a9bb7122c2c28c4c9b17081c14a4d4b8db222a43b74d4984f202ee05d8edc99433eb43e8459b8b363bca626c459180624ca61fcc6118c6239c6324145828a3b7a614c4591843300c232492192423bd260fc459183b11a4601cfd31385300630086050a0d250e4a189d88bf317e47764bfb801e002c13c82811e992fc60bf812897df1b647f44bed89863f6a4fcc4df13f12fa67fe8ef287670ecc7724be586020bec11b4be38e0e1dec38e4bd794ae24b240ac8151de50f7e1ef8ee6928f3b9c4a38ede97ab14642868e449027204c7794bcd8e0e1dec439871e903320647794bc98db23c725e3cedf02fa04f25e0c6db178112162428ee897871e94353414182823b7a5e0c4eb1e2d2dae20383d087b70f6c7734ab58e121b643be82810ee10ec61d88ee4916f3bcc45b8ee6925f00b4003478b941a24bc4e184588ea31b6c3bc878b156a1dd23a6c06105021c2c7db40e781ce08b4071410b8ea21aac3a64105820a003408540af816a02bc012497b8b0e25ec7744b598036002c081481b8d661adc4094817902e1ad440d4ab589be3baa559c68d0ada159c3c584d892f711142c18589090a1b963728ef292771b1c265893784be1c82499c4dd0db6119241bc6070c022302416c82d106e30ac1e18c20906f0f141e38c1c905b310c61483cd183d09260fd82490d7d094e0ad815d04a51fb634f869b05ee03bc3fa87dba02a0b52011c0f3020d00460088023020d10962f884248faf3f0476f47118e223a044758e7a8e2323a44768e7c8d87114476b88d91d9d114647588d51da1113e0be80c11dba113c585809316c5113e047808d1a7d10962a2868e851f05f40608edd051e2d940498b0c851f02340478d4084a305f47e08edf022e04546db420f94c625ea0d2c32d066600fe77181fb04a100e601f8038832b26941bb413f805600c477484450dca166c27a8484818700b47fd403f81de04343638eef05ae1b0434f869b007e3bd4061881f106e3bcc17b87ed05a1030e36086c71dde043401f8ef505ca3b9416b80c30d123b8420881950f1e155c2ae84431a9204fc2fb41958d821b1c777810d007e3bd477282d701861a2477084110cf619c407782eb05ca06542fb81a5065a0ccc7718711041e21f4147874b128a2dac09fc13f089e1144212428f8e2207ec26687451f9a094400580691941083e3888b070fb61d2429f86b50d761eac3d782650e0616dc2408037008608da0d2c6c10d3e0b4c4cb892f134a083c43687db0d6e1d240b5825506e906563448ee101de1b1c77782eb05ca0b5c360869f0d36121c24d84a5094e17ac2a88ee9160e00c443687d7032a11ac2c58ef3034a0b4c4cb892f134a083e0b58378834b0cbc1998ee71dc61c443a58265046e1b9c1818818832b1b044e789d1125e24cc4d289991eda3b8c388816b0e9609541bf40c381de1b1c777869f0d3617d42fd8583090e126c774803108d62744499893113323e1c1698f6d1dce0cb477181fb0e22001c02c805b04a601061478edc807f1a1c44188430f1617d449087db0bf6193c3d587af093616da01cc6c71dde0bac1728ee505ae3b7c079803f0072121c24d84a5094e3ba406180410d0e210c2fa85830b3e24ec55a8ef280830b941758edf01e600fc01c84a5094e126c77480c30d8e3bbc3608ef500822ff40d28bff032a239c2a88bfa834b1f642f88c0111c22fea0cacbfd1dea129c2528b0717fe223c47388e911a22fec5e68c030d1217ac21e8ddb07be2f0a020cef505ca0bac76f80f3007e00e425284a709363ba406186c71dde3b943608451032a010434485eb0cf617c42a8843d1bb62fb45f58bc111a20f7c5f740419dca3b7c01f803905ca0bac07984a5094e126c77480c31dea11440ca804105621b1c77786c1034a2fac5f4875111ce1f645f641a59dca3b7c01f803905ca0bac07984a5094e126c77480c31dea11440ca804105620adc24386c71dde0b5c36084cf041e20dc2f787d91de61d2440f8d4b187e0692107c5f50b06) (ReplayFast.packedGroup 6 0x3bca394c7291ddd1ce639c8eee8f2b231c38b87948f33231c38b85090f311e7646385090e2e1e722a3c5471dd5152e2a58eea8f133bbc3c48eea8e671ccc77746cf8d9e3bc236ac6d51de11b4677886d11ddd1d063a08eee8e6f1cdc77746cd8d9a3bba369c6d31ddd11d623a8ee888ef11dc77446e98dd23ba22cecee91dbe167477644a39dda128c774449f9dd6127c7744f019dd23c04775404380863ba201bc0371dd112062408ee889373ba4776849b1dd511162228ee8853b0ed4044823905390d3611c8351069901b611c808900d93c1e7868ee29e0b3c7c771428b9dc60a2c77342919dce0a4476e4efd9dd23b7477e8eea9e073ba47908eea8f27231c38b85090f251e5e38b85090f2d09ce38b823904e5225646387170f6e225244bc8c706a21edc38b88968e1f1c3c777470d8e1a3bba38ac7151dc53bfe7748f051dd52ec67798ee31dd62ec47744efb9dd63bcc7988ee88887231c1a881b508850e6e1cd8ee4873b0e74772438387063b92220c8c7036a0ed4220491b92363bd248ec91d1de90e661cc8ee487030e0477243e987d23b9a21dc8c7076a0d4421d43e387c63b9a211cee708463bd220ccee508323b9a485c90b1de924164828ef4870f0e1c7724439836a0ed41a88438887b231c0da83b506a210f221fc8c7076a0d440da843e873f0e7c772441d9dca3b8420e8ee683d307a4770442d9dea10b47724385870a3b92484c9091de90f961f28ee691ff23fc77a44359dea10d4770491f923e3bd248bc9171de924464888ef487cf0f9c77341ef83de3b820f9c1f31dc107c60f88ee083eb07d477041ed83da3b822b7c56f1dd515962b28eea8acf159c7754915922a3bd2495c92b1de9223677a888d1dc9222677788891de924064808ef48d173bd43458eec921b243477a44339dea3b842198ee48f0f3bd43c38eee90673bd477988331de1220e77a8eef11063bc2421cef51dda210c77848859dea221477848b39dce3bd44598ef28a0b3bd42828eec88533bd42148ee6883f3bd420f8ee49d873c6c77a4eb99dea3ce477546879dea3bb43438eea87f70fec77340c5818a3b722cbcef30b2e3bb22d3cee90b4e3bca458cef511623bca2d4cee90b523b7a2ccceed0b323b7a0d1cedf03463b722d5cedf0b563bca45ccee711723bca0d3cee7034e3b7245acee7116a3bd233ccee10cf23baa33aceed0cea3b820cccee103323b7233bcef50cee3baa339cef50ce63bb2338ceed0ce23baa26ac5090e2e135244fc8c70f6e0d4438b889e9137231c38b83511135227638b83510f6e227226cc71709b1134e28484d283cb079477041e783ce3b82054c0a91db902960528edc83c3078477040e1811206d407040e9836a142404480e881d714240da80ea81cf06d4284808901cd038e0448509036a038a072c0890a12039275bc0890a123d8a2a6c54d1dd5034e77080d31db9037677580dd1dc115262a48eea8ac7158c77540a181423b722b0c5611dd5028e0518edc81ab3bac06a8edc87ff0ffc7734405880a3b9a0bdc351036a05ea1a5c351076a08e41a5434f876a08e41a747b58fce1edc3da4349876a0d441a4447988f23ba2238c4711dd102e605c8edc89ff022422e850909fd141e22e80890a0d140e04485090a0502de05b8edc89fb117428484fc815702ac76e40a7814e3b72058c0b11db902b60568edc88f711ec774446f88de3ba2239c4731dd113c676e84f11dd513be77484ef1dd513d67748eeb09ea3b72279cee909e63baa27dcee909f63b7227bceeb09ee3b7205fc0bf1db910062008ee68183030476e424b84963b8a126c24d1dc53a3e7a28eee902f205c779448389063ba2407c80f1de520464088ef29007200c779480b90163bca17fcef305fe3b7a186c7e7021a0ed418643f787ee3b9a099c1331dbd04e609c8ede86171f9c1da830a861f1f9c086830e862704341da87e706250fb61f68ee685fb3bcc17e8ee685f73b9c17d8ede87d70fac77343039de60c0c77343f387e63b9a1fac3f51dcd0f861f08ee69247248c77a41979dce3b840cb8edc89f33ba427c8edc807700ec76e403380663b7201ecedd007a3ba223fc47f1dd10c461da87e7021a0c42184c10d076a0c22138c23906a209c221bcef5086e3b82213cef5084e3b9a3c8cef50f223baa3c6cef50f1a3bba217cee5085e3b8206bcee101ae3b7220dcee508363b9a142cee7050a3b8a3c7ceef0f1e3baa06fcee101be3baa06dceeb01b63b72218cef508623b92144cee705123b72143cee3050e3b72492c9251de91f763ee8ef08fc71f8c77847e58fca3bc23efc7df1de10ebe1d78ee4875b0eb477243ab87563b923a4c7491ddd1d3e3a78eee9cfb3dbc77247318e623bba396c72d1ddd1cee39d8eee8e8b1d14777473d8e7a3bba73cc0890a123e12122c2451dc509a61348eee84cb3b8c1328eee84c73b8c1318ee484df3b941378eee84db3bbc1368ee49cef3b947928ee285db1edc1a882ec871b0e3477243a387463b921d2c3a51dc90e5e1cb8ee487170e2c77242e99de20ba477243a187423b92170c2e11dc90b9e1738ee4872b0e54772438987123b920c7c18f1dcd10ae770842b1dc9108677084211dcd076e0ed8ee09ce7401c77246839dd61a0c770468d9dea3b843468eea8d133b8477586891dd903667708edd01b23baa72dcee11dbe)))) (q (q (ReplayFast.packedGroup 6 0x335a775c62510da13b437486f30d661aa47718af10ab60aec2b0874f0f2a33444808cdf0bb21bc4773c667140a294c4ed849900962e42771c091011e32d462a82af05360fe276fc2bb01d53b7601e8482949f0aec78d458d890e16323f4ca1508ae1ee650089ca8c871eac409458d99a22e442f88cdf063a17ac66c8cd70ae23b7466e86ed0efe1df476f88fd1106338c3dc87c10c861fa43ae87530eb21a9c4178a0f149e296453189d113da163c2c68ee1806211a276fccdf19ae33843de86d10e921adc7a44edd8dfe3b743cd82bb15e2071c0de8c2318aa18bc32586949dbb337c66c8cd71226241c6708ce30f7a1fa43d588130d523d22735cc550c8e06f40db8b4f15e2308c66e862f1226241c48c869119c2338c66f8859063a39ac66b87bd0c523b742f58cd09dbb1bc476e883110ee29445298a5e9cd731547358cd89dbb0aec3cb823501d52d3e5c88c55037a2bc407380ad196a1d7c5a78ce29cd7045c3f48e23860a1f5a6c5c4c519a6134c315863303dd300613c82810a06380c25d8f4c969f1de40db81c11846336c31788fd0a9a1df40858973896a134a22ecf770b3a05021dac16902090d4652e897284730ed411c8d8a811311740448c0080733bb47788eeb06a200e2129c2531dc5206e40d8ef28ea33bd43a88eee918f3bc47768b4f1dbd153e7758eed0a9e3b7a011c0231dbd20de46383b5106d2c1e7788b071ddd251676f8e6b1dcd06d646381b506a225125a9cb531dbd2f967738be51dbd04fe7758eed1dba04fc7794c979dea3bc47778c971dd909261248ee2815f02bc76e47e788ba1f9c7114425918e1092559cee11dea2acc7754ee5a0063b927b1d0451de53ba68148ee897d33bc45f48ef482e73b8477a81731dc93d167778fe51dc5222e77a8ee51dde222c77147179dd23bcc76e90091dcd16e6779900b1dd114263f388c71de216e482d44d78b721c5c28488c709ad3ce67738eef1dca40347794f33918e16e428490429e6316e446385091fed3cbe81a8ef09e533b9477a8fff1de13c967728ef120923bba790c5090b7240ac77443419dc60d047724f1f9dca3bc4779903f1de91ede2dc87b706a2231c81942679dc2099c7754f1b836a02247df44039de63b9c2018ee09e2f3e3c77949279dea3b9477789271dc139867308ef4917f3ecc77246998b7206d446385090d31077e0ef8ee083c7078c77041939dc23b9c0c98ede83433b7c77381a11db906467708edf03223b7234ac8c70a1206d434a468f8b72231c284868e8d27231c0da85b90d251a5e0da85b9118e142434b41ad918e1f9c1da88be821b06d408683b503591a462dc81b50a121a420d9c10d076a02240d941ab836a043404481aa836306d408683b5011206c2340ceeb0d023bd2342cef50d0a3b8233fceed0cfe3b8233eceed0cfa3bd233dceed0cf63baa0f5c1eb1dc1241e4838ef491fb23f477a48bd918e0ed43f388bc918b0ed43f388c49183231c1da88c09177231c3f388ba87e30fc4773419b9dbe066c76e419d9dce067476f419f9dce067c76e418b9dc2062c76f418d9dc2063476e48af9dea22bc77348ad9de622b477a406b80d63b8a034c0691dc5019e0338edc80c7018c76e43479dc60d1c77343459dce0d14771433d9dce0cf4772433f9dce0cfc77243439dca0d0c77140b5816a3b721fcc3f91dcd0fbe1f78ee6816702cc76e45a59de6169476f4137826e3b7a406c80d1de5164e77685931de520264048ef29003200477945b788ba1f9c08685b68bdb17b477645eb8bd63bb22d1cedf0b463ba22caceed0b2a3b7a09ac1351dbd16be2dc845d0fce16ba2d9c7e70b7204342d945b1821a16e422e85b08b233ba42c88eec8b6b16e422e810d0fce16d22d0cee90b423bca1fec3fd1dcd215e2dc87b7118e215a427c8c70fce1edc4274855918e1f9c2dc88549207240c77a490f921e3bd248cc9191de920164028ef2900f201c77947ff8ffe3bca426c5b90f6e1f9c463884c8ffb1ff477947fb8ff63bca2f8c5f11dd917be2f78eec8f5b1eb477847af8f5e3bc23ecc7d91de11f563ea8ef090973bd44258eec907f3bb441f8ef2907b3bcc41e8ef485cb0b9477842e39dca0b8c77848459de2211477a48399de620e477848499de2212477642eb85d63bc214ac3b504720a52149c3b5011208e4149479b918e14243cd429b81120ed414d42978472022414b4299876a08e4044829882eb05d4770416d82da3b820b8c1711dc905be772816f1dc10e3e1c78ee482ef3b940bb8ee082f305e477248f991f23bd2489c9131de923ee47d8ef490f73bd443d8eee9133231c3db8351113121fe772887f1de121f6778887d1ddd223e777888f1de11f4e3e98ef087270e4c77248879dca3bd44438ef091273b944498eee874f0e9c77248919dca3bbc4488ef091033b944408eee87230e4477241dd9de23bd477781dd1dd503ee07d8ede81f303e476f40f381e63b7a1d4c3a91dc91f863f08ef0835f06d404483b5035d06a60da810d01120ed40d4428d9dc60a3476e43019dce0c0476f43079de60c1c76f48419dea210477848479dda211c77848359de220d47794035806a3b7a24ecee9093a3baa2a2c5451dd5157e2af8eea894f3bb42538eea89433ba42508eec894b3bb42528eea8abb15747754f0d9dde3bc47978ef28f671ecc77947b18f62) (q (ReplayFast.packedGroup 6 0x856079813c841b137425a85030169079e66a84b50c9a11bc27f80b48383334466d853d0aaa154c66a8af119ba074c0248ef30c76334424d81c1146a281c2da41c1854e258427580d08273291c4e38456826b216c44c409187f2024465a410f8bae335a05bccdb0a32337425f808b03de05a40438949129a295c5238a25138e02dc66886ff0f2e338c66886ff097e336c39c84b319c2115c22a88cd0f8a210c49240b78a32137425f8045114202dc03380c504f2115c34d869d0edd02de0458d8a816b022c66a84b50169029666d808b0a26335425a80a5016b02ac6c540a599b6144c66a84b50a05022e0678af1016e0154668808b19b607042898c5519aa043c055408b819e2bc4052810f011502960678af1016e01546688045016a33542858cd30c5604d44a98cd9014a191434a40a5808a033c57880b700aa334405a8cd50a16334c31580a519ae241c48c891319c6337c670831d0de2216431487bd106229445298a5f09b621da09accd5150613842b18480816b033c57880b5021f033c0738af0816f039c05b8cdb038231540558cd50a323b7c66e40b781ce3b7c04540b58116191c05580ad18aa32d40db8c230c5e1a547358907079a338a045c04519ba022c31580a50b1a334428a8cd50c8e02ac34a8b4e814b051c34880f30c8a192c09e408b99ba334c775850f0a4218b466a8cd10c8e1a442c6404583ce336c04580b519a2013c02281d303822bc462a80e3014901160228f7701163da4270850119a9011605a8cd10116079c66d8045198a046c08a8cd918aa194423b8f5503b62bc428d852719aa334c05b84b509fd011605a8cd1009e022c0f3820d021e31540f9811719b211dc02280a709be3352087c20d016a334404581e719b6043c66a851b15e2076c7aa41338f3a1ce446e8ce0821f013c05b804508e502d604581e719b614b4289852b15e2335466e804d1d6e029a045c139011604cc6628315026a33647c2885103ce336c0a6863912f2270450585b4811704e47c2885103ce336c10a8cd10116036405b80b515e2335465a8049054218ec4b189c1141619a43118cd30ec2154c66e408b9f0a085466884a7093604e4428802b008a08341048cc5196a046c0878f5503b62bc4048808b1de2119a2dbca591262001a10acf8503ce121c2f98f8f042a012c09c8f8510a2079c66d8cd71eaa18840ac81db15e23dbc3348a05140e294c51a897512c20a842db8807198a0c540a945b78ca206cc57885b70c223ecc65a83f31de93ece048850719a90a8605a80d1054232d27b7c6510c7a18ec6718cd5100202dc0d98f6e9f1f121c7c281e70bf53bc67c78006842b079c66d82150c7618e477842159f0a21440f38cdb042a16d6334847b8c42335a10ac04b1f0a21445028a5312ea276c24c821502a504e642881e718aa07cc02680d90272045c08a818519b23314106804508f611dc66a8093196a0fd46718eed0ab61d7466e413983ce21440f980d91f0a3ddc09c85f30a9216d209cc85103ce336c62a863f1f0a04e4662831519ae18843348a0514a625d40a64f8f9e7a24c27c2c1e719b63bce2e88cd690a3079c66d81c118aa21440a385c7026a3362428c1e719b6070462a81d315e2029402688510a86156c66a80e119ba0ab43b08cb490a3079c66d81d315e2214466a85491dd93bae66e8cd319c21c64085485183ce336c0e08c5503a62bc40528eed09d6126a0f3ceeb03ce157c2ac8eec83cf214477580e703cd2146775885119b23da4052811718a93bae0f38af1038e308c0de8c5502b2192c4288cd901923da405b80b50236043466a8cb5198a0fdc3b58ce290a3079c32288510bd63d546688eed1dd63bcc57881bd18aa05640d580b7016a335465a85170aae1d8466e4f6f87ee3bd617b8cc49de701342ac80eb01ce0aec0538cdd0a2a3352775c8510bd63bb40f38f69026a31540de8af101ce1562428c64503ce3bac0a38f69026a31540de81b715e2308c31786910a9a16d62758cd483cf00240f38ef5007a3da47b78cd90c8a3e142d885b510a2335c0ef8ef318a93e167b78cd903ce3bd401e86890bd63dce2448cd09edf079c77a8f69022e31540ef8f5483cf079c7aa4ef595e2032c57886891dea33540478c5503be308c03c8cd30aa2334478dc5d519ad3bd63448eeb0a8a122c6684ef3822a175c662880719bd3bae775803d1eee2e440a38f5503ce077c5788c55022e023c778ccd908f63352775ccdb1dd633642e38b909dd7336c23b8cd11dc7176c5c847ff99ba1acc35488b30ffe1dfc3bd8cdf0e96239c3f3c53f19b51bd665a828305021acc540824d1e9a01ac00d80130ebe1d846718cd50ca60fc41f68507198a11e417b81448b870ab414b86b315021f9c66e85c309d61bac66a86f50a9a337c66d88e71252194c1f7850709763dd22e1c7e719ba1acc3548ee319aa11e4238854d0a8633646688cdb19a61d2c37786390b86188c3bd8ee69dc71acc540875d19c60fe41f783f51eea3314009801b05ee04ea3f3c6f31f461f9c66a85638dd21b9454184dd09ca3bc47718af10ac2158c66d8eeb19c223ec42d88bd1176195c3278c5519b211fc0498f77196a048c1fa8cc49de313943728ce311521dac65a8ef115e2023c62a83f3198a032417b81929de31b9467188a31d72156c777c4cb19a53bb66688cd30896) (ReplayFast.packedGroup 6 0x99c22f846119b2200477188430f422e4429587ef0396292451684a9929e021a133cce119ae079c4808cdd02963354377890319b6189431d808b0b9a3b9a0f3c14b19aa022c67184a919b6079c6688b910bb6170c3ae85fb1dda3374421855b1d7224345788ce103a6099a2daccd10296335454185b48b87338c4518ce30952336c4698cdf03ce33445c885db19ae382c67184a919b6233467088d719ba2e440f38cd10116112c669855b0c621ce4578889f03a6163673981f48ac7412c11f451594ae283435341e78116052c66a8ce30eba33740f38eb90aa63bba0f3c08b02963354671875d19ba1584578876b196a0abc37f84a919b62a0454188cd11a6229c451879519c2337c394873303ce2e440f98045032e13ac2b184850ffa1afa285c1c1172112ae07980248953022c2548cdd0aae1574776449995e2126466944a999c6052c3ae8cd48297022c2548cdd029612ac67188d719b614fc2a28eec895714540a584a919ba194c42d850b0956336c4738cdf1176200a28ac14b095233740458ce11dd623843f3450b8ca6052c42d84ab19b6142c46085150296216c255858d0b863bb431888950e7d170e6118cdb0116170a2c6c5151846052c2548cdd10b612ac66d865301162a04541858d0ef622ec3ff86bf0e5e3bb42e1c54915e207340fa458d90b6194c0a584a919ba239c66f88bb0ff5145642d8cc5029618d42558cdb0a1622641c983a5199e0afc661450b829612a466e88e719be216c3298cd71176200470585bb19b112ae66b808b0a7e1514669844b19a1126603c8c22854f285c353414b9722052c66f849901161a1c2fd808b1722052c66f84990d0e336c2548cdd0dda14f42a48cd315e20a9c0e98515140e28d451984cb0f09126604585dd0bbe336c2a28cd0829712a4045814b0932336c29f890f1dd512667798b9082972e4404586870a0a336c24c8cd10382152424d85ef19a62bc466c862303a6012431c858b0cd6142c0a5449981161a1c66d8b910952337402584ab0a8612d457881d303e6195424c85158cde17f43364499854e1bbc5028a0714a628d44ed89610932141c06844ab99ba1bbc28288430f42022c3438cdb103e334c775862310da23e4671863d0cce281452989db0932112c22686df0f9228dc52b8a0d0ea61a9a0a8ccdb15e2022c5c881d303e60c5466284ab1002336431c81510cd2142e4bc89c1141512ae54088c311760fc40cb83f910ca32d4140824c862b0fdc461880282a3046c18a81508953022c2a385411dd90a862c185f283cf074c5c84133806211b205ac0a701460092052c7af0169028635a8f48811712a40508cdb01160294255408b83ce028466d8b91011612a409984aa83cf131466940a1972216342e18af105422e442c68cd90b8e170c578808b03ce335428a851900aa337437f80a08543334c285851f054233422e1c5270a36334c0f38cd48b1b029466a8b910116143428d8cd302662bc228bc0f3020512ae5c8808b09550d461a889ea8a172e440458cd50a1a336c28884ab15e112a65c884c519a612a40f384b519b618ac26944a9898a334c57880cb0116011466a85170a3a146c6688cdd19b61bfc31584d30c1612dc05f82af09521e6c34544a99e62170a150cb910116029466984a90542337402a84ab0a1514a632985028a172e440458045014a336429481db0a1514a65c8808b03de3adc05544ab9722011466c81e30a150a8666c85250a52336c578858d03c62e4462a8045054112a60528cd91722170466b410f8c9a12d427e40a5814a124c668846f016f12a411a84aa814b029405b810f19b619fc57885eb19a2148c66984b515e217ac668852309a6334a087c0a515e2149c33a40a5814a02de0458b90814b029405b82bb0dea16742cd810f19b6078c3458c5517221e6c08a822304660c3c662410f821e334428f867599a6079c5c840b78dea337433a80b68deb043c6688f1b1721043e23780a5821e336c5c880a519a6147c6688055016e1bfc256410f9ee62e4402a85eb021e12c233ac77f0d15085e0c880bb02a7006c09e40b799b633742928cd30a5e2bc40528b90814312b402284871506028466d862b0bd61a2c33a85f119ae337c05b84850d521ad437288210f321ce47a440b795022a0c25a847109a21cd439c872b19c21afc3de88c90f5a1eac45d8ce2814301145408a830cb2079c66a851b15e20aec09984850d66158c05b8197015202847ab8cb482672e442958515090e335437a8cdb0c76146466e82bb0dfe3bcc2f78cdf19ae0c7409986210cd62814529897514a2054c66e84bf042e20c43de87c119c2115c39c89cb0e4e1f165008a208deb2e44295851500aa17ac259810f8e02043a2e1c919021f043c66f451599aa01145418cd10a2a144c66e8cdb05763dcc24086e30f36246434585df19bd14ae66a8b91008a2a0c2ac8555038214ac2daccd908be11fa295c55919b62e440e085db0ab6337406f80d90aaa33540228a8309d6166c24086e90dea0a6c2e1420d8ef2199c75c8707140a1c845298a1913b6295c24c8a0d0db61a9a0f3c659014a2bc40e981f5096a18cc26940b58f5a1872052c543014a14ac0f340a58a86137432c8cdd041a029405a8cd10a43015475b420d808a193432a850b19b1079e66884dd03ce3364022820d0caa142e62a82a1822e))) (q (ReplayFast.packedGroup 6 0x13cc24d83530a160d540fd86bd03f20a0440e8a85053a22ca1aac49b0a160d542bf8db9093615fc24e849f090e171c2e285570ae20b6c45982830b6a3b0c085826d04de09ac14c82111a2a20f411b45b58b6a206447c8baf0e322ef22dac57f0ff636f22b8c7a30d92126c2bf881d0d6e1ab429087070ae21d647848a15141a280452b89cb146e3bfc38c87c88ae315fc6df45578f461b24295c7cf0a4b28f451689c908b1142e24d849d0a151486364849b0afe1d1c43687c9147a28b44e48efa8a17209c2bf83551b7236f42e388ed10ae0ca45d643558afe36ea1a9c7ab103a206440f883306a6230442d886506aa0e96368874686a720cc40f835306ab1dec81c8f6286a720cc1a98f0d03f62a5c14083a486a720cc40f8e0305020e946898f6307ce0fbc6c88d8711c6373444887d90e620d541a98cc0874b16ec6dd8d0f11da0f9c6c6431588e211bc2228a95074a0c542a2854709ea1274279849b1b82370c47388d70ef623b44708dc51b92363c6e3832910b6215c4608f0d07ce380c1408d10862b0e942378471062a142c32f8dc10c8e1a3c3038db70afe1eac460881c8a17128418a83a508de11c4290850b103217c4292877f1b8514966e086650ca61e6c46082bb056a0ae443381f51992363c6c283551ce5148640b8dc90be220fc6e088d9119a235c6c78dc71b860ae421d8399073e0412285c7b108f7194c46043a588e211bc23d8819102e37143d588b3074a14ac2928dc30ca6142c6c788ff0a4114ae47d85208a4b370447e85219b8e1ef46db43a5874a126a285c5250a5e368459184b50a0602b40558d11078631c223dc833074a141222fc1fd05d90e96237857f1b6d0c5623d846f152a0c541d284a90efe117c6e182bb056a1e641578b231a223004046865518e10e96237847b0a160c5423883a50a56370432e865b0cbe22cc214881d1b1e1ec429085030c1e19547a583ff0aae370c2978b230ab7015415680e48aaf22cc6e4890d055e371c3cb88591156299452e8a5b10f20d341b582451991148625a8da10a4e149459185211b8514ae1d286470a06181425c84b50d1e3684459890f123220746e38dc30d5a1c643a3450b8a1619846e086470d221266302850288f711cc237847b0a1612640d081428a170c54254877f08be370c15c82bb176a363c0e88b2288f711bc18a84f908e211cc23d84a90efe117c6e180d7056a2c8c664807b1b4201dc2698633186112a628288b3102d11ee0cb847b09521f5a23dc19708f6019403180a31646142c459865f0efe117c6e08dc31e660ad46d0807b1991142e40e8f4b080a1ec41a6841c89530e940cb82790512010422f870b116620cc21483ff0f4603bc19682d5133a28b44c8805f048512660a38bb488f7065c05d80d708be22cc230c4291e95117e3bf879b1b850e9640c88171b8a1eac41388b2862b1c0437f88171b861dfc45941c18e1609fc19a82428123161c018846681170c8c380885680971c344604045903e17ea011c1c103ce022c66b804b0046336c022864f0122337c2e788e711ba167c66e8ce11722158442d8af1035a074c7a14091808a008c66d804b19ae17bc2e88b90808b07040f3809119be2e440228314863306440f9431581e604f40a082138cae0c52106c80302a303cc0a0409199ae008c66d8cd90b76207c2fa40238096335c0f3814b19aa022c32485510aba157c7758af110b6008c2f586890be233645c88cdf0c8215c402481bd063a3154048858f13da298c4b8814e812307040f381ad0fd60fdc66240238096022c2a8855d1dd618b42af849915e2079c3248cd70382052c66a869303be2e4462a85d70b82023c66f8cd91cb6200442687d90016008a025cb9119a2335c0e0808b0baa153c0488ce10096337c2fd88db19ba155c776404b99ae18a402285b519a2012c2ea81c103ce022c2f68cdb11c23374776855b02a1024602285b519a2335c2ea859d0b3e1b7c2c1808b0a9e07040f388a1029621b442d81ad0122337c2f68cdb041a1e843f78a49148228b452b894f14ce23c43bc856d0aca031c29584bf0396021a106ccd719a2175402285b50382167c045854f03ce216c0d6809119be17b466d86210296335431d859d0dbe160c02588a10fb23bb466184bf0632053c08289790f4a05a44e087ef141629243348a2d03a612a2048ccd119ae17540f3814b19aa022c40f85fb0d123bb42ac8af1037a315404881a08383079c10688fd11f2336c66f81c10bba2e420e0c1e7041a23e466f88fb19ba1bb447e814b19aa022c5c8831d08be28145298a51106220bc3d081c10aca121c24d86c90dbe17d42c18213006211ac4e88a59141e1d54353421383ce083447c8cdf11f633743768b91063a117c5028a5314a220c466b87c31986022c47e8a07146a28cc4ba8cdb10b605340a781cb0426308c3c28635113a0e920e0c1e7041a23e45c888fd0116070424385fa88bf052c66a81e7041a23f466d863b011611ec33342678d4e3f7c392420d9722022c22f868719b6052c66a863b19c218943338a0514a62944133892b1d72337c18e84610de2012c418882f0f421b14265820c88c3022c0e08eee88bf099c66f808b1722177c2ee8cd119b615442ae8eea84cf079c045890112063bac28581e712023bac25f890319b6207c450814b19aa022c243856d018e) (q (ReplayFast.packedGroup 6 0x38c37682f301de0e84238846f103e1cbc1fd881d07fe1e7c3d5832d05b621c416989a1137628fc2bf87cc87f71cbc380881f0e52038c37682f301de0e842388473088a137424388a10ca622dc3fd87270e66197c3bf83fb0eb20b6c42b87b704561e6c5d5811518d51d663ac873487f71dfc199870b07f623dc477836906d61eec516899d05a61a8c3b68a2f144e280452c89e5131a14e43c2823c8f771c2c51589e313221dcc29c8785848209e414080c700b202ea1fdc70b14ce29b452b8a2d144a278c3b9853904f20a0406383fb017605941a647598ef621cc4778a6d145a278c5f647338a8a15240f9472f8e02207c39480e30dda0bcc1d0847108de111426e840706521c6442b88a10ff60f9c1ef87330a8e13d43ac87350ef61cba3acc333050234640918c568e5f111439783330e6a21cc4788a6b148e271c5d8473583f61b4470186be8e67207c243865f0efe23dc5368a2d13c61cc626285308e5f2f1408a8c7c8e53038c37682f3074211c4237872907d2205c19487188e53195407186ed05e60e8439381970e52151424cc4990d1d1cae24e87a310e2209c42b88190d6e1ab435e85210ef6225c76a47298dda038c17983a10caa1c9c0cb802d02fa03bc238846f0e52197c397872b096601540fa472f8cbe08a411987010dfe20643d5877f05b60bb46bf472b82ea076c06584c512e62d52394c4dd00b6001c498894114b226ec4ab89cd013e0a045d847278cc610440a38bd10d2e151238cc817103a1c0442b87aa8deb219c1a443a181c611bc1d084a905e61ac6079845c874311bc238866f05b61e8c07184dd090e1ac41d0881f0dda03bc17988b30dea1c6439483ff0852051c36487cf146e28e452b8a59132e27d416985e50666048c092872700811ca626e817d017200b4364872784f20b6c3d187cf146e295c4aa805b013d1c6645980ef103e0b6c3d1848707fa10a40a386c90f9e28dc51c8a3d14ae2964516899713ea272416985e9066619845d846f581de207c16d87a3065a0b4c4d089bb147e1b243e746f18ef21dc2377c279065a095411e82448ddb11bc2398150874311bc07184730741058e0b183488d6311bc238831487430e8440b46398d5a20722dfc2db03ee0bb454843a191660d56179815086a705fc5c643158afe19ba0afc647096a18ac7e641358976140c03240e3826a038c2828701103e11bc238866f0c720d541a9831508e61114243857f0966014c02a815f103a1adc356855705b616fc48c890f07421d1c336c62b12e516fe2df891b083e19b41d0888a8b7f1ac42df858d0cc2033459245bf8caa111427c80b1004a3f3407981790cea07d20afc66f0a0a15fc31c88b31206240448283a10cda380c35886b90b7e0a0c783806504d60094793815f06911ae6110822d053602e2358c1f30fae19d633090368cdb0884116827f052a16fe5cc85c71a250e863be8dba81c711bc238813506a60c542df84a301c5072665082d081c7205c45988190d5a1adc33785f50cfa23f448589070d16038c33687c70f7a35845dd8d951ba20724204877d186a0e843a4466d9ba61df44b9874681c72ecc1288d8d03a219b40718b208b7f16fc5dd85c11b7916fe2e585bf176519be3d58833103119b627c84c509a6033c63680ab1639199e39e83b28cbb28b4016865b9272001a31ec503016118e645687b1103916d619683fe874f3b0c3a341b7897613ec031861c826b04d40db835308e611bc31183a7090e16d43d5450b85761e6a1d3c46f08e604d41d384a1036e0d4c28583148c4703b407781408a1719943d5879f0bea207c3fd850b05ae0b6c2e1ce730209142e364850b0b860b444d089bb147e1f2c47288cd11c2365c3128dd48b8703b408881408a172efc46c88d70c7104d61d384a1036e0d4c18a847108e611bc243881d1032207c70585c30cca04d40ba820d0c4618f45de86310a1518f647288e10c732eb45dc862585721e6a311c10505ae1b2408887a305a226744d08a2d1376272451f87cb10da18dc25f8456826b199470586c9098a115c4e18a57132e188c4388973026a36a2311ce0b1ce61e8c08282d705a203bc10645c39c162edc10681110b6b16d426289731b4516d66dc86c90b6a0b5c2e184bf0c6237343dd82d120a6115a2e1c4c51b4516d66dc8d5f020a1f1c31a8dcc884b0cf430e43a786a6197c0db8315176e17046dc41b788e211bc32381b7102e207438085f1084a1eac42b862f0ae106de323835506a616d435b86ad0f621eac3fd85c3094612840db869512e60e9a2feca2d13910e9e2ef8895113217f41d383a3020917f63a588c10f360aec15784c5083a342c6008e73032e07aa2efc5fd0f32177c3a745fd8e8e130c3c1886f1d05177e15a879a836f170c316862b0cfe18bc2ef81b70f7e237c43788710f7a35743a783951b1906de5de8da9186e130c0e381b70e8e1d3c5938c77056a03a405545df898a369a2e1c8270afe36f22dac64706a60c54238846f103217c4798850b0b8213146cf4571864e0412285c4c5175d0d561a9831508e211bc35e881d10320d542858a970be22a4c2e08a788a1707dc00780210cbe1994705883f020e040c1768e7286ab07e435886b903f622cc481890111f209fc54b8a99150a1df429782950e920acc5384353862a11c4239846f088a151429e854709ea) (ReplayFast.packedGroup 6 0x1e8c007830506060bf4077823705aa0b4419682d705b61f0420d8431018e033c2c644318a6a3b943bf877d1d85072e02d892e801f00a4007800b001a10844e38a47129a271452c89df098a0bbc26e87e70006001407782ff060e08dc09e817d07f6064405580cf0a6a14cc040877f039e072c0b58431157d1f9e21089c7148e28744e28a5913be270c52b8997098a0b54168832d065e0b5c31e87070efa3bdc390853510da09540678e73076118f619a8e030c791f0624386590a6604143c9c0cf1ce51c66016818507f51c5e0d0814489530bcc25446ef938226fa333c06104fa090a31ec32d066a0cbc1358f748c47291c4e343a385021dda1aac9bb1461038e433834e80db038c239846f06aa01b21cbc661098a033c78882cb8a6605944e241618caa12ec31e406d82c20b2c238846f00da207440c865311661c041cb84b30e021ffc32f877f045a01543cd810502f239cc34780cf16e90e5e0b0846f08e201b440e88b310320b2c23984870be2382c26e877f0d92188c1d183970715188e73983a38cca0c521a9c16514350c5621084c50dde27120b2ca5913bd01b603688b30ff61eac0b081650afe209c3bf83150dfe3aea18ac57f104e1dfc259822d0f363aea0b2c06d11661fec3d987ab0d5a1adc23784710fce05841658473090e12840b285f50c5618b42ef41658d92194c1cb84f9036e3f341a9406d8f5611bc23887e702c20b2c2398487102e1c0403685050be21b240b28315072e12fc36484dd0efe25cc0bc838b0cca14c44f08a47138e108218ac6c9072e13ec18a43978f82108218ac01b0d7a1adc27c877f1f9a05e431b810511260e8c1c6879309863dd412f8cf082cb1eac36487b30d7a111426e81650016108426289c3138a295c52c892d13be0c5427c84fb0efe14c41a9866502f20e2e20e819703dd0d4e38b861d067a05c40b3431580b6188a0b2c0250206041c25d8179072e05c41c5861d0caa0ffa036c46f102e1c04238816100da1c640afc231096501b60b0846f102e1c0439586bd059611cc222841f02be01b4012415f82ca12d4165841f08de205c380879f08e21f9c0b0848702be0c541ff8f4b065a0d4c333888d09a23b0a333c4bf09ba3f5c3bc82af10621e5c333435381e605e47398fcd0cc2051c1a985b8906303b416b82d302e6266433086ef94b2277c298431588de11c43f3816502be03cc25a82cb083e058440b881f0f56121c32a8fcd0c623f5c3bc83150a06065a18ac4bf09ba19840a3853113c2291c4fb857f0bd10596165841f08de205c0b087010e561ecc3d586bd0d5a1adc23887e708e6111426e8165004a03cc18a817d0dde0ff441884f901561c5c0cb8179111a033c31b89190e8e1df42638b5690630cec016828100c21eec7c1809e8ddf19540be86bd08e6111401280f301ea107c26e80b9005a06ac3778919055e1634417c05501c91bbe13c86ad090e1bbc44586c507f51bbe35686b70e16018404f895714b2263411f825504be1d2a18ac2cb02c211bc23887e70f56205c0b284730e021cac20f86ad0d6e038c24383ff1e960cec37783148e67191c34846ef883e0ffc19d870b1e961c04243890d055e1e5c3a786ef131e291c4e38f10862b0cb418a8ec307221df412f84c719e10c5613c86bd088a00940798817103e1ab435b8fd70e8e191c3be831509f202b47e68685098e033c5ab43158cb21c2c26e802d00c2090c18a898d14b2255c4fa809f02461782395c053096514860bc863682cb0b2c20f816100db059425d85030c1e19541ff806d0675059605880b31e95058616580e308e211cc23785450a7a151c24e84f309de126c1aa87e70e56006c005801d0e661ecc290882f083e3f5c446861d02c205941ff482f902e1ffc083452189361eac2bf879f0d5a1adc3fd88b3104e14843bd8eba8e6711bc238847301c60b2c24d8355093a207440c88b30ffe1cca3f3c7b1116e2072395c46f08e611c407182cb09ea126c1aa849d0e56207440c88b30fce1ffe17482e110ad1f9e237847308e2038c16584f506aa1cac40e88b30e67126c27a85490a8a1ccc3f38e73083a07d23f3c0c90cc62cbc15f8b168e67126c27a85490a8a0cec1ef83f107de0a0439980c90cc62c223c2c8910fc51cae3d586c90e561e123e0c05b1386295c49686228f770cb419d87b78e160a04121462382a2188c49747858d7a1adc222802501da03cc0168efb00b6001c3accbd713851cae780805b1386295c496872b01de24ba395c00d02810fee210805b019627147c0809687433e544e142cb81c611c42378445090e0e8437680ef05e60fec24d84a10e560b2c39488190f3e1eac16d82d30d921cbe393899c8e53207c70587a305b621c4364902305a50b2e19682bf05960ccc39788191e0a207c70588710e511cbe45b86530d6e1ab43d581350082140c30284b51132177a395c817103a207c705879f05b621c436487298f9628f4393ca2d139210862628456826b1af435b81351e4d0fee07186ed05e60e84238846f09ba0fec40c88170d6e1ab435e879f0f621eac16d8871104e1cbc29e85470e56148439384210ef6051c60a472788de11c41d084dd01c61bb417983fb102e20643cf87ab05b621c439785490a8a194c394872703e51cbe41388a10cbe1dfc4778a6714d6295c5238a2514763c5c3e543fb8e52))))) (q (q (q (ReplayFast.packedGroup 6 0x28b44ef894d147a14cc04080830f9e1f2432f866102d2095416b837310da10cc1d949558e020c8c429475981e604021fbc70102be214a17ec27904aa09360fd824c80db081c149822b0615003e238846f088a1374036800f07ee151429e85490a8e13d424f849d05fa1b1c38382ef090e1d644198a070506276c2658f151386271c52b8a47144a265c4aa89b1143a1ddc4ba86a314e20cbc13083d1059e0da43924a71910e10cc4954a5b82ba0d223acc2fd090e296c1828f150eb2072a52dc77b0506276c52d4303948e271c78a42fd8f561cd4140806105de0bf44ed8335038229c44c688331106296449589b316d50bf6030870b060a0c0c17e80ef005a001c49a8a47131e23ec418808a94e3276c19a81c1131a29644d983d107b2101c205840f02fa266e73981f087ef266c2378471001e29c4503877f09f2137424384c507ee3c5426a86c70f32271c18a8a470cbe28747058ef711ba3a021fbc4c508de11c40078a71140e1dfc036830501de1eac177844509ba121c36887350e160fdc32f8531062a277434f8a571316265c47d82d111220b5c3f143f7898a266c2378471001e29c4503877f0f5601b423984dd090e382c40983f707ea0f8c53c86590cca2a0405d80c70a6a27744f08a57148e28944e38a839e2e1082540c0a303e529e62628531062a27745298f1694e3266c00787ab00da0bbc238847308de111426e848713b6298a532c05f04fe0704820802094c7131452f81fb1e0a1cd403284210e0e1df44e189c5138e295c52c8a47144a265c4ef8a1d00423fa429a872104f21a8c06380cf04aa092c05d832d032203bc16a4a5f80be07044c6898f14b2291c51389c71e161a6c21049db8f56228445389da9337003c036847108de1374243899b060a281c3bf80cb098a14d47b081ca9337032c00787ab00da0bbc238846f088a137424382831336131c3be853513ba295c5128719004220cc450881294b73c5401089c314a7295c5124a518dfe1e5c51dc22d096528ce4198a1791063d22506c2af0f35281e3d588331166204a502c6471e6127b603083350f6d27ae51789e5940227924cdc7ab0da21cd40308335038226344c78a59148e289c4cd87191066220c40987dd11420b5c78586a3059d199e19a866693b720cc409408b9122042a007c06d09ba003c04585450a7a15242a389db09e9278e154829a93b715fc36482ef090e276c22c89c314ae24b44cb895503960c1414189bf12ea39ca4edc7a30afe1b24177848700b611644e189c71392295c5238a2d125a262c4cb8955143a28f40e58305050607044df8975132207d4265872f0865072e07781ca937f1e8c16d8f8a932309ac085897990da3b0c41387c892eb060c064809a824f00b40c2812692e31c2c47d49618f460b4416a82d705b60cb420e83ac92830cb419d82d50e12404a497c41d1ce607aa47dc05f1eb123e652c88d992ae026246bc98f119b407c16a48ab843a08ac184489f916e3ce244ec02d00b63ebc061489783220852418c26d04de08da405c28301351f0673981008ccf1c2433345578c561a420e4c05f0381062e76189228117121c237847308e201b4007808b106208bc111822904661c0437f86fb039211140c58309116624a420f842905b60bb433081471751062e2bf80f3060a04f43e0881312521ec4405818b08660b6c19782ed0692155c6b285c51acd202e26e83968f83195418284dd10161f041cb81908f8315fc44b41c989ba0e5c34281c90f81225e2818283053612e454586be8f8303cc09e81e3032215fc4b984c501962d420e4c7a30afe1b2417780ef061222cc214892310da1f0416b81c89063022c007806d08e211cc2378445090e12cc790805300aa20c2446c4330b1920c617786c90d720c1407788310f8222343308147019e2b22446c42903e61ffc0cb487983e619840a38b8d17a2070c56448318f460b5c168899d145a272478847c18c8e15fc082862f0d2239cc262897305b635ca35cc2310afe0c24079813d0d72058401281fb04fe2a2a3bac8651181022e243806d001e209c2bf855705b60b5c045865f020a3ad473986470d2d085e16b8104801f121c24d800f0a0a1b2426e877f042e13142108165819627140b28534842f126c007850508e601b4191846f09ba1dfc36482ef090e13142108315138627144e3866514ae29645238a2513be287429a872f018e085c01088a708620c1210bc4870d9210844e18a57132e1e8c1778279042e03bc21882d5061209fc19681f900ca380c79347739c063c1a397c86f17c51c66141877f114e00863b986a10ee9003e00786c9093601b4177847108e611bc22284dd090e1e8c3e08719106203bc397801b00421f9a397c72f10a307ec03280248e5f03bc19a872f05a920c6079813d033602c405c802503f61af419a827f1026038e0718a868e331e8c17786c909ba1314210805b01961c644e189c701e6295c523813d132e25340be808107f605a400190308fff10843ac81ca8f8301b418282ef09361374218c0ef0f46121c36484c50842270c4e289c714ae2964523892d132e277c4a681cb05aa0b4419682d705b61f043ff853508621dfc20f47ff818e033c20e87fb832e07ca007c6c90942128c24d806d05de11cc23784dd090e00a42628421138627144e38a5714b2291c4cb89df129a) (ReplayFast.packedGroup 6 0x308e27e861711811cc63bf8355001e1b6c26e8487006211a44e78a5713ba308c32c87309847382c2fa4bd785de1fd25e4c4b509fa191c2fa4b91896a13f430084d086ab0d5424387e8939327ac5f74355801e02dc1aa478b834204ea376cf6903422e42239c883108624821aac3551ed2003c23984b509fa193432a82148957220c490447386aa3da4368800f08e607ec0328a4109561bfc3cd84ad1106210c02980f3004a1aec7a444ab9c060e9443e88830efe228c2628e850ca622ea239c3551ed21b4400784730dfe12b411680530f36220c42186ed0c8e13f47a4844709761af425546ed90863da407985f51e92193435d86bd09fa12ec012447386aa1374243800f0e163da436886db01e6325c5d78a29148e274c23484650006160c46686ec86ab1b443d2800f0db613742c580ef05ee04cc4e889d514b228b44cc8a4905a21fd43fc82d7103e228c036c8830fc9003e007806d0a7a151c1aa86c90db2121c237870718463c22237c6c9093615fc41187a1090e11bc2388a3d145a272478044718f9e0b6c4c8446f8d921e843c58bc886ab01b4007849b09e613d42a385490a7a1514238847308de111426e848717ae1b641aa87070d8e2f0c611ca151402272c78a4355984622a41aa8e030e6a0e943d688830fa623144128ed31d8216ec76643558db201841aa81c0984703cc51280c91846380c39a83a50f5a220c3e98825114622ec5c24c2380b61e9436c870b050229bc4c68a59144e255c3bb809901362284451800302fa220c0a28fd7083e0bbc46b4a6f8e1608fc4b88a6e982b08fc1998a6e97af01b424d84f50a92151400786d917722f1652c893103952ef638386c717852ee617b80ef0f4a16240168967148604b409887f5028e05f441281f3030a10a20b2c4c302ca3c525dbc8a90db22f244ae8f0a95e3291c52287f094830194701828704ca3d324c5ca57148123e680d8a2a80db003c24387e900d908f6518904b047901b6007806d09ba08ec4c5489d82fe051c44e423b80b6032c01680ef098a08ec0038e0312620a0447c4a8b80ca18f2542c661028e179a531c33d0759297e3d28f490fc6207c16b87f5132f4054168498b801e01b417b847108de13144c58589151636844b9862b1b6e2bc46e0498b89f613e4007806d08e211bc22284dd0862262c17b80ef0f4a170c46b81fb0e6a01944cb863d0f5a22a418688c5177e37246c48117176d170e17485c2932f07ec701873500ca01047938345014a19fc0ba8a850be9235e4b8833311ad10c617b80ef0f4a121c3648431119a07ec03287e69317128425184fb001e01b42388473088a137406784c505ee03bc3d28487132e297c4c588a9061a23340c08a6303f6380c03287ad1eea23145dbc16318f1262e4c58bb294bf1b4444882e90fca1f8c42185f10f5a22ec52f498b84b6262a5d9c1fb0082380c0328f4c932f033c26282f701de1e9412a899702d6262c04388a903021024197894907a626c652b89b0932f1b44067889105d209b43f280eb108617c43bf86650f362dd24c5c16b1316021c03289491f2a25c24c5c16b010e252452b898b132e25c416a81fb0082380c41d4baf8db21dfc5d5c8a30ed92ea643388c49733006c05d45638ac628c24cac41f1fad06de38681b686ab26541aa8dea919b1e9436c82f51bd60cd44668a2897232f940a24b8d850208fa5b5c2b301d51fa636c870709861b1c3f48bc2969f03e430e4b2f885224a2593c42903e529ce3e985f494bf1dfc33288a31da2142c5bd495d94520c4e5238a1081c7038c0fd4135a03e26d2036c47308de03cc03681350dda11bc2398a2501e60c4c09e46b991060e92189c0cd0cc219542818605096a1a4426280e716a904d6036800f08e211cc237815114e20c4a036c0f30d72003c238847308de121c2518151027a19540b0806d144a0fac0d083f3019a140c25c84b5098a039c5398b0305023c9a036c0f3027a05840be815105de13744548135050601b47c68a2f01960e26500895d013504d60b08655088a137427c80b90336298c52f86b70d7a1eb409a80a51e9a0d240bc8389020929e632a85030c3206ba512c0f314f1271e15682968d73003c3d2847308de137424380f3144a208c35c89c70ddb068409e46b9944a1bb4007847108e611bc2228a710e5612cc79086b8944b121c37680f30d92003c3d286d908e611bc26e84a3027a05f432a8161144a0fac0d0819307e6140c06684b9164b2a3c590c1fb1e4d2a3e1408f1d01363e045074a2582c205f417786c90db21374454806d0172297c21081fb1386295c51289971fd226fc701826b1e99038e13f833501c62a3a036c2ef0f4a137403683fb00061f9a58ec9df129729644a54af18b7617445da4abf85ae0ba419982ce9533064c3eb4a9785d2221c7948a958d5a1f9204ec0cd01392a4e0bf809694e3088c119830a94df0954045431389663c84118830a80db032c0fd81f904fa01b41858a7114dd0c36186821f06252a4605286be927322443a4423b80b61e94077802d05ee072c498892d1272296452b8a2d12ae25244ce809901060b5413c825504760cb41264a8b950e12cc7908231061d2a1e1118233061d2a163ea810495030b5c1d44a79832604f2538c22b01c9281e214868b1255271e2bf86c9098a032c02d8421138a271c4e48a59148e)) (q (ReplayFast.packedGroup 6 0x88411184ac972721f4447861c9523066c7b486df128604ec2c182ef1ea61192507c70900be0cd480b82d493a708bc256401d803a007c0318a90939f26744a7ca2d129d266628b87a50dbe03bc17b803108d2274452c89992001263606780869263167c40b482b8e0e1dec5d547f782fe04aa36ac82511461fda0e5c8b310550046008800f090e2f044ae89cf0daa1eac243800f00222f044e88a59131a24c428085470a7a072c07989d30c9a141c22384b909760e94448897103f630d45e449d3801e0044280853d0a8e121c5e089d114b224c44c681cb01e6016c4e786d50f56274c52389b512b200bc26e8a0f050627b404f8e0302fa0e943eb8891155a220a507c00f09ba0c144a28b93028a1c045074b93801e13741828945103205143708a0f809e12ba4e7c6d5090e003c00885010a8a273a4eac77b0ed9273e7058bc113a2296449885f50396167a36ac487001e00445e089d114b2283c4c685010a8e14f42a286db09ba2ef44e7897711060e9408587051c06095402d90050da9273e00786db090e00445e089d114b2283c5de86d10f4a27545168a4913a6291c4ac8931139e295c4d285010a8e14f42a2802f09ba0d545c988a30b0619342f787ef0ff2141c5838617097221b444888bb0e96095402d800705820b241bb88e90d852e4e01786db06aa228c4e587a50bea207c3f882ef05ea286e4a287d693971e942c582f70ff11ae635c86a68f0b1b443c249959ece001a41dca5914351f66514831386261a9a36ac6db0f4a16145e1846513aa28b452486d5103e1fbc45088a913291b56490892b1142107c17a8f88808f3cf44cc40119076004402384f109ee151c29e800f090e1f6438386d510da221c3e2c6c71e2a132c13089cb0f8a1c9236ac83b090e137400786db0022011c29e854709ee13c43ec87070d8e2f0c41987ab169e3d2479486d50996098413b8b9319e6175c6764bc38b0a2f0c7ea84648fb3220c36887470d6e1f647a4483b8022011c2a3853d0a8a003c26e848712ee1eac41d87070ef631c20c6c18d03e131c6007848718e221b463bc6c71e2a132c4e587c50e3931c6638887305d21f8c37d84af00a6041c2e180f30cc64092638c4cb1d0531b60c88441034131ae1188233095d31563d5813d0276203c408830505fe08e439a88a7081610ec54f4bc9895e013c0298024969f08b411784ae9077121c26e800f002225dc3d5804709e213dc2a3853d10761f6638084af045a089c0298b4f10fa223c3ec8fcd020d2d3e368874702161f8c701827105d120ee02385470a7a1b44583888f112221f4436848709ba003c00889770f561f8427884f70a921b6c7e6883b1ed215e42d285830c3a1194031819b13a602ec5238279136a04ec556c2ef060a229c205832f07a115e67e6844912861872224c4490af120ee16b80ef006202444e789d114ae29644d289c3126226344cc8a55155625c422b800703f6380c032807300ea20ec1be4aab8d3e3db4539c2d303f6380c032883b808220ea4bbc6db0f4a209445185850fde3d4423240118022011c29e854706aa210c00786db12ed295619782f305992846450877692ef151400784dd090e25da4d0c5830be90d563688c968023011c27884f70a8e152429e8545001e1b6c26e848706aa17bc70588a30e22268443e888f14e61f6445d8fcd002204142bc861d128605640b6858b194e302c0de8b7293431b443d286db0e8e042c35b87051c0609543f182e9066600e43538a0f1422296452389d1131e11a4000824086ab011c2a2800f0db61374243835512ef17d42c1846512bb273c52b89c31e2920ae182881686ab20ac3d58047094e129427884f70a8e14f400786db09ba121c36883550b06167c2c98465160e1f840778031139e274452b8a59134a270c498898d111e21f430e806305ae224443686d105ca0bac01c895d12e2380a4aec74b04aa25c4003845703f62904039823706fa0a3441d49439ed2066c07c813c91a726844a184689057011c27884f70a8e14f400786db09ba121c3d288a30e221b441aa858308ca2c1c4ea887d111e28b452487f905de0bdc17a8f690b2a06845a7813a8e23228c38386c70ef62f0c35cc95d0ed90d5602385450be90c767688ed711ba3b62023c00f0d72011c37f87110f2d011e00780b7008d053e32384fd0c0a1a3a023c6b906aa003c36d84dd090e382c02385830c9a17ac23284fd139e274c25a8a57148e28645148fe91142234c490886d1ded011e1aa8e0b001e2f241aa86b918aa003c7058c310efa1eac24384c315562ab47408c35095a011c5f5831d1056295450489770bea1b6c26e86591eca00c40a74c5586aa382c35c800f09ba121c469c77d0db6130c7408bed11ba234c77b8fe914a628625f6c6c709862fb461bc13913c130d637d86e10d7d1ae600780b706aa382c35c87ab0dfe1b440078c350f36285a61ac6ff0e2308b425646b9801e02dc36883550f56003c36d84dd090e382c35c85830c9a17ac2cf846509fa1f847a480ef0062273c4e884b9096a0b5c43688831122295c52c874b0efe26944ee893104aa131438885351e460dfa398c9dd0a711ae61aa8e0b001e2f2400783551c1630c439886b8986312e440d865309f91cc61aa8e0b0f56003c3988f6918621acc1d285f5111e191c34a88969863204c40c8653060a) (q (ReplayFast.packedGroup 6 0x29245218a4d1e9e253c4e289b91e06095477180c7017e02f413c817d07ad3b8e36487a10dbe01fc0438001097e11ac6e2844b1dc53c0e676803f065a0f4277fc70b1e1e3bee82582a69df30304063807e9deb290c3f74ee789963b9a779c46d1f7a025a3fbc1470fed1ee63dc8a209ddf16146d44eed818e0262536c9fb14d9159e2cf81ca83631a242b341a98362183c0d44eeb8e121452773c7091dce0c4c50e4ee78e123fd23a1c73d0e861c0a772ca1d0e413b8e41088710f91393627284931c993b363728ecc9dbb3ef45e04ecd8b3611f275dc98f047d3ad67bb859d04a539de5158a429cd7130c2498ff09bd727c44da4ddb84f205f40604dc99ea211aa6e2ceb90d0e15926e0c6870bf536e6343856c9b53160c2c48f7704a5369e30686130b61368e701803e9b3f1b7c2324a9383221f5a51ac05b019228d22a3c05b01922a4a10bc169042d003600886c9001e121c3d1800d0afe35fc2a34d8d819206bc0c18ae88a8f121c00886c9001a15fc22c85fd147a270c8138fd3001e02dc62685870b061ee46ed85470a7a13743d186db08d22624001870b132211c416d881f104e0b4c19781ca959b004c5904a599e8e0842509c05b0132027c064817d1ce607b24ffcfcd089218724ccc07b047d15e65f2813a80e73f4c232400d80221e8c364800f090e137436d8201001a01cc0178bc10a02016c52b89d10a7a151c2a28e03138a16dc07680ef198a207c282854904d6042c43687cb05ae041c082800b1b1915263d182db14b101ce243800f00221b243d186db0402003426e84310a9214f42a384a7094a13dc278899900e63da42cf894302a20c1c17f883102162204449861d0f6615e2039c6db040200c4077846914ae2744701806504d627042db810b007e115c038807500e60e4c5664999890e003c00886c90f461b6c100800d09ba0b6c4cc8f690b3e08540a881a10172064405882ef065e10240b589bf133a409c80886a7134a25c4382837513fb095412749998db600c44698a57065a0cbc3f3ce0300ca362a218c6db0842270c7e9851508ca11a438585830056000c01881fb00ca08540a881a105de1f9a100cf150e0e02263dc8988801b10c425284a70a8a151c29e8549001e1b6c00887a30d92121c26e89fd13a227647a78f99134e27044e28f9f1456257c5248705001a00bc02d899501da03bc0448e77021621b4761882111461f2c16087f08113003c01781fb00221e8c26e82db140225140448009001600a409d8be505de09940d282ce81130044007848709ba2664083808905f6117c17682010e9502260078089002204ec3eb80191e8e19342ca86eb0a0e185c30c87b502f61afc0f986d3064a0bb2006c6db0f4629045098009001a00a44ff8e7702162ecc76182f51b2b22a441087f093ff1e8c16d8ca1140227fa509c065133205a45098e77021636361c9803e942701940fd87a305b632840798f69004a1abc509832d065e362e0208b20994303bc65049fd801e1b6c00887a30d92121c26e8933178211a42c1858b1ed2000c10a8151034202e40c8819b01620bbc4548bb701c6380c127863d04aa09ac16a82db081205ac81389a506e910c600786db00221b2424384dd177a31c42108501138610c44fe8fd31b0f160c2324bf1828e2fc26c2c7a305b621d43e84d7f8db61c1c50a4d7390da3f5a52ec7070eed296643887ca94af1b6c3858a44948f1b6c3838a459f8a11a251cc6a71339234e077803111a60b4a516c8a9145928d60c18096945b0be43fc4a2b8e163e7a50ac9890f721162509c74b0e8e0954436837c94133e64500c2f5137d27fe5f2878a93fb3da4079821502820c2c0d049bb80fe020412a84bf0e9526e64dd89b8935f26ec4d749839376260a003ca01000d2606500898093af28044eb46a7945a1a9a32dca2d0cb527ee5168a2a926b291c49a49f7948e27da4f8ca471489271652c8a38938329644e249a794b2269a496ca571259268e4e089a292c727044b149e9941227c249eca351279261652e89848d4f284c3534989942a1a9a2ffc9ff0bfd261e4fe85fe930b27ec2ff457393d215ca10cc989043124f64c38218840b26141024007927a001a49ac935000d24b649680069acf0954135805f0d3a08fa6b2cf771abd35863728d5f8906003c24244718f4611c2106c8010419283e12f8a0e803b019c00e4bc38dbe2f0a44ec0c911391ca639485048dab1b6436a44a985de12a2583c6d1160d2ad62728ab490571b6441549cb8dbe272a52ac0ef14a91c6627287188e5f1b1439749db9152276a6aec70b1df1346679b826a9a2b162c7814bd58db237aa49dc7091275114647484508a27144c5ea4d1189263c42679c02f1ef51ede03087b699db09fc783424b83f6092a241c44509051216222848488ff111476e4253888a11fa101c1fb04a504fe016813e83ef07dc101421183f2084225ec44709791206222848088fb111423e4a4183f62902671c9d912de04c2670c2ef07a1337e20881d899b7013c09e4cd98f4a3f5c490841f103e0bd43fa4cd78ef2248266ac2ef0fad334e0fd80691e4d334620583d0998b167c2fa4cc38c9a194c4094cc18e022152653c0c900fd2f162348bc513a1328617b82d093a708b44e94c9790c2226a63ec17d042931e670587ab1e4931c6118823309592f2618f8308977b) (ReplayFast.packedGroup 6 0x380c3d1857309921b9423e84810b0616b4009802b01de00fc196833b030a0bcc276cf9d026113262b9818b04d6380c3d186d909921b242768f771d6a12046d488230afe1aa47d988a31fde292452185fd138a116c3e484bf10da1d3a276c6d91052016c077802d05ee24d432d8959133a29247e582d51ce60cb4276803f083a004c68a8a2c899315cc2648eb50afe3932414c27905061b7619d824c8ae711140c5826b1c0607ec3d1803d00ca2ecc24082530c7a33b435486d70dca160c17a88a90ff229245218a4d0bfa3e644dc82d507b203b4077817d004a3ad405e8d1101b240947d944ed85aa0b441968a80892f209c2a4418b80be062c24b825f098e1c24362818b1b721e8c3be872114323e5411f8281007a120436b8514892f062c6dc849709da3b34372847d0b5a03bc1fe44ed8316139414080cb1b7213247bb8eb50902208c37486e309da214c1158231052e039458244ed850235044e38b648993139411d44978e16062c6dc87a3007a120436b84971d6a1b240448d10892f36e401e82530b06120437286d703160bdc38587a30d92131451586a70a2a290c4ce89c30fea32843e1845a831f063c0b343fd8d92124c3ff4257a01e0b4a0c5c18b0e12095c7f5825703161e8c1fe86d90d8a132c2bf8eeb1386116a24ac6a714910ff612b818b04be1c2402f8db90f461b9423e84810b0616b400480150056010c01e80ef050208fc4c789931f2a407c7c88a191ffa3f14459841f092a0bbc7e58e730f220a5c1fe832d20a5125620f825f00be1c24140823f131e25a44a087f702621e440be829708010afe0a3812884af36e47668eb505ee03bc0c586d904be1c2436287a309963bac35389c31432267422d87250f8e0b420c5c05f1b721e8c3648257057e3ad40c582d981de0bdc46b42bf8d921e8c6d488230afe1c2c36c8a2b0d4e14541538a43147a270c8258f7f1fde1f243e7845b114621b415f84bf1d72042c12a824083171e8c75a80ef05ee096438586d9145626245218007005634543fa87f9103e20844508eb9083e062a12ccffd133a40440e042578d92017c6dc87a31d9a1b942bf847d0902160c2d6802b007a03bc2db892d126a196c0038957138628dc4c7899d0ae6116c22c8ffd0992130424a84970e1625c414087b70f76262411f8339066e1b7412a825904ae01ec04c809509da05fc4c38e73083a24f41d782d9105221b43e65009883e4022831c59f02fa1f5a804c505124936e680487090d8a1e8c6dc90619f82270c82fc6db0a2936e680487a30db636e282ec13120b7160c2fb50539f620b4a824c05f2005411607981a11ed204ea81bc0c70181402680487a30d9240da821c6c9104614ae2bf848b0a5540fe041807f097e05ac3448564a073160c3eb50378db61c2c81ac2a7209625c2819c183012940c6808897091b300bc515828109d62362816c99d1e9e11aa809c5930891402680986df0f461b24804857f091640ae22c89c320371c2c28a5009a0121b2480986df2002017c3d1870b145614545138a4312ae270c793901b005e13ac140877101321de47ba501b81e61e8c7b481a1042a04ec2c182ef0fea1fe441088a11d72406a5ebc58317ad40a60b881790c393dd606380c91ee93ebe41088a50fea29344dc8faf07a140960058009104222942078f3d0fea05f452680c5137209e41e8502385ea1e8c41088a50fe2290c5268f9913720b3c1e882d7081e1f0280dcec30d0e336279ec821114a103c79e87f0a02f27644af8098a02740043d186c920121b6c3858a2b0a2a255c4e1900b201b15fc2458458a0170c142cf81510fae00ac7b484eb12894026364900780be40163d190038db61c2c77d81c0a00300c4077805f0f463ffe36480070db61c2c4c44ffd81de0bcc19a82d49ff70a1c0624ff7818e1de4346856c9feb111401e88508f23037c34687910ad93fae13088750d8a132c2bf87250f731ee422d4fe58b4616a430e4fdf8da2223c3f14fdb81063e5c11f4fd59f922522791c6d90f42208443888a30f963c8c3f743fb89ca0fea7e7c255047d3f2e0bf80c901293f1e45487f29f8b1b14437877b0e3d3f062458f149f7f3bbc7bf4fbda0421fc26dcc6c51dd625244e18a1904be1c2402f86c509963c9c49d80830e4a1de4063886f1b71015e01380d50066015a7dbc8a71f1a0f441ec8e730d12101c0be81ee9f673ae44454faf87b2101c207817d1ce61a240f74f8f8302103c1eb4f8d8302103c1e94e779cee28b27c5c48b0062131432f8fea9f131a6c1ab8f3f08d53e1670587e09f071b6c2c185ab0b4a30a426f8f6f1d72187434084cf0ac93e062828f7b8d0e17e27bac6890ad93dce282868b0bf53dbe701806b1ecf133425e4f638c3622627b0c4bf01093d66282868b0bf13d5e06380949eab1a240cb80d903d93d36306860f06953d0e02f8709010a3e5c1204f3d949a26e41e94f3985de3cde0c8813a86e7091c4e643718d92116c4e685fd048e28f43e787c906e20dcc04240739ed20644032813d1cb6160c2448f271386137c0394c1d805e13842448c1d1e4f12242104f23938a290a790c6c908b640b43e84f1d9ea211b278dcf6910a13c461bd895113593c260b580cf098a122421089c3139a3f4c123808100023c1e26f84689dff1a1c75c856c9dc71b7c3d086c91dfe380c03288a90ff2)))) (q (q (ReplayFast.packedGroup 6 0x61c02f82f71dde1e9444886d105d200f412c8fdd04a61ad437486e31e5e16cc79281a70c9e207c3fa8a490d4e1fb41968fef061e215477f4fef88320c8c1ff4fdd807a12027e2c8911f7f1b447d7c2e90fc53eb617f8307046d3e760be81729f37212c11b4f8180b603248194f7b81e61f027bac02f09221384233448d94aa3e6c206c0ef0819062e2c1846c830f34540c386c50e0e1e8c36d85151432270c2658fc11e4e1cbc343818b0a0a17ea0c5c1870996345438386c50f461b6c28a89c31f8228643978f270d0e3e7c4e886a71492062c24685fb0be6207c2c187f505ea3b8c1fe4f558b0617e27a0c7070efa27e439089fd84f227f2246c7070f461b1436d8f9f13a21a9c5248515143212342c582f7139604cc3fa875d0f7e1c7278cc33b1dff107c1ff4ee3805e13ac2364d15830e1c1c362818b0f46132c6e289c31432116c2bf8eb51d9a0bdc36c83130d4e25644ce8a4919420b6c3e187c70fea1fc477b871d1a2a1d743af812f0056284a6e2c5150dae1b6423e84810b5a00ac01e80ef00b624b2668c05b0e0e032c3be84c713d31c8451089510105261e192843a92a7122478c42dd81de0b72276c18509d9250610c804714a910360c28fdc840b03b47a080f2830f062c701818705b6081436d86c9081a25044a9805b005e13ac4f48871130e167c6688283065e102c4538d4302fa1f5c1778aad026a26fa6a1c09f19ab40741ea4cd18b3e016c182900b02a22a644ab801302d60324208894b134e01fc1bc82550349261e43882db0f4620844c387cb1f5a28024f4c2050d921b6c4a98c1d09d600bc2068941030e062c7018eb91b8a1a1c25f89e917f70a8423649e99eea016c4e889d91296257c81f8081013209540b48bfb0a2d261e43888a31e4620842c187cb146e262c7e487f1128a33524a9c40d12821b2410286db030e0b6c0c587a3127a3da403983fd02d6102419789530b3e08547c0815102fa21c445382ef07a60de44d389b292a71b6c50082f51f323b8c52185831ef5250620686c9040a1b6c0c382db0f4603bc018848d1282016c2758c1d125a26542db8a3713b2255c23685470b061a242fc8f81103e15224a0c7a3030e0b6c10286c9091a00c4077840d0db6062c701893d0aca0bcc1978a55133a409c7cc8f4f0d4e26944d9894119da1d9c12a846d1e56160c7c049418f023bfc06c818108120f3a3c0c8a719a1159603282db1c061e8c5d9804104aa2c8419682d30e52409c4d284c906fa0dd44368871080e1a1c4598924899305a40b58f54891f164c2cb861c891b1b6c2c58ca1133a3e647a786a7148604cc3b189ca881b1b2410286db030e0b6c0c58e030f46122c2bf90431502270c4e685fd1fa6409c4d78a3d17821f3c3e8881f104e21b410c894100e63ae40b583fd137e0cbc20482ef05a60dd4001825508d61d242c186a90d5a20621fecf6900ca01040d080c4843300c42c3846a840b061c16d818b1c061e8c102805b04323ad4766836181de00b416ecca1000e267a10cc6c900b60b6c3d1857f04323ddc24082530d521b5c372858310463c8c1b887cf097e131451b8eb9131614542b287471fde1d4c48787631d4508662bf86c900b60b6c3d180ef005a0ff449a865b132a25344ce8a3d139a0b4c3e787d108b6209c1b18361097e3ae403f80c70ad108160c382db03161e8c01e848104a61b5c37285830d9208140798eb50afe208c3e78a371316409c7df8a0105de1e2a102c6c90f4604bc65082f7098a26747cc85fd0d4e290c22d8a2d0fea1fe43de8bb300821d8c3b28d430e8a34ca0c3c18b1c0609ac26486db12a6016c017882909d6261c3648c1d18da284c4ac895b1f223eec4f8901f20a224d44db8a2f178211b4246848f0b063e0c7bd8f81114e00843bc8f75030e0bbc16481510fae3d1c747817d05360f54156840f11da1a245b041878f02229c2c180f10f4608140c38013042a05f41ec83d7058a238c47487ca830f229c70181fb0f4618f478182cf07b2103416e8187043227a42c74f7b8f460bd445487f1103e20847bd4f838676093401f801307e5284e02d8099018e03243448a1287e705441f9821498db1b24245857f183d261e275802f00b61b6c07786c9126a3074496895913863f2c04c8a810d12031c509495389921b6c0c5826b1c0629040328bb3007e0d0c4c38f9d1ed21b2403989411f06167c0a882151f020bfc63681a3114e103c4608e2d1bfe254c70d4f838d9203cc0c58e0304d600fc1a18ced03f618f436d8e070f46122c2bf8a811386409c4d885151f5e0bbc7e28f8302a13f16453840f1f6f0f540be813a9f5f380c67681fb0c7a1b6c16a8003183e1d8c3aa8f0307b2103c0df8eb917bd01ce07980729f3b261c0c5826b1c060194127828d176633b40fd863d148213243d180ef05e60b544ce8f990bfa26cc3648f2715023edc75c8fb31d863bfc28286870d9a1b4c06a892b085a08da540c6c92019261e0c5826b1c060194127828d176633b40fd863d1482132436d87a305ea1f6c7b489411cb6261c5408027005236a475c8fb31d861a1c3668db9846e212c216892a9b533ebc79e858318f92a06079806503f609ac5d9863d1e36408c3578fb2930f1b242458fbf0afe408422c49418d921e8c49ec4df091210c23edc2f50db603bc2c585738fb628b2264c18b04d6) (q (ReplayFast.packedGroup 6 0x3f7435486b50fc61f8443683910d8e3b9c2ff4391807a094c7ee86e30db23bbc3d28149030e220c43e88a310aa09641158323149240444b8839101e616a409d83fd1176058c19782f51b110e4617b812f09261e6c3bf8d9a84b320946fd41799f6a027a0a4c18702920ba412c81791d9a1eac705802f1e4a132c1c884e98b3e17da1c8c05b01de0e420bcc259030e052417487a502f21b1c26584e91d6a1b7c08284e712921976383851489d3016c077802d072324b44a484e7020905e612c805b07221b7c0bc4391830e0ba444886d10fc61ad42408009002a041a12cc18702920ba412c86c7099613a4032865d1d9a1eac7058f850fbe3ca43558cd90e0e1b6c5f1877b1432294c453876f04f233b41c88b2099b3019419d8d8a8cbb13a412c84cb029219745a9c6d90f4a1b1c383893d1f3e290c4d183fd05ea22a43f887f9103e416a4d1c7a505ee162c4e587f51146207c6e0465d8db21e940c386c705d23f7438386a90d6a145432e44e9830e096426586c702920ba402f825f0e1213a43d58e0b0fbe21b43928a2112a21af61da808489d3096438481870d8e0ba43d286d909d119763f18a1917c509660c3814905d21b4444887e50fc6207c70588430d6a1af43cf86d91fba05e4002805900be09ac5d9863d05ea229416a90150fe105e60c3814905d21b4444887e30f3e1f944218e0b103e096407981050b86041c0b4817102f2002c32e86650912131406780811296277c26f85328cbb1adc2a78f6701490966077803105ee162c4ca8a4d0fe9052632e825909963f044e6824702924094273c05b02d239cc064808082932d4c2c181490cba061c24589a304b23f044e18fd319b23da41fe80f30c46287426587ab0d8e0ba436d8be300e639dc0bc87e30fbe050409e86a91066200c0d189db09ce1a4c7314e778d8e132c5f187070f560ba43ac8027005239dc12a82630e421dec78f88330d521b3c7d688189cef1c1c52987ab05d21f8c3ef86a90d5620cc4ed8ced1ac71dec3b74b538cba061c24582591f82270c7e98623143a132c36386db08d600045f19025029219740c3848b134609647e089c31fa633647b480f300ca273412384cb0f560ba40b481790102031c5a980bf050e0a346b1885100521f8c3ef86cf107208da6b1c4cb088e13645514be390da2f8c4434cd98db608624d1c65d04b21f0636f87a509161c5e36382008cbb061c174865d058a1b943f680ef090211f400480150b0600b402d85b712ce2fc43e0465d8f4a096436381490bfe016c32e8f15139a1b2c7bb84810dae0802365c0ef005a265232ec14904b217fc02d818709963bbc3d286c705d219747bb84810d521ad436b87071b8a1a9c4e18a4908b6174c3f187ef1146221a32ec0ef05ee00b44ca85b7139a259c22d85d5025917fe2658eef0f4a1b1c36c870704023714353849313862924097845b07fa174c17a8fc684b3061c368889105d23bfc0c3825909161b44448814904d60ba43d28eef0dbe17fc017805b08d627447a785b714921f9440f87f505ea0b04164833b1ac517fe36f87a503f601945d9863d05bf0bd445487f91492290c7a78f9905bd15f600182d484b3052470181fb030e111412c857b8dca3c3212cc18711220ba4777903f00b615ec7bb8259090115ee3d280ef05ee197473b42598d6a3f120a4c18705d209640a4857b058a122c120cf15138627343118f95048e2874120457b82921b1c12c87a50af61b7c77589c31f8115ee0c386c70e120ba47bb84810dae13a677582a71292286482582418d8e1c2402f825f099624ec0e08241010a1c943bd832d02d221b48214149830e0ba4368889102923bfa162cf770b5a094a0a4ceef029201840c382e909d2122c36f802f08d627447b885b709d61edc1628d6a89d33bbc3d28149030e224412c82e91eee120435986b50dae1ba43718f250502207c2748a490fde228445188450af6124c27280cb1a5a271c5a2457b91223ae40ee83a519b220c42ac8b5289d30a0438587a500c2404435389ed0f76359c81983aa8293061c44886d105d2052477f44e78cc6197c72d800b1ef50ce67b483050e2d0b7e16a800308d5052636c8eef04b23da40c380f3207e3fbc0b48e7320a6122c3d288910da20ba40a4800308d63d3c16f4337898a11520a4c7a511221b44174814905bf29247ec87f48293122c38587a500be3d3c808894f0d4e11940e086cb09be139c27481a1029240dc0ee86b71f8905263d288250daa198c5258a43127e3e642f085e705aa0b442be857b02920ce419b82df134617fa829c2ef05ea1e2a821c41f075940fe0c388910da20ba47ee86b50fc534661d683b3065a346281bc2551ace01fc13c9036a067107c20c8854a04b061c7f7c2e9020939de01680ef12d626747f78bf105aa39cc19683ac84b303bc38582591cee40940308281005a097c75dc9351d7540963f690238db6122c10c901d93a240364e08fc09cef061c12c86c70e161e9436c8eef05ee39dc7cf8eeb148628643fa86d50ff2207c443841f1142248c3bc893a9fdf00b4077840d17e2107212cc1870da20ba444882591dff1eac3f147ed8dca3f7212cc187112203bc17487a50db20964016828100c21c2c49a800712b2263c4c48fcb0f6e359c739830f865a0ec212cc6d90e1603bc02f8259091600c4778821884b3) (ReplayFast.packedGroup 6 0x382c3d586d11ede3d24447848f0bed113603982531d9a061c70584e900621b6c3d582c10912131426f8e3f08d227444e08f150da22ecc3a28f4886db01cc0c38e0b0f563b34160806502922c8412586ab0e0a380c38a8f851e920bac43682770f8a0acc15a84890ada15a433d84d884a70b04032818700e605243d2825316a6380c520836d065e1f6c2268e5b0a9e0cdc0aec40902d622a419788c3087e310c6f3815d14b6181c0bd444d82920cbc3d287db01e622a424484df1bd22a4437a8e5486db1b643d2806507fa010407782f70b162c8419682d5133a3e647a78a430266137c4d142538db21e94160807302923ad47ee803d025e03bc17b86b304a613142c18359065e15ca1acc06500820314590824f017e065c1968255018e05ac16a89cf010d0cde4218dc08583052412d8333030e01cc4b8898f13263e547dd8f91134a28641608ecd05921b1c2658bcd1e8605ac7b942c98db6382c3d586d11f0a3d2416b886d11060ddc1be840b0992402c162c48909be3b82160c14912e23dc44d9899312a2263c80f870b04b60ccc03981870f4a1b6416c83131d6a3da413382c102fa06840c8827f115210241ea42c181e6085409d858305de15f47c4426784b6017c244844d00721af2039c35904ce01cc017805b030e0b143d5848b029213ac5e08aa513a227644e0895f1f82380c39a86e705820a0c69680990536278c06582ab03ba102c6fc42c1858a0d640c38267091601cc2758aa50f562f044e889c11f821cd437086e71c061b4402d802f0b6e03b44ec86cb12be252c0a48305128a366416482c11bd235ac1a282eb05ca2f6c3eb813b100a0db401a8e511cee08dc2eb83370f210db655287ab0e6a1b842d585a5100a20347288e5511a223544648e4f1bf2394c3128f6f17250d6603982670916052415fcbc11e7e25c203acf69112d01ce133848b02921b6c1ac807507fa0cbc15f86c7099609843838f15040201cc4e189cd0c4605ac2048fd3136226bc50e857706ea1c8400082c308d21d743b083d0857f061c16287ab0da228cc1ac8a4100ea0ff403282c5030e099c24581490816229c15f816b0cc610fc61d8dfd1bfe18bc3248692857f3da4079819118aa031203ac35904ce1b6c0c382c50f56122c0a480ef0b0e00c410c89d113b23e644e085b712de260c7e086d1057e0bcc7c38941025a115c21082d7028e12fc03a807101b21f8c579873b0ad10afe52081870da2099c018858701de019416287ab029201045d98269057e03140608019006600ec39a86e106da08dc419888305ca1f721b6c0c71f1603640b581470cc6337a15fc17d057e065a1acc2670db6061c16287ab091605241998971131e3dc47dd8623136608647e08f690da20d6413f8a3301e6102c4538aad1f6d0d6613386db091605244b8898f1f7608647b480f3058a0c143c542c5830e099c77786df09160b14017846b13a227047e086d11e9e292402d89d90d96257c7b8894b0f4a052427582df12e209644a28e031106323c73b8e53085237e41ac836b06da37a4673807f048a0234696435d90aa0c8c09d42c584ce3bbc2458149058a0b7c1ae83fc8723000c16942df8dbe1e9419782de86bb05241338eef058a3da407986df0f4a122c4b8898f1f7611ac001905311ad0b1636f87a5091603bc17b821905b227447a780650f823e645248e0305aa28b41968d8a84cf061c0a4844504ce1eac16286e50fda03bc016847d00b6196c003858312d6264c510840d17e225c439a8f05099609843838bcd0e423344392883308521de4346886d1255099e0a487a51dde099c16b835d00b60d847bb848104a61aa435986b50dae1ba437185a907221b1c26582610e0e08044c486a71b8a124c4a88a491432329c04182591fee1c821c8c18702920b5c02d836107220b94175818700b60d8407981490bfe220c7a4881f15660bbc17a813b033a064c73b894b13be1fdc75c81dd074a0994267823702f6009c0814ab3830e220c02d836101e63bbc3d281490fea29245218fd1129e3e6473b82cf065e064c09d87f71d722acc60dc4cf07491fde24984c50196393427285330ba22f6a2ffc8250a12228c42a887d117639a476085d518350e4607987a504b625c44c78993203e254455f8ca705de0bd46cd43618f4a0d821aec2670f4a05240c386d91fba1ba4371835d07221b1c2ff870720690e46079803d05ca0bac1c88ff514823cb21c8c0f30f4a25c44c7901f20a62afa1aecfdd0d6a1aa436c826705ae3bbc3d28149030e03bc17b8ca105b2297c7cc85ff1486096444142679dde1e940a4818707220d747bb84810d521ad436b86e30fc61f8443687f70d8e132c130870704cd1fde0798fdf185e220a1aec05b1dde1e940a480ef05ee00b416e865b125a25ac4ce89490fee0b54199835d06b604140428175099637ea19bc493066d2ace70181871ede07743c88ab304d23b9e06e8be49cef016c0b580c9010226ec2628eb8985f1e9412c8855149629341948323130226e409d817d185e0bd40c9816b0822198c06481d6985f30bc19782830f0130be0ce819302d610440bd8c2e9bf7016c77787a5029203bc17b802d0d9624d432d82dd149a25344b5899d17e20b541ae835b00fe031c0658f6f0daa2aca6cdc1930275329e02d816b194d0b663d282d887231e940a481870db2))) (q (ReplayFast.packedGroup 6 0x253c652851b09ca14341098ecb0a162dca109c213117a07bc1f681691e2a1f9c02f8080994b3a5474c879b04260aec0f949058a3223b470844278bde3f647058f53090e109a074d0650bde1c042439037094603a47a98e0b1fb2109e36480ef0ffd03a60748665084e1894451877f180e3b2c45e8ca507c6370a213c62509ca1dfc74a40e98652210c4828911123635dc2728e951d3214bc4548b5f084e03a42144d77807a357c35486b30dd235f47458e951d323a5c3be88a90f8e1d242138d7703fa08da6bec51b0a322dc47568ec91d960adc3e388a9046e35f420f81fd10ea1d22833c6c90841419681b800ea0b70bbc0be81150fad2ce659c851b03a62fca59cc66516be2b1c28c81d516e2246c59c50538c6a225281bc9d3001a137c2f885ef206e3a4a652c2ef032e2a6408a8ca4a0871e8c7cf50378e0217bc2f8903709be410c5af80cf0a5e3a543cd891b120214143fd88a91d31410e3808055095940de4179036a07f1df43cb8e94a06f137c28080cb16bd16b62d68d60a06b0c1409d4f759eea405e270802f202d40ce36f83b4a05b409c51b87ce9ea7003c7a9502580aa03a411784b0a017160c2c485871ac132a6016840c992732a464a851f19253fde7a78a4913953fb6761841f07553f8e17b8fec9fc313f40074fdd85f6108c7a54fdb8dbe14524eac70713a93f663728fc7807a357a7d4c6db17823ea43bb4fc581de26527dbc4eb17823ea40104fad84d6093a51dc6ff14761e6a7c5c00d1ea603bc3d584450dca1cd402f82f31f153e5e18f87e09f170cd4368827f0382263c7b8901f13660b3416b87e311221e044414f8991223eba7b3cf1513863e5438488fb05d209027a9c6e50b5a3ddc242429d853a087414c4f3b80b63cea7a1c77900413cb63c782bc9807300c5e04f2980c22362464c6b70d660c142cf88c89e3b1e8c1894d3b98ba023c69d4f0780b6096c4c18eea9d771c1c140825d1d753bfe13c80209ddf016c72a8eea831f18cc31883ae82df05bc0c74eeb80b60a047f04ee19c063aae19d8e7784d600fa51cc6d90f4a28e46504e55800e264a6d1c0591b45394e04c893512b1368e030833b1b45394670188289c9b09ac1264e3f850220a26fdc25d1aba09fc7b88a2713f137e6159827699431e946504deb818e033c2404135826a1e02162c6db058937a6244846896a73c3c02f825b16a5371624489fc9b83001403f4d9991523c0a6c5c25504b62eca6b1c707114e358a6b5c48b043134b613f8d291c720abc14a437386e6116a673c98b0fe5337e3d088a51b2a1af417782f90b062a4a461c70f00ce3d9a45ec8c30c1a22f247cc33504fe23e41ea4cd182fa06047b480bc91f323e43b742e385c61f72647c649118131560c880c4987707ec31e4c2f8f4a0bd416a4c1d826a0b525ebc13d17ae04ea60dc335151707ec54547f7914e1dec3fb4bdb8dfa1e6a456c8ad116218725acca430ff12d4e7cb8084968b18bc3484af38f661122559c05f1e162a964ca8a30831b05bc0c64a9184aa00fa519c61d06821c4c5904773914e1dfc785802104d61dca3fbc27f0fed288612a8cec940f095447b49fd8db63c1a4e7c2550755225e3be80cf112d268e3d2851493073e5c03f48af883e22bc19f840091ef017c7ed48d584f2228c6b148c99c16206244bc6c709963f8c39047f784be1f0602f85628f230c142cf8a988f1709ac5d946f58b0604f235ec8210f421fba349c4df175d17fe1778a988afb27ac5d745638e16158c3b740d381a608da276c2791e950afe24584891c160afa1b6c2d706d910f621e822b087d13a61308bcc8583245c75542bf8d1217ea129c0ef005a13b20a4c2f7058101ce0c3807304a6016c0a48ecd1c1613a436589d9036300bc27586db20b611b20a4c187029201cc12987a503623ad415f832f05ea1b7c01784eb11520a0c1da85830bee207c42187f11bd61e02226cb93183618721b6c81f0fc10d6e5ac824e857f094c03981b11d6a00bc07987a5030e052436c82bf09d60d6c19b88a30e221b44701836d05de113440f85730b0617cc3eb81510cf60674004851702f62a622b9c46d0ad33d443f7444d805e016c2fd85f70d12160c0b580c908da3bcc4e889d902fa252c4af813b00fe026400989fc86db00bc02d836d0cb21a240b580c908220ed42c185f7103e1fc4524898b129e299c4dd877911ed0ed67a9846c86db17ec2f9881f0b063c743f8435b84a601cc0d88eb509d61b640c38489098a032c60e89530fd22d1434e8fd31f76039c4ee8a290a6a2ebc3bc88431106281a0d8c7a504a6016c039814901de0bdc01682dd0cb624b416b899d12920ed416a835b194e021403f84bf098a031c0d842bf8db21e9412980730292061c16c89710e163ad44c9904b054e0afc4a8826685831e9407780310b1640b416a42538582061c039814904a63b3470584e906da113423e86c71b8209841978873179a102c50c8a23204e26bc52a8217842e0dea23ec2f3065e382c3d580650da2380c7c28f4905ae220c52a88a7081626748138f991e9e256c4d289b305920954781444d80621b6c24484c509be11a44e88f9913823e1c22b436d80e6094c0c38e0b05820524020836d065a0d1c1a2844d099211f436384cb1b8209844398bcd1442288c4a889af010e0dec06384110903065c060447d830e) (q (ReplayFast.packedGroup 6 0x1c3c3a7827107810dae368861d014a1c3439a82710e9d0c460ad815f0e0203a439582a500de121c25980b7045a0884113823100aa11d426b8cc109b60c441b585b30f5e1cd416c85c286d7220c26286010ca2191426981ed10f20fdc0b4842912362d4c70183a486230bdc2628f151386409c26a860306d616cc328864510f20fdc214827704c20c44663460385ae328226dc60b0c2216ca26ac4db0c0a13522dfc26104ee09446758cef0a3a246467844d780de03a405b84750e0212cc113822d098a056c0af88330ffa169c2e185bf04ee09843c1879d09ae33c22dfc65f098a0a9439a827104b628ec3bf8cff1e6233c226bc65f09ae1e0c3ce8cfe82b7057c03780e90e021984067815b028e180c32285be8c07051c06786610e0218a430185b310661a5c2df4629828e033c33087010d2216fe259821380aa2b220adc15b01d2057c109806e882b019c031801d0c3a13443864213854a03cc380872b08ee040c2df8213082916fe07986010c1e05ec1748106882b040c0678661168a131453a8b55004a18cc20a415b819e03a4330815f0e021cac152806f08ee207c24380e7016e13142df80f30b52040c0838b4505d229d45aa80250c66056c0bd45bf950a03bc01689f312ca2fc20eac4e103a916d6300860b09a115c602f870b03820ffc7a5832d04f2090a297c4e500c21c2c7c98242884f0a0c2728c5a87ef10cc4cd42e7846e20c417381f682bf03a41fb815e86d703dc083425184ee131c1308af482bf1c04074881f084e057c1b582508a330bb4083436b8cc20daa1e0c06b09790dae2598055111a1b242bf87a305b61f3c18d8a3c854b02dc222425182be20f4213825100de200440288070ffa03a40068519121a246c29785bf0ae2139426f844506d630441528dcc86d70f0443a836b0e5a1cdc35f43c197a23644152c14705e60a921b5c36b1a06332c5cb83c1028e0a922b8c2db1d3e384c6bc836b08be33da152c2db032e0a947a5899d20620102297c251090e207c074806f001a1ff440388051002109c0af8519121a246c07787a30ae20bcc2978147150a29f453d8bf5182627cc27284df0ed61d8c3b48f95204e16e42d085150d821b146b386bf113e39f438790288a5f16347398055057614ba2b8cdaf0cea373c272858d02e61dac0548d128a5f03941c54519884e01bc400800d0a322fd4606875d182514660af842704a201bc40080e9103e121c0a3857f0f4617844f989f5204e271428c892705b629543e684291ae514663d186c51b0a1f242198d7282bf1c04074815f10ad11de23b804f0961142e2bf90551fe1109e32c80e9103e121c2bf90551a210c6e2fe8d10854b1e8c07782d314aa16d2128c0e9016e3d4a0edcb4503bd075633080cd16c101be006806e83a31404007406f8e0203a4109806f01d21c0425980b7045a08c401b8d5f1ac21aa435983f710aa243c48e89031232076c5af8bf31d2e384474c831b03a20a940ea86291d15076e27281db0c5609447158ecb16e2301c0e888a9032e02f420ac06709a50c9e31584d084a314743ae8b7283b71d1c3be8b710a2239d20eac859207e22a443b850b082901be074870100de076c2588055064e094428d81d4864f03a438081db09620154037865f0cc200440ea852f0a4e109c25a85191d5a240448d832703e6387432a84ff0ff602e41e28d468a331744603888d121a246c6048bcf10ea0dac39e8b948a171bbc53041db83b6003c074806f04a32fcc2e88e8a83b701bc12881da884f2f9c2e88e6e864f302c2e88eb084a301bc28c851b01d2197c330803700aa35845b884e51202246c3fd88a916e5076e074850d0a32146c0ea870101d2197c33081db0ba2301c5f3890d1236142c6048bcf04a2214c2e1836906d62e9c5ca82eb0cd5094619388450f8e2e9a0edc70101d2197c3308ead1cde2fe4486891b1d5e3874285842710a625542b8825103b63272213c5c3084e0dac67d866b9bf21cf2285ceb71fb1109e17585c306d235ea0eacac70ba22d9a037c0e90e020754258805516de032c074870103aa12c402a8b6f019e03a438081d5096201545b78053084e313c0fa81ed00de01dc0c8819719fa040c082803101da0b5c1ca800705e60cbc4cf82cc884f03a438084b100aa08c4602848709be3a4c008885700ea39cc04889d11f32109c65181f320b626fc2144427832e0a8e17989be83ab03a4380800f1d260754762851d16de084e02a84b283ab003c7498c0501d21c04259803700aa35845b784e51476246c4808e291d8e074445487fa81d31c042f785f101d240dc0078e9303aa1394749803d1fb2084c3cd88a305760abc7638b6f117a37aa109c6d9103e210c48086c90f423b1c45487630ed63e7c6a68a431fc60fca0eace93103e3b140ea8fd90db21d743bf875510861b243d08f9f1de907562728e9281d340dc07490650bde1c04251842704260a8c59c850b0a323b7c0ea4417a02a32820eace2b03aa301a151c72705460bdc54942a39b1e36b45da8db709c6146c28c850d063618845918dc31b420aec3cb873d0f361ce4664866b1b8e0a8c505836b0dde105a3f9cf7702a11c9e2728dad05ee1ac2109c42701d241942f885ef0e02207c243821310861b243d082ef0db21fd43938a488a172fcc0ea8e1084270bbc40f8665120a228c3f98a490bfa) (ReplayFast.packedGroup 6 0x1bbc20f8ec304d6131407f47c382fa05fc3e1451d9eee167409e415b93ba270c4a486c90842121c2258d150dde3b0c067805f010625cc29b825502b50d361aa86c901121a1c34584dd09be139428e80730d66121c66c87c106991f0e7bb859d04291e0e04483550d0e1a2c36487c30f0603cc3d187cd04a23ddc2ce86b30dae04f47c1817d034203342728a8e8f9b137c36d8489183e28546bf802f0e161e2a3c1c7c30d921e0c26f86db091238023e1c6c904aa1f0c4e186230f82287413584c50efa1c1c39047838d921e0c4e187c3898a116a3c1cfc90f061f043c58e03019a13946d1802d105202623e0c7c1019a13943e14783883e130c3be8783139a188c1238a1d1dee21b449d80ff86760eac1d780ff01fa139c7fa47c78d9209447bb85ad0dae1e8428a47c39f920a0404d879d02fe159e28285668f833f4c3ce85050ace0b142ba479d8d921e8436c901a8f071b1c261845a86ab0224343868b0cb20d5426f86db0912061c4ee8fd30ed327f41628bc108ca00ac0d0858304291c9e0b58a9686ab1a1c34580cf108619f432c84c50e4e1b444418f490fca02843d582d704a2147411d8ca1007a26746af8fd10bd614dc039877912e60d52393c843152e19d6383816b04c2225a339c883014116fe16b8a388a3b1a1c26e84e500e600f42f58d5e88eb1b4450b40898112210c343868b08ea137426f84e500e600f42ba85eb1152357c05088871226220c47e891708121df471c44758d0e147426184750912121c34586590efa16fc4548bef145e279437745bf8112210c33986870d161eac2ba859b0dca3b3440981830a0629e448384b519291476343847509120224421868b0da2220c3f280a11e920b5c17482510f5610241978a5505e606044548f9909b726cc1e944758112210c343868b0cb211d436888830fca3d2416b82e90f3e1eac17a832f059e26747e8818688eb1a1c3458659030e1a1c26186c7186d08f634e8456830f033c26d40898112061c28e823d0ce61a1c345867d0cb21e8c39e8475133e28bc4df85bf0d8a1c1c37789dd20be19d22dfc7a30b7e1b2449e447593ca26044eb8475000603b40778f690dde37142ce85bf027a05f4067816b03ad16fe76185be88eb279439e84750aea233403287270ed111d64f2873d00e613f425d876908ea26723b4c7a305aa0cd43778c3a8e7b0bbc17982f50e6f3da42cf81508e4f27943d1899d20ae3e644fd89b30dde1b2439384750aea1b645ea82f511520a9c0fd80650eae18f41e84475891211d2393c4c50e4d1cb62cf82148e4f033c29b46ef819e143a33ac57511522fba0c3c51d047a022433986870d1619640c18283013a256c4db8675050602744ab8f7113da07ec7e489dd019a061c28184bb0a1e18f233ac3cf07aa0bbc17982f511421414498465180c2394a28ec089078908f6044823d078b1374039423d8d16102411e8ec310da1a1c34580cf0cb20d4e77b83530a1d0eee36f8fa085971e8c07782d0847b1a2c04486730d0e19f432c851d00e6102406785bf0db613f425c84b5047a1df4263853713ba294c4fc83c51fd108f636d82cb0e8e1d3c314877904aa09ac1e283bb0e1608f43b842cb8d82122426282cb1e4d18a63a3874f0ef20954135827f0f8116fe067807309f215d43d088a90b7e18a45148a2f144e27c44f28f710cd611fc3288779098a14da328c6a90ca209fc445466b8db2160c516859c8ca31aa4359888b0e921c2c02f8fce8c5315d44548bd500ca380c1358ced007e00841a087790b221d24354847e8b7f1df426389c90a6d15d62cd8fd88a3b1a2c339868701ce01cc28184b50c3213146c6450f8efa130c29b40898d0e1a2c32c8487011203342728283013a3f244ee84db898a14ca218c6a90d5a204a044c687090e17ac0448fd90f46137c364843088eb17f4833431f9ed20542044c5f10bd619cc343868b0cfa0224483890b11fa231430b886710ca3f8418f84df007a357c35484db08120cbc23a44db8d921e8436c848708a6080444544538d921e8436c848720360d364e18420863f22a436c831108120c7c7858a271ee2070400288cc863f019401f826b0efa131c2688e6c8583019401f4089915217c42f584870d0e1a2c26d8409069a003c251803d1abe1aa435986e9058202247168e3b1c4e1fac3e18d971ad20c7c18540898d9222a43d086d9123e245c28e85751d7e143c3aa808908a5147676d8ed710ea14743a48b85056203aa2bac7c30f7a360c76c83250a3a10e415b8b8685833aa47488e1b0f7a0b021a6c4091152137c006834d1c35136e45484db0aea137c0068c71177a3a6475487eb061636d22bacf691152128c6b286e902a20c2c115831f019e03ac5b68b850f862c6a26dc8a9090e0be418687e91b7e375c76187bd1bb1135e02984ac88ef1b7c018858b05f237243fc44759bca37743de8de286d7321c64087bd1911085e10b8376869b31c44e984388623383c70b87bd1c31028635480a084a316746b242278aea16bc3d5415f80be24b20adc779021503a60c98b2680df056c38080e90e56057c18880f3020605b47398175054a01bc23b800d096602dc26284d7045a089c118805508ea16a42d18cc1069a0dac13b82610b7e094428d8cea86d7220c1b5434d89a6185c25b802503f609c4199825b069a29fa1b5c6d106d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23045df419f82360bcc0584111823602c417986890162137408d818102ba15d401886db01de04446718132832b219c4604111816204442c186890d9214fc2a584dd0112046c453815d0aea00c436d867b0f4624c455981fb032a0b5431e877b09961d920cac8a7081e3e644b289b3032a18f47c6411b8162057434480890cb2067c34580ef067e29a408d84dd0a8a1cdc208887111e6048e40f85f682370574058812301de0cfc4e8868b0aea00c436d867b011201cc24385f10aba11ac40b811b116e0654800833c832b21bc3bd88951ba5048e044819f024601cc26e853f0e6e21c434484110a961a2c36480b102ba15d436d867b0cb21e8c07782db067e289c53489d511e6207c40b88b71132042c12a85650db6406c19981948e6f1b240ae8575016200c436d80890f4603bc19f8a2713aa1e2c385873682471a2c43c86c9016205742ba86db0d12022424385f10aba151440b812308221e8c10090010f15048e4a180c107ce2e2c5e781231759250e1fc83e917362f2c3b08bd28f8f1044438837a833f067c345c0b102ba15d436d85830bd601cc26e813313a203bc19fc7a30aea1b6c3648f9f14561c1c19ec5650f15067e19e819f1142057440b85f100e602e429f854b09e213742ba80b1006219ec33887a301de1b2419f868b0f8e250c2258a470ebe36ec08d8eac948f351c08d8d0e92871d943af8d0b023634d23e3ca4714ae1f9a3b2cda5023639d2345c6db0d161f1c3b2875f148a112c5f547c7973e112c5ce468b97421d7c5fe433f865a1ca419f868b0c390cf6450815d102e17c4039854d09e202c433d86711286101419680ef142a1ca419f833d0f8d28ee7e282a6942b00545cc49438f460104385815d0aea02c401886db0d921cde153831180be3f12058c15d0112167c05888a702a7068471140b182ba167c7b485750d12022432c80b109ba01cc2af85510aba1b240a884dd1ed21b6c1778305081e054c3d18931017e09e41eb89b5136626c41898a2b14ce1c1c3aa89ed11e902c67b4815d0aea19c43448089016201cc2f8855f0d921cdc18282ff081e1e8c1888757017e24c602c900300c90c4670d831111f3216c46040b182ba167c7b485750db619ec3388689011213c4498881f01f6103c0798943102e0514460886510ce216c0be80b101722c8413f870b11f20cd446d8d1e928705742cf894302ba13c407986710cf6167c3e3815d0f460bbc34480890ce219ec2cf84f11262207c07d840f1ed215d436d861312ca285c10a86c9016202e48248a3292cb26748138f9913f626944d989d51e161c340fd80651e0618f412a88c704d503ee19c830501f203ec40b88b70c3924c629f854b02ba167c34483550b3e15d436d80890cb2103c49889651e1627b44798a67204e285450bc73d137d28567018f69121e02e410a49ed90da21c44e4c26b021525965138a531ee2299c479886d10e2042c12a826b00be09fc7f3493190de275453688f2923b00c42c58572922f019403187f712a9057648e807309ea153429f854b09e2137404488a30db219ec3388689124e3da449886750e22245c4aa8a4900c6066c4fd80bb04f21ddc382870b074a2904020815d1121245e04488a3123a01cc27a8927126219d43d2853f0a9613c426e86d90cf619c438889170ff2160c4a189558da218745c9870d0e8d245e33a8f6905de0bd40d087d70bda04ec07c891692630224451891d00e613d44938f690f4a1b6441089310d7a24f63f8858305de0542498c6c90db20224451891d00e6137452489fb13aa290c4e2882109ea249c7b487a50d121a9c51585490e0a07ec032826b0f1618f467682f51b51247604488a30db217ac2f8849b0aba15143d28927123a208436483550e7a22f46ca8ea91dae29243aa86a6924f3fdc3e6491d8f4a15142ae85510be217ac24386d90ce2250c33a8717123115a62b487cc9233230c48bcb93160d1f362c580310dbe1f3446681329227167c03a490f80ca3eb2486c00b0175240e2cf89029217160c03a49058dbe162c0998f511fc5240e0c882ff0fad054e7b4817d02a63342480c6d11e9123f636f80310b160bdc3e68f510fe911de018858b08ee0be41da88cd890e0f12463c2db1e55225e36f87a5131122363d08d9490f3157c2a6807290ef0fd41fc87d690b305ac4388adb17063d8c0bd485388d21a6c79348138b16126a0b7c16f0c391ff617b82d48f9b1b7c2c5846a8f8f2bcc30e47c18ed225623c1c53f0aa201ca3b4c0ef12691d5e15584408d173f3457946439c16190a343c6c90ffd05be19e816e8cfb016c04b467581f6231a32ec58308ca119c36f80310b3d01b6368806c86ab3da41aa44a9805600c41aac1a1042903fe177814481130d5404486870d16196407f865d09521f044a480cf098a017c0b5808089531e8c33a816b098a033c16d867d0fce362c19680871292409c25482cf0ddf03cc177845c8cfb131406784e50f86016c0408949048e409c7e489e70952026c29b87570f8d12a60778ca105a2166c254465d86aa1b24044868709be056c1a6c9d113823c9a07fc78306aa1b2404486870d1619f432c834d01fe3f4c7e487c10676056c32e80cd0f86026c13c805b012e00b412887c70d661c1c726465d867615d43f387a10db219720adc6db09121da207fc6c913863c9c4ee894902b6) (ReplayFast.packedGroup 6 0x2c644688b1a836b1ab43a3874b10ba22641ce41af833e03e415580b107c20f9c3c1836b0d120224111821f0416110c0d781b50d5a1d1c1ce874a836b022407c8689043e082c111819f01620f841f3800703522054451882101922e120d7c0070ce21a2404486b70e1e06a440a88a310422e14658808f02fe09dc75441a9811217b4427881c833f03e415580b107c209e4203878306d6001c344808902ba1b440cf8297043e110c448808b074a0e5435b87e2833f1b443c1836b000e1a2432c8e0300b603241d2874b112209540b58ca71292253c7e4897f03ae05fc164415d8f060dac003868902ba022207cc36b000e1a24044819f050203e43bd8b0b18c606f45d140f9800e067c14080f901620dac3448089035206bc1f181b51146382c182817f18c6234463241b581922c420d7c00700c20a0438580b10f060dac3448405114206d460a800700c20a04344899320963e44518833d02fe06bc164c2c909d60cfe0178098867b001c0308281067a126c1648073005a137404f433d80c20a04275802f013d0b262ce87d6835f0a04385817f011e06ba0dac2810e161edc62b8aff209605fc0478a31035f1ddc36b86db04a106a63c1836b000e1a24044832d0f6e3e544d281a90706022a0d4c6d103520e9408586b7036a0c9442487dc83530cb4203886d02d6096c1bd419f81f202c43c1840706d6001c33d8689011206bc196833b033e06a436883a50e9621b40b582551e22329a0d4c77b10e6325c0d48d54833f067c70141af81f21e0c1b580070d12022411c81af02ba0e9213bc50704a108e63c1836b000e1a2404481af01621e0c1b5867b0ce21a2404481c716420934035839d014a067c0da86d1064a21243f041af9c0605763bd84cb01922d5a07cc0b10f060dac003867b0d12022407c8281035e08940ae8e0310be2252112c33b068e22620aec24d073a22640da885b02b9071e1a28cd2835f0a040d7810b13da380c13580c902d62b74101817a835f21bc3bd81a996fe023465640f9800e19ec3448089038e05fc0d481af01f2186c44c839f070e0e640b3800b0eb106a60038689038e05fc0d481af819202c41b5808916162c3c46d88cb161a2c442f683e30fad06a63c180070cf61a240d4839d02f603240b58ace8353001c34480890cf602c40e3817f03522bbc58181af11320e7c03e8ace835f216c4308b11080a228c18241a9800e0324344415d86421012058c0070ce21a24044828303060574460861b035e06a40588879038f032457041a9835e060c20780c910f22b920aec089114e1a24207800701f606a40ae80b1038e157c2a68eb509d6386a0e3c0890d12001c0ae80b10ce203ec0d78159114e103c2a8415d800e19c4344808901f606bc0ac88a7050630ac0ae8b11038e2e920aec689000e022407d81a9114e0a0c2af854d1d6a046e2758d4481f7060c453840f0506322c63480b18eae0aac10f829a800f19c4044815d0aea1b6c05887ab1c16001c45380fb02361aac08885830bd61f8403984dd02663eec51482e91e16275423e411b81f6022400388a70f0602c40ae836b0aea1b6c08d85830bd601cc26e81331f7628a478589d5074a11f4448411b823603ec00387830162057470587ab06d619ec33886890112089446088170862190c3f086e7179108960c086170c3604344aa877b0996325208dc689000e03ec0c08089114e103c0ae80b11c161eac43c86710c26185422488c1021a285440b811b191503ee003815d0162382c3c1836b0aea1b6c33d86710112167c33a811101f6019c48b41118eea206a07dc0fb09e21374058867502ba167c7b48089000e229c344840f0f0621e41b585750db619ec33881110da20e943a5895510fa22440cd88c1087a1f5c05d832f1bce091415482388223229c383877b0d8e2754513883b09961c8474282551182219c01f83351bd903ee058867502ba167c7b48089000e229c344840f1c161eac43c878306d615d436d86710cb202fc05e8cd104f2066c48c877b1ac628c452989b914ce0f5c47a82ef10da028440c400782ba02c470587830cf619c4003859f0672232407d801b09e212f2003c0b102ba15d40188e0b0f5621e43c1836b0cf61a2404480ef022210440b5815f000e067c3688bb30fce1f841a282e502f606d456880711879067e3bd82610996067c678822b044a09da0cfc4110ef609842658e09036a33c2003c575006203bc088815f01123f14003876913b2288c4d68959033e1b1c274419f8aea1f9c6c5832d0591057e38588fb00be3952088ce0b0f563c9417486c709963e143ef86ab17c633640af8a18816305742ba86db011202c4018811105de067c3d180ef0d920cf44c483130d4e001c50e899d00be0b4416d878b09961cba19ec7070e160cf20cfc879011219c434480b1033e043430d88c102b2229c2078111067e15465ec8b41038e310a1b5c55d0a9601ca0cfc1110162057433886890112067c039854b114e103c0c0833f190a322c40188c1190e216c46d8c88867f0c844558440833f02244538689081e02c40c081110ce217c42af85450182046c1b588f91915046e1908756822302c40ae86710112046c08880730bd617c42a8855d102e23043d8886510b62064354874705e621bc3bd8dd28223022408d88a70d1202c40c086710222067c5c4810d0c36)) (q (ReplayFast.packedGroup 6 0x3d9a1f2c4910d9202dc2108073138613747e9846687bb1a742a4439d8b36358219ec6d911520a0c52e42c980c21c2c5c641b79cce3afc2258e8482bb1ad44938fc682a722ec431887d120102c63708236811300f405f401d8dfe1e6a003c15300e6191c26e8089000e1dfc32c84c5003a1b6c27e8489067a3d94302831504ee277401886950d3a294c3c888a70ed9007600380b102a601cc33684c50c8e1374044877f0aea13e436c88a3059217b42c8801d1d0a3a0445d88210c0e186c3888954803b02c40a98073059211e42ce85910b0602242ba88a3088a001c33684c50c8e057413c8799003a07ec03283531c061b3435f8b2110d222ec54382f71b55007604480b10aea228c36c803d02a601cc32384dd02ba09e4003877f0cb21c2c13f8baf145228bc4f889e50d7a14dc36880c7019e19fc0cb80bb036e0072164c0b102a601cc01e8575000e19b4262864709ba057413c80890efe196423f86a90d661b8c1ce8a2f144e27947b8883b0a6e031c06783dd0f321e6c1a982b50e1623ec16443dd914613143bf8e85117a22ec1cc885b1276177c1d2439d91461dfc5d7882b0e16019459083530e8e3a1443088ba84ef13143bf83150a621a742be415382ba09e40588089000e1dfc32c84870bd617c413b870b00be09fc0068deb02a615d401e8485098a14ec4ee89e113be1e74311894b01423c54041825b1121054e3bf84df0db614e44ee8fd314a611a45d7803102a509de00680b100ca17ac0ae8279000e09dc1ac839d007a121406280bf0d66078c5b5824e873b12b41acc04f00aa02fa13bc1fb090e0224003877f0cb2128437b86ff09be0cf45f68315155e2774701869d0d92294c5d78f0c82bb001c0ae84df04ed0d4e3cc8a410f3505761a985f10bd6121c0ae80b10112001c3bf8575007a128400784850f4a131435486b30d6a1ba43f48a410f360e741fe8cd905ee03bc1ac439d914622f417a8ed71baa20847cb830a86a705740588089000e1dfc32c807309ba0d4c2ba803d114600845148a2f13e227942628537018e033c1cc867f117a25cc69c8e85050e1e6c37984830f4a19aa1ccc065032e010405d43898c7a30ba1a9c07309ba09de04480070efe1964244833d062a277434e8a5304ed057604480070efe1964385815d09be1b6c3b88a2f13ca0cf626284890a610a5e451882111dd057602f870b02ba08fc12d825f04aa02c404480070efe15d436c88a30ede28a45178a270c46279414b82c9801e137405885750db20224003877f0cb2131429b80cf0cfe25cc16486c90f4228aa164c0b1007a1b44448874f0d661adc24185ed1e910a5e058803d000e01cc24385eb0be2108424286c90d6a3c920aec0b10112001c3bf898f2096407c518827709ba137c039857502ba1b643b7427781620224003877f175e1dc436d85748473131c74140f98c8e140a058c0f9000e139404480b1091208e413b862b09a212d476686d90e2109de0038239098602243cc870709ca1dfc32c8e6d0c8e140c30286950196143c1a98b5713ba21bc0f48a531c122ebc46f8e0b1d0108e600380f909ca02243bf865900e6191c28186050d2a08e4385828100c2032c262853713ba294c7e48719175e026401687908473001c27280890efe196411c825500b6032c262853704772c74041423983f6022407c80070162122403986470a06181425d84b50972185c22284e50cb200fc1278239035e0abc3cd86f30d9a09443a7889904763c3211cc4e50efe0cec06584c50e3227ac29b41af8e96042c44c86d08163001c27280890efe19640d780b083af140c03941af81f2001c044877f0cb227744ef8a53129601cc3238503096a139402d816501960c54262869b0d3a2a84041877104aa300207cc00709ca02243bf8659090e03e406583150a721a6c34e89dd14a6409c0ae876c83531dfc7538a0d1a89057600785f10bd6022445088a3102e206c2188d610dca3d4c07782ef1dd2002400a879f1f4d03e6243800709ca02243bf865917823f4c4ee80b1819614e2003c689000e21e407c80b1090e126c2a28bc109d600bc4ec895f00b6032404b8ac3037e2cd2058c78306d6001c338868900e605740d481af000e1aa40da81a90da21aac360815d016201cc26e86710d12016c06481bd04a21b6c28387a30976236475541bd80b61f042a341b5805600bc016859d090506be26e805b019206bc3a5825504d61c2c1409059047e00bc4c987c3071106be26e86b31c061c3c140850704a200b407786508353001c34480c901121dec43c878306d62d2c5ab844b16d105763448007019205720cfc59f1c4505763448089082221e407c878316662cc42258b3681f3101c058878306d6001c34480890cb203e40be83e507d205740cf80c902d606a40eb810b12fe09544a78ca683530224344800701620dac3c180f907ca0fa40ae819f07ba05f4203867b0cb205ac0eb897d1f2a3bac7018239049a0ac40de419f833e06a41cf839d019206bc1408e50835f2b3c577807d160506a6085826b0502032458788cb1621067e0cf810b04d60a040648b0a833f0e7c1ce80c916ae2b6403e8af881f305740cf80f9055602c41f083e70f060dac003867b0d1202240d782971c0606d406481bd083209ac3a586a90d9a06a440a88a310422e120dec443064a0ca416d80c910b2) (q (ReplayFast.packedGroup 6 0x39ec10d83bd007a003c067819112f63acc0378ecf0bae303210dc3bd007a003c054877d017a0304067806500ce097c2688cff0c660aa413981f104ea086c14a841c8607069c28883bd007a003c05484870e0e076c05e80c100b2019413c825f047e0c0c4c741db834e121c32581db0d8e1df438384d51e2a312431180771dc9069e1de80a90efa104c24084e5034e131c5ba800f007a17ac05e864b16ae155c0c8897b159601bc5be85d716d117ae03384c7064e2d5a0d3c3bd007a003c05485df07960ad406080bf00ca131c2f5825f032e069c57a855715ed12061de800f01521df42404413877a003c054877d08261394240ca5116c5104e33083bd001e02a43be8413079617ac240441396c6104c5b445eb877a00f400780a90bbe0f2c15a80bf00ca097c13f8aee89c7160c4bd80748857173c2dd806f1d45104e28d85cf0b7601bc5be43cb855e177a1c7c487071e0f261818a1c871f0ef404484e5007a130c00780a9090e1df438384d51e2a24ec4e1806514a602fc13c8041050e352c2ef85750afe39c2044c3bd001e02a4243877d071e177c157893b02ca0194044438f89861df41de800f071d0ef63be84df0986274c00685df071f135473641398272287218bc00710860e3a0c7d043144d02a6243877d018e02a4272818f17823f4c4ee84c70a69063e05484e5001e0c5c3be818f0502156c69f418f8152139418b877d001e063c2638e6c831f02a4272877d062e003c02a80c7090e12fc29a89dd1f2a39e402d80e519f20ab415b82611a7e0a0c41487bb0e2a063c26843b7830a202a0adc4df02b50e3e20f892a86c7207c5eb43178576177a0abc25502ad09ee3d58f48848b137c01885351ebe27f20f2c9eb0a69073e7b48c5481531354054415784c2097c19d815580ca092a054c77d098e02a415982bb055a0adc67885eb1a6e3824130825f039e019412583bd067502a62ef8055018e1df438384c701d617b42158cf102aa09e40548c9511ee09140208ded07960ee41e48e851c12073c0f28c490be222f421988ff06c63a0a0aac4c70bbe1df402a80eb085633c42f6800f1cda138c01e8d37076e065c0628c9500ca09ec13a8273083a07f47048d75062e104c4de820f0312055c0aa8ded071e31221dbc77d001e39b469b876b1d0a00f413f8065018a06640f08e09077a0edc0e78ded10ce23142f8c80f1fb110ae263877d0bda003c736803d04aa098412f80650be210ac69b824f049603143b586b30e260cec0cc8e851f8e0bcc462880f039d10ae26385ed04c2097c2f8877d01520a340208c950c2a3f6417981cf101e0c24742842b078e382230ac2f9061a073a2f8c065007a003c3be80c7090e1c1c0c883fd1ea6031464a86d9115209e41468e851a9622f45178a27086627947d08e090a76221c1df86591256073c422830a8bdb1df426380c7090e1c1c36d84df0a6a39b44ee8fa5002114563d185148bd71df410e822b05660ab426384d519e2098412f806504960cec455830b1ed2274c2d641cf8efa17ac15982bb055a0adc6668d930bda035c263825f1b4a0194127871509a218cc3158c33039e372a2f6c4e503a236c22f5c0550efa177c2f6800f1b6213942f545578aae001a2f6c77d0bbe015426f8db10a0217ae075877d01ae177c26384d51b49177e37f87968b2313940ea457d865a2a422b2c0070be915764b984b50c0213f22a8cc6d006201d22a6c4c50d8e1df438382610e41151632e85f48a6f1b6c26f89dd1fa6024448584648a1f0cd46f244bd9f46158403944bb8aaa01ca250ca950fbd025666a809488ff193c0d68800882b105459d8b3d11c22cfa20ac41511da23945bf441596ea238c5bc43c396f623b45c042138d22001a0eac28301363ed4010404f9eee075402784b3045e1bdc3808d5f0c8a2d1434b86910c56033c26280eb15a62d440b5857f152d040e027810300de1c04258800f09ca2d742e08ac2820702dc0ea804f001e084c0818b450d2e1a4454b862b0c5a12cc37f8b07098605ac56941038c8a139408142139eee16b441184e516c9040e5b28b5f0b962b0a027c04f00aa19841e18147020610541094103809e0f0c805814700aa009c081801b08fe1284323864b0c8a02f40668ac68943051c348862b019e1314560447f828e1984109c0cf042510568058147168a19140678ac68787009c07981d502062d14325864519b507560ea805501d608bc25941d5819e03cc3308a7714ea11fc1e18415004a3ddc7b4850103a911fe33080731692124405a44158cc200345b084e5098a019c5aa83c301e6134c319810287871cac05b8f770b5a02d40398661045e08d437d86ff0dee1c046af85a90b46033c07584c516ee2d845aa88251046139426a84ab110624ac1e1841509a602fc30b88c507cd0f0e319872715ad0e5e06780eb169102d600784450cc2033c05a800b072e124c5a440b581e6198424980cf154e2d2407380b4872f003c26e80f31eee16b4222866101ce13e405680ab072e11fc012439781ce198401380eb0926131415982b7072e09dc6978c911c8633a46fe83c309a613546c58633110a0ece17483b28907033c5a4447f89262a9a233c1750209112e40085f28887207c413868d165d10664368924825b03bc2c38031025a25ac4b38f4f1f320b543518d6a880b01cc24387091fd6) (ReplayFast.packedGroup 6 0x1ac15582b7049a2c246308d51011e219c23d8d3c80d7102c5208e0304ca01ac1148c8280d7061403582ad114e2cec719808f117a384c0bf86531182185c283406b830a060c691824d049e024c1e6808d00d6384c7198b3b0ca6219c06f84ff035a05fa114c40b114e38cc32b88c110ce0cbc6ef41c389c20cfa0b2ccad1d4a024c6aa410f8c02181427f40a98d1e001a033c16903d500de01b849300cd0226148821080cf131c0548067043a088c3cb803701121df472284b5064e397472b85d117bd019e05484dd006e1df40b285010922019c06384c70a6a14dc01b81650db602a426e849100ce031c3be80890a02131c29a89dd1fa611942c2858314a63fa44fc8245015608a4330831509fa191c72e8c9105760f343cb86fd0395019e0b28229006e12440548089021e019c330831509fa19543238c911692070c6fe4315806e198405480890c16181425a8213098e390a114c037092202a40a7842a80cf00dc24880a90a021b6c26e822900ce1964323890709fa12d418a83c908ca160c2a84315806e124405485010db613743be84c71eca14c401889dd03223f4c6c3831480cf00dc24880a90a021b6c26e8089078e13f430884b500ce0c642638e43079611947208fbb0b6228a47b481911a9227e21e5c5850b8a20cc7234319815200dc24885010db60f2410c831887931b14054850100ce12e43be870713a23eec41d8a29098e24dc7a043c7815219540f94315806e124404484c71bee392c6468e41078e16142c38833039508a601b8491015202243be8b4b045239742938b911c8908a601b8491015202243be864709fa12d4114410f806e059424880a901121df4087864709fa181425a868f123e08a62638e44821f00dc0b2849101121df41e4842b086e10cc214810f07960c5421a8429086610dc01b816509221b6c05484dd01121df4383891b121224543cb82290df21bcc223876d1cd228a42e28fbb08c9111e0b28dfb03f600dc24880a90a020224454844709fa193440b830900e9111e22384b90d7e1eac16d82ed10ea35ba087c037092210ac05480890efa397448487971cc2398c3798875098e276c0878e42885700dc044877d0f32197c72e43cb806e197c2148433092202a436d84dd01121df42e885dd0b8e11947dd8a291fd222a472c88331222246c43a8e64879300dc24880890cc2120a1d9c5a11fb10c56565852d17bd05960b283150112131c05484dd006e1df438386c709260ecc73589c10c46277c50e85310a6a3bdc390866110ea1354739807718890ece01b84930d8e022426383c90efa1c1c26a8e430cc23c5463b862310da2874390854d04aa10cc73983b2862b02a426e80370efa1964363849306290f2605484fb006e1e641e48f310795104e4378238879700dc044877d098e124c72243c9806e197c3be87990112124c72e43bd8c8e12620b2c0a909ba00dc3be849302c90e3e06380e8862f06cc64a41d58caa06cc30c850282ff3ddc2d641398ca6231430b850281530224039409d945e3e4479d4037811201cc0548501000e022401b859b0be500de05481390d8e02740ea8501098613943be8037062e357c2c182f70db200b436387070f4a28e4077871113460a9c16b841f143225bc45f813102fe39ca18bc6d90d8e02a4383831700b206ae3d286cb054d00de05481390d8e02740ea850109861c1c0048015006e06ac73985bf02010c5e17b86d909861b1c054877d0e0e1acc3d280ef13460a9c7cf8a1920ae289c39082d5156a15f20eac50109ca3ddc2d682510b3a28940a886d90d660fcc10a80cd0f861e940b083eb164902760548501000e022404e859d0be5027604e8a191dee21b40548501098613940038089030a07543978317071e166c2fc438f8d8e1c1c36c833d0f421f6218bc81f0a0a1b6419e88a905f21e8413acaf11451075609c80a909ca001c044877d05d212844218e0b0f32228c45e8e671da214b40ea409d81520a0c27280890efa1c1c5298fc913f2352c38c809d0b363d620d5c0a90a02001c044877d019a1f0c18b85030c3212d40d58274862f02a4066800701121df432a85b504eb2ba45278c92827302a43be8707098e016c06582610d8e27a2054c0a90aea069c36382748153131c05480650112069c03984dd0d8e09d409c83171c163c9c24489c31fa6294c32e8c311e810c5e09c8089034e02a403986c704ea131c03287070f461cbc189850514523d0435986b70e2a0c0e66184fc8273131c363813884eb131c044807309ba1df438387a513460c4c50c8a290e421dc47f482791152055a12ec06516420cb43d280ef0ff9076e28a8a18834f1b6c36c8574815302a43be893a8153131c50c86c7015215d409cc489027102a6529808900e61374003882b0f3a210c2fd40898efa02a41de800f0112139401e82730c4628740ed83bd034e09cc3118a1d1dee21b438386c709861df439089c314a6022427285750db20e3c13c83cb1a96010446a825d062d09ce2438f148113121c1e4808883b702fc49d8064834f069c06581da843720cc13d41db834e0ef400780a9007a076c2ef83cb056a02fc0328067098e37ac12f827f196e32e4193851b1975076e1de81a7001e1df40ed851b08563a320edc3bd007a003c054877d04363a6c2638e6d03b60c9c25b80bc8437069c18185110efa)))) (q (q (ReplayFast.packedGroup 6 0x121c7db817e831f046c3298657002a0f2445e877f00d609fc06b82ab053a16e426f8c9b1c2a3d741df88031b61035e3bf8d4f18c634fc332844f09ca035a08dc8c10c2e181c26980158f1e005408d826d031e07140ef418f802a1e0c08d826d002a001c3c7806b04fe229c117822b01160c54193411b802a01ac205833102360aac154825b031d071632488f8831f079c1148cce823701ac198801504fe229c24182b1087a19e412d8cb3032a32fa00ac78f00d609fc453801505560ac408d83191aa232fc6ab88e11ab6096c155842f073e0734615411b802a0adc155878f00d609fc08d842f031e065432b8653018203240c18ae0831f0cd468d8d1d15fe23840e68d1f073e309a08dc01505620aac035827f0662120412d8cb2802b229c03581c5002a102c1988e330902377a00ac1c500d609fc453826d002a0c647198d0300ee103c7398c50802b01ac13f878f038a09b408d829d114e1c2c00a84dd09ee13d402586db086e3c2c364818e802b01ac3c781c504da0af402f84bf00e6121c00a804b086e1b2422b89c31f2a070200ac06b04fe1e3c0e2826d02360a7415686570c9e00540f9840f190633440c080130279046e691840f02350af6136878f00d609fc453810b082a220446086570ca615ac06d82ad01be060c63041c580d6071415e8867032a183c1a742bd838a0cb4215826d0f1e01ac13f88a70e160c6406382bd053a017c121898f2096188c5188415097e130c22b845b090e17342b681a72079130e34d86c90ede2244476849991c238f220ac319018e1e3c1a0c4150ad5071603588a7038a0d0419a8de6868301ac453878f11da0cd46fa41c5885609b43c7806b0932195c0e2840f01be266a0e2c06b0f1e10ac13684990cae09fc19a8d1718f60ab459581c50681005600d8015055a0a7405e44999182216c1d78499096f103c739449989320cd46f0449991c2143a215c06b08160cc424182a90856102c7a6819504b6079a241c331081609fc4538d291a2e12067a6819488f7001c34c86010d2d111e79880068857096c66743c99e66001a1e1c49b1d990d0615582ad03e50cfe19f8d2311ce349219fc8eb11d2353a0d7c02d01f5046e06f842f057903ee02d81850ed2256433e4093940a001a035ca41045e0a0c45381af067e031c1e1842b012611ec2b680c90792102c0358447068203ec155811b09350f261178a4108f615b41328e03086e0f24217849b068213ac7ae447b89ca06a21a0ca410ada121c07d849b09d63edc75088ed1c3503ee70181fb045633041e48b4f0799024e19f842b078606bc4538a4105060d0432a80fb08f6024c223806b085e38e44738e3288f70f0c52083410caa03ec19f80c7035e101c0f944378da224e2049c3c314820d0432a80fb067e031c0d78093085e07ca1e3c6db18d9024e1a0860d0c020f0c4538a410506024c44c88711ab60aac71e4093868219540d780930786290432688a7050600441e38e0b0cbe13cc2458dff055634c21e3c22f045621542f94341867e10ac1e180c7035e229c520828304ca380c0fd822f04560d040658415096a14f42838445086e1d241e38891081601ac22387d310aa1afc23c85f280d70cfc21583c3035e229c520828300d60aac6a888e71aad01ae205833f08560f0c0d788a700d6239c71c44479c760aac6ac43c7845e08ac4278821078d10de117822b0da21cfc42788211bdd10ae52080cb0f1d0d0619f80c7035e290421584450dca0d02215c5010a0e133420ac00d0add0d065208283114e06bc1e181fb1c06099420a83c9045608740bf839d0b36004c01f83410d5a0c2440e43419c0607ec3a587490d7e12d4318886111321ecc1a044158da21d2c25a8507079b11142bd43c9845e08ac4138857078f3b5c7698d5911da0aac71d43c384ca380c52088bd07860abc1e386531182185c30d886710b6141c01f874902fe004c3688185036635841ce8801104e0f221e3c3c3055e22f419f80c7035e09947018a41078e230442d87490216016c06586c1097e15b42438457138627347e98bc107971b2c0bf43c787860abc15588bd067e031c0d78e03148207ec117822b0cae0f1c27284eb011e15b422286e509363c344138857079315fc64f43c78c9e195c7ae8803078e31fc64c88ed19350f1e52081850fad0f0e19f80c714820994701824d049e0324065886700d21e3c15e8349085d0cfe0d788a714820a0c1328e03063222f419f8e8f049a219c46086530c9e35842758d3d1eb62c1219fc283114e0c6445e82ad05560abc20a885b1182195c329864f067e103c20581f1072600fc0098d6109d62bac1dc8b2c867f2b9459a818509d605fa18cc319055a0aac15783c316810c666a88b1105760adc6ab88ed1a5106be4538a41050609947018007063206bc19386d1067e2c4415d874b1aae1dfc2ac433f84ca380c15682af17021d2c3bf8782864f08bc1158857104e2e141568d588633001c1328e030c922304114860710b6093434782af03bf1e0c08541af914e09947018a410192032c341878f0f060c6408581df035e0aac430824c8633001c1328a41045e08ac065878301160c5642b88271d0e01ec68341df914e102c0f38315019201dc0ef8c42862b229c2058e390efe079c645808f1c3614fc03d8e0c8453219c6474093914e290414182651c06) (q (ReplayFast.packedGroup 6 0x12d429481a902fe088c11986fd05e60c240e2859b102d07160d4817f035a01f404981850cbe075463941ad80f6005408741a9914a01f403d8015006e1e6c141810f02721ce411186fd01260a6c6ac8d5111ba356a0ccc6490d1e181c0d6407d898a005403d807d021f0074039407d888a01ec00a80370f36229c14182230d9a1b8c14d8d391512194c45e804b0d7e1ec4460407b80fa1dfc0d4807b0332043c72285131cda197c24485fb0be6166c4528e8508fe19342ce861b030a0c5a0d4c10f0efe01ec0cc807d0a26147c7278527114e14042c88e67030a22f40bf410f8efe01f4087800d09ca39b2087c1d100f6066428685270efe00544178b6280f71dfc0d4800700f61a3c316847b00fa043c4e484130b85043e0d4800700f61a3c316862f0c0e11ec03e81c503a6043c46780cb106e2e020efc3bd000d043e7418b7f0a22148c7528e65021e003a0e9c27d000e00540f181d31d7a355460b82930bae3fbc111821f10ae3b520e9c27d11be233c0ef8c631aa6355c0e98fef109a200a0efc8df002a0a4c111821f040e074c65588571fdd074e46788df030a0efc3eb8dd508fe37420e2c01508f6071413e8d250526088407280cb1679071613e81e90532032c58541a9800e01ec347862d0c12181c03e801508161dfc0e2827d06620d2c68e81a91bc1071600381d31c0607120e9c873047107161d288710afe3af203dc6490c8e01ea0d4c293043e10ea0ccc77f00fa131473d418f861220fc2fc407d80fa024c25a8015114e1dfc14185010a06194c32a80d71aae32bc32f829b030a082c128407d802a01f403d877f09ca0a0c38c88bd1d3634fc517865f05363e44104839d005e3cea0aac2f301de1e8c60e83d8825326e44ec40d7914e1dfc768407d879201ee453877f09ca3a9a024c645088d005600a877b009201ec15982b5055201f420580d704c6065413f83351a3901f603d82a905620ad402480150ef6349413f826310e638dc42d889b0c02230203dc049002a00dc3bd807d00f604a432b865302aa0a0c06d80c082ab055415b82b9089e318a0aacd2518b2348415d80c1011e2c02094c07b00fa012400a877b032a23044328ced049a04a415c825f196904a6126825f197901ee03e8049002a00dc203840f0816037c06b8e7300f5035e2078407117a183432b86490ca6193c0f880c10506035c47588e502522b846338c6518be414c70585bb1a7504a614183bf030a0a3c0bf880309d6343206bc0c1161231840478d3c80fb012415682ab01ae103c205807d01ae102c25b40d7802a0ab415582af0ef6337459e825f00ee09841438c41019239ca03ec07b0cae19240f8407b832a230442d83ae8093229c00a877b009201ec15682a9035101ee03d88a7002a1dec15a82b11aae38e413f840b04c501ee06b80150ef600dc4538155031e0a0c13f8065049601ec57d871b00fa0984094407b914e005401b877b00f601e46828c2505720dac0688d03081623941c98d08831f08a465f415581b60aec1418d5682532e1c5888adf05060e4c0aa40d78092229c00a80370ef634e4742828304fe0ae415a82bb06d601947068cf516b639fc125840b11ca01dc7448393189503460f3807b168101264538015006e1dec14f80d704f20a0c13f80db0f06063c29e85531d4e2e04768863b0252306475f81d300921884068866912c6282a094c03701b6019429e80bf1ed200ac3bd87830aa63b4422784871dfa1b6c10c858713b23afc4b785d101de04a20c7c015006e035c14180db04f209fc0328efd0db61e0c25f88a70ef61c1c03984dd0a821db47688e67144e20ec0cc818f0b9a3afa0ccc065063a1b0c4368e390e460ac41258261070d063e25f803700ca3bf436d8707114e1dec26e876d144e20ec3978a5314ce28a47dd87830a823b445c084b509ee207c70587cd1ed219d405d81910336103c0e688f118a621cc3198a3281af229c00a80370ef6035c6ab811b8aa6150403940d7802a00dc3c188a7002a046c155877b055e38e476888e5055a035a08dc8a7002a1dec15782ab1c723b4447284bf0e0e13740108a2710761b1c38e40d78ef600dc383856d00d7121c63b4015843a01ac453827f002a1dfc06b81c502361834307818f05560abc14e8d2d081e066465783b9069e37d20c7c8a700d609fc00a80d7038a046c3bf822f045608746ab86250e7234b46ad88e511be35446ac80070c8e192c42a818e838b035c0e280150efe01ac13f88a703be32fc6ab8d39057608a603d8b1083bf035c0e280150efe229c15681a9855e2e04742807b1a09046e117877f03be06a422384b506323f8408d852d0451077e0ef84470632146c114ced1055e35420efc1df055a0abc5c085111d09077e6ab8d3905761444588411b9a620abc73340d7838a00543bf806b04fe229c45e811b01ae012c460861710b61d3c36881df09ba140c27e80211fb215d451485830cbe124c413857f13ee17820efc11b01ae230442d81c502160054117861b117a08b40c78073095a12cc0bf81b30ae90716035822f045a08ac10e883105620aa424140d7823622f400a877f00d609fc32b86490ca6063c06b82ad05520a742dc84df19f22d8c03d8e6c831f00543bf806b04fe229c0e2411b917a00543bf806b04fe229c08d86570ca6063c0e2c2af057603040398427030a) (ReplayFast.packedGroup 6 0x19413a814b00421db413c8ced0d4a2c8412a832d01de0bcc16a899d204e3d3c4d28d6b118e11f20a5c0650f62043426e804909ea047413a86db0c2e184c3068a29203e3eec6b58a171726382c480411d8db6229c08e40b38092043427a86db114e1374059811d93aa289c41d82528167043408e80b3009213d436d8031114e137430b86130c0e183400a814b12aa31b4003856f01b202ac2078181051e10fc14e414b8e1a012427a86db0062229c26e860d0a7e052c0ca829d054a0194590827905521ddc352813581de0bcc197813505a90aa645386db054a28a4143d01f1f7635ac14342a59e1e0a868208f0a853b0a74149414b8db600c445387b110d6052c1a1829d81de2aca0a5c40b029638e424c8e328297005421d83210652205c6d385fa8167012427a86db0062229c26e8607002a218442d885f053a21f44408c6d0816001c14f856f0e8a33b4059843b06420bcc1978d888167052c694825b016600fa14fc049002a036405680ab087e05ec0b5882c853b185c30384cb09b21dec742411d801a04363068049002a01cc08e887901b215842aa840f0302043413188a7051e10fc22088811392087c13f8295065230fa147cc8b1906321442d88e1191109f636d87f6823b01cc131827d023a0a3c149c06504e90a3e80f805f1ffa1da43d180311f150476131827d1f76407c453840b065e0a3c13f8f0f1ee226cc13683d5023a04840af428f8092098c0398487025e1b6c10c8287942e11f213ec98f136a0724032827505e60cbc13642758e1a0d0c73b426d914e102c3c08ddb07a5098e03984871e2a188c50e82538d8e132c383877b09d224ec39083430e260194548424b902a207440f85830bcd08e61798252845b1ca42fc422b800e382c6624229914e0f144ea421d8d8a1ee439741e98f4a0bd445282830db209d40ea41e7890e17e20f1c6df09d61c420eac6d91ac506de17a83d0833305f46a483d081af00bc016817e80f73b7404f404b9c161592024c04900f6035c2ba804b0062001c0cc8e0b006e229c3bf84df0db629940fd806501de0bcc31e81b705ae0b344ce8f4f13fa04cc0e9c4871ea906de01b86d11c161eac3f04199809201ec06b8575009600dc453877f09be1b6c0cc80ef05e61e8c53281fb00ca18f416a899d204e27ec4d280210ee62884463419994ca380a025c04900f6035c025891281af012c03d80d7033206443eb858305ea074a06bc0d7114a249c17781b70b06074e06b84df01ae1b7c45287a50ff2290c7cc8a4913f60ed40018c2f065e00dc3b941b780f6012c03a40d781ae012c024807b033209440c8859d0dd20c2c3eb4199806e0c3417c88a50092001c00a877f117a373c6ea879b003a1bf46ce8dd70a3e23746d587391bb1035e06b81990092001c63885fa835b03cc09d41998dbe012c024807b10920c8c66f8a491e9e1f340a7c0f3021f3da479b40d78466035c19188a50096012403d80150efe1e6c45e8dd505f2167403a40d7846622940248007002a035c3bf879b117a1b0c71c40d784660c844528049002a1dfc3cd88bd1baa3b5c17c87eb0b3a3b2a049c0cf01d62de458b87bf16ed012e0258665081e0124003807b002a229c00e879b00e608cc2208e33117a194c6118574809719942078049000e005402584410125012e025840f0092001c33280938efe38ba025c6650092001c1909047009201ec39e4049806e01ec02484dd00e60a9432f8015114e1dfc26f810f0096024c3728fd90b72035c46086070d1e078c41381d481af01ec02484df0efe005426e810f0096024c2dc88a70cbe035c76b868f088e209c3168b068127229c41288bd1dad012e03d804909be00f400a84dd021e01cc32f806f0b06402c7ec88bd1982035c191847b1525012601b804b03ce229c0a788bd0092066400781ac8093012c45e877f114e024c0a7865f00f600540db879b0092035c753888f09f61a3a0dbc77f00f61b8c37e87011f8e035c75381b70c9a111a024c04b117a024c368814f0cbe01ec00a85090f361ad435b80d71f8e01243a3404b914e024c03d814f007a00540bf87ab1fb216e4025900b0d1e111c31681d3006e240403788010efe1e6c0db41e78126053c03d881f104a1eac2dc804b0d1e18b401b8900809701ec0a785b901261eac37288a7088a197c00a80370e6a09fc0ea879b04460a546a88a8d009507563bf8037156e035c025c04b1e19024e453882700f6053c01e81d502fe402c049800f00de3aa42f882f31b65024e03d85b91fb21b9441384450cbe005404981e310022f6c06b41e38efe00dc00a8ab91da63b3c404804b0f361be435f40938efe01cc413801501261a3c30388c1036e1e6c37e857f1d810756413814f109a066400788bd035b124c73441998cbe3a740cc8ea8829f00540a781d5104e124432f877f035a397c5ed8e5c835b1dfc413865f035a007476741d58cbe12440a7801503aa1dfc3cd8e5d00223a6a0eac14f0922197c0ea86fd0e021dfc72e41d58922197c0ea88251d3a004472f41d58d9e124432f87ab0dc207540398aa715521afc25c830283ab197c00886ff0efe3a6a0a7c14f016e01ca0e9c7ab0d9e20d47a441ad8e02215c11884b080f706b4280807a83a30cb419a832f1c9907162cf85648353001c150407d800e17ca03dc07b002a1e6c03d81ad00fa))) (q (ReplayFast.packedGroup 6 0x33b470381fb114e012400a826d0d521ab436686d3050e115c22c84bf0afe27240038779097a04cc039849b094e3edc498890f03f21cf431e828d046e0b840828e73070a103c66880d102aa3cf47b4820d198904ce0068132850f04443648183114e0124243828f09ba04cc22d84bf13921de42a58021145228bc51889f11f220a1c02d86cb05562a04156817e855706d45094287809213d4245804909e20aac143413389ba01242bf8007054213d414984f709e20aac143861d1f9a29242248f4f0b0604cc2ca42ab899e1482150c00700b606d450989591f761da45fd8250850f012414984f70e7a18747e6888d202509b6088812d0d92060c13588a7009218a43a484bf0a820a3c22b41838e163bec0e4412d914e012436888910c5204a40ca812d0aa601ca096c8bd05ea229c088843704d60cd40e4827f131e3dc44f889b3055a1fc41e8800708a104a645388910da218a402484dd0a8210dc129826a822304443d1812911221b443cf8fae82531e943d1811100460764197840b114e04a4243848b000e382c03984dd03060afc0968cc48307121c3d187a500b60a0c06b8d4303060afa0ecce0303f60f32094c8a708161e9405986a500920054138812900e613dc4608dff08760aac1908d7105863672094c6a5114e09c408880231c060cbc20587a30da21e9405987a70f521a8c34f8049002a0044094826d087e04b40d180c70ac215543a3874b10da09541bd89a5135226ac4d68fd30c46253c4c0845908ae01fc31384c10002017423584690c8226144f7858f0cc617040ec412d85e60cbc23e81470259068e0118065114e0cbc2058f69017a058c0d188c11bcd09b6011832f02221e94351804901b206dc179826d050e26d2094c023065e04443d187a50d4601240b580d9036e0bcc23e8d6b025209b2138c283033713ac7d4408f811e26ea088c6a30d4a0444130887309961f141508f12822304443d286a50d3e132c0cd827102fe3f043118a1d0ef61c82138c4cb0f4a1a8c352869f009203bc3fb877b04e21c841588a191fa635aa0f3c05b0d95066e26581110d46066c50c8a1d14a6188c78a84870451066e3d287a31c16001c352869f0e4a1c8446d88e111c638c46808383072a37cc1638d80823b001c0f341118f461e9435186a50d3e0ba40888e0b055e1282088c7a304be09543d286a30d4a1a7c08e800301de05fc7e0848b13863f4c234846b09ba160c039817f1f82270c5298fd31782358c0328f6904f20d640888835095d047612f82550092229c13882af00ca0ac47e0848b13863f4c529821913aa358c7b484dd04f233b406286ab0336068c08e42b1825e05fa157c86d09961dec5f18c77054328642438a530451079e0f38f148223229c4ea8d6309ba09e467680c503460442138c05b0506035c5528d628167186c05941b780ca396a011c25b004626947ca8d5c8047102c02f832f04e2008c4538f0f054209fc8018f7102fe26cc0db40238d4a23ec7b889b30f3e1a8c12d832f118e102c02f88a70fee0a8413f86d100461e043f18105058621b40b4837e855b229417a88250fe109c6205825b065e231c1ab898f203e3e1c011869f13e21b0434d810502d20dec43687e30fca1eac40f8e208047096c205801505560bac13880228553132c22d42a184fe0bcc19a903b03810a564538049002a1bfc2a987951c0618a2129c05f05420702119c7790ef6380c135874883f3380c16041db8f5620e4171411d823a06563d58fae823b1eac154840b0166229c460832f0692379a059c0150c1a184c30b87b1016605fc08e81db0466102c45386db04a62e4c36882a9055a1c342418331052a06540fc86e71e190ab63d881db0466184c3068617023a229c059817f0db6094c5c986d10552102c00a832f04c6065439a86e101e63c6c0138029046e20e47a442a9802a10ec15588390fb906564538a9b032a2a7a131cf690dce0c1c146821084a7098c12984dd1432294c4ea4233816605fc45381db10fe04743d8823304fa3efa119c6170c26181c3068065052628cc13182530ef609e426e8a1914a600820edc11d016605fc36d86c9055208cc14982530e0e076a119c17f002a102c438832f05b60ab421d843f055608c41198903095e122c2bf8d6c855b229c30682ad032a216c6f242ad9c7a21846f342ab802a261a154d00702fd0a66003859f0be5047602d80d7016605fc30b86130c0e1834024811d05320ab425f82830a0e13ac154877912aa0aac6368bc1000e27642b5895f1dd90ab6059817f114e0a0c27582ab1f522f0434e89d11382115a155c17f0c1a185c283828e855305fc14188a7051e3eda14cc17f0c2e181c306801509961364141850709d61dec6998e6d0536088c3ca411d8166038e36d817e816702cc08e80e2851f121c039411d830a016c06b82830db6047413ac4dd04e9047602d80d700e603bc0248935132a263c4e681c91761038e453811d0dca111405981850c1a06cc024801505060a3c15484dd05321fdc1e180e30e1a3c342bf8c5c8553016c024828f09ba01cc152cbb1053b1b2c4e6428f8506061402d80d704eb1f0404f414b8d96276208ec0b3030a18340d98617002a141c275828318b60a6c10382f318dd04362758ff88167043426e88a701661de4532810d09ba012427a80b3023a1c343bc86db114e) (q (ReplayFast.packedGroup 6 0x188c38386c703161b6418941b5800e07bc0fa817d1ead04a61748f7a80470cd409640158252008c0968129002a26b4205826110e6085a00ac1290816068c02d8f910432098443982830e0e1dec0718a29144e407c4d3883b036a00541bd872309ba01e404c42198252008c09641d580b603240b589ba825304a44ce901113f607540f4c1c9025907560d1828301c5062e0bf8f151f82121c0038e0b0b3e17e2094c111114e005426e818b025a04a4129418b802a004426e81a30506229c38380e3145e3e444ba818b02fe0afc138418b945e3e4451489f10506044402486d9185e0ab40018a12802b068c14188a702220054096870701c628a44f881d505ea1b6415687f9031607a20eac17f051e09c200ac1a3050607244c7904b146200540ea827d02fd00564f88fbb0346044400a8129051e1acc5e0817f055a0942106cf1513861b1c10641a38222068c363813500e6121c78a89c3041b1c1c100905f04131b640bf41a38da204b400a80230d6e3e2209fc70720bd04d6088804909ba13d445387070ef61b6c35c412d9c060052086c5430975038e6b181d501c502e61c2839b007d02563648827205e2a0200ac111009204d404a817f01de0bcc00a896b133a3ff416a81fb056202ce31e802d081a004c805839c802b02cc34d8135012a05fc00a812d009217f4808895b1c4a072413582b1176233b402d8185078a027a059c0150171025600a86db0171005609a812d027e0bcc0bf86db025a04fc17982ef026a02cc104887105b6008c197840b114e044400a81a3040a0b4c0018005021a269c463837904aa01dc676809502763da47a3829b1d1d02560be8095032104360bf89d112ae07343eb807502fa04320e6c17f0b06167c245846a834704d4096813f05e605fc177832f0816229c4ce90271f3217f44d289b3118e095467683d51502418a09fc32f137e409c7cc89a51366231c5108780826b04b417a86d9111a290c50480b8825b04440248129025a0cbc011813f136a04d417a88bd0f020a0c0d187db025d068e011832f0f020a0c03288a708160f4c0be8279039a3da4303861b01760a7c0624135827e26d40888129025a008c197840b114e02cc0ec81a3041226747a78135039a0bbc106817d03220a0c1ea420d8fae160c2cf80f3091604ec015846a84130cbc20588a7002a10fc0b5820911821804307834902f630e2104c32f0816005421f816b1bce296c62141cd80460cbc20588a7009200543c083d304f20a0c0be80651ed22c8406280bb14b613dc06c88c1087e05ac6214135865e102c453811100920bcc09a8f8d00620f4c13c828301b205f406084dd00220afc23441a3822204a4096832f1efa0444094812d0da207b4245832f040a02cc09f89b512b2229c00a81a300b60a0c27580d7013e2ab40be813b0fae3d1c2d5829b118235140088d3083470444094812d0da207b419782050f5604fc4d4840b043e082209fc111025204b401181fb08161b444538049002a407c7dd89f1027e07343d580b303da122c5e082190446004463581b70876198c10681a3186a21e454e42239782102c4538049002a01cc49984f70b06230403a843f1bfd087e24580b30816229c0248015106a20e421d820d002213dc4608dfe841b01cc0d18055095d08267b486d112021f8443682d706f20b3c0b58f3883db1eac0038e0b1f0a331416b8a54839b044417a87f10ff20ab40c5c81f0b06159209fc1110092076417a87f10ff20ab440f8583000e04ce24d85f882531b6436d81d902fe04260e480d1a01e3ff205cc0d113863e540e4826b01721b444488129086e0a5403940b9809203444e18f95039207ec813898b0222042405c80ef05e6223416a813f0c7a016449640b9821203444e18fd31f2a07241358ced13623f24813898b0266121c14784dd03160734487873d1ed202e4446872c839b012450981b5800630bc06b418b84d633b40248015065a07440fc820b055504ce135818b111a04cc0bf832d178207e20c5c0f300920bbc39e826d08b904ce453888d07a2167c0bf840f178201d2084c8a701a2270c7e98f95039209ac67686c903f617f451e89c113ea26c4813898b14a604442bf8827055a1f243e7886d05ae04cc079817f09162f04084890f00ca3da426e8933017218f40108583028a238c6704133822203bc1798f8f1ce60c3c16a410983f6229c024817f178201940db863d081e198c1e883d50bc217a42c1905a820b011c16a40d1825a04443648183026601241358ced041a0734082845b01a22204084800d09ba229c02480150536082c111821f040e08240c58a81104e215c27988c11d81062e02d81b5142625647dd876904a2062c0a840d1910209ac453804909ea13dc48781f9015a02e424588c107260e1c0688007081e07b2082c00d09ba0444364818304d633b42bf8109020a012400a820b054104261358fad049a006c0058393071a0422105c20b05350736024812d02221b240c1826b19da04cc106800d09ba224c4408e0708b215fc0e6826d054213cc27786b508f227fa0e6c007110209ac453804909ee243c0fc88c1015a02e41c98e63169a311c0e681ec841b1b24147845900e615fc24d826d04190a1e369802903ed09b62758bc1005e27644af8a12841b09ac082c1f907260e340824133822204b4364818304d6) (ReplayFast.packedGroup 6 0x166c1ce866f008600dc24d818e800306dc0008007026e005441985f4833300540db8833152d00060db801510662a5c09b81ed053601d4204832f04f63da424586db011e1c1c363900d13663f042658717043209840b589cd0c46000412389af143a11a404383750e42031c161875d00b206641e9429ba046023a09bc583002a06dc419808f026e167c15581d3090e1b6c4ae82b6826f04dc2458f67011d09ee80e808e826f023c81181ed00ca122c2c18015036e20cc0478f6900a6203c09b82ff1f82270c7e9893300e63fec05e803701b2157c2b08929124210e444341ed836e035c13d89d912de07b42c1840d002a062a0f6c08f04f627447dd8a291f3227040db801510661c1c36d84eb05061ddc45084311e3e3f040f6427b836e035c00a88330db613ac5e0846d090e160c24585f6840f0bd43d287f91492292c5218f4f04f506de17a87a5011e00540db803711521b641038f4f04161fe45258a4304f725b47cc8ca90f9a3ff4097420b8b0616242c58007108604ca103c6d9115206dc07782f50f4a00544ce8a49185e1fc4197881f152d07063fc87f10b06161440f8564836f1b64454808f0e0e0bd43d286c71f3e268c52189c30ff21fc410685830b92207c08e41398d8e1a9a047c0151106023c4ce827b02720b843d282f5038104e63688015065a0cd4197830b036e07ec7018fb3111607e431e81d10f1a032c00f820b05363c34110820711520bd40728b1f02722ca2155c02b00620e7213dc08f1492005440f8833043722a436c81e18f4a387a0e0c2cf05ae12820dbc335065e09aa050c6030941023e80881c9002a023c42188830da209ec0e08f4f01421f345208015011e210c00388830da2078426e84df1d723ecc0db892b08720c9425041e19e9e028400a808f1086001c0f084870a89078600a884303a7001c2fd40a18382023c2ba803d03a60bd44548a4100ca380c00a884313f617f444181e100e613ec27a84c504361de401082791e8a2c8415a80a11b560c34128421b800e005444186d108e61d1c462860712e507862ba86d9007a001c243800f0936128c210869d0eee1db413c8779017e031449580eb03c1074e3d28015011e210c44184dd01421284128848505ae105c33541c1811e00540e081d90506380c047895b00b6074c27280cb076e3de404d859d18f9074e00a808f1086001c44186d11d72126c239874700e60aac32984cd099e02947a441c19086001c7a7802f09d62f0436d81d308d9023e00a88830da2023c10d82f301de1b643d28589145a292c521896d1f3232a47fe8a8b05a9023e16f801511061b4417088a90db21e9417a8303060e0c2c1e284dd05ea1e944548445129e404400a8a43149a3e644dc82d5059e00140e08e03061e0b0414184e507a20f6475c8367011d0b0670180f305ea111400a82c11e360c5475c81b70e8e05ac7b0431581e6013c3958a71021d0c3e0798fb3111613943c3872b1e350c2e00a832d066a0cbc7d9826b09ca07e2181c2e105ea1e9436c88a9002a0c0c183c7f90fe2094c40f867286071b444fd82e111522f5417e832f1c06005444182f50f4a0b7c7bb894f148629347cc89b9185e0b3c079800505ae0c0c3a38749097e0954042808302d20d9c06383d107a6040413c828302fa2432181c9fb05c2005436c88a90bfa1de475c876d09261a7421042fd9c060054445826b0ef233b401042df9e9e1b44170858505be122c6cf42df8db63d3c808801509be0adc000846303820b7c7d942e38db635aa170c7ab002a0b8a120c10d0175014e2c1818b02fe1b6c24582e11f82270c7e9846b12660004039817f09163da4079810f04320ba478f82410d5e1b3c4288053095d0b8e4198474831705fc36d88330f56160c06b84eb08da27444e0818b08e90b8641987ab08e90b1e243848b09260ae2160c25504b609841b280651c06366215ec4dd09ea122c7e142bb8d922a0478082b989ea01ca15bc46d119a11aa15ac65317510ace36d8cf2819b05f40c980cd012d050602d802f027605040be81930b06032477942af80b613ac0178501019601cc2438bc113a227644a5895f00fe0bf404c41fd8da607f43a4874b10da12fc79042ad8dbe00bc23542ab8c1e186c462429f8106020412a81690751094e2c18252852b1b5c36f825084fb017c2bb42438e1609fc12142718d923132136c0c902d63c1a129c5851ac908a612a8e8e844700bc636421f82fe035c1e3421984c205ac2bb42178dbe16147bf90211501082624d87a110461b247de8f0083d32f0479f82c88207409408141a3819a040a09ac0cb09ca0a045b2855b1a8104b61ba837b05ae21b43ee411189ea1fb2071c6a10d4a1fc2011c2730c46132c7724015802a044436480e3025a008c02f8183200a0822071c01510de1c1c3bd84cb18ee1cbc2438a1900e6294c26e877b002a1b144538021050604d204ac57f012901262c3807c802b005417980ef022201244538023141e1c1c3bd80e312b226d450e8a29034604bc02d802d030a0a0c7e58f3507ae1dbc73982e9080e1a6c26588be83470124088801505e6229c0778023141e1c1c0718a290db608a4243871681c703bc80f8fbb13e20b4416b80d10db6272c18987ab0d8235ac7c240d1825e016c01689348047044409680d103d1005608881a3002a008c14180e31452))))) (q (q (q (ReplayFast.packedGroup 6 0x60c0a240399c061b44448826b046620a47db401d8046007400b8015007200c41718587204627444ec8fd31382269c4f98a810da20c440fd80411c061f9c0548fc507e20f7c0a380d9073203043fd8019001a1e0c0c18e4100e22d1a054c6d10f56005c00a81fb0082380c3c587e71b160cb41f8809101b20e640608019001a060c5ee40919fe605ac208881f02590176182904480733da400b801503420c140d64023802e0054011859f06aa167c00b8015060a035c5e084eb036d008e36d80310072008c23489d113b227044d3895f1e2a151c1888017002a1e2c3f3816b1b161044077832d0f8e1ca43d586d10259008e01c801d002e005426e84eb00e60174002805f0082024438380228123005c00a804109ba01cc0038e030f161f9c0e38411065a0fc41ef8729018215840488761067e349a048c41102d638d46208e2f11ba05ec31a8e3680bb005c00a84eb09ba00e400e805d0e0a1c2c38387550ece336402087e708220fc41ef8d25097a030202ec017002a137403984eb007200c402e804100461e2c3f3816b1b161da41f8894d1df1008e00a877b0d8e055c011405d802e1374039805d0ef61b1c12f802280bb00c480087ab1c163c94077815e8073001c00e8017002a00e426e84eb01b2065c18e80c0807300c400e86db08d227444e08f1500ba12fc22b86c10d921eac70587e11e9200e4448405d8062005c00a86db08d23eec5148007003a2284055861f062e03640cb822d001a024457380a900ba2d2431f86691406083c0c4431780621b6c5e240ab8062005c00a86db08d23eec51489d9000e007445080ab001a079c116c0d9032e15ac06087791dfd02ae01886db08d227444e08f1513b2001c00e81e701b215bc3bc8017002a01cc7dd8a29000e007436d88b7114200843b682790e0a1c2c0e380a9000a016402d8fad164213c4196848f045902a64ec80311f89024601886db08d23eec51489d11382276400e88a1018e15bc3bc876d0d3a115c0388fc4803b005c00a88b909be007427e8605096a02a404880cf098a12240068e430cbe1e4416289d11f7627045148a828123005c00a877f012202ac33283170f2102ae2448091003a005c00a850109be1dfc36d853913ba3f4c234865d0951024600e8017002a140445c84fd0c0a02a418c80ab09be1dfc36d865f092214e44ee8fd30122119418290388633007400b8015117213f425a8319098a2d5218cc017002a197c33283190f210c761f387fa86331dfc18bc4c50912091200ec017002a01cc24384df0efe228426289d3016e00740038e9b0cca1e4412282c501963eec6f58a291dfd0c0e3bf84e500410b7e26e84e5078506ce36d82de8307203440486be82ab167c19c409f808e0b1200bc8b3060605540d980d700b60c5c00b84870d9215fc22c8fc51399005e4598303002e05540d9818500b6035c141807309ba027c0c18958862f061402d80d705061b2418b827584ea01ca18bc05b090e01ec1fd849a80f713ac03d41b3836615d436d81550556141400b830311660c5600382a3133a3d3c4d082b680af129c02b430f869a0b12185c6c90e0e132c43a904c85ff3ae444484cf0e8d06ce0aa8017060622cc364857f058e11644e190270545060e80f82a282ab005c18188b3114205fc0aa8183021f3da436d82db065e1e8c07986c909162a044e18fd3204e26c482f82cf05a60bbc001810f18da11ac20487670b060f540be814483073da4197859f0e7a285c10a80751f3205f420484da82ab05fc18184eb043e0c1a07dce730759005e18188b11166228417f8505000e03ec0bf839d0b3615d40c08013002e0a0c0aa85f90c7a00dc24d40fb8f46141400386c90db6060c18380ef05e600c40c0830d1c0609ac1858e0709d603ec0d980c701920fda186c0310db61c1c38b8139090e25ac82e430b9c0609ac60d8ced02a90606003817d030205ca183c50503890bfe18188b3114215fc185830705fe122c540880313863f4c5e082e3063d0c2e18187a30afe1b244598583061605fc07782f3061a035c02d8ca90b6e259a186c17f01de0b1c22c89c31f2a409c0e482d5056200dc60d430b8b060c0c3d1857f0d9222cc36d848b150208040c18c2913863b0c701826b09ba13ac26f8fd31c0e230c75c82e31392169426788ac85ff1e8c2bf86c9060e1b6c2458a810402060c4e18e0304d63f4c5298ced17820b8c3a88a4101e6098c44586a90d5a1abc36688191e360bfc01386d3046d0c1e364817f1fb23584077828301ae016c0c28013002e26540aa89cd055218f2181c00111650b862438bc085bf13ac3bb42c39d720e9a160c0070a0a248214dc00710da21bc45990088533018482c427b890e01140cc42198a8e3f5465341ed800e112a022c05b00e6137400380d70d921da43658959147e151c0f68f73000e01142a441ed883a39cc2c681ef018e3daa0ccc199090e0a620dbc9d912be286a0ccc48b02fd04de3548638800306640478037011e00040db817f03da160c363832f05e600544198707026e035c0c28ca9050612344b58969143e26d41ec83cf1142101c204836906ca1a3438f8779125104de00081b7026e023c15882c71ecd07b619781b7000205fc17980ef0dca023c7ec89db006e0a0c0c283d9136a26dc808866701a104de0db800102fe1b940478015000e) (q (ReplayFast.packedGroup 6 0xbc44a585b712be188404e814d01e20d442c0419d81ea023c11587a501e6059c26e801103a6207c4238369005600bc52081a100ae15e2089c0f5011e08ac3d2807d090e0d54017822b052a228c2758bc1036e3d3c1778a49038103d624d808d8b3a01f201dc08f0da2380c01d81d9025e1e9402d80b101be2924526808d129e1b2c034819d068a075407a40df91461b6441282590fe2160c2c482ef0fe5023601d81d91c06023c368812f0162228c02d844502ce07ec5248a4d129e1b2c0ea8f77144a16a42d18113011a127437180730d7e13bc3d6844c811b3ddc104808d01be3b9a0b3c26905d60a1a089c7830d06255427781b28163016c3c484bd06d61b64451808d01de00b42db8bb8811b20940798f770162064c104835d03e6251c1f08cb1170a02346ac40b1904a0324331841116762dec5bb83e906b900ee047848b00761e94412833f022616141fe80b11265044e01d848b0b0a1e9415680b19e9e292412c403b8f56122c04786d11c0607ec055806514820a943f38bb300820cb4134805d0b0e0b8c4ec8fd3135e27cc04880d9032e0c7c05d8019006600ec0588f0c8157122c5e089d113b227044a5895f070a059c54083050da2062c0898387107202741048009015638140fb409d805e02721c3c7ab02261b443f0418b9066062c0e5438589d61b6c1118000803b00bc00e42678916099a1c1c05f14dd0dfe2bf847086f715fc4c8424b802e092a0c7c007031d0de600b857086db3cec50940ab811e02aa10cc02d0431033606681a082a7054c00b43698dbe15ca16ec7a505b90d9e0178ef280f700bc03d404f816e013a12ec04104b90d96335859a86b31b7c48e4357850214ba1a7c02d0919096636c8258869b016c7e5434b8b161bd21a1c02d17e1044636c8a2c81eb03d40884181802a0602029c0530b3d08260798d9a825f04bc15884f507fa22a417a80730db208240004225802a08920aec15d0f550cfe3d288fc8663032c6f541498dbe052215fc487057d0ca60038472864f00b42a3431f802e100a07bc0f708910a8e15180008583005c16042b5856a005a18ec733000d0c661ac8072862f005c32143119c06243a170ce031f590b7e5a28006854b09846c5428594020002129c9bf000108ce00b881c845b005c5f4421d802e205209bc017026d083e2c4825283db005c21841b38e2a0f020d8c4f11185062600b881682cf016c245814b82962f02099c9cd13b2122427088528227044c02d80d702ce04cc7e289d913ce28fc0c4816d0efe0b1426280cb03b209ec29a418985c607640c1c6c9092d05b602d80d71f8a27640b68e0b03b20b840d8416d81ae016c7e289d9008a09ec5e0849a8267035c09941678226035c27584e5078a0454099c0ef1ddd045602d82a48227035c0bf830501e613ac01c848b043e2f0417582e513a227647b8894b12be3bac055809d1b3502ae70181fb003200d47a38f0d0dc208dc13282851d1d027627586db01e6016c0648ca70132095413c8e8f028100e60bf84eb060a035c2cf81b703322f0200ec6db09d611b44a29038802f02ac01c87ab003a005c4508115006e04cc792881f1002044c04e8fd88267005c00a80390f56007422286e5022a00dc39a8971131e407c311805f0da202ac249817f01de1da421080d702260db45554115802e005401c80ab0f5600740bf88b9022a00ac06b8d6120160ecc27a82b1058e20047b386d11e4a230c6c589710666263c7ca89f7134a02440cb80d9017a018c5c98900822b00e400e817f01de02ac3d581151fb20ac4163880102be3d9c7924115807200740bf8017002a03bc02d892d126a270c50c8959131e0454174812d01f6151c7e584dd05022ec4039412d9122132c3638be2822b00e43d5801d0dca111400b897103b23c14274411182da059a055c0390f5600740bf86e5088a005c45080070aea166c70582ab05be04cc01b877f01961d3439a4039803a00e42ba817f01de005c00a804504f61a1c24d40398222005c41380ab022600e400a88a109ca0274438806b14ce29ac52990511e2e1522088c01701560054413801d02fe17c47ec88010222065c09688270afe36f408a8c9e825b209c2bf8bfe8227005c00a801d02fe00ac06b8d610be22004088819702262e3c0908bba822704640898c748223197c23d8147181d02763bf80cb09ca1d34701826b1052027418140ab802e209c3d1801d02fe00542bf80ab01ae016c08889c3146e1b243b48f010f9e1f244ac898f078a0b5c43685470a9203ee3dd841d01f50446055805b01ae00740bf80ef125902ae01c857f002e209c00e817f002a22e445b8fd90766044427a82b10b06121c46186c91e02270c4e08f9513ea25c42f08ff3205219641c5406b8efe197c4774039802e21bc03580150ef61c1c63b80390afe09ea035c0170ef61c1c01b801d00d60442054c70b050206ca038c0ef1de100e6265821c803b0074243848b03da0074243848b03a5008e3d18a3a803f0d143f3401d8db62284011801d178213ac11189d113b23eec4e08a291f82079c00f870b0745007e00b80151782274406b80f313b2257c2758945060a1b444a588a103f6380c01c801f01520fbc1278255194e366c03887d6815307ec0798017002a0c1401f8b2104aa329c6cd887700e300640c1401f802e00541828013003e) (ReplayFast.packedGroup 6 0x1662528043908e074a012c77917563ae2005c043002a3ae404781fb0d9201644e185fd1fa6409c51e800b09160b8c3d18069111609ac761837b0d5e1b4c3668bc100ca29041888c1b1ed20a340fc8783040a009401384af046e01cc21682b51fad002e00a8eb900d23b0c160800b04f2001c02c89c3204e010c00a8eb9050a222c1358ec30da61b3408584bf013a290402b828d1b7102764e6824713863f2400a802f00b63e0427384330369002e02c89cd048e270c81380151d72023c70187a303a201a4102826b1d860b8418882c10216002c17a84bf059e139c7d8405980860054047805900d23ae47618a8105810166053881f00b2023c36480151d7201a41358ec3021612fc04e8456814f029c034826a814f01a404786c900b2010c36f87a1002a3ae47018e071d86042c25f84cd099e115c243807309ba0bd405389051492153c7a7807d0b06165415b861d005e0a4a02cc0431502023a021c0590936010c04786c90afe043c047804300b2126c41186c9002a3ae444586a91152083c78082f519ce270a02cc08f0d92010c3d0812f002a3ae4034888b04d63b0c354805b021612fc03982f509ba0a0c45486d900b2116c2bf82a080b3270c4e6898b0d961fe42c18d648087380c09780591ac2004c0218115065a038208ac03f13c62c8202cc12f02fe035c2c1808f03f61e8c0778ca9047225ac31e80590cb5038608a817f025e023c07085830f4608e208ac01500d23eca070cd61008600540bf81ed026e20f4184406980761b243d182db00d204bc070857f021e05fc15182f301de0d3c4cf902712da28dc09385cb0f9d043e16d87a3104640b414240e18936038417a828511521b644ce90570d4e293407183650245038600a817f0a0a0e742cd8043031e062204ec48703a501a600a8069013a141401d86db038a00c418a409d80d200ec1429057149a0384243809c81c31e8c17a80a701bb207c0e940a78dbe06a43fa409d850a415c5269027146e26742fe86df05ea0b6c3d186c908b2115c25f809d04aa029c3de88a903c1029e1429027146e26944ce8f4f000e0cbc16d87a30f960ddc1be881f080e10240b4856503ea160c15680d8813b005475c86c9021621b43e5881f0aca160c80c4069807601a417a821680d3122c197803b05b61e8c3648a810156270c36d902720be2504169810f00061d8c636404d809a21b4063803b00d20a943f380d90f460b6c196816b06fa26944d59027129e37041694069809a21ec444886d018e3ae401d8e0300b6027416d80a700d2003426e82db0f46016c01780dd01c228dc8138fc9128a026413c82150fae004c1778b21065a0b3a070c6c90f961f4440f857f0bed029e06380730aaa029a06ec2db0f461b2426e800d01ba28f43e587d1103e15fc0e940dd8b0600bc2fe8f4f15021974236829504f501a6006803b0f461b244368e0303f6111427784f302fe1b64046857f10461f2451b8a3d1316268c4a780d50b06168c23c87ef0f6a18743a986bf00d20d146f88741034903567bb8d5f144a1aa40ea40a79d72380c0398f6f090e029c237817e814f1e8c36486db005e13ac234822313a227644e2895f0f96026440f82790aca071c2cc85950c39027602d803b005a027416d82dd022a02ac0b6409d9d7201cc26e8543013a00b402d803b0d920b6c16e86cb002e011451f844306fd027601681bc809b3ae401d809d00e613742a1810b04aa099405389211256052c1f1842907d2013406a82190359029e75c854302160954701874703fe137401d80a70462037401380d5043203cc28c40a7903e3ae42a1810b04ca380c3a386cd03fe1aa426e803b05b606740a682c1109608dc07084f5014e24145f2821081c3016c070836117ca3d1c104414d8d920dfc0258a3f09160b1c02d80e10d962f940a6419d89ba02b4145805b01c208dc191883d10961b641b08223029b3ddc104409d9d72380c24380550aaa1d1c08581ff0df609940a5881f013a012c1458f9a82972484495842907be03843f3409d9c063ae408582650e8e1bec0ff86a9090e207c02582c10936212c19f823717ca2962025c6c90afe14941bf403b9c0600ec75c8883074a1e0c0868e030da2023c01d81dd04aa3ae444183a5097e0274078814b1486274417f84cd009603a4653894d0c4605320a9c5d90b9e11520a6c08f01d203240b580f31c06220c1d284bf029a05ec0ac820303161e9436c81531eee122c5e04153811e04ec5eb83f5103e12aa0a6cabb15ae176c2e884548297016c75c894b03aa020c346838e81e3019402081a11ed2090204eceb90da2380c17f8883074a133402581dd04aa023c04e80f10916052c3f38783065a12ac0a488328297016c0a540f181de12fc0ec812f01a21b6402d802d129a1e0c2db8083018e2ee204ec8a1002e249c3d2820b05ee1b6409780f10ff1012e441808f1c06001c1948843125622d423a83e7038e029201dc09d0076012c26e801103a6207c70587a505ee1b6445189050fe204bc078c1e71499012e04e803b00e63dbc24d86db01e2012c089c8a3124d03c6018808f01de1b4470185830bde0adc4e88f990b6e016c00f825d0f56164c2cb8b931e91027601d8007011e08ac3d280f50226160c2cc88a3033a01cc1fe828f0bde00bc02d84eb055a054c81989d113b22fdc7508e9105de))) (q (ReplayFast.packedGroup 6 0x2c7018871104200543d084e50db2228c3bf804b11e20a5c0358407082219640c981f303de05a4023800301da14740ba850106d20abc1a58225006a3adc0b240479042139436c88a30efe012c16d87a100ba0134017836905de160c02340779c0609ac36e405d8efe228c36c8821002a1e8416d8871009623c40358411009a16742ff404d932e1fc2025ca6714d6294c82883dd0ed9011e3bf801510e223c42088a98803b003441080150f42002c13c804109ca1b644518303145228bc4f88f910fe21fbc79d809b05de0bdc2c1802b02fa050a00dc02d030a0be4098896f149a0442006c00b001a139402d801b008e0034005801d033205fc27080cb0efe2f0401c8fd30cbe1cc2023c00b001a032c00e80d7002e1394023817f060a159c28082b300e62764081895f032610a42768f3a808f002c00684e500b6006a01fc2d705b6012a00ec7a3001a035c00581fb050600740bf80ef05e6139479d8959203e25a405982d4803b002c00684e10506035c79d89591f76140414789fc801b00342ba817f00161e8c077803f003a0bcc60d804d05a900fe006817f01de1e8c2ba803f18360bcc16a899d0bfa3444005403f8f4600342ba817f00ca002c03b8ee0801b00fc006801d80ca0b6c770400d802a00fc00e800b0f460b6c60d800d05e60b140778104801b0194170826b0016003405b805c801b03cc7b48ec300ca0b8400584df03f61414160859f0bee1e1c10a800d09ae2ac4057403f807e011c079815500d3005418340478016011c16289d11f320bcc165404780ca002c77087a3013e01a201fc01d0f461b24295401d803a011c7018cd918361e8c01f80ef05e60b544ce8f4f0bfa002c1628d110ae9011e16d801d008e15d401f800b0f4601de026806981de2954539404d86362672023c03f003a002c02384df0db61e8c16d8c1b0912234a023c03f003a002c3f387a301de0b6c196809f05a500fe00e8065103e005c005817f007e0c14770801f176601041fe81a103120b6c1348f4b0b56167c27e88270c0a3f74214831d05da05ec0b58661185900fe005817f003a0134023826b007e017603980ad00e612242ae84c519ca2d0c03b80cf1ce6311201fc01d00ca380c023826b007e0054761800b02fe207c00b80f3016e001c16089250f0e02e41c084d70201011e0bf801d0016137c36d86c909123c2403a814f0b060bbc232804704a5013600a801d1ed205fc032881f002e002c70183111642013402e860d0c0e185c43084fd124a084c0e7405d8692058c307861909fa0312026c01d00ca380c127826906220b6c00a82631482207c00b800b00ba01a40e7804d0d9a1b84006870280d3033c21c8231064a03ac58c8afd0ebe2c6a02ec2db002a207c3c38915123e0134067843904620c8419280eb157a062404985dd0b3d01367b48191086a034c05d401d801600740bf84e101ae207c00b80cb00b61404026827905060664182803900e62f0441389d912be040c0668460809b05fc27080d71e7625647dd82b30389007602d800b09ca006e00580cb01de035c26286c90ed21b2c3ff894d1ca604cc249808304f208a41ce400b9c06002c00d801d04d60cec66c805b1dc2004c71f803b009a035c034876900ba2564413839d09d60db2034c04d1c06002c00e826b007633640bf806909d6087a02ec7a30d921b2c3b48a3f12b20d3420e8e7307520ebc16b886d0f950136701800b003a09ac01d86c919b2016c00d86d911462084026802d0d96008c17b8a4d01c50136005801b1c06007466c833b04d60934770801300761b6445187a3009a29247a783f30b060174771859c80bb27ec2fe800b0036380c00e8cd900b60cec135824d1dc2004c01d86d91146017441087a30d9238fc2bf8a810f92116c780886d097e0f147a189c8809b2084026405d90421e8c51b8a3f13161b2c026c7ef0b060fca01dc6d1112210dc08d874e803b00ec364801b10e20b6c3d1800b1c06013402e801d0306025451e817f0162253c791858301a9007602e80f3009a00ec36487a30036002c0348821052a152451b8fd313163f2445187f105de007422e4069801600e202ec04d00b600ec16d801b00161b2c1b08a3f030605b2026c03b0d92006c43882db0f46002c09782a50fce0254196804d01de0b4c81389a509920df2026c35500ba160c791401b8016380c00d8cd9025e1f9c196803b0f460b6c02682bb13863f4c81382e305a60ff400182bc809b380c005801b19b200ec16d87a30fce0cb45d9812f1d72001c026834101e21d1407782c105a6011c3e6401b8016006c16b804b05b600ea025c26b06763fb200dc05b1d72002c701804b04d60cec770841f1d860934009801b13921e0c7eb801707ea0fe41b0813a80973ae40058e0300761e8c034804b000e1a0443c868d0afe032458a8ad503fa05ec1768159158a108c57681bf166d012e034803b0d92016c75c800b009a0d0425f804b01ae027421480c90102253431187690332115a025ceb9001601341a084bf00d200ec364805b06c203a40648081129225347e9862308ae121c025845b103e174c0e9404b8076016c025829501ea00bc053c1a9056d012e3d1857f06e212fc2b784870095027601d86c90f46016c75c80171fae24a4436881f0a0a1f2c05583cb147d01a6005816902d61a34214804d03e9) (q (ReplayFast.packedGroup 6 0x29045d9804100ca002c01a8445007a092403b8479008e012c00480f7001a1f9c5d98035088a092437186e903b21b6401e8347003e29040b384f909f618745c98fdf05ca08dc013885101da03cc17b858914bd011e00481d9010e0034520804b0082019400584c51c060d5412e899d0bfa01ac11e804680d700f400884a3018a01ac05f404780120764006804b1c060d5412e899d13f6002c1e280470bed021e025800d0fce2ecc0058035090e124c0398489088a021c124847900f9021e043804b1c06003424380730016002424484f909f6124c04681d904ba415c52682f70f4a001c0d3801f0d6a1ebc7e38b930b061fd43fc881f1142228c49040878096380c006848700e6002c004848909f213ec3f38493011a076412e899d129e1114003801f19b20a945d9804100ca131401a8f450e76021c052863702d226340ba408784923d243798353108502060758208801b002c02580cb00b6002426280351c0600342728501005e01cc24389fd13a227647e9894b12be277404b85330a6a05f432c87790efe220c3a4825504ca021c0b481bb085220bc0f84077817e0c64062806b81d6065a025c009011d00d600486d080431e8c00040138d8a0022006c00d0012076404787a50016131451789511452407c02d80cb0106020412a8169002605ac1b7835f19420b3c7bb82ef0411004e004808f0676224417483b0801b002c272800903b2016c065808f0f4a004c31189f1001a091c4f38021005a1da2010c4c50db2008401f859d006a159434e8047975e210a01fc4930cc2061a010c0f31eee064c28e8bd70926054c299401b81ce068a009c94d001b002c2628e03001a09e402d80cb0106020412a816906b50036005800901961b44701800d0ef21dfc4418749074a095425f801300b6253404140138016032c27280090da200343bc8e030efe220c3a48255074a12fc00d81d90db2188c80f80210a66004c249869d14220ca2010c00903b2023c3d28e0311060e9425f86d10e92095436c800b09ca016c0658659010625247e4809b013205f4015802d01e6007433087c2803b27c421483631255006e02d823a801b00240ec86d900161394010877111461a7400686230842407c31180091106076400580138926210c0508034801b016c00580cb12b2278404d809902fa00b407984c50a6a124c28e40098012019400d800d0f42002c70181fb0d92004c17a8c1b003a094c1c4826b000633b4454803f0db2208c7de8d10807f03cc01a89c31fa626c46e283d902fa147201ac4211e4e121c046401d801a004c364800b133a415c2fe8a4d1e4e012a009c01b00121b240798f69003a0034005803f0db20ff40d084dd0026085428e85830912308479340138d921e844118d110afe413a004c00b0026006c0048583006a3ddc51280e709ca007401f80cb1c06054410a83f305f60fac03b8b21049a058422f8b12806b0074009803f0012160c02d800b0196006c00687a11c0600bc270895313a227640db8f9912be0bbc16781c3019a0cb413c8acd0429004e004801b003a003417a858300b6002c0658013005e13844a9858513a227640038f9912be094c04b8a351f39004e17a800b01963ddc6b284e5050622a4354801312b2257c80f8a3104a60bf2009c0f3178e026a004c00d0db2016c00580cb003600347018035008e2284272806b05de024c04a836713a227640be894b12be03cc0e1813b04f20024009824f0a2e09540b4807e8127002c006801b006a011c45086ef00d71e8403587f8808f002c00d8035008e0bbc04980950d61024e02382ef003a002c006801b006a024c70189d912be016c06580f308ba00bc270814103860334004801304f23c64083824f1fba117a023c01d0016003400d8035012600fc02d80cb0f42380c03587f5103e011c16782d1065a000c04f84e1012a0d9c4e889d902fa252c4af8f3b04f201dc126840104aa329c214409f8b3a1592023c99d0bfa3d3c02380950b3a17da04ac02f09c211b2049c7a105ea4064035ca490bfa3d3c023807d12a6167201ac00d001601ac17a80351efd01ae006882300361e84005806b0fea0bbc04980951eee01cc104809d816a03e4302831c812b024c005850100e5024e00687a1104601ac3f788a10fea0bbc02d800b0196006c00e806f012613847ba836704f2040c0be84608127002c065801b1eee003c2728b6501ce0822035c00b006b0c6c524401b803a00343d082f701de00d40358589003600fc36c8ca1202a0132035c01d001a002c035803f1942267482b85fd008e024c36c805d949a0172049c00b001a0074035803f194226742fe8047035101ae01a800b09ca00d400580cb035d00d600682f7001600d44ce90570bfa293436c804d008e06a4035404b8096086a035c00d006a267400585fd05ee415c52686d9009a011c02ec0dd1fc501362c48f7e809700343d0800b103e208c02383650bed011e2439066806b01940778e0303f60e2412e401d801a002c00a8821003a031c06580cf00820e64198803d1ed21374482401d801a208400a801d00ee0b6c01a8ca1204e011a01ac015003a01dc16d800d10421e8400580350fce3da41fe81a1065a1374023902705a60b3c00180ed05de13147e9804b000a0dc40a2857f0b39012e36f8de8808f28dc3648548806b005400e8077001a) (ReplayFast.packedGroup 6 0x64002817f1eee003c3d2801b0326082451282ef0b06012c0378035026a01540728823045e1cac094401d8032121c00e849b005e13ac5e089d113b227047b8895f1e2a002414080499dd60db200ec0490032121c5e0901d0039012600e8005003e05fa00ec019090e00241408061003a00bc2758bc100f627444ec817d1ee2257c3db80990666031c0648035800a24ba00ec17f0db21e9400c8f7700120a0438580f3090e001402686d1006a3ae4441801d083e01742d485a300a607741618255097e1e0c2aa804911ed014e17486b70e1a1c3c7ef861d2052298a00ec7a500390136004857f0d9240aa01ac17f104a228c36c87a51eee00240308281009a00d43bc805313e224f412c405385d222440048061050200144a6898f07060b243dd84bf04aa139c1d8403591461b64004870b0ede158c514825513e200d401d404d82fe1e94004870b11f6263c4f880de807300bc7788bc0806b0964359820e8043014c01a401980e6006401085010119008600c800501ea1b6c017803900421c1c0f18337077627440534021800a006403984dd01ea00e43d286db000e002401088a3066e1b2479480c700930324074402185021c2c01786db0152066c5148a2f06263e444a886c904ce0db200cc00500e6137401080370a02032c004817f1eee0a043d280190092064c1048429144a0bbc180864d03ae12d40258e73098a124c0f589c71a55012e140870b04b6235c00182988093140404e40198a0205fc36c87a5006e00243858f7701e613740028baf03be209451480b513e20062010c00500e61374010804d0db6012438380690096062a034c005003d0136010800500e605fc00f817f0db21e9402d800500121c2c02688230afe1b243ce8313146e263c3e787c91dd60b243dd82d710da107c4e7404d80120a043858eb902fe1e9427984ef01e613740028883009a0ba420f805d0b06168c032853f0d0225540b88a6280cb1b647eb892b1142207c7dc405d8da20024140870b1eee00145128d6501921acc161803b097e281a026c0090e163ae40bf86d90f4a3ddc00ec00511f609b44c781930d1a0072010c0210092122c6018fc0809700bc0cc87a30d8a2912024c02f0db6016c002807309ba00242458281178207a411189d113b2096c17488911ee2257c07d80c901310086002807309ba05fc00f817f11461b64004870b050200843bb904111f50086004870b0db21e9445187771452289c4f883131ee209643648d67041e1acc01d4005809a1b6c0248005000215fc245804b0db6008481540518b060bbc119404d80920014010800102fe0bd441186d911521fc45248a430d4e28ac383800880931b24000400580021b24034829500920004002898f0e163c72002c0490e1601a414a8049066a0084353899d185e00141214049802a0c1c14a82f50012008400080490096121c03e87071152160c1dd8b5880970004009802104020022024c03701e9011e2c48812806b20cc00081ca80671b243d086a714920bdc02640278f4a12547f1401f8d8e1c1c36c802704c2268c4a489c314323c545e682c7194e007a013c4cb0d8e1c1c36c80270afe116c4d189c2804f132c36387070db20ba43d289a30d4e080418989491386286452482c7131e116c096805b09ce1eec2de83ad04b2107a00fc4cb0d8e00dc38386d904c2007c06380d900b6009c041401f84c2132c01b868d08521b1c0749023003e07c40b48033025e0b1c13e40338e0e1b6402d8085004f268c4a4401f806e1a34074858904c2132c21486c702fa065c02d801f03ea05a42bb80850baa0dca00fc7070db20bdc095896b0f4a1a9a00cc19317ad003607782f70db2297a005c03f1ce63462004ce030096002c0048167001a01940208a410fce007c196808700321ad435d87ab0f5e1b64019803d1f8e01dc2c1864d001e13e40528b93006a011c013885101e609742d9905700b9011e03b864d0f5e1eac35a80470faa01242d981a117ca020405d4049800e119c4218665072d011e03b864d09420b9411b8211060216cc0e94035801200643d7804b0016003403280411482059c3f3832d010e00cc01e80770d6a3f1c326801f09f22e4c00784dd0f562ecc2628035008e1d0c72387031c921e1c46e8276808f211c42080438cbe09da019c7ab0d760104032814903423da41fe80f31e3602ec008805101d601d40a7864d044e010c5f24019810e012c00687e7065a2ecc0058009098a00d402386db09be006400880490b0615742328aa313a209244e08f991e4e1a7c0358221046a00cc01386eb10a2201407687e105ae0b4a035c04b0012006400880870016131402386db09be01242c1846513a22704793869d1f7628a400687e7176600d42ae8aa30492193427e8611065a29040b3806b0126053c4088be507da16bc34986f30651024e0a485b1100a074a00cc047010e012c00687e7065a29040208065001600242628e0303f601cc19883fd063201dc122814900321de43bf8017186a12bc1944049808e021c006800b00121314008855d1c82024c0248f688127002c004804b098a004404380470aba2a8c00687e7065a007c7018cd91482024c0b5806b188a009c0bd885101fa3f7a049ce41008234ac0cb839900ea32340638149048a045c00b875f17c101ae06780eb1685011e025800d0fce)))) (q (q (ReplayFast.packedGroup 6 0x220c36882f701de0b6420f8035001e297a006c0030b12009c006402f8006002442182d9152d0036001807309f6003c00640278006017c01880710f99004601780110012208436c870b1146114c00187a1008e15a40194011800600bc00882f7090e002c004870b1146009c262803f05b2000c44882e90f0a12842f7815c807f000c3bf88a30db2162436a865f149227ec7e8876f0a7609e4198402780060024005803f0e161b6402f802f00220bdc243849b008e209436a8a491496290c808893f1f323fcc301819701b2030413c823f054a2244739841d1a32009a017c00b005e000c004805f10421e8403984dd0db21c2c451835905722ebc51489f10d7a1fc4092811f126900be004807309ba002c36c870b114600fc15c8baf1452407c4f880030da20bdc00482d9112200ba01fc1130005002e001800b01960024030802d09ca1c2c140835705320264196825504b625644af901f14622ebc20f8ec30c060eaa019c0030066126a005c003001600b42c586df056e276400480611f89002e005802580061b243d08009005a1b643858281145600cc15389570936412c1e280488017000c0058073008e126c00182f7001201840168281004a1b54441804305d21da44ac898f069a03ea012c00300c200b47e28a4c8017002426e86d90e160a04005803f0eee009445088a3065100fe0018061005a1da4514400b80060024140870b05ee162401f8043083e03bc3d2889d0015010e16c8002807f000c2c486d90daa228c7d5403b806e0ae2017c0030f4a32843fc87f105ae160c40f815d0fb900a60d580028043000c0168eba80331b1c154400f80061ad43d785b31f8d002e004870b1d723b0c3468064800b1b4444881948007001400c81a10016067c00c8f6901e600140d0800b0f4a000c383800f0db600841dd86c514863f6c5eb89c3103e09cc0e9402180323da407980050342002c09d82ef0f4a000c01b8707001e1b6c38b8139090e292419b88a30381000e004870b0016003c36d80191ed200140d080f306aa067c2c187a502760bbc17d8301000600a45248f4f0d4e1b240ad8020805300640078009000a002c1aa85830342067c3d28f6901e604ec1778003000e1b6c3fc8bd71142228c40f841f1d862492010c0570da2016400d40038db625c446b898f00063eec15b401b805220c420d80db05123cb2005c00f0042002c383802f00361e8c3629060805f01a4005c0210076003c36d800500320684004848b0e1600bc26f846513a23dc447d841f00160c141bc400b80420024385800f0db600bc26f848b007611944e88f7111f63b0c002841f1fa627744e08bc315020ba4005403b81e6003c00c80050b06161419c402f804203cc0028019034206c475c802f083e3b0c01a803b002e0c1419c889f1fae0ffc2d28681084900ee00787a5000a008475c802f083e3b0c01a8019091603cc36d8f690342013436882e9027a3cbc2d74035916a19dc7eb402f80120084079800f0db6006400289710666263c80f8fbb005e006c19c87a305b60e440e6402f801225c44c78fbb203e0ccc00c8005001e122c07986db1ed206843d2858508d6000c16a82ef0275008607980191ed200140d0903500d2008407980191ed200140d09035001e122c07980191ed200140d08585104a25dc02584dd149601cc49f802f0afe0ba444884a10e020d72017c5e10cb2198c739838a8043002407980191ed200140d08971131e27c40259034803700141828020801f0064002800f0b3a0d52007c01b006e002402f817f0f4a00647b4800503421314249802f001e013c0a784e305de01bc01d8429007e25344c789e112e23b0c739803502e6031c32c853b01061de412a892307da0eba01fc0090c46407c6888abf00d900ee017800f00323da400d804f09c6124c26280f3006e00240bf865f104a012c2858a49202225c42e1402f8036124c26280f3006e0024385817f000a00640d08073078a13e427d802f0076107c01f8075006a05cc2d180ad01461a14457816e807f02d42ab82df191a37dc0dc8c448077131402f800503420a9447d899313ca254401f8083010a10a40638066805f124c021401d8666095a00dc17f0db21e9400c8005025e0ae43858487093a127c24d820d009a1b4400e827905220a2400d82e9005e107c01d802985ce00a411b403b800a211417d832a805f03cc36c87a500323da400281a106ba012c7928a490d6e40443538d670075006e07980190572121c24d817f0f4a001427a820d0db201340d8812f00be1c2c7b481a1054a23ec4c7899313e225440258eb9110600bc00d816b018e021405e84bf00c60d041d286810cee1acc386861d0b463592025c6d90f4a00647b480050342228c41282590fe2160c07f402f800a036434680e8803b03cc00c82b9090e126c0bf87a5000a13d410686d9009a06c424f849d025e1c2c7b481a10182031406380d9021a036c25e806300362244174808b074a09bc35b870d0dda3f7c7f2401b80be001415288fb02d6260a00cc01d006e002403082810032121c065801b202e2f0200dc01b003a032c01b800905021c2c2728019090e05fc12886d9098a1aa435988f704aa096c01787790efe3b0c3a4402f806e002438581e50ee1006e00e80cb006e002403082810036405c159401b803a032c01b800909ca) (q (ReplayFast.packedGroup 5 0x1f2c38f837d06ee207c3bc816b080e1a3449440258006051c061401f801616842d3861c802f051c33085e2800f001c16d87a3002200240098037002e007409f8a190615007600580030aea126c0224017800e0b6c3d1801100121c1c7f54011800603bc00e8970800f002c00882610e0e005c00384cb1c16003c36d86c7004213a400f40218006002c1558a19143a3f4c31182b70b06047200fc00d0e4a1c844368cd6802f000c00890230006004401b80ef002e017c202802109e9005e001800b001a004401b84cb0d8e1c1c13080ef01a204bc4a68a1d194e13a439288330d1a10a420c40118016000c004805f12e2263c00882ab0ed10046001800b004a05ac00882d7001225c44c78fbb05c61b947ca89a5132627944fb833300be1eac3b4802b005a357c80582c7003e08b410e8017098a01bc32f877f078a14c200bc00b0dca16e41d980d9036213d400b40258016000c00882d7001225c44c78fbb05c61b947ca89a5132625444fb833304b6017c042807f098a031c3b4802b005a357c1d985b9036213d41638017003f002c36887ab100e1f8200bc00b0006402c004825b0da21eac1168091032e02f40318b930fc500460058003001225c44c78fbb05c627dc80f862306661eac0778f6d059a0bbc0af802d02320484008816b0016065c0b486e5058e108422b824b09ea036403c8659018207c41ed8ae28023002c001800912e2263c80f833301de0b340af8119005a3eec17186e50f560bbc1198583043a207c1168f95134a264c4a889f704b6017c042837d06ea131447284f5051e179a007c00b0dca166c18b400d802e002e005870700060034018858b0dbe0adc4eb800b0d8e225a006c00b0e0e00dc007800d007604bc2438f1504be017c13f83a1047d0036001800f1152002c01b86d900b6004426e800c8023000c1418185005a002c0bc833c801f002c01b8011001e0ae2008c00b006e007c24d400f80b6002c38386d90d8e00a2006c073008e081a005c0030016023c3d086d9115211dc007800b011e0024229800c801f002c04787a100120f143648bb6801b0034004870b0db2002c0478033057100360018009001609fc45486d9011e00b401284e51e763ed4785400b800600343d086d90012002c3e689d10d9228aa005c0090e16003436c800b08a600ca005c00d0016002415c86c90f3a13144a48003001a1e84004870b0db21a9c4ce805f002203bc17b82d914720b5420f8ec305ae0cb414f87930759003600480270006002400586d10022220c017800d0b1200d403782d9083e3c9435a800f1f8e22d43228924806b000c0088eb9001600bc2c480090db2) (ReplayFast.packedGroup 4 0x2c004805f000a00343d18575055603bc7ff400d800e002c63c4005801a0044001858700620f940024011801e002c7ec8583001e000c00682c7000a34442bf86c90f46270c4e085fd1f2a409c4fa8a3d0022005c0018007001e002c00480ef083a39cc0cb837905de2582008c00712f10016005800700090036001800900be03bc006803100210036005800f0006001c00681b1113e3f641638583003215fc15d89c113ea004c0a385e30bca1964331881f083e3ae449440138016001c007803d0b720ecc27a841d032e036405e801300c61a0c30e4019800e002c00782b9093e127401e8fd90dca1eac368889103b63c9400d88070111004e005800f000e3f640c681f102ee007a007c003001e00dc02d802d09ca002414087c11e75003e001805b001e06141418013090e01ec00086c9053a3c02009c003001e0a0c02d8185005a09d2007c00f0016000c275805b01de00b43b480110072256413d8327057d003e009801d001d004e0038003001603bc02d802d0cb625ac49689c30ed228744c786e500261eac174812d01f60d0c02880248027000c02d802d0d9215fc780801908b600241e2870b05022664328401180063bc41714007800600340038015065e0a8c000899d204e0b6c3d18a1f134a28dc00880090026098401b870710ea))) (q (ReplayFast.packedGroup 3 0x422008c0010006003c00586c9002215d41878015802a003c0058005000e0034000800303020bcc282857501de1e8c1864015800e002c0068eb91d860b02008c00f00e60b1c00880138002001401b80090d9207241d08420802300040078003058e15fc27a858704e100060008004801b0054002c0070016000c007800d0aea1b6c00287070556132c36380110536008c78e805f143a01040ab87248023003c0058007001a15d436d800505d2382c250802102590036001800d20460012006c005001e002c01d84871e2a188c50e89c31f2a1b1c01b87070562017c12f8f67127608fc2bf87a30eb640aa002c003001e) (q (ReplayFast.packedGroup 1 0x44243803709be27f40048ec31f7609fc38582c114521bc2000c0030002004c17189d113822a02009c011090e004c007800b0562000400180050f46) (ReplayFast.packedGroup 0 0x400a8003001e001c002800b001a00042ba86db0556)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529135 : (runProg 6 (evenMask 217) (s529135,get4 s529135 0) p529135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1001 := (m.upC 19 0 [23, 3] (by decide))
  have Z1004 := (m.upC 19 0 [27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [3, 51] (by decide))
  have Z1006 := (m.lowC 19 0 [18, 17, 23, 27, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [18, 17] (by decide))
  have Z1008 := (m.upC 19 1 [18, 23] (by decide))
  have Z1009 := (m.upC 19 1 [18, 27] (by decide))
  have Z1010 := (m.upC 19 1 [18, 3] (by decide))
  have Z1011 := (m.upC 19 1 [18, 51] (by decide))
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
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z4924 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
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
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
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
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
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
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u6 (R u1 Z42 1) 6) 34)
  have u70 := (R u6 Z247 6)
  have u20 := Z989
  have u84 := Z990
  have u89 := (R u25 Z1235 25)
  have u98 := (R u34 Z1712 34)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u119 := (R u55 Z2787 55)
  have u74 := (R Z5875 u10 10)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s529135 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3031,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z924 84),Z3756,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1603,(R (R Z5040 u76 76) u106 106),Z1603,Z1603⟩,⟨(R u109 Z2313 109),Z5717,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u6 (R Z269 u2 2) 6),Z3193,(R u6 (R Z269 u2 2) 6),(R u6 (R Z269 u2 2) 6)⟩,⟨(R u55 Z1145 55),Z4270,(R u55 Z1145 55),(R u55 Z1145 55)⟩,⟨Z1814,(R Z5261 u106 106),Z1814,Z1814⟩,⟨Z2475,Z5811,Z2475,Z2475⟩⟩,⟨⟨(R (R u74 Z506 74) u76 76),Z3295,(R (R u74 Z506 74) u76 76),(R (R u74 Z506 74) u76 76)⟩,⟨Z1384,Z4802,Z1384,Z1384⟩,⟨(R Z2026 u119 119),Z5409,(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R u84 Z2674 84)⟩,⟨⟨Z730,Z3473,Z730,Z730⟩,⟨Z1527,Z4900,Z1527,Z1527⟩,⟨(R Z2159 u10 10),Z5578,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u55 Z2849 55)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3053,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1010 84),Z3816,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1638,Z5072,Z1638,Z1638⟩,⟨(R u45 Z2330 45),(R Z5734 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z328,Z3211,Z328,Z328⟩,⟨(R u20 Z1188 20),Z4554,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z1852,(R Z5297 u106 106),Z1852,Z1852⟩,⟨(R u49 Z2495 49),Z5831,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z529,Z3311,Z529,Z529⟩,⟨(R u84 Z1425 84),(R Z4831 u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2042,Z5456,Z2042,Z2042⟩,Z2757⟩,⟨⟨Z767,Z3561,Z767,Z767⟩,⟨Z1543,(R (R Z4959 u76 76) u106 106),Z1543,Z1543⟩,⟨Z2229,Z5619,Z2229,Z2229⟩,(R u49 Z2895 49)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3089,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1048 u17 17),Z3850,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1657,Z5144,Z1657,Z1657⟩,⟨(R u45 Z2393 45),Z5755,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z350,(R Z3261 u119 119),Z350,Z350⟩,⟨(R u25 Z1238 25),(R Z4742 u76 76),(R u25 Z1238 25),(R u25 Z1238 25)⟩,⟨(R u34 (R u6 Z1931 6) 34),Z5327,(R u34 (R u6 Z1931 6) 34),(R u34 (R u6 Z1931 6) 34)⟩,⟨Z2522,(R Z5851 u106 106),Z2522,Z2522⟩⟩,⟨⟨(R Z562 u76 76),Z3327,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1481,Z4858,Z1481,Z1481⟩,⟨Z2059,Z5485,Z2059,Z2059⟩,Z2778⟩,⟨⟨Z784,Z3620,Z784,Z784⟩,⟨Z1560,(R Z4993 u76 76),Z1560,Z1560⟩,⟨Z2246,Z5638,Z2246,Z2246⟩,Z2960⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u109 Z3141 109),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u6 Z1096 6),Z3879,(R u6 Z1096 6),(R u6 Z1096 6)⟩,⟨Z1771,Z5217,Z1771,Z1771⟩,⟨Z2453,Z5781,Z2453,Z2453⟩⟩,⟨⟨(R Z400 u70 70),Z3278,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u74 Z1326 74),Z4769,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z1984,Z5371,Z1984,Z1984⟩,⟨(R u113 Z2603 113),Z5877,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u109 Z659 109),Z3395,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1509,Z4878,Z1509,Z1509⟩,⟨Z2075,Z5518,Z2075,Z2075⟩,(R u55 Z2797 55)⟩,⟨⟨Z811,Z3691,Z811,Z811⟩,⟨Z1584,(R Z5020 u76 76),Z1584,Z1584⟩,⟨Z2263,Z5659,Z2263,Z2263⟩,(R Z2996 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3037,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z968 84),Z3763,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1609,(R Z5045 u76 76),Z1609,Z1609⟩,⟨(R u109 Z2317 109),Z5721,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z300,Z3198,Z300,Z300⟩,⟨Z1163,Z4334,Z1163,Z1163⟩,⟨(R u34 Z1819 34),Z5266,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨Z2479,Z5816,Z2479,Z2479⟩⟩,⟨⟨(R (R u74 Z510 74) u106 106),Z3299,(R (R u74 Z510 74) u106 106),(R (R u74 Z510 74) u106 106)⟩,⟨(R Z1388 u89 89),Z4808,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2030,Z5417,Z2030,Z2030⟩,(R u49 Z2688 49)⟩,⟨⟨Z748,Z3514,Z748,Z748⟩,⟨Z1531,(R Z4924 u76 76),Z1531,Z1531⟩,⟨Z2199,Z5597,Z2199,Z2199⟩,Z2878⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3068,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u84 Z1015 84),Z3821,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1642,Z5091,Z1642,Z1642⟩,⟨(R u45 Z2335 45),Z5738,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z334,(R u55 Z3229 55),Z334,Z334⟩,⟨(R u84 Z1209 84),Z4572,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z1865 u98 98),Z5303,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u113 Z2506 113),Z5836,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z534,Z3315,Z534,Z534⟩,⟨(R u84 Z1438 84),Z4837,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2046,Z5463,Z2046,Z2046⟩,Z2762⟩,⟨⟨Z771,Z3601,Z771,Z771⟩,⟨Z1547,(R Z4974 u76 76),Z1547,Z1547⟩,⟨Z2233,Z5623,Z2233,Z2233⟩,(R u49 (R u25 Z2913 25) 49)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3094,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1058,Z3855,Z1058,Z1058⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5161,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2411 109),Z5759,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u6 Z355 6),Z3265,(R u6 Z355 6),(R u6 Z355 6)⟩,⟨(R u25 Z1247 25),(R Z4746 u76 76),(R u25 Z1247 25),(R u25 Z1247 25)⟩,⟨(R u34 (R u6 Z1942 6) 34),Z5346,(R u34 (R u6 Z1942 6) 34),(R u34 (R u6 Z1942 6) 34)⟩,⟨(R u49 (R u34 Z2530 34) 49),Z5858,(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩⟩,⟨⟨Z584,Z3372,Z584,Z584⟩,⟨(R Z1496 u89 89),Z4863,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2063,(R Z5491 u106 106),Z2063,Z2063⟩,Z2782⟩,⟨⟨Z789,Z3637,Z789,Z789⟩,⟨Z1565,(R Z5003 u76 76),Z1565,Z1565⟩,⟨Z2250,Z5642,Z2250,Z2250⟩,Z2967⟩⟩,⟨⟨⟨(R u65 Z237 65),(R u109 Z3150 109),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1109,Z3888,Z1109,Z1109⟩,⟨(R Z1788 u33 33),Z5221,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2457,Z5787,Z2457,Z2457⟩⟩,⟨⟨Z404,Z3282,Z404,Z404⟩,⟨(R u74 Z1333 74),Z4775,(R u74 Z1333 74),(R u74 Z1333 74)⟩,⟨(R u55 Z1994 55),Z5377,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u113 Z2617 113),Z5883,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z671,Z3425,Z671,Z671⟩,⟨Z1513,(R Z4885 u106 106),Z1513,Z1513⟩,⟨Z2079,Z5541,Z2079,Z2079⟩,(R u55 Z2804 55)⟩,⟨⟨Z823,Z3703,Z823,Z823⟩,⟨Z1589,(R Z5024 u76 76),Z1589,Z1589⟩,⟨Z2268,Z5664,Z2268,Z2268⟩,Z3005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3045,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z988,Z3769,Z988,Z988⟩,⟨Z1622,(R Z5049 u76 76),Z1622,Z1622⟩,⟨(R u109 Z2322 109),Z5726,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z310,Z3202,Z310,Z310⟩,⟨Z1172,Z4402,Z1172,Z1172⟩,⟨Z1823,Z5272,Z1823,Z1823⟩,⟨Z2483,(R Z5822 u106 106),Z2483,Z2483⟩⟩,⟨⟨Z516,Z3303,Z516,Z516⟩,⟨Z1392,Z4812,Z1392,Z1392⟩,⟨Z2034,Z5437,Z2034,Z2034⟩,(R u113 Z2714 113)⟩,⟨⟨Z755,Z3522,Z755,Z755⟩,⟨Z1535,(R Z4941 u76 76),Z1535,Z1535⟩,⟨Z2217,Z5603,Z2217,Z2217⟩,Z2886⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3078,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1019 84),Z3825,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1647,Z5121,Z1647,Z1647⟩,⟨(R u109 Z2363 109),Z5744,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z341,Z3243,Z341,Z341⟩,⟨(R u84 Z1219 84),Z4640,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1869,Z5311,Z1869,Z1869⟩,⟨(R u113 Z2510 113),(R Z5842 u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z538,Z3319,Z538,Z538⟩,⟨Z1449,Z4849,Z1449,Z1449⟩,⟨Z2051,Z5472,Z2051,Z2051⟩,Z2769⟩,⟨⟨Z775,Z3606,Z775,Z775⟩,⟨Z1551,(R Z4983 u76 76),Z1551,Z1551⟩,⟨Z2237,Z5628,Z2237,Z2237⟩,(R u113 Z2930 113)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3101,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1074,Z3860,Z1074,Z1074⟩,⟨(R u34 Z1729 34),Z5186,(R u34 Z1729 34),(R u34 Z1729 34)⟩,⟨(R u109 Z2421 109),Z5765,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z378,Z3269,Z378,Z378⟩,⟨(R u25 (R Z1259 u17 17) 25),Z4757,(R u25 (R Z1259 u17 17) 25),(R u25 (R Z1259 u17 17) 25)⟩,⟨(R Z1971 u98 98),Z5363,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2553 113),Z5865,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z590,Z3378,Z590,Z590⟩,⟨Z1500,(R Z4869 u106 106),Z1500,Z1500⟩,⟨Z2067,Z5502,Z2067,Z2067⟩,Z2786⟩,⟨⟨Z794,Z3644,Z794,Z794⟩,⟨Z1575,(R Z5007 u76 76),Z1575,Z1575⟩,⟨Z2255,Z5647,Z2255,Z2255⟩,Z2971⟩⟩,⟨⟨⟨(R u6 Z251 6),Z3171,(R u6 Z251 6),(R u6 Z251 6)⟩,⟨(R Z1123 u70 70),Z3998,(R Z1123 u70 70),(R Z1123 u70 70)⟩,⟨Z1797,Z5241,Z1797,Z1797⟩,⟨Z2466,(R Z5798 u106 106),Z2466,Z2466⟩⟩,⟨⟨(R u25 (R u1 Z426 1) 25),Z3286,(R u25 (R u1 Z426 1) 25),(R u25 (R u1 Z426 1) 25)⟩,⟨(R u25 Z1345 25),Z4788,(R u25 Z1345 25),(R u25 Z1345 25)⟩,⟨Z2007,Z5386,Z2007,Z2007⟩,⟨(R u20 Z2648 20),Z5888,(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨(R u74 Z703 74),Z3432,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1518,Z4890,Z1518,Z1518⟩,⟨(R u45 Z2084 45),Z5550,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u55 Z2810 55)⟩,⟨⟨Z827,Z3722,Z827,Z827⟩,⟨Z1595,(R (R Z5029 u76 76) u106 106),Z1595,Z1595⟩,⟨Z2285,(R Z5689 u106 106),Z2285,Z2285⟩,Z3021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3049,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1006 20),Z3810,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1633,(R Z5053 u76 76),Z1633,Z1633⟩,⟨(R u109 Z2326 109),Z5730,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z323,Z3207,Z323,Z323⟩,⟨(R Z1179 u119 119),Z4454,(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨Z1843,Z5287,Z1843,Z1843⟩,⟨Z2487,Z5827,Z2487,Z2487⟩⟩,⟨⟨Z520,Z3307,Z520,Z520⟩,⟨(R u20 Z1408 20),Z4822,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2038,Z5448,Z2038,Z2038⟩,Z2748⟩,⟨⟨Z759,Z3555,Z759,Z759⟩,⟨Z1539,(R Z4953 u76 76),Z1539,Z1539⟩,⟨Z2222,Z5609,Z2222,Z2222⟩,(R Z2890 u119 119)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3082,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1023,Z3843,Z1023,Z1023⟩,⟨Z1653,Z5127,Z1653,Z1653⟩,⟨(R u45 Z2383 45),Z5749,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z346,Z3256,Z346,Z346⟩,⟨(R u84 Z1226 84),Z4698,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u109 Z1911 109),Z5319,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u113 Z2517 113),(R Z5846 u106 106),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z558,Z3323,Z558,Z558⟩,⟨(R u25 Z1465 25),Z4853,(R u25 Z1465 25),(R u25 Z1465 25)⟩,⟨Z2055,Z5480,Z2055,Z2055⟩,Z2774⟩,⟨⟨Z780,Z3612,Z780,Z780⟩,⟨Z1556,(R Z4987 u76 76),Z1556,Z1556⟩,⟨Z2242,(R Z5633 u106 106),Z2242,Z2242⟩,Z2949⟩⟩,⟨⟨⟨Z194,(R u45 Z3108 45),Z194,Z194⟩,⟨(R u6 Z1082 6),Z3868,(R u6 Z1082 6),(R u6 Z1082 6)⟩,⟨(R u34 (R (R Z1736 u2 2) u33 33) 34),Z5211,(R u34 (R (R Z1736 u2 2) u33 33) 34),(R u34 (R (R Z1736 u2 2) u33 33) 34)⟩,⟨Z2435,(R Z5771 u106 106),Z2435,Z2435⟩⟩,⟨⟨Z388,Z3274,Z388,Z388⟩,⟨(R u25 Z1292 25),Z4764,(R u25 Z1292 25),(R u25 Z1292 25)⟩,⟨(R (R Z1975 u70 70) u98 98),Z5367,(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨(R u55 (R u49 Z2586 49) 55),Z5871,(R u55 (R u49 Z2586 49) 55),(R u55 (R u49 Z2586 49) 55)⟩⟩,⟨⟨(R u109 Z648 109),Z3385,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1504,Z4873,Z1504,Z1504⟩,⟨Z2071,Z5507,Z2071,Z2071⟩,(R u55 Z2792 55)⟩,⟨⟨Z803,Z3651,Z803,Z803⟩,⟨Z1579,(R Z5011 u76 76),Z1579,Z1579⟩,⟨Z2259,Z5652,Z2259,Z2259⟩,Z2985⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3182,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1129,(R Z4070 u76 76),Z1129,Z1129⟩,⟨Z1808,Z5246,Z1808,Z1808⟩,⟨Z2470,Z5806,Z2470,Z2470⟩⟩,⟨⟨(R u65 Z443 65),Z3291,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1360,Z4795,Z1360,Z1360⟩,⟨Z2016,Z5393,Z2016,Z2016⟩,(R u84 Z2667 84)⟩,⟨⟨(R u74 Z716 74),Z3439,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1523,Z4896,Z1523,Z1523⟩,⟨(R Z2133 u106 106),Z5561,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z2840⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3730,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1599,(R (R Z5036 u76 76) u106 106),Z1599,Z1599⟩,⟨(R Z2293 u76 76),Z5709,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3032,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z934,Z3758,Z934,Z934⟩,⟨Z1604,(R (R Z5041 u76 76) u106 106),Z1604,Z1604⟩,⟨(R u109 Z2314 109),(R Z5718 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u6 (R Z270 u2 2) 6),Z3195,(R u6 (R Z270 u2 2) 6),(R u6 (R Z270 u2 2) 6)⟩,⟨(R u55 Z1149 55),Z4272,(R u55 Z1149 55),(R u55 Z1149 55)⟩,⟨Z1815,Z5263,Z1815,Z1815⟩,⟨Z2476,Z5812,Z2476,Z2476⟩⟩,⟨⟨(R (R (R u74 Z507 74) u76 76) u106 106),Z3296,(R (R (R u74 Z507 74) u76 76) u106 106),(R (R (R u74 Z507 74) u76 76) u106 106)⟩,⟨Z1385,Z4804,Z1385,Z1385⟩,⟨(R Z2027 u119 119),Z5411,(R Z2027 u119 119),(R Z2027 u119 119)⟩,Z2675⟩,⟨⟨Z732,Z3475,Z732,Z732⟩,⟨Z1528,Z4901,Z1528,Z1528⟩,⟨Z2189,Z5586,Z2189,Z2189⟩,Z2854⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3055,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1011 84),Z3817,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1639,Z5077,Z1639,Z1639⟩,⟨(R u45 Z2331 45),(R Z5735 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z330,(R u55 Z3216 55),Z330,Z330⟩,⟨(R u20 Z1193 20),Z4556,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1853,Z5298,Z1853,Z1853⟩,⟨(R u49 Z2496 49),Z5832,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z531,Z3312,Z531,Z531⟩,⟨(R u84 Z1429 84),Z4832,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2043,Z5459,Z2043,Z2043⟩,Z2758⟩,⟨⟨Z768,Z3570,Z768,Z768⟩,⟨Z1544,(R Z4962 u76 76),Z1544,Z1544⟩,⟨Z2230,Z5620,Z2230,Z2230⟩,(R u49 (R u25 Z2902 25) 49)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3090,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1049 u17 17),Z3852,(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z1658,Z5147,Z1658,Z1658⟩,⟨(R u45 Z2394 45),Z5756,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z351,(R Z3262 u119 119),Z351,Z351⟩,⟨(R u25 Z1239 25),(R Z4743 u76 76),(R u25 Z1239 25),(R u25 Z1239 25)⟩,⟨(R u34 Z1936 34),Z5329,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u49 (R u34 Z2525 34) 49),(R Z5852 u106 106),(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩⟩,⟨⟨(R Z563 u76 76),Z3328,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1482,Z4859,Z1482,Z1482⟩,⟨Z2060,Z5486,Z2060,Z2060⟩,Z2779⟩,⟨⟨Z785,Z3632,Z785,Z785⟩,⟨Z1561,(R (R Z4995 u76 76) u106 106),Z1561,Z1561⟩,⟨Z2247,Z5639,Z2247,Z2247⟩,Z2962⟩⟩,⟨⟨⟨(R u65 Z231 65),(R u109 Z3143 109),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1104,Z3881,Z1104,Z1104⟩,⟨Z1772,Z5218,Z1772,Z1772⟩,⟨Z2454,Z5782,Z2454,Z2454⟩⟩,⟨⟨(R Z401 u70 70),Z3279,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1327,Z4772,Z1327,Z1327⟩,⟨(R u55 Z1985 55),Z5372,(R u55 Z1985 55),(R u55 Z1985 55)⟩,⟨(R u113 Z2604 113),Z5878,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u109 Z660 109),Z3399,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1510,Z4879,Z1510,Z1510⟩,⟨Z2076,Z5522,Z2076,Z2076⟩,(R u55 Z2801 55)⟩,⟨⟨Z812,Z3692,Z812,Z812⟩,⟨Z1586,(R Z5021 u76 76),Z1586,Z1586⟩,⟨Z2264,Z5660,Z2264,Z2264⟩,(R Z2997 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3038,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z969 84),Z3764,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1610,(R Z5046 u76 76),Z1610,Z1610⟩,⟨(R u109 Z2319 109),Z5722,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z303,Z3199,Z303,Z303⟩,⟨Z1166,(R Z4342 u106 106),Z1166,Z1166⟩,⟨(R u34 Z1820 34),Z5267,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2480,(R Z5817 u106 106),Z2480,Z2480⟩⟩,⟨⟨(R (R (R u74 Z511 74) u76 76) u106 106),Z3300,(R (R (R u74 Z511 74) u76 76) u106 106),(R (R (R u74 Z511 74) u76 76) u106 106)⟩,⟨(R Z1389 u89 89),Z4809,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2031,Z5434,Z2031,Z2031⟩,(R u55 (R u49 Z2694 49) 55)⟩,⟨⟨Z751,Z3517,Z751,Z751⟩,⟨Z1532,(R Z4926 u76 76),Z1532,Z1532⟩,⟨Z2209,Z5599,Z2209,Z2209⟩,Z2880⟩⟩,⟨⟨⟨Z88,Z3075,Z88,Z88⟩,⟨(R u84 Z1016 84),Z3822,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1644,Z5101,Z1644,Z1644⟩,⟨(R u109 Z2357 109),Z5739,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z335,Z3234,Z335,Z335⟩,⟨(R u84 Z1213 84),Z4606,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z1866 u98 98),Z5307,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2507 113),Z5837,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z535,Z3316,Z535,Z535⟩,⟨(R Z1443 u76 76),Z4838,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2047,Z5464,Z2047,Z2047⟩,Z2763⟩,⟨⟨Z772,Z3602,Z772,Z772⟩,⟨Z1548,(R Z4975 u76 76),Z1548,Z1548⟩,⟨Z2234,Z5624,Z2234,Z2234⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3097,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1070,Z3856,Z1070,Z1070⟩,⟨(R u34 Z1723 34),Z5164,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u109 Z2412 109),Z5760,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u6 Z357 6),Z3266,(R u6 Z357 6),(R u6 Z357 6)⟩,⟨(R u25 Z1248 25),(R Z4747 u76 76),(R u25 Z1248 25),(R u25 Z1248 25)⟩,⟨(R u34 (R u6 Z1943 6) 34),Z5347,(R u34 (R u6 Z1943 6) 34),(R u34 (R u6 Z1943 6) 34)⟩,⟨(R u49 (R u34 Z2532 34) 49),Z5859,(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩⟩,⟨⟨(R Z587 u10 10),Z3373,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨Z1497,Z4864,Z1497,Z1497⟩,⟨Z2064,(R Z5493 u106 106),Z2064,Z2064⟩,Z2783⟩,⟨⟨Z790,Z3639,Z790,Z790⟩,⟨Z1569,(R Z5004 u76 76),Z1569,Z1569⟩,⟨Z2252,Z5643,Z2252,Z2252⟩,Z2968⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3153,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1111,Z3889,Z1111,Z1111⟩,⟨(R Z1789 u33 33),Z5231,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2458,(R Z5789 u106 106),Z2458,Z2458⟩⟩,⟨⟨(R Z405 u70 70),Z3283,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u74 Z1334 74),Z4776,(R u74 Z1334 74),(R u74 Z1334 74)⟩,⟨(R u55 Z1996 55),Z5382,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R Z2626 u119 119),Z5884,(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨(R u6 Z685 6),Z3427,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1515,(R Z4886 u106 106),Z1515,Z1515⟩,⟨Z2080,Z5543,Z2080,Z2080⟩,(R u55 Z2807 55)⟩,⟨⟨(R Z824 u76 76),Z3708,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1591,(R Z5025 u76 76),Z1591,Z1591⟩,⟨Z2273,Z5674,Z2273,Z2273⟩,Z3009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3046,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1001 20),Z3771,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1627,(R Z5050 u76 76),Z1627,Z1627⟩,⟨(R u109 Z2323 109),Z5727,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z320,Z3204,Z320,Z320⟩,⟨Z1176,(R Z4442 u106 106),Z1176,Z1176⟩,⟨(R u34 Z1829 34),Z5273,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨Z2484,Z5823,Z2484,Z2484⟩⟩,⟨⟨Z517,Z3304,Z517,Z517⟩,⟨(R Z1393 u89 89),Z4818,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2035,Z5438,Z2035,Z2035⟩,(R u113 Z2725 113)⟩,⟨⟨Z756,Z3524,Z756,Z756⟩,⟨Z1536,(R Z4943 u76 76),Z1536,Z1536⟩,⟨Z2218,Z5604,Z2218,Z2218⟩,(R Z2887 u119 119)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3079,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1020 84),Z3829,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1648,Z5123,Z1648,Z1648⟩,⟨(R u109 Z2364 109),Z5746,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z342,Z3244,Z342,Z342⟩,⟨(R u84 Z1220 84),(R Z4670 u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z1870 u98 98),Z5315,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2511 113),(R Z5843 u106 106),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z555,Z3320,Z555,Z555⟩,⟨(R u25 Z1452 25),Z4850,(R u25 Z1452 25),(R u25 Z1452 25)⟩,⟨Z2052,Z5473,Z2052,Z2052⟩,Z2771⟩,⟨⟨Z776,Z3608,Z776,Z776⟩,⟨Z1552,(R (R Z4984 u76 76) u106 106),Z1552,Z1552⟩,⟨Z2238,Z5629,Z2238,Z2238⟩,(R u113 Z2933 113)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3102,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1075,Z3861,Z1075,Z1075⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5189,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u109 Z2422 109),Z5766,(R u109 Z2422 109),(R u109 Z2422 109)⟩⟩,⟨⟨Z384,Z3270,Z384,Z384⟩,⟨(R u25 (R Z1260 u17 17) 25),Z4759,(R u25 (R Z1260 u17 17) 25),(R u25 (R Z1260 u17 17) 25)⟩,⟨(R (R Z1972 u70 70) u98 98),Z5364,(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,⟨(R u113 Z2555 113),Z5867,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z591 u10 10),Z3380,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1501,Z4870,Z1501,Z1501⟩,⟨Z2068,Z5503,Z2068,Z2068⟩,(R u55 Z2789 55)⟩,⟨⟨Z795,Z3645,Z795,Z795⟩,⟨Z1576,(R Z5008 u76 76),Z1576,Z1576⟩,⟨Z2256,Z5648,Z2256,Z2256⟩,Z2973⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3173,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1125 u70 70),Z4014,(R Z1125 u70 70),(R Z1125 u70 70)⟩,⟨Z1798,Z5242,Z1798,Z1798⟩,⟨Z2467,(R Z5801 u106 106),Z2467,Z2467⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3287,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u25 Z1353 25),Z4789,(R u25 Z1353 25),(R u25 Z1353 25)⟩,⟨Z2008,Z5387,Z2008,Z2008⟩,⟨(R u84 Z2661 84),Z5889,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u74 Z709 74),Z3433,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1519,Z4893,Z1519,Z1519⟩,⟨(R Z2107 u33 33),(R Z5552 u106 106),(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R u55 Z2811 55)⟩,⟨⟨(R Z828 u76 76),Z3725,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1596,(R Z5030 u76 76),Z1596,Z1596⟩,⟨(R (R Z2290 u76 76) u106 106),Z5699,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3050,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1007 84),Z3811,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1634,(R Z5055 u76 76),Z1634,Z1634⟩,⟨(R u109 Z2327 109),Z5731,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z324,Z3208,Z324,Z324⟩,⟨(R Z1180 u119 119),Z4472,(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨Z1849,Z5288,Z1849,Z1849⟩,⟨(R u49 Z2490 49),Z5828,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z522,Z3308,Z522,Z522⟩,⟨(R u20 Z1411 20),Z4825,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2039,Z5449,Z2039,Z2039⟩,Z2754⟩,⟨⟨Z761,Z3557,Z761,Z761⟩,⟨Z1540,(R Z4955 u76 76),Z1540,Z1540⟩,⟨Z2223,Z5613,Z2223,Z2223⟩,(R Z2891 u119 119)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3084,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1025,Z3845,Z1025,Z1025⟩,⟨Z1654,Z5138,Z1654,Z1654⟩,⟨(R u45 Z2384 45),Z5751,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z347,(R Z3258 u119 119),Z347,Z347⟩,⟨(R u84 Z1227 84),(R Z4733 u76 76),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u109 Z1912 109),Z5322,(R u109 Z1912 109),(R u109 Z1912 109)⟩,⟨(R u113 Z2518 113),(R Z5847 u106 106),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z559 u76 76),Z3324,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1475,Z4854,Z1475,Z1475⟩,⟨Z2056,(R Z5481 u106 106),Z2056,Z2056⟩,Z2775⟩,⟨⟨Z781,Z3613,Z781,Z781⟩,⟨Z1557,(R Z4988 u76 76),Z1557,Z1557⟩,⟨Z2243,(R Z5634 u106 106),Z2243,Z2243⟩,Z2952⟩⟩,⟨⟨⟨(R u6 (R u1 Z195 1) 6),(R u109 Z3134 109),(R u6 (R u1 Z195 1) 6),(R u6 (R u1 Z195 1) 6)⟩,⟨(R u6 Z1084 6),Z3874,(R u6 Z1084 6),(R u6 Z1084 6)⟩,⟨(R u34 (R (R Z1737 u2 2) u33 33) 34),Z5214,(R u34 (R (R Z1737 u2 2) u33 33) 34),(R u34 (R (R Z1737 u2 2) u33 33) 34)⟩,⟨Z2440,(R Z5773 u106 106),Z2440,Z2440⟩⟩,⟨⟨Z389,Z3275,Z389,Z389⟩,⟨(R u25 Z1295 25),Z4765,(R u25 Z1295 25),(R u25 Z1295 25)⟩,⟨(R (R Z1976 u70 70) u98 98),Z5368,(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,⟨(R u55 (R u49 Z2587 49) 55),Z5872,(R u55 (R u49 Z2587 49) 55),(R u55 (R u49 Z2587 49) 55)⟩⟩,⟨⟨(R u109 Z653 109),Z3386,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1505,Z4875,Z1505,Z1505⟩,⟨Z2072,Z5508,Z2072,Z2072⟩,(R u55 Z2794 55)⟩,⟨⟨Z805,Z3654,Z805,Z805⟩,⟨Z1581,(R Z5013 u76 76),Z1581,Z1581⟩,⟨Z2260,Z5654,Z2260,Z2260⟩,(R Z2993 u106 106)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3186,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u55 Z1133 55),(R Z4102 u76 76),(R u55 Z1133 55),(R u55 Z1133 55)⟩,⟨Z1809,Z5247,Z1809,Z1809⟩,⟨Z2472,Z5807,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z447 65),Z3292,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1373,Z4798,Z1373,Z1373⟩,⟨Z2021,(R Z5397 u106 106),Z2021,Z2021⟩,(R u84 Z2670 84)⟩,⟨⟨(R Z721 u70 70),Z3460,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1524,Z4897,Z1524,Z1524⟩,⟨(R u34 Z2138 34),(R Z5566 u106 106),(R u34 Z2138 34),(R u34 Z2138 34)⟩,(R u55 Z2842 55)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3735,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1600,(R (R Z5037 u76 76) u106 106),Z1600,Z1600⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5710 u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3033,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z962 u17 17),Z3760,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1605,(R Z5042 u76 76),Z1605,Z1605⟩,⟨(R u109 Z2315 109),Z5719,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u6 (R Z272 u2 2) 6),Z3196,(R u6 (R Z272 u2 2) 6),(R u6 (R Z272 u2 2) 6)⟩,⟨Z1157,Z4318,Z1157,Z1157⟩,⟨Z1817,Z5264,Z1817,Z1817⟩,⟨Z2477,Z5813,Z2477,Z2477⟩⟩,⟨⟨(R (R (R u74 Z508 74) u76 76) u106 106),Z3297,(R (R (R u74 Z508 74) u76 76) u106 106),(R (R (R u74 Z508 74) u76 76) u106 106)⟩,⟨Z1386,Z4805,Z1386,Z1386⟩,⟨(R Z2028 u119 119),Z5414,(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z2681⟩,⟨⟨Z741,Z3505,Z741,Z741⟩,⟨Z1529,Z4902,Z1529,Z1529⟩,⟨Z2197,Z5592,Z2197,Z2197⟩,Z2866⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3058,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1013 84),Z3818,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1640,Z5087,Z1640,Z1640⟩,⟨(R u45 Z2332 45),(R Z5736 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z331,Z3218,Z331,Z331⟩,⟨(R u20 Z1199 20),Z4560,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z1861,Z5299,Z1861,Z1861⟩,⟨(R u49 Z2499 49),Z5833,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z532,Z3313,Z532,Z532⟩,⟨(R u84 Z1431 84),Z4833,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2044,Z5460,Z2044,Z2044⟩,Z2759⟩,⟨⟨Z769,Z3598,Z769,Z769⟩,⟨Z1545,(R Z4965 u76 76),Z1545,Z1545⟩,⟨Z2231,Z5621,Z2231,Z2231⟩,(R u49 (R u25 Z2908 25) 49)⟩⟩,⟨⟨⟨Z139,Z3091,Z139,Z139⟩,⟨Z1051,Z3853,Z1051,Z1051⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5148,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2409 109),Z5757,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z352,(R Z3263 u119 119),Z352,Z352⟩,⟨(R u25 Z1241 25),(R (R Z4744 u76 76) u106 106),(R u25 Z1241 25),(R u25 Z1241 25)⟩,⟨(R u34 (R u6 Z1937 6) 34),Z5341,(R u34 (R u6 Z1937 6) 34),(R u34 (R u6 Z1937 6) 34)⟩,⟨(R u49 Z2527 49),Z5853,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z564,Z3337,Z564,Z564⟩,⟨Z1487,Z4860,Z1487,Z1487⟩,⟨Z2061,Z5487,Z2061,Z2061⟩,Z2780⟩,⟨⟨Z786,Z3633,Z786,Z786⟩,⟨Z1562,(R Z4998 u76 76),Z1562,Z1562⟩,⟨Z2248,Z5640,Z2248,Z2248⟩,Z2963⟩⟩,⟨⟨⟨(R u65 Z232 65),(R u109 Z3145 109),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1106,Z3882,Z1106,Z1106⟩,⟨(R Z1786 u33 33),Z5219,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2455,Z5784,Z2455,Z2455⟩⟩,⟨⟨(R Z402 u70 70),Z3280,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u74 Z1330 74),Z4773,(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨(R u55 Z1987 55),Z5373,(R u55 Z1987 55),(R u55 Z1987 55)⟩,⟨(R u113 Z2615 113),Z5880,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u109 Z664 109),Z3422,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1511,Z4880,Z1511,Z1511⟩,⟨Z2077,Z5526,Z2077,Z2077⟩,(R u55 Z2802 55)⟩,⟨⟨Z817,Z3694,Z817,Z817⟩,⟨Z1587,(R (R Z5022 u76 76) u106 106),Z1587,Z1587⟩,⟨Z2266,Z5661,Z2266,Z2266⟩,(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3042,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z970 84),Z3765,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1613,(R Z5047 u76 76),Z1613,Z1613⟩,⟨(R u109 Z2320 109),Z5724,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z308,Z3200,Z308,Z308⟩,⟨Z1167,Z4350,Z1167,Z1167⟩,⟨(R u34 Z1821 34),Z5268,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2481,(R Z5819 u106 106),Z2481,Z2481⟩⟩,⟨⟨Z512,Z3301,Z512,Z512⟩,⟨(R Z1390 u89 89),Z4810,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2032,Z5435,Z2032,Z2032⟩,(R u113 Z2712 113)⟩,⟨⟨Z752,Z3519,Z752,Z752⟩,⟨Z1533,(R Z4932 u76 76),Z1533,Z1533⟩,⟨Z2210,(R Z5601 u106 106),Z2210,Z2210⟩,Z2881⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3076,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1017 84),Z3823,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1645,Z5110,Z1645,Z1645⟩,⟨(R u109 Z2358 109),Z5742,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z336,Z3238,Z336,Z336⟩,⟨(R u84 Z1214 84),Z4608,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R Z1867 u98 98),Z5308,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u113 Z2508 113),(R Z5839 u106 106),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z536,Z3317,Z536,Z536⟩,⟨Z1447,Z4841,Z1447,Z1447⟩,⟨Z2048,Z5465,Z2048,Z2048⟩,Z2764⟩,⟨⟨Z773,Z3603,Z773,Z773⟩,⟨Z1549,(R Z4980 u76 76),Z1549,Z1549⟩,⟨Z2235,Z5626,Z2235,Z2235⟩,(R u113 Z2924 113)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3099,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1071,Z3857,Z1071,Z1071⟩,⟨(R u34 Z1724 34),(R Z5177 u106 106),(R u34 Z1724 34),(R u34 Z1724 34)⟩,⟨(R u109 Z2419 109),(R Z5761 u106 106),(R u109 Z2419 109),(R u109 Z2419 109)⟩⟩,⟨⟨Z362,Z3267,Z362,Z362⟩,⟨(R u25 (R Z1256 u17 17) 25),Z4752,(R u25 (R Z1256 u17 17) 25),(R u25 (R Z1256 u17 17) 25)⟩,⟨Z1953,Z5348,Z1953,Z1953⟩,⟨(R u113 Z2549 113),Z5861,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z588 u10 10),Z3375,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R Z1498 u89 89),Z4867,(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨Z2065,Z5494,Z2065,Z2065⟩,Z2784⟩,⟨⟨Z792,Z3641,Z792,Z792⟩,⟨Z1573,(R (R Z5005 u76 76) u106 106),Z1573,Z1573⟩,⟨Z2253,Z5645,Z2253,Z2253⟩,Z2969⟩⟩,⟨⟨⟨(R Z244 u70 70),Z3158,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1117,Z3890,Z1117,Z1117⟩,⟨(R Z1791 u33 33),Z5238,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2460,Z5792,Z2460,Z2460⟩⟩,⟨⟨Z406,Z3284,Z406,Z406⟩,⟨(R Z1336 u89 89),(R Z4777 u106 106),(R Z1336 u89 89),(R Z1336 u89 89)⟩,⟨(R u55 Z1997 55),(R Z5383 u106 106),(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u20 Z2646 20),Z5885,(R u20 Z2646 20),(R u20 Z2646 20)⟩⟩,⟨⟨(R u74 Z698 74),Z3428,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1516,(R Z4888 u106 106),Z1516,Z1516⟩,⟨Z2081,(R Z5544 u106 106),Z2081,Z2081⟩,(R u55 Z2808 55)⟩,⟨⟨(R Z825 u76 76),Z3716,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1592,(R Z5026 u76 76),Z1592,Z1592⟩,⟨Z2274,Z5676,Z2274,Z2274⟩,Z3018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3047,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1004 20),Z3773,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1631,(R Z5051 u76 76),Z1631,Z1631⟩,⟨(R u109 Z2324 109),Z5728,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z321,Z3205,Z321,Z321⟩,⟨(R Z1177 u119 119),Z4446,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u34 Z1832 34),Z5281,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨Z2485,Z5824,Z2485,Z2485⟩⟩,⟨⟨Z518,Z3305,Z518,Z518⟩,⟨(R u20 Z1402 20),(R Z4819 u106 106),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2036,Z5440,Z2036,Z2036⟩,(R u113 Z2726 113)⟩,⟨⟨Z757,Z3525,Z757,Z757⟩,⟨Z1537,(R Z4946 u76 76),Z1537,Z1537⟩,⟨Z2219,Z5605,Z2219,Z2219⟩,(R Z2888 u119 119)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3080,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1021 84),Z3830,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1651,Z5124,Z1651,Z1651⟩,⟨(R u109 Z2365 109),Z5747,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z343,Z3247,Z343,Z343⟩,⟨(R u84 Z1221 84),(R Z4672 u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u109 Z1899 109),Z5316,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u113 Z2512 113),(R Z5844 u106 106),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z556,Z3321,Z556,Z556⟩,⟨(R u25 Z1458 25),Z4851,(R u25 Z1458 25),(R u25 Z1458 25)⟩,⟨Z2053,Z5475,Z2053,Z2053⟩,Z2772⟩,⟨⟨Z777,Z3609,Z777,Z777⟩,⟨Z1553,(R Z4985 u76 76),Z1553,Z1553⟩,⟨Z2240,Z5631,Z2240,Z2240⟩,(R Z2942 u89 89)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3103,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1076,Z3863,Z1076,Z1076⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5197,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u109 Z2423 109),Z5767,(R u109 Z2423 109),(R u109 Z2423 109)⟩⟩,⟨⟨Z386,Z3271,Z386,Z386⟩,⟨(R u25 (R Z1261 u17 17) 25),(R Z4761 u106 106),(R u25 (R Z1261 u17 17) 25),(R u25 (R Z1261 u17 17) 25)⟩,⟨(R (R Z1973 u70 70) u98 98),Z5365,(R (R Z1973 u70 70) u98 98),(R (R Z1973 u70 70) u98 98)⟩,⟨(R u113 Z2557 113),Z5869,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u45 Z622 45),Z3382,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1502,Z4871,Z1502,Z1502⟩,⟨Z2069,Z5504,Z2069,Z2069⟩,(R u55 Z2790 55)⟩,⟨⟨Z796,Z3647,Z796,Z796⟩,⟨Z1577,(R Z5009 u76 76),Z1577,Z1577⟩,⟨Z2257,Z5649,Z2257,Z2257⟩,Z2976⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3176,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1126 u70 70),Z4030,(R Z1126 u70 70),(R Z1126 u70 70)⟩,⟨Z1799,Z5244,Z1799,Z1799⟩,⟨Z2468,Z5803,Z2468,Z2468⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3288,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u25 Z1354 25),Z4790,(R u25 Z1354 25),(R u25 Z1354 25)⟩,⟨Z2010,Z5389,Z2010,Z2010⟩,⟨(R u84 Z2663 84),Z5890,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u74 Z710 74),Z3434,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1521,Z4894,Z1521,Z1521⟩,⟨(R u109 Z2121 109),Z5555,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u55 Z2812 55)⟩,⟨⟨(R Z829 u76 76),Z3726,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1597,(R Z5031 u76 76),Z1597,Z1597⟩,⟨(R (R Z2291 u76 76) u106 106),Z5704,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,Z3023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3051,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1008 84),Z3813,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1635,Z5058,Z1635,Z1635⟩,⟨(R u109 Z2328 109),(R Z5732 u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z325,Z3209,Z325,Z325⟩,⟨(R Z1181 u119 119),Z4536,(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨Z1850,(R Z5292 u106 106),Z1850,Z1850⟩,⟨(R u49 Z2491 49),Z5829,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z524,Z3309,Z524,Z524⟩,⟨(R u20 Z1414 20),Z4829,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2040,Z5450,Z2040,Z2040⟩,Z2755⟩,⟨⟨Z762,Z3559,Z762,Z762⟩,⟨Z1541,(R Z4956 u76 76),Z1541,Z1541⟩,⟨Z2224,Z5616,Z2224,Z2224⟩,Z2892⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3085,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1045 u17 17),Z3847,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z1655,Z5139,Z1655,Z1655⟩,⟨(R u45 Z2385 45),Z5752,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z348,(R Z3259 u119 119),Z348,Z348⟩,⟨Z1232,(R Z4737 u76 76),Z1232,Z1232⟩,⟨Z1920,Z5323,Z1920,Z1920⟩,⟨(R u113 Z2519 113),(R Z5848 u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z560 u76 76),Z3325,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1476,Z4855,Z1476,Z1476⟩,⟨Z2057,Z5483,Z2057,Z2057⟩,Z2776⟩,⟨⟨Z782,Z3614,Z782,Z782⟩,⟨Z1558,(R Z4989 u76 76),Z1558,Z1558⟩,⟨Z2244,(R Z5635 u106 106),Z2244,Z2244⟩,Z2958⟩⟩,⟨⟨⟨(R u6 (R u1 Z199 1) 6),(R u109 Z3137 109),(R u6 (R u1 Z199 1) 6),(R u6 (R u1 Z199 1) 6)⟩,⟨Z1085,Z3875,Z1085,Z1085⟩,⟨Z1765,(R Z5215 u106 106),Z1765,Z1765⟩,⟨Z2446,Z5779,Z2446,Z2446⟩⟩,⟨⟨Z397,Z3276,Z397,Z397⟩,⟨(R u25 Z1297 25),Z4766,(R u25 Z1297 25),(R u25 Z1297 25)⟩,⟨Z1977,Z5369,Z1977,Z1977⟩,⟨(R u55 (R u49 Z2588 49) 55),Z5874,(R u55 (R u49 Z2588 49) 55),(R u55 (R u49 Z2588 49) 55)⟩⟩,⟨⟨(R u109 Z654 109),Z3388,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1506,(R Z4876 u106 106),Z1506,Z1506⟩,⟨Z2073,(R Z5514 u106 106),Z2073,Z2073⟩,(R u55 Z2795 55)⟩,⟨⟨Z806,Z3689,Z806,Z806⟩,⟨Z1582,(R Z5015 u76 76),Z1582,Z1582⟩,⟨Z2261,(R Z5656 u106 106),Z2261,Z2261⟩,Z2994⟩⟩,⟨⟨⟨(R u6 Z267 6),Z3189,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨Z1143,(R Z4104 u76 76),Z1143,Z1143⟩,⟨Z1812,Z5254,Z1812,Z1812⟩,⟨Z2473,Z5808,Z2473,Z2473⟩⟩,⟨⟨(R u74 Z491 74),Z3293,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1374,Z4799,Z1374,Z1374⟩,⟨(R Z2024 u119 119),Z5403,(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R u84 Z2672 84)⟩,⟨⟨Z724,Z3469,Z724,Z724⟩,⟨Z1525,Z4898,Z1525,Z1525⟩,⟨(R u34 Z2147 34),Z5573,(R u34 Z2147 34),(R u34 Z2147 34)⟩,(R u55 Z2843 55)⟩,⟨⟨(R u84 Z920 84),Z3738,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1601,(R (R Z5038 u76 76) u106 106),Z1601,Z1601⟩,⟨(R u45 Z2297 45),Z5712,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3035,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u84 Z967 84),Z3761,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1606,(R Z5043 u76 76),Z1606,Z1606⟩,⟨(R u109 Z2316 109),Z5720,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u6 (R Z273 u2 2) 6),Z3197,(R u6 (R Z273 u2 2) 6),(R u6 (R Z273 u2 2) 6)⟩,⟨Z1158,Z4322,Z1158,Z1158⟩,⟨Z1818,Z5265,Z1818,Z1818⟩,⟨Z2478,Z5815,Z2478,Z2478⟩⟩,⟨⟨(R (R (R u74 Z509 74) u76 76) u106 106),Z3298,(R (R (R u74 Z509 74) u76 76) u106 106),(R (R (R u74 Z509 74) u76 76) u106 106)⟩,⟨Z1387,(R Z4806 u106 106),Z1387,Z1387⟩,⟨(R Z2029 u119 119),Z5416,(R Z2029 u119 119),(R Z2029 u119 119)⟩,(R u55 (R u49 Z2682 49) 55)⟩,⟨⟨Z744,Z3512,Z744,Z744⟩,⟨Z1530,Z4903,Z1530,Z1530⟩,⟨Z2198,Z5593,Z2198,Z2198⟩,Z2877⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3064,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u84 Z1014 84),Z3820,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1641,Z5090,Z1641,Z1641⟩,⟨(R u45 Z2334 45),(R Z5737 u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z333,(R u55 Z3220 55),Z333,Z333⟩,⟨(R u20 Z1201 20),Z4570,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z1862,Z5302,Z1862,Z1862⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z5834,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z533,Z3314,Z533,Z533⟩,⟨(R u84 Z1435 84),Z4836,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2045,Z5461,Z2045,Z2045⟩,Z2760⟩,⟨⟨Z770,Z3599,Z770,Z770⟩,⟨Z1546,(R Z4973 u76 76),Z1546,Z1546⟩,⟨Z2232,Z5622,Z2232,Z2232⟩,(R u49 (R u25 Z2911 25) 49)⟩⟩,⟨⟨⟨Z141,Z3092,Z141,Z141⟩,⟨Z1053,Z3854,Z1053,Z1053⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5156,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2410 109),Z5758,(R u109 Z2410 109),(R u109 Z2410 109)⟩⟩,⟨⟨Z353,Z3264,Z353,Z353⟩,⟨(R u25 Z1242 25),(R Z4745 u76 76),(R u25 Z1242 25),(R u25 Z1242 25)⟩,⟨(R u6 Z1940 6),Z5343,(R u6 Z1940 6),(R u6 Z1940 6)⟩,⟨(R u49 (R u34 Z2528 34) 49),Z5856,(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩⟩,⟨⟨Z572,Z3341,Z572,Z572⟩,⟨Z1488,Z4862,Z1488,Z1488⟩,⟨Z2062,(R Z5488 u106 106),Z2062,Z2062⟩,Z2781⟩,⟨⟨Z788,Z3635,Z788,Z788⟩,⟨Z1563,(R Z5002 u76 76),Z1563,Z1563⟩,⟨Z2249,Z5641,Z2249,Z2249⟩,Z2965⟩⟩,⟨⟨⟨(R u65 Z233 65),(R u109 Z3147 109),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1107,Z3887,Z1107,Z1107⟩,⟨(R Z1787 u33 33),Z5220,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2456,Z5785,Z2456,Z2456⟩⟩,⟨⟨(R Z403 u70 70),Z3281,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u74 Z1331 74),Z4774,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R u55 Z1989 55),Z5374,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u113 Z2616 113),Z5881,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z665,Z3424,Z665,Z665⟩,⟨Z1512,(R Z4883 u106 106),Z1512,Z1512⟩,⟨Z2078,Z5527,Z2078,Z2078⟩,(R u55 Z2803 55)⟩,⟨⟨Z818,Z3696,Z818,Z818⟩,⟨Z1588,(R Z5023 u76 76),Z1588,Z1588⟩,⟨Z2267,Z5662,Z2267,Z2267⟩,Z2999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3044,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z971 84),Z3767,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1616,(R Z5048 u76 76),Z1616,Z1616⟩,⟨(R u109 Z2321 109),(R Z5725 u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z309,Z3201,Z309,Z309⟩,⟨Z1169,Z4366,Z1169,Z1169⟩,⟨(R u34 Z1822 34),Z5269,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2482,(R Z5820 u106 106),Z2482,Z2482⟩⟩,⟨⟨Z515,Z3302,Z515,Z515⟩,⟨(R Z1391 u89 89),Z4811,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2033,(R Z5436 u106 106),Z2033,Z2033⟩,(R u113 Z2713 113)⟩,⟨⟨Z753,Z3521,Z753,Z753⟩,⟨Z1534,(R Z4934 u76 76),Z1534,Z1534⟩,⟨Z2212,Z5602,Z2212,Z2212⟩,Z2882⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3077,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1018 84),Z3824,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1646,Z5116,Z1646,Z1646⟩,⟨(R u109 Z2359 109),Z5743,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z340,Z3241,Z340,Z340⟩,⟨(R u84 Z1215 84),Z4636,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z1868 u98 98),Z5309,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2509 113),(R Z5841 u106 106),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z537,Z3318,Z537,Z537⟩,⟨(R u25 Z1448 25),Z4844,(R u25 Z1448 25),(R u25 Z1448 25)⟩,⟨Z2050,Z5468,Z2050,Z2050⟩,Z2768⟩,⟨⟨Z774,Z3604,Z774,Z774⟩,⟨Z1550,(R Z4982 u76 76),Z1550,Z1550⟩,⟨Z2236,Z5627,Z2236,Z2236⟩,(R u113 Z2927 113)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3100,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1072,Z3858,Z1072,Z1072⟩,⟨(R u34 Z1726 34),Z5178,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R u109 Z2420 109),Z5764,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u6 Z368 6),Z3268,(R u6 Z368 6),(R u6 Z368 6)⟩,⟨(R u25 (R Z1257 u17 17) 25),Z4753,(R u25 (R Z1257 u17 17) 25),(R u25 (R Z1257 u17 17) 25)⟩,⟨Z1964,Z5352,Z1964,Z1964⟩,⟨(R u113 Z2550 113),Z5863,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z589 u10 10),Z3376,(R Z589 u10 10),(R Z589 u10 10)⟩,⟨(R Z1499 u89 89),Z4868,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨Z2066,Z5499,Z2066,Z2066⟩,Z2785⟩,⟨⟨Z793,Z3642,Z793,Z793⟩,⟨Z1574,(R Z5006 u76 76),Z1574,Z1574⟩,⟨Z2254,Z5646,Z2254,Z2254⟩,Z2970⟩⟩,⟨⟨⟨(R u6 Z249 6),Z3169,(R u6 Z249 6),(R u6 Z249 6)⟩,⟨Z1120,Z3990,Z1120,Z1120⟩,⟨Z1796,Z5239,Z1796,Z1796⟩,⟨Z2461,(R Z5796 u106 106),Z2461,Z2461⟩⟩,⟨⟨(R u25 (R u1 Z420 1) 25),Z3285,(R u25 (R u1 Z420 1) 25),(R u25 (R u1 Z420 1) 25)⟩,⟨Z1341,Z4784,Z1341,Z1341⟩,⟨Z2004,Z5385,Z2004,Z2004⟩,⟨(R u20 Z2647 20),Z5886,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z700,Z3430,Z700,Z700⟩,⟨Z1517,Z4889,Z1517,Z1517⟩,⟨Z2082,Z5549,Z2082,Z2082⟩,(R u55 Z2809 55)⟩,⟨⟨(R Z826 u76 76),Z3718,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1594,(R Z5028 u76 76),Z1594,Z1594⟩,⟨Z2276,Z5677,Z2276,Z2276⟩,Z3020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3048,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1005 20),Z3774,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1632,(R Z5052 u76 76),Z1632,Z1632⟩,⟨(R u109 Z2325 109),Z5729,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z322,Z3206,Z322,Z322⟩,⟨(R Z1178 u119 119),Z4450,(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨(R u34 Z1833 34),Z5282,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2486,Z5826,Z2486,Z2486⟩⟩,⟨⟨Z519,Z3306,Z519,Z519⟩,⟨(R u20 Z1405 20),Z4821,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2037,Z5443,Z2037,Z2037⟩,Z2734⟩,⟨⟨Z758,Z3553,Z758,Z758⟩,⟨Z1538,(R Z4947 u76 76),Z1538,Z1538⟩,⟨Z2221,Z5607,Z2221,Z2221⟩,(R Z2889 u119 119)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3081,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1022 84),Z3842,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1652,Z5125,Z1652,Z1652⟩,⟨(R Z2381 u106 106),Z5748,(R Z2381 u106 106),(R Z2381 u106 106)⟩⟩,⟨⟨Z344,Z3250,Z344,Z344⟩,⟨(R u84 Z1225 84),Z4694,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u109 Z1906 109),Z5318,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2515 113),(R Z5845 u106 106),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z557,Z3322,Z557,Z557⟩,⟨(R u25 Z1464 25),(R Z4852 u106 106),(R u25 Z1464 25),(R u25 Z1464 25)⟩,⟨Z2054,Z5477,Z2054,Z2054⟩,Z2773⟩,⟨⟨Z778,Z3610,Z778,Z778⟩,⟨Z1555,(R Z4986 u76 76),Z1555,Z1555⟩,⟨Z2241,(R Z5632 u106 106),Z2241,Z2241⟩,Z2946⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3104,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u6 Z1079 6),Z3866,(R u6 Z1079 6),(R u6 Z1079 6)⟩,⟨(R u34 (R (R Z1735 u2 2) u33 33) 34),Z5210,(R u34 (R (R Z1735 u2 2) u33 33) 34),(R u34 (R (R Z1735 u2 2) u33 33) 34)⟩,⟨(R u109 Z2424 109),(R Z5770 u106 106),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z387,Z3272,Z387,Z387⟩,⟨Z1288,Z4763,Z1288,Z1288⟩,⟨(R Z1974 u70 70),(R Z5366 u106 106),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2575,Z5870,Z2575,Z2575⟩⟩,⟨⟨(R u45 Z634 45),Z3384,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1503,Z4872,Z1503,Z1503⟩,⟨Z2070,Z5505,Z2070,Z2070⟩,(R u55 Z2791 55)⟩,⟨⟨Z801,Z3649,Z801,Z801⟩,⟨Z1578,(R Z5010 u76 76),Z1578,Z1578⟩,⟨Z2258,Z5651,Z2258,Z2258⟩,Z2979⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3179,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1128 u70 70),Z4032,(R Z1128 u70 70),(R Z1128 u70 70)⟩,⟨Z1800,Z5245,Z1800,Z1800⟩,⟨Z2469,Z5804,Z2469,Z2469⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3289,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u25 Z1357 25),Z4794,(R u25 Z1357 25),(R u25 Z1357 25)⟩,⟨Z2012,Z5392,Z2012,Z2012⟩,(R u84 Z2664 84)⟩,⟨⟨Z713,Z3437,Z713,Z713⟩,⟨Z1522,Z4895,Z1522,Z1522⟩,⟨(R u109 Z2122 109),Z5560,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u55 Z2813 55)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3727,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1598,(R Z5035 u76 76),Z1598,Z1598⟩,⟨(R (R Z2292 u76 76) u106 106),Z5708,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3052,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1009 84),Z3814,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1636,Z5062,Z1636,Z1636⟩,⟨Z2329,(R Z5733 u106 106),Z2329,Z2329⟩⟩,⟨⟨Z326,Z3210,Z326,Z326⟩,⟨Z1182,Z4552,Z1182,Z1182⟩,⟨Z1851,(R Z5295 u106 106),Z1851,Z1851⟩,⟨(R u49 Z2492 49),Z5830,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z528,Z3310,Z528,Z528⟩,⟨(R u84 Z1422 84),Z4830,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2041,Z5452,Z2041,Z2041⟩,Z2756⟩,⟨⟨Z764,Z3560,Z764,Z764⟩,⟨Z1542,(R Z4957 u76 76),Z1542,Z1542⟩,⟨Z2225,(R Z5618 u106 106),Z2225,Z2225⟩,Z2893⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3088,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1046 u17 17),Z3849,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1656,(R Z5141 u106 106),Z1656,Z1656⟩,⟨(R u45 Z2386 45),Z5753,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z349,Z3260,Z349,Z349⟩,⟨(R u25 Z1236 25),(R Z4740 u76 76),(R u25 Z1236 25),(R u25 Z1236 25)⟩,⟨Z1924,Z5326,Z1924,Z1924⟩,⟨(R u113 Z2521 113),(R Z5849 u106 106),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z561 u76 76),Z3326,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1477,Z4857,Z1477,Z1477⟩,⟨Z2058,Z5484,Z2058,Z2058⟩,Z2777⟩,⟨⟨Z783,Z3619,Z783,Z783⟩,⟨Z1559,(R Z4990 u76 76),Z1559,Z1559⟩,⟨Z2245,(R Z5637 u106 106),Z2245,Z2245⟩,Z2959⟩⟩,⟨⟨⟨(R u6 (R u1 Z200 1) 6),(R u109 Z3139 109),(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,⟨(R u6 Z1086 6),Z3876,(R u6 Z1086 6),(R u6 Z1086 6)⟩,⟨Z1770,Z5216,Z1770,Z1770⟩,⟨Z2452,Z5780,Z2452,Z2452⟩⟩,⟨⟨Z399,Z3277,Z399,Z399⟩,⟨(R Z1314 u10 10),Z4767,(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨(R u55 Z1983 55),Z5370,(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨(R u49 Z2589 49),Z5876,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u109 Z657 109),Z3390,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1508,Z4877,Z1508,Z1508⟩,⟨Z2074,Z5516,Z2074,Z2074⟩,(R u55 Z2796 55)⟩,⟨⟨Z807,Z3690,Z807,Z807⟩,⟨Z1583,(R Z5017 u76 76),Z1583,Z1583⟩,⟨Z2262,Z5658,Z2262,Z2262⟩,(R Z2995 u106 106)⟩⟩,⟨⟨⟨(R u6 (R Z268 u2 2) 6),Z3191,(R u6 (R Z268 u2 2) 6),(R u6 (R Z268 u2 2) 6)⟩,⟨(R u55 Z1144 55),Z4266,(R u55 Z1144 55),(R u55 Z1144 55)⟩,⟨Z1813,Z5260,Z1813,Z1813⟩,⟨Z2474,Z5810,Z2474,Z2474⟩⟩,⟨⟨(R u74 Z502 74),Z3294,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1377,Z4801,Z1377,Z1377⟩,⟨Z2025,Z5408,Z2025,Z2025⟩,(R u84 Z2673 84)⟩,⟨⟨Z729,Z3472,Z729,Z729⟩,⟨Z1526,Z4899,Z1526,Z1526⟩,⟨(R u34 Z2150 34),Z5577,(R u34 Z2150 34),(R u34 Z2150 34)⟩,(R u55 Z2848 55)⟩,⟨⟨(R u84 Z922 84),Z3741,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1602,(R (R Z5039 u76 76) u106 106),Z1602,Z1602⟩,⟨(R u45 Z2312 45),Z5716,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3030⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529135 ok529135)
