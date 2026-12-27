import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s529932 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 66528306159669) (lf 57349) (lf 57349)) (node (lf 53328528793617) (lf 3178813) (lf 53328528793617) (lf 53328528793617)) (node (lf 139100906021045) (lf 9371720694350722990108) (lf 139100906021045) (lf 139100906021045)) (node (lf 66526963769417) (lf 1116998268757901376) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 13624270987) (lf 113643749955258445145505848) (lf 13624270987) (lf 13624270987)) (node (lf 12550774923) (lf 3309935) (lf 12550774923) (lf 12550774923)) (node (lf 7084410014100092207262) (lf 7896026205547059920926) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 12986944728738600517664) (lf 9372062999808240975958) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 7600842271574581174410) (lf 70927023792191) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 63225475784723) (lf 878307492130979886) (lf 63225475784723) (lf 63225475784723)) (node (lf 127008023044231) (lf 9150593961442522431532) (lf 127008023044231) (lf 127008023044231)) (lf 8121032777)) (node (node (lf 118759605141652) (lf 9482770506747171700928) (lf 118759605141652) (lf 118759605141652)) (node (lf 12416639157) (lf 6715326490739862650896) (lf 12416639157) (lf 12416639157)) (node (lf 16174932169) (lf 9371954894725486215220) (lf 16174932169) (lf 16174932169)) (lf 110620845065368920025317422))) (node (node (node (lf 1204359) (lf 139104933028021) (lf 1204359) (lf 1204359)) (node (lf 10805813393) (lf 3195205) (lf 10805813393) (lf 10805813393)) (node (lf 9298023808194401632412) (lf 8265006121918684200988) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 778333) (lf 8855355999663247949896) (lf 778333) (lf 778333))) (node (node (lf 81000834017453136398098442) (lf 9445854497302812360888) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15906250925) (lf 3228023) (lf 15906250925) (lf 15906250925)) (node (lf 106115691421881) (lf 9371810767442782191646) (lf 106115691421881) (lf 106115691421881)) (node (lf 942181) (lf 1556542) (lf 942181) (lf 942181))) (node (node (lf 11879456909) (lf 140204578889967) (lf 11879456909) (lf 11879456909)) (node (lf 33538661834773) (lf 1116999922857476160) (lf 33538661834773) (lf 33538661834773)) (node (lf 14564270217) (lf 864786791604420654) (lf 14564270217) (lf 14564270217)) (lf 16040943819)) (node (node (lf 33537319477269) (lf 3350935) (lf 33537319477269) (lf 33537319477269)) (node (lf 105016045559987) (lf 9150368766067990708240) (lf 105016045559987) (lf 105016045559987)) (node (lf 1008919579920498832) (lf 963870381587464246) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 9372026984762365821102))) (node (node (node (lf 1105927) (lf 69826975162455) (lf 1105927) (lf 1105927)) (node (lf 15369412773) (lf 3277145) (lf 15369412773) (lf 15369412773)) (node (lf 69823216705591) (lf 9150512887853136592924) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056395) (lf 1117004865827668044) (lf 2056395) (lf 2056395))) (node (node (lf 1171471) (lf 68727732019261) (lf 1171471) (lf 1171471)) (node (lf 12819243183) (lf 3211649) (lf 12819243183) (lf 12819243183)) (node (lf 9445602264933327044768) (lf 963857187447930910) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1990891)) (node (node (lf 46732801122323) (lf 70927023808625) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702859493557) (lf 113255335444515) (lf 134702859493557) (lf 134702859493557)) (node (lf 15906480331) (lf 1008901980485746734) (lf 15906480331) (lf 15906480331)) (lf 110016824868412175078228012)) (node (node (lf 103914386137229) (lf 3178773) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150620029082) (lf 9371810759746200797200) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1761367) (lf 9371810782835944980538) (lf 1761367) (lf 1761367)) (lf 16175194345))) (node (node (node (lf 13490004101) (lf 140204310323383) (lf 13490004101) (lf 13490004101)) (node (lf 1368229) (lf 3195235) (lf 1368229) (lf 1368229)) (node (lf 140200686117051) (lf 7084333437505344225310) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510338135) (lf 9150666037728258162766) (lf 6510338135) (lf 6510338135))) (node (node (lf 81605370723245044590043142) (lf 141304224653533) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11879702701) (lf 918841536836894748) (lf 11879702701) (lf 11879702701)) (node (lf 1630279) (lf 7084387488397454164012) (lf 1630279) (lf 1630279)) (lf 1892455)) (node (node (lf 5838921759) (lf 116061638510497148659695680) (lf 5838921759) (lf 5838921759)) (node (lf 7986470967) (lf 1080987063388209187) (lf 7986470967) (lf 7986470967)) (node (lf 13893197967) (lf 864790090139303988) (lf 13893197967) (lf 13893197967)) (lf 9298240007368015970476)) (node (node (lf 86441664369572614550798350) (lf 3277089) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 68723839311901) (lf 9298167898639304491024) (lf 68723839311901) (lf 68723839311901)) (node (lf 135804653068487) (lf 8855337980866691924032) (lf 135804653068487) (lf 135804653068487)) (lf 7986896947)))) (node (node (node (node (lf 90119) (lf 68727329300565) (lf 90119) (lf 90119)) (node (lf 10625756950164884652048) (lf 3309885) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115557138605) (lf 8855247889082935050268) (lf 106115557138605) (lf 106115557138605)) (node (lf 12691900407449987498056) (lf 9371909865326282195008) (lf 12691900407449987498056) (lf 12691900407449987498056))) (node (node (lf 15944059559947) (lf 136905775554777) (lf 15944059559947) (lf 15944059559947)) (node (lf 102266259734666) (lf 3482023) (lf 102266259734666) (lf 102266259734666)) (node (lf 9371810785588483047582) (lf 8264979101420431556638) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101321433) (lf 9372026976508780085344) (lf 15101321433) (lf 15101321433))) (node (node (lf 18143082831885) (lf 69826975227967) (lf 18143082831885) (lf 18143082831885)) (node (lf 92484965266054652776169490) (lf 107214463991860) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8486466154191170060422) (lf 9298276000423524368428) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15638241481)) (node (node (lf 1269787) (lf 9482761497348356702400) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 7600770206279531741200) (lf 12953526453) (lf 12953526453)) (node (lf 16174932113) (lf 8264979114614571089974) (lf 16174932113) (lf 16174932113)) (lf 140203907735787))) (node (node (node (lf 1597587) (lf 1135043461982863540) (lf 1597587) (lf 1597587)) (node (lf 123708011454621) (lf 3342661) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356244535) (lf 9371810766343270563868) (lf 35738356244535) (lf 35738356244535)) (node (lf 1827037) (lf 9371873840927309676616) (lf 1827037) (lf 1827037))) (node (node (lf 95117487743109) (lf 9445854496202495295672) (lf 95117487743109) (lf 95117487743109)) (node (lf 12684992653) (lf 3342711) (lf 12684992653) (lf 12684992653)) (node (lf 106115691323553) (lf 8265042151815214858270) (lf 106115691323553) (lf 106115691323553)) (node (lf 843811) (lf 1949806) (lf 843811) (lf 843811))) (node (node (lf 1204243) (lf 140204310257855) (lf 1204243) (lf 1204243)) (node (lf 64325524299813) (lf 1144021520621748288) (lf 64325524299813) (lf 64325524299813)) (node (lf 13893214411) (lf 9298023799943902789678) (lf 13893214411) (lf 13893214411)) (lf 1941613)) (node (node (lf 88521223397525) (lf 3244301) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685107379) (lf 8855247882485865283600) (lf 12685107379) (lf 12685107379)) (node (lf 1080987069563076752) (lf 1135007169977679926) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 62129856946281))) (node (node (node (lf 4764852231) (lf 113039213253971786519461942) (lf 4764852231) (lf 4764852231)) (node (lf 12282355879) (lf 3473755) (lf 12282355879) (lf 12282355879)) (node (lf 69823216672815) (lf 1116978477548601372) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810525) (lf 9371954907919625748556) (lf 1810525) (lf 1810525))) (node (node (lf 25839664226311) (lf 68727329366077) (lf 25839664226311) (lf 25839664226311)) (node (lf 131403519221903) (lf 3342721) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728707) (lf 1144001175227105310) (lf 1728707) (lf 1728707)) (lf 1876069)) (node (node (lf 10182981059645553156114) (lf 70927023743041) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 134702322458773) (lf 1135020364117164067) (lf 134702322458773) (lf 134702322458773)) (node (lf 15906480269) (lf 8855401021365870575662) (lf 15906480269) (lf 15906480269)) (lf 139104127639725)) (node (node (lf 6936696433977169445004) (lf 3293461) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738222026781) (lf 9371846788543219826704) (lf 35738222026781) (lf 35738222026781)) (node (lf 5973401671) (lf 9371864826031473524794) (lf 5973401671) (lf 5973401671)) (lf 17248952557))) (node (node (node (lf 1138699) (lf 9372063017957968363702) (lf 1138699) (lf 1138699)) (node (lf 1908903) (lf 3342691) (lf 1908903) (lf 1908903)) (node (lf 140200686117039) (lf 7895990176750040891422) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101321431) (lf 1144031961552699476) (lf 15101321431) (lf 15101321431))) (node (node (lf 113810124972175) (lf 139104664527037) (lf 113810124972175) (lf 113810124972175)) (node (lf 12953460909) (lf 783713199668355102) (lf 12953460909) (lf 12953460909)) (node (lf 12027736550504854519879) (lf 864785692092792876) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 16040927463)) (node (node (lf 1252047979033018374) (lf 141304359002361) (lf 1252047979033018374) (lf 1252047979033018374)) (node (lf 105015642841255) (lf 1144050653250650147) (lf 105015642841255) (lf 105015642841255)) (node (lf 16040845519) (lf 900818887158333492) (lf 16040845519) (lf 16040845519)) (lf 62129856929871)) (node (node (lf 122606352326799) (lf 3227943) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570745373) (lf 9298275985030361579536) (lf 68723570745373) (lf 68723570745373)) (node (lf 1108007568621101254) (lf 918839882737614912) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 16577896691)))) (node (node (node (node (lf 286731) (lf 112434676557187077582258228) (lf 286731) (lf 286731)) (node (lf 10625756967207516209168) (lf 3244351) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 139101174472861) (lf 837755298235498524) (lf 139101174472861) (lf 139101174472861)) (node (lf 136903762043081) (lf 9371954901322555981888) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 42334217674763) (lf 141303956299961) (lf 42334217674763) (lf 42334217674763)) (node (lf 128655344124042) (lf 3178869) (lf 128655344124042) (lf 128655344124042)) (node (lf 35738356260913) (lf 7527136360068471586846) (lf 35738356260913) (lf 35738356260913)) (node (lf 15101304993) (lf 9372081028500401651824) (lf 15101304993) (lf 15101304993))) (node (node (lf 88520417992845) (lf 141304358985975) (lf 88520417992845) (lf 88520417992845)) (node (lf 92487031319406406267060242) (lf 900827140743299136) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 4899528713) (lf 7084387489496965791790) (lf 4899528713) (lf 4899528713)) (lf 9150666052579048063176)) (node (node (lf 10671579283) (lf 3219847) (lf 10671579283) (lf 10671579283)) (node (lf 16711688377) (lf 6420241635954756255760) (lf 16711688377) (lf 16711688377)) (node (lf 16175079629) (lf 864791189650931766) (lf 16175079629) (lf 16175079629)) (lf 132507191861423))) (node (node (node (lf 106501) (lf 2023543) (lf 106501) (lf 106501)) (node (lf 303139) (lf 3260743) (lf 303139) (lf 303139)) (node (lf 35738356211759) (lf 8855337961075482624028) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810587) (lf 1117002666804412488) (lf 1810587) (lf 1810587))) (node (node (lf 112711552835717) (lf 16980599027) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577741) (lf 3187075) (lf 130304007577741) (lf 130304007577741)) (node (lf 141300197728433) (lf 8265060166213724373022) (lf 141300197728433) (lf 141300197728433)) (lf 13060808272824844976162)) (node (node (lf 417811) (lf 9445881521099733975230) (lf 417811) (lf 417811)) (node (lf 134702591025331) (lf 963880284506996808) (lf 134702591025331) (lf 134702591025331)) (node (lf 13893197963) (lf 9371846805035894243374) (lf 13893197963) (lf 13893197963)) (lf 68727060930637)) (node (node (lf 103914386186389) (lf 3162383) (lf 103914386186389) (lf 103914386186389)) (node (lf 16845873339) (lf 8264979093723850162192) (lf 16845873339) (lf 16845873339)) (node (lf 14430134419) (lf 9150548930943806783542) (lf 14430134419) (lf 14430134419)) (lf 13577380161132323242088))) (node (node (node (lf 11208351879) (lf 140204444672243) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981531652230) (lf 3375457) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 96114251527134608856891438) (lf 6715389548831227346974) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 6510321693) (lf 9372062994310682837068) (lf 6510321693) (lf 6510321693))) (node (node (lf 25840603750411) (lf 141304224768237) (lf 25840603750411) (lf 25840603750411)) (node (lf 12819226767) (lf 1143993478645309456) (lf 12819226767) (lf 12819226767)) (node (lf 6778691657) (lf 9298239963929923944478) (lf 6778691657) (lf 6778691657)) (lf 958565)) (node (node (lf 10537312403) (lf 70926889525345) (lf 10537312403) (lf 10537312403)) (node (lf 9002857885867424645268) (lf 131948912214051) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 61028197556295) (lf 9298239972726016966702) (lf 61028197556295) (lf 61028197556295)) (lf 132507057627309)) (node (node (lf 8117414155484147122316) (lf 3227927) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570860085) (lf 8855364976076177129488) (lf 68723570860085) (lf 68723570860085)) (node (lf 7986733143) (lf 9150593969139103825978) (lf 7986733143) (lf 7986733143)) (lf 9445818464107210014896))) (node (node (node (lf 5033287691) (lf 9372058511608756486326) (lf 5033287691) (lf 5033287691)) (node (lf 1515697) (lf 3260781) (lf 1515697) (lf 1515697)) (node (lf 140200551866551) (lf 9297942726354516951070) (lf 140200551866551) (lf 140200551866551)) (node (lf 17114587351) (lf 1117024657037197396) (lf 17114587351) (lf 17114587351))) (node (node (lf 113811198697611) (lf 9445872513900345131196) (lf 113811198697611) (lf 113811198697611)) (node (lf 16174817457) (lf 918821190502735902) (lf 16174817457) (lf 16174817457)) (node (lf 12027736550504854511622) (lf 9150449846254446313516) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 16040911047)) (node (node (lf 12416458901) (lf 141304358969569) (lf 12416458901) (lf 12416458901)) (node (lf 855785096552530086) (lf 702640712344371216) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 122609439662223) (lf 9371864822732938641460) (lf 122609439662223) (lf 122609439662223)) (lf 69826572574767)) (node (node (lf 999887088878043278) (lf 3522857) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 95509714830349899919622172) (lf 7084261378811794538524) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 48934106603593) (lf 927847081992372288) (lf 48934106603593) (lf 48934106603593)) (lf 16846348531)))) (node (node (node (node (lf 1138821) (lf 139104933028083) (lf 1138821) (lf 1138821)) (node (lf 10805829777) (lf 3506497) (lf 10805829777) (lf 10805829777)) (node (lf 139100905906333) (lf 7527136358968959959068) (lf 139100905906333) (lf 139100905906333)) (node (lf 15101272265) (lf 9298276011418640646208) (lf 15101272265) (lf 15101272265))) (node (node (lf 42334217805837) (lf 136905641107641) (lf 42334217805837) (lf 42334217805837)) (node (lf 59927477723173) (lf 3309941) (lf 59927477723173) (lf 59927477723173)) (node (lf 70922862567457) (lf 8265006123018195828766) (lf 70922862567457) (lf 70922862567457)) (node (lf 17248821409) (lf 1212436) (lf 17248821409) (lf 17248821409))) (node (node (lf 11879456911) (lf 141304358953151) (lf 11879456911) (lf 11879456911)) (node (lf 1089971177462849682) (lf 963875879145439267) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14564270279) (lf 9150422825756193669166) (lf 14564270279) (lf 14564270279)) (lf 16846266603)) (node (node (lf 6862900449933387776138) (lf 3285391) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33539064487963) (lf 7527055287578597376016) (lf 33539064487963) (lf 33539064487963)) (node (lf 15101141137) (lf 9371846809433940754486) (lf 15101141137) (lf 15101141137)) (lf 140203773255855))) (node (node (node (lf 10000375941) (lf 66528440279127) (lf 10000375941) (lf 10000375941)) (node (lf 12148121765) (lf 3359055) (lf 12148121765) (lf 12148121765)) (node (lf 69823350956079) (lf 9150503880653881835548) (lf 69823350956079) (lf 69823350956079)) (node (lf 1826971) (lf 9372026963314640552008) (lf 1826971) (lf 1826971))) (node (node (lf 7527046280383705464964) (lf 17114816747) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488437388) (lf 3359103) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7121298999747529801888) (lf 9371864810638310735902) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1876163)) (node (node (lf 12013756563) (lf 2105473) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 927853678659469347) (lf 99517816152213) (lf 99517816152213)) (node (lf 5167996941) (lf 8265069182209072152622) (lf 5167996941) (lf 5167996941)) (lf 110016824881924623630630988)) (node (node (lf 121506840682645) (lf 3293455) (lf 121506840682645) (lf 121506840682645)) (node (lf 12819325083) (lf 864770298930003984) (lf 12819325083) (lf 12819325083)) (node (lf 5973385237) (lf 9372062982216054931510) (lf 5973385237) (lf 5973385237)) (lf 132507192107241))) (node (node (node (lf 4899086345) (lf 136905775440087) (lf 4899086345) (lf 4899086345)) (node (lf 466953) (lf 3490145) (lf 466953) (lf 466953)) (node (lf 96114251522628260181950494) (lf 774706002963824670) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 16980353229) (lf 1144027563506171982) (lf 16980353229) (lf 16980353229))) (node (node (lf 81604190059559036492267526) (lf 139105067180221) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131404458745999) (lf 837755296490479644) (lf 131404458745999) (lf 131404458745999)) (node (lf 1459212463857270788) (lf 9297942734051098345516) (lf 1459212463857270788) (lf 1459212463857270788)) (lf 16443613413)) (node (node (lf 12147925125) (lf 70926621089857) (lf 12147925125) (lf 12147925125)) (node (lf 4228309043) (lf 138551552344148) (lf 4228309043) (lf 4228309043)) (node (lf 12322848423038629232654) (lf 819754093865517108) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 139104127393965)) (node (node (lf 4228128799) (lf 3359007) (lf 4228128799) (lf 4228128799)) (node (lf 35738221977645) (lf 1134986279256752144) (lf 35738221977645) (lf 35738221977645)) (node (lf 122610110881991) (lf 7600959383852160712768) (lf 122610110881991) (lf 122610110881991)) (lf 7852679251))) (node (node (node (lf 1155211) (lf 70926621139033) (lf 1155211) (lf 1155211)) (node (lf 1908921) (lf 3211631) (lf 1908921) (lf 1908921)) (node (lf 105015642808479) (lf 7379517371482252951582) (lf 105015642808479) (lf 105015642808479)) (node (lf 17114587295) (lf 1144050653250650196) (lf 17114587295) (lf 17114587295))) (node (node (lf 113811198828687) (lf 9445872510601273245884) (lf 113811198828687) (lf 113811198828687)) (node (lf 32439284441139) (lf 1144001175226703902) (lf 32439284441139) (lf 32439284441139)) (node (lf 118210990497927) (lf 9298059827641410191404) (lf 118210990497927) (lf 118210990497927)) (lf 15503777959)) (node (node (lf 14563942537) (lf 141304224751857) (lf 14563942537) (lf 14563942537)) (node (lf 1107989974287311014) (lf 9297861653864642740240) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 15101190349) (lf 1144013269855010868) (lf 15101190349) (lf 15101190349)) (lf 69826438291535)) (node (node (lf 999903581552459918) (lf 3277107) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115557187757) (lf 9371657643955939688476) (lf 106115557187757) (lf 106115557187757)) (node (lf 66526426882121) (lf 9298086860234290741312) (lf 66526426882121) (lf 66526426882121)) (lf 16309182643))))) (node (node (node (node (node (lf 90117) (lf 68727597867093) (lf 90117) (lf 90117)) (node (lf 35736342732817) (lf 3195197) (lf 35736342732817) (lf 35736342732817)) (node (lf 103916399599773) (lf 7084333436405832597532) (lf 103916399599773) (lf 103916399599773)) (node (lf 12691792317210438565960) (lf 1135012667535818816) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 1269899) (lf 113643749955257345633878072) (lf 1269899) (lf 1269899)) (node (lf 15772115117) (lf 3342703) (lf 15772115117) (lf 15772115117)) (node (lf 9371810785588751548590) (lf 9150404802561591132190) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 12987084341976450695200) (lf 9372081014206750490710) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 7600842271574581174406) (lf 70927023726687) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 32439284424723) (lf 963877534318641198) (lf 32439284424723) (lf 32439284424723)) (node (lf 8486466157489772093634) (lf 9371954890327439704108) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16712016103)) (node (node (lf 118759605043336) (lf 9482770506747171569856) (lf 118759605043336) (lf 118759605043336)) (node (lf 12953526455) (lf 7084261372214724771856) (lf 12953526455) (lf 12953526455)) (node (lf 13893181585) (lf 9298239976024551850036) (lf 13893181585) (lf 13893181585)) (lf 110621361578709332567638062))) (node (node (node (lf 1597575) (lf 139104664461493) (lf 1597575) (lf 1597575)) (node (lf 12953329821) (lf 3227973) (lf 12953329821) (lf 12953329821)) (node (lf 9298010295745849426076) (lf 8855301932278463594524) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1007691) (lf 9150503904843137646664) (lf 1007691) (lf 1007691))) (node (node (lf 81000834017453136196747268) (lf 9445854497302812229816) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12684992677) (lf 3252619) (lf 12684992677) (lf 12684992677)) (node (lf 106115691421857) (lf 7527172388865490616350) (lf 106115691421857) (lf 106115691421857)) (node (lf 827427) (lf 1622086) (lf 827427) (lf 827427))) (node (node (lf 10805715081) (lf 140204578889919) (lf 10805715081) (lf 10805715081)) (node (lf 64325524299827) (lf 1135012667535654947) (lf 64325524299827) (lf 64325524299827)) (node (lf 1044953874296258696) (lf 8265006131814288850990) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1958123)) (node (node (lf 33537319477261) (lf 3522827) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819341499) (lf 9371729694952907980816) (lf 12819341499) (lf 12819341499)) (node (lf 1080977173958426768) (lf 1008906378532257846) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 9372026984762097385646))) (node (node (node (lf 1006706695) (lf 69826975031351) (lf 1006706695) (lf 1006706695)) (node (lf 1026919682631049348) (lf 3293529) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 34638576082975) (lf 9298086840443081441308) (lf 34638576082975) (lf 34638576082975)) (node (lf 1663131) (lf 8855401037858544992332) (lf 1663131) (lf 1663131))) (node (node (lf 17043571204107) (lf 70926889558125) (lf 17043571204107) (lf 17043571204107)) (node (lf 11879702671) (lf 3244417) (lf 11879702671) (lf 11879702671)) (node (lf 9445602263833815416992) (lf 1080950779504394270) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1925315)) (node (node (lf 46732801187861) (lf 70927023808609) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025301) (lf 963883575726948387) (lf 134702591025301) (lf 134702591025301)) (node (lf 13758980237) (lf 1135002771931168814) (lf 13758980237) (lf 13758980237)) (lf 110016824881924623227781164)) (node (node (lf 121506572181645) (lf 3195157) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548349) (lf 900799095949033488) (lf 1548349) (lf 1548349)) (node (lf 5973401683) (lf 7600959380553625829434) (lf 5973401683) (lf 5973401683)) (lf 17248952559))) (node (node (node (lf 1187977) (lf 140204310192311) (lf 1187977) (lf 1187977)) (node (lf 1450151) (lf 3228003) (lf 1450151) (lf 1450151)) (node (lf 106115691372719) (lf 7379481342685233922078) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510338127) (lf 9298239990318203011150) (lf 6510338127) (lf 6510338127))) (node (node (lf 81605370723245044522893318) (lf 141304224653501) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12953460911) (lf 927827290380066844) (lf 12953460911) (lf 12953460911)) (node (lf 47834058006599) (lf 7379562415175108132908) (lf 47834058006599) (lf 47834058006599)) (lf 7986864231)) (node (node (lf 1252030385236361222) (lf 116061638510497148659564608) (lf 1252030385236361222) (lf 1252030385236361222)) (node (lf 105015777091763) (lf 1117015860944044067) (lf 105015777091763) (lf 105015777091763)) (node (lf 14966972615) (lf 8855301945472603127860) (lf 14966972615) (lf 14966972615)) (lf 9298226494919463764140)) (node (node (lf 88521357615247) (lf 3293473) (lf 88521357615247) (lf 88521357615247)) (node (lf 33538661785629) (lf 9371954874934276915216) (lf 33538661785629) (lf 33538661785629)) (node (lf 999917878962176198) (lf 9298059838636526469184) (lf 999917878962176198) (lf 999917878962176198)) (lf 8255332403)))) (node (node (node (node (lf 155655) (lf 68727329169461) (lf 155655) (lf 155655)) (node (lf 10625756967207516225564) (lf 3326269) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557138589) (lf 9297969746852769595420) (lf 106115557138589) (lf 106115557138589)) (node (lf 123709622509769) (lf 8855446067257749012544) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 42332338626571) (lf 136905775554745) (lf 42332338626571) (lf 42332338626571)) (node (lf 128655344124076) (lf 3539313) (lf 128655344124076) (lf 128655344124076)) (node (lf 9371806279240076607646) (lf 8855274911780210950174) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17248821471) (lf 9372063005305799114848) (lf 17248821471) (lf 17248821471))) (node (node (lf 10035244966473436872716) (lf 69826438225983) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 92487031319406406334308386) (lf 900822184887795747) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8486466157489704943750) (lf 9372062976718496792620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16712081641)) (node (node (lf 10671595675) (lf 3162371) (lf 10671595675) (lf 10671595675)) (node (lf 1515701) (lf 7895918111459421437968) (lf 1515701) (lf 1515701)) (node (lf 15101173961) (lf 8855274924974350483510) (lf 15101173961) (lf 15101173961)) (lf 132507192090799))) (node (node (node (lf 873778601320824964) (lf 1117027414004498612) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 15100813457) (lf 3162439) (lf 15100813457) (lf 15100813457)) (node (lf 35738356244527) (lf 7527172387765978988572) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810643) (lf 963880277192114248) (lf 1810643) (lf 1810643))) (node (node (lf 95118293082253) (lf 8523833403) (lf 95118293082253) (lf 95118293082253)) (node (lf 15906349229) (lf 3375481) (lf 15906349229) (lf 15906349229)) (node (lf 141300197744801) (lf 8855337962174994251806) (lf 141300197744801) (lf 141300197744801)) (node (lf 942187) (lf 1998964) (lf 942187) (lf 942187))) (node (node (lf 172051) (lf 140203773386943) (lf 172051) (lf 172051)) (node (lf 64325524299797) (lf 927851479636181027) (lf 64325524299797) (lf 64325524299797)) (node (lf 15772262603) (lf 9371810776238875213870) (lf 15772262603) (lf 15772262603)) (lf 62129722712141)) (node (node (lf 88521223397517) (lf 3260685) (lf 88521223397517) (lf 88521223397517)) (node (lf 103916399648923) (lf 9371756716550672252944) (lf 103916399648923) (lf 103916399648923)) (node (lf 7718232147) (lf 1144014369366638646) (lf 7718232147) (lf 7718232147)) (lf 70926084202605))) (node (node (node (lf 581639) (lf 113038991888536552793096246) (lf 581639) (lf 581639)) (node (lf 11745419399) (lf 3490139) (lf 11745419399) (lf 11745419399)) (node (lf 69823216672799) (lf 1144000075715477532) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321749) (lf 9150666036628746534988) (lf 6510321749) (lf 6510321749))) (node (node (lf 25840603766799) (lf 68726792364093) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819226791) (lf 702640709056036880) (lf 12819226791) (lf 12819226791)) (node (lf 5704884297) (lf 9371909846634584522782) (lf 5704884297) (lf 5704884297)) (lf 860261)) (node (node (lf 10182981059645083369476) (lf 70927023611969) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 6936804533563976614036) (lf 1144027563506122787) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 130306960629901) (lf 8855446057362144362542) (lf 130306960629901) (lf 130306960629901)) (lf 132507057823917)) (node (node (lf 8117288054694580748428) (lf 3326229) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723839311931) (lf 8855355968876922372112) (lf 68723839311931) (lf 68723839311931)) (node (lf 7986683991) (lf 1080966172667183162) (lf 7986683991) (lf 7986683991)) (lf 16175177905))) (node (node (node (lf 1006739467) (lf 9372063017957968232630) (lf 1006739467) (lf 1006739467)) (node (lf 1450149) (lf 3178861) (lf 1450149) (lf 1450149)) (node (lf 140200686117023) (lf 8264925058224903012382) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114603743) (lf 1080987063388209236) (lf 17114603743) (lf 17114603743))) (node (node (lf 113811198713999) (lf 139104664395965) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879686289) (lf 837756396002107422) (lf 11879686289) (lf 11879686289)) (node (lf 12027664488512367419398) (lf 7896071249239915102252) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 16577798375)) (node (node (lf 1252047979033116678) (lf 141304359002353) (lf 1252047979033116678) (lf 1252047979033116678)) (node (lf 135802505322675) (lf 6346382602065745772560) (lf 135802505322675) (lf 135802505322675)) (node (lf 14966972559) (lf 9371846808334429126708) (lf 14966972559) (lf 14966972559)) (lf 69826572574823)) (node (node (lf 105014032031887) (lf 3260711) (lf 105014032031887) (lf 105014032031887)) (node (lf 95507501207548606221221916) (lf 9372062961325334003728) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1108007568553951430) (lf 8855355995265201438784) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16846332147)))) (node (node (node (node (lf 286739) (lf 112434528969722038816768052) (lf 286739) (lf 286739)) (node (lf 10805829789) (lf 3277119) (lf 10805829789) (lf 10805829789)) (node (lf 103915996946589) (lf 8855274910680699322396) (lf 103915996946589) (lf 103915996946589)) (node (lf 14564384969) (lf 9150666030031676768320) (lf 14564384969) (lf 14564384969))) (node (node (lf 24740957921293) (lf 136905775456473) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417261) (lf 3195253) (lf 1417261) (lf 1417261)) (node (lf 35738356260897) (lf 7600923336363444011038) (lf 35738356260897) (lf 35738356260897)) (node (lf 17248821465) (lf 9372081032898448162936) (lf 17248821465) (lf 17248821465))) (node (node (lf 9731956877) (lf 141304358985919) (lf 9731956877) (lf 9731956877)) (node (lf 102816619602099) (lf 918839882200645667) (lf 102816619602099) (lf 102816619602099)) (node (lf 7047159881) (lf 7379535394676855488558) (lf 7047159881) (lf 7047159881)) (lf 1925227)) (node (node (lf 10671579275) (lf 3227907) (lf 10671579275) (lf 10671579275)) (node (lf 2039993) (lf 7084324422609508073488) (lf 2039993) (lf 2039993)) (node (lf 15101173905) (lf 7896071254737473241142) (lf 15101173905) (lf 15101173905)) (lf 140203773485263))) (node (node (node (lf 172037) (lf 66528440377431) (lf 172037) (lf 172037)) (node (lf 319523) (lf 3293511) (lf 319523) (lf 319523)) (node (lf 35738356211743) (lf 9371846795140289593372) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827027) (lf 1144024264971288648) (lf 1827027) (lf 1827027))) (node (node (lf 112711552966797) (lf 16980599019) (lf 112711552966797) (lf 112711552966797)) (node (lf 103915460010125) (lf 3219847) (lf 103915460010125) (lf 103915460010125)) (node (lf 141300197728417) (lf 8855355976573503766558) (lf 141300197728417) (lf 141300197728417)) (lf 1892581)) (node (node (lf 10403094675) (lf 9445881521099197104318) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995749) (lf 1080973874818842696) (lf 103915996995749) (lf 103915996995749)) (node (lf 8634004080183119200394) (lf 8855355985369596788782) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 68727060930605)) (node (node (lf 103914386186381) (lf 3211535) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325107) (lf 7379562399781945344016) (lf 12819325107) (lf 12819325107)) (node (lf 1089988771729391762) (lf 8855446061760190873654) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 13577380161132323242032))) (node (node (node (lf 13355835527) (lf 140204444672231) (lf 13355835527) (lf 13355835527)) (node (lf 466993) (lf 3408225) (lf 466993) (lf 466993)) (node (lf 96114251527134608856891422) (lf 6862963501421172195358) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 15101305037) (lf 9372081008709192351820) (lf 15101305037) (lf 15101305037))) (node (node (lf 43432789794827) (lf 141304224768189) (lf 43432789794827) (lf 43432789794827)) (node (lf 16040583343) (lf 711654505380560924) (lf 16040583343) (lf 16040583343)) (node (lf 6778691661) (lf 9372026940224896368670) (lf 6778691661) (lf 6778691661)) (lf 827429)) (node (node (lf 12147925139) (lf 70926889525313) (lf 12147925139) (lf 12147925139)) (node (lf 1499191) (lf 131954482479188) (lf 1499191) (lf 1499191)) (node (lf 61029271330887) (lf 9372026949020989390894) (lf 61029271330887) (lf 61029271330887)) (lf 139104127590605)) (node (node (lf 8117414157133615890572) (lf 3277079) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 33539064438813) (lf 9150512881256066826256) (lf 33539064438813) (lf 33539064438813)) (node (lf 7986667591) (lf 9298167921729048674362) (lf 7986667591) (lf 7986667591)) (lf 1990771))) (node (node (node (lf 9814001127880497659915) (lf 2039929) (lf 9814001127880497659915) (lf 9814001127880497659915)) (node (lf 1450121) (lf 3309933) (lf 1450121) (lf 1450121)) (node (lf 105015911243935) (lf 9371729702649489375262) (lf 105015911243935) (lf 105015911243935)) (node (lf 14967038111) (lf 1135039055815114836) (lf 14967038111) (lf 14967038111))) (node (node (lf 96217938911367) (lf 9445872513900345000124) (lf 96217938911367) (lf 96217938911367)) (node (lf 16174686353) (lf 918841536971112478) (lf 16174686353) (lf 16174686353)) (node (lf 118211393167559) (lf 9298023798844391161900) (lf 118211393167559) (lf 118211393167559)) (lf 16040911015)) (node (node (lf 14563942549) (lf 141304358969537) (lf 14563942549) (lf 14563942549)) (node (lf 9076653869361651925158) (lf 8264843985735028801552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 131405532684431) (lf 1008905279020630068) (lf 131405532684431) (lf 131405532684431)) (lf 62129856700463)) (node (node (lf 999903581619609754) (lf 3162419) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 95509714816837451367415836) (lf 7600770212876601507868) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 66526426882133) (lf 8265069192104676802624) (lf 66526426882133) (lf 66526426882133)) (lf 16577880275)))) (node (node (node (node (lf 1204357) (lf 136905641320629) (lf 1204357) (lf 1204357)) (node (lf 12953329823) (lf 3522881) (lf 12953329823) (lf 12953329823)) (node (lf 7084401006900703232156) (lf 7600923335263932383260) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16711950553) (lf 9372062987713613070400) (lf 16711950553) (lf 16711950553))) (node (node (lf 80999653353768227677749252) (lf 141303956185305) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59927477723149) (lf 3342709) (lf 59927477723149) (lf 59927477723149)) (node (lf 96718788228421268288241696) (lf 8855301933377975222302) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9445746397716005191840) (lf 1310752) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 9731940489) (lf 141304358887647) (lf 9731940489) (lf 9731940489)) (node (lf 1089973376486105234) (lf 963877535526600768) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 15638012103) (lf 7379562416274619760686) (lf 15638012103) (lf 15638012103)) (lf 15906726091)) (node (node (lf 1286173) (lf 3293443) (lf 1286173) (lf 1286173)) (node (lf 67624059232307) (lf 7600842263873569800208) (lf 67624059232307) (lf 67624059232307)) (node (lf 16174882961) (lf 918834385179476022) (lf 16174882961) (lf 16174882961)) (lf 9372026984762366017742))) (node (node (node (lf 11074117765) (lf 66528440148023) (lf 11074117765) (lf 11074117765)) (node (lf 11611185285) (lf 3162451) (lf 11611185285) (lf 11611185285)) (node (lf 69823350956063) (lf 9298077833243826683932) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728715) (lf 9372062992111659581512) (lf 1728715) (lf 1728715))) (node (node (lf 7527046286980976582794) (lf 17114816699) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1433647) (lf 3383707) (lf 1433647) (lf 1433647)) (node (lf 9445602264933595545776) (lf 8265069173412979130398) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1925351)) (node (node (lf 14161436819) (lf 70927023841401) (lf 14161436819) (lf 14161436819)) (node (lf 134702322573477) (lf 1008918473160097827) (lf 134702322573477) (lf 134702322573477)) (node (lf 7315628109) (lf 8855364992568851546158) (lf 7315628109) (lf 7315628109)) (lf 110016824881924623630630956)) (node (node (lf 103914654638221) (lf 3326223) (lf 103914654638221) (lf 103914654638221)) (node (lf 16845889723) (lf 8265006115321614434320) (lf 16845889723) (lf 16845889723)) (node (lf 64327403610133) (lf 7379562422871689527354) (lf 64327403610133) (lf 64327403610133)) (lf 141303419363565))) (node (node (node (lf 1122439) (lf 136905775308983) (lf 1122439) (lf 1122439)) (node (lf 860217) (lf 3514795) (lf 860217) (lf 860217)) (node (lf 106115691405495) (lf 9297933719155262193694) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832738461) (lf 8855446074954330406990) (lf 14832738461) (lf 14832738461))) (node (node (lf 81605370651179753903570950) (lf 141304224719085) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8781505959783715618958) (lf 878307490923020316) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1459221259950292996) (lf 9371729710346070769708) (lf 1459221259950292996) (lf 1459221259950292996)) (lf 15906676901)) (node (node (lf 99516339626117) (lf 70926620958785) (lf 99516339626117) (lf 99516339626117)) (node (lf 65425170161715) (lf 139646433132579) (lf 65425170161715) (lf 65425170161715)) (node (lf 12322920488879339945998) (lf 7379535397975390371892) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 9298240007368016167116)) (node (node (lf 34636831121423) (lf 3178785) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738221977629) (lf 1143993478645710864) (lf 35738221977629) (lf 35738221977629)) (node (lf 135804653084887) (lf 900825484228100160) (lf 135804653084887) (lf 135804653084887)) (lf 7852679219))) (node (node (node (lf 13624254603) (lf 70926621122649) (lf 13624254603) (lf 13624254603)) (node (lf 8560118009300832780424) (lf 3244399) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 140200551833775) (lf 7527091324072197799966) (lf 140200551833775) (lf 140200551833775)) (node (lf 1843297) (lf 9371954913417183887446) (lf 1843297) (lf 1843297))) (node (node (lf 6420178585566483398790) (lf 2089087) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 30240126951443) (lf 1144021518340046878) (lf 30240126951443) (lf 30240126951443)) (node (lf 127008023109831) (lf 8855355984270085161004) (lf 127008023109831) (lf 127008023109831)) (lf 9076870068535266164902)) (node (node (lf 14564139169) (lf 141304224751841) (lf 14564139169) (lf 14564139169)) (node (lf 1107989974220161190) (lf 9371648630159615164432) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16174932173) (lf 8855446060660679245876) (lf 16174932173) (lf 16174932173)) (lf 69826438094895)) (node (node (lf 1318945) (lf 3309875) (lf 1318945) (lf 1318945)) (node (lf 106115557187741) (lf 7084324429206577840156) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332287332425) (lf 9371873836529263165504) (lf 53332287332425) (lf 53332287332425)) (lf 2007157))))) (node (node (node (node (node (lf 155653) (lf 68727597867061) (lf 155653) (lf 155653)) (node (lf 53328528777233) (lf 3244349) (lf 53328528777233) (lf 53328528777233)) (node (lf 139100906021037) (lf 9371729701549977747484) (lf 139100906021037) (lf 139100906021037)) (node (lf 12691900407449987498068) (lf 1144019866924777536) (lf 12691900407449987498068) (lf 12691900407449987498068))) (node (node (lf 1663115) (lf 141303956300021) (lf 1663115) (lf 1663115)) (node (lf 12550791307) (lf 3375473) (lf 12550791307) (lf 12550791307)) (node (lf 9371810785588751548574) (lf 9371765731446508404766) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 12987084341976450662432) (lf 9150666047623862812768) (lf 12987084341976450662432) (lf 12987084341976450662432))) (node (node (lf 7600842271574514024582) (lf 70927023726655) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 63225878470707) (lf 918841538447507508) (lf 63225878470707) (lf 63225878470707)) (node (lf 7896134315035445444742) (lf 9298239971626505338924) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 15638257865)) (node (node (lf 118759605141640) (lf 9482770506746634698944) (lf 118759605141640) (lf 118759605141640)) (node (lf 1515703) (lf 7379409277394614468624) (lf 1515703) (lf 1515703)) (node (lf 16175079631) (lf 9372062981116543303732) (lf 16175079631) (lf 16175079631)) (lf 110621361578709332299202606))) (node (node (node (lf 1204363) (lf 1135043461982863588) (lf 1204363) (lf 1204363)) (node (lf 15100813469) (lf 3260741) (lf 15100813469) (lf 15100813469)) (node (lf 9298023808193998979228) (lf 9150449837458353291292) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1007643) (lf 927851480038883400) (lf 1007643) (lf 1007643))) (node (node (lf 81000834017453136398098436) (lf 9187586568371679461560) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11611185293) (lf 3277175) (lf 11611185293) (lf 11611185293)) (node (lf 141300197744829) (lf 7600959365160463040542) (lf 141300197744829) (lf 141300197744829)) (node (lf 876647) (lf 1769560) (lf 876647) (lf 876647))) (node (node (lf 11879587985) (lf 140204310388959) (lf 11879587985) (lf 11879587985)) (node (lf 64324987412501) (lf 1135014321366990912) (lf 64324987412501) (lf 64324987412501)) (node (lf 1663051) (lf 8855301942174068244526) (lf 1663051) (lf 1663051)) (lf 2056427)) (node (node (lf 33537050976269) (lf 3178765) (lf 33537050976269) (lf 33537050976269)) (node (lf 105016045559963) (lf 810727103401459728) (lf 105016045559963) (lf 105016045559963)) (node (lf 1080987069697327248) (lf 1080963973643927606) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 9372022478413690945710))) (node (node (node (lf 122887) (lf 113039213253971786519593046) (lf 122887) (lf 122887)) (node (lf 1368103) (lf 3359067) (lf 1368103) (lf 1368103)) (node (lf 69823216705567) (lf 1008892084881096732) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056347) (lf 8855446073854818779212) (lf 2056347) (lf 2056347))) (node (node (lf 25839664226315) (lf 70926889558077) (lf 25839664226315) (lf 25839664226315)) (node (lf 16040468655) (lf 3277185) (lf 16040468655) (lf 16040468655)) (node (lf 1630403) (lf 1116979577060229150) (lf 1630403) (lf 1630403)) (lf 1990851)) (node (node (lf 10182836931262867980292) (lf 70927023808577) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134702859460773) (lf 1008919572671741987) (lf 134702859460773) (lf 134702859460773)) (node (lf 15906611405) (lf 1144009971320127534) (lf 15906611405) (lf 15906611405)) (lf 139104396091627)) (node (node (lf 121508719730837) (lf 3227925) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738222026805) (lf 8265042144118633463824) (lf 35738222026805) (lf 35738222026805)) (node (lf 6376071255) (lf 8855355991966666555450) (lf 6376071255) (lf 6376071255)) (lf 16175194289))) (node (node (node (lf 13490069641) (lf 135805189939383) (lf 13490069641) (lf 13490069641)) (node (lf 1515687) (lf 3260771) (lf 1515687) (lf 1515687)) (node (lf 106115691372703) (lf 7600842271570151194654) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510338079) (lf 9372026966613175435342) (lf 6510338079) (lf 6510338079))) (node (node (lf 113809185431691) (lf 141304224522429) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879702673) (lf 107212853379100) (lf 11879702673) (lf 11879702673)) (node (lf 56630151028807) (lf 7527136367765052981292) (lf 56630151028807) (lf 56630151028807)) (lf 7449927751)) (node (node (lf 1252047977422405638) (lf 116061638510497148122693696) (lf 1252047977422405638) (lf 1252047977422405638)) (node (lf 135802102669491) (lf 1135039055815114787) (lf 135802102669491) (lf 135802102669491)) (node (lf 16040714439) (lf 9298023803242437673012) (lf 16040714439) (lf 16040714439)) (lf 9298240007367613317292)) (node (node (lf 105014166282395) (lf 3326241) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570810925) (lf 9298239956233342550032) (lf 68723570810925) (lf 68723570810925)) (node (lf 1108007568621101266) (lf 9371846814931498893376) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 7718199347)))) (node (node (node (node (lf 286727) (lf 112434676557187077582389332) (lf 286727) (lf 286727)) (node (lf 87046201075363972919820304) (lf 3162431) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 139101174472885) (lf 819740899725983772) (lf 139101174472885) (lf 139101174472885)) (node (lf 136904298930391) (lf 9150593972437638709312) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 24740957888523) (lf 141303956300009) (lf 24740957888523) (lf 24740957888523)) (node (lf 128654538801290) (lf 3359091) (lf 128654538801290) (lf 128654538801290)) (node (lf 1581121) (lf 9150422816960100646942) (lf 1581121) (lf 1581121)) (node (lf 15101321377) (lf 9298276037806919712880) (lf 15101321377) (lf 15101321377))) (node (node (lf 10035244966473436872712) (lf 115457138711704186634616894) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 92487031301390908245950482) (lf 1144016568389681187) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1646665) (lf 9372080991117006307372) (lf 1646665) (lf 1646665)) (lf 16175145161)) (node (node (lf 10537361547) (lf 3187075) (lf 10537361547) (lf 10537361547)) (node (lf 16711622837) (lf 8855148803294062952464) (lf 16711622837) (lf 16711622837)) (node (lf 16174915785) (lf 9150422830154240180278) (lf 16174915785) (lf 16174915785)) (lf 140203907735759))) (node (node (node (lf 1089541) (lf 1135041812513980596) (lf 1089541) (lf 1089541)) (node (lf 15101075617) (lf 3211591) (lf 15101075617) (lf 15101075617)) (node (lf 35738356244511) (lf 7600959364060951412764) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810635) (lf 1008916274136907848) (lf 1810635) (lf 1810635))) (node (node (lf 112710479126669) (lf 140204713140467) (lf 112710479126669) (lf 112710479126669)) (node (lf 15906218125) (lf 3424633) (lf 15906218125) (lf 15906218125)) (node (lf 141300197728441) (lf 7600977379558972555294) (lf 141300197728441) (lf 141300197728441)) (node (lf 876579) (lf 2015350) (lf 876579) (lf 876579))) (node (node (lf 3422724115) (lf 9445881521099734106334) (lf 3422724115) (lf 3422724115)) (node (lf 103916265447603) (lf 109956800512035) (lf 103916265447603) (lf 103916265447603)) (node (lf 13758980235) (lf 7600959373956556062766) (lf 13758980235) (lf 13758980235)) (lf 68726792478797)) (node (node (lf 103914654638235) (lf 3293453) (lf 103914654638235) (lf 103914654638235)) (node (lf 138001394393267) (lf 7379535378184181071888) (lf 138001394393267) (lf 138001394393267)) (node (lf 12470512451469814947858) (lf 8265105215404137693238) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 62129856946225))) (node (node (node (lf 9597689991) (lf 113039213253971785714155574) (lf 9597689991) (lf 9597689991)) (node (lf 12282290311) (lf 3539291) (lf 12282290311) (lf 12282290311)) (node (lf 69823216607263) (lf 9298239962830412316700) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510321741) (lf 9298239989218691383372) (lf 6510321741) (lf 6510321741))) (node (node (lf 43432789811215) (lf 114852675792889672658419804) (lf 43432789811215) (lf 43432789811215)) (node (lf 11745419407) (lf 927820693310300176) (lf 11745419407) (lf 11745419407)) (node (lf 6778626121) (lf 9298167906335885885470) (lf 6778626121) (lf 6778626121)) (lf 7852630117)) (node (node (lf 83418980840616371454885892) (lf 70926889590897) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9002839869819446395028) (lf 117660831105108) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1062970472097464460) (lf 9150593962542034059310) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 139104396091597)) (node (node (lf 8117414157133615939732) (lf 3162391) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 33539064504365) (lf 9371864802941729341456) (lf 33539064504365) (lf 33539064504365)) (node (lf 5839151175) (lf 1116994970223018042) (lf 5839151175) (lf 5839151175)) (lf 17248952553))) (node (node (node (lf 1812045835) (lf 9150697582724241866934) (lf 1812045835) (lf 1812045835)) (node (lf 1515685) (lf 3195245) (lf 1515685) (lf 1515685)) (node (lf 105015911309487) (lf 8855220868584682405918) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321375) (lf 1117015860944044116) (lf 15101321375) (lf 15101321375))) (node (node (lf 96217938911371) (lf 139104127525053) (lf 96217938911371) (lf 96217938911371)) (node (lf 16174686381) (lf 864777994168983582) (lf 16174686381) (lf 16174686381)) (node (lf 12027736546106405347334) (lf 8265006130714777223212) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 15638257863)) (node (node (lf 10256777044239291924486) (lf 141304359002337) (lf 10256777044239291924486) (lf 10256777044239291924486)) (node (lf 135801968418983) (lf 6420169578360718196752) (lf 135801968418983) (lf 135801968418983)) (node (lf 16040714383) (lf 918833285667848244) (lf 16040714383) (lf 16040714383)) (lf 62129856897103)) (node (node (lf 122608365592719) (lf 3424553) (lf 122608365592719) (lf 122608365592719)) (node (lf 95509714830349899919687724) (lf 9372080975723843518480) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1777753) (lf 9298077853035035983936) (lf 1777753) (lf 1777753)) (lf 16443662547)))) (node (node (node (node (lf 9518673074317735018500) (lf 112434676543674628493180980) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 88521357631633) (lf 3326271) (lf 88521357631633) (lf 88521357631633)) (node (lf 139100905971885) (lf 9371783744745506291740) (lf 139100905971885) (lf 139100905971885)) (node (lf 16711885015) (lf 9298239982621621616704) (lf 16711885015) (lf 16711885015))) (node (node (lf 42333143965709) (lf 136905775325369) (lf 42333143965709) (lf 42333143965709)) (node (lf 59927477755949) (lf 3228021) (lf 59927477755949) (lf 59927477755949)) (node (lf 70922862583869) (lf 864777995511398430) (lf 70922862583869) (lf 70922862583869)) (node (lf 15101272225) (lf 1146892) (lf 15101272225) (lf 15101272225))) (node (node (lf 9731956873) (lf 141304358953199) (lf 9731956873) (lf 9731956873)) (node (lf 837769598330101906) (lf 927847081589604387) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 5973286921) (lf 7896044228741662457902) (lf 5973286921) (lf 5973286921)) (lf 7449976939)) (node (node (lf 12550660251) (lf 3252619) (lf 12550660251) (lf 12550660251)) (node (lf 1531963) (lf 9371720687753653223440) (lf 1531963) (lf 1531963)) (node (lf 16174915729) (lf 9298023804341949300790) (lf 16174915729) (lf 16174915729)) (lf 140203773452495))) (node (node (node (lf 9463472261) (lf 66528440377399) (lf 9463472261) (lf 9463472261)) (node (lf 417827) (lf 3342663) (lf 417827) (lf 417827)) (node (lf 69823350956087) (lf 918820091528314908) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827019) (lf 9371954905720602493000) (lf 1827019) (lf 1827019))) (node (node (lf 6346382602072256233604) (lf 16980598971) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 3391869) (lf 130303739076749) (lf 130303739076749)) (node (lf 141300197695649) (lf 9150503881753393463326) (lf 141300197695649) (lf 141300197695649)) (lf 1925349)) (node (node (lf 12013707411) (lf 9445881518900173848766) (lf 12013707411) (lf 12013707411)) (node (lf 103915996995733) (lf 1117002671837872200) (lf 103915996995733) (lf 103915996995733)) (node (lf 1679437) (lf 9371864819434403758126) (lf 1679437) (lf 1679437)) (lf 62129722466349)) (node (node (lf 88521223348365) (lf 3244303) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911276699) (lf 7527136352371890192400) (lf 105015911276699) (lf 105015911276699)) (node (lf 5704933397) (lf 9298239977124063477814) (lf 5704933397) (lf 5704933397)) (lf 13577380161132323209264))) (node (node (node (lf 13356032135) (lf 140204444672215) (lf 13356032135) (lf 13356032135)) (node (lf 401417) (lf 3440993) (lf 401417) (lf 401417)) (node (lf 96114251527134608856825886) (lf 7084324430306089467934) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 16980386013) (lf 1080977167783460942) (lf 16980386013) (lf 16980386013))) (node (node (lf 43433863536651) (lf 139105067245805) (lf 43433863536651) (lf 43433863536651)) (node (lf 16040452239) (lf 783712100156727324) (lf 16040452239) (lf 16040452239)) (node (lf 5704884229) (lf 9298275992726942973982) (lf 5704884229) (lf 5704884229)) (lf 15906709733)) (node (node (lf 10537312389) (lf 70926889394241) (lf 10537312389) (lf 10537312389)) (node (lf 3825655859) (lf 136347495596067) (lf 3825655859) (lf 3825655859)) (node (lf 61028197523471) (lf 9372062977818008420398) (lf 61028197523471) (lf 61028197523471)) (lf 139104127590573)) (node (node (lf 1302559) (lf 3293463) (lf 1302559) (lf 1302559)) (node (lf 68723570860077) (lf 1080943082922999824) (lf 68723570860077) (lf 68723570860077)) (node (lf 119311441748167) (lf 9371954898024021098554) (lf 119311441748167) (lf 119311441748167)) (lf 7986913395))) (node (node (node (lf 9597722763) (lf 70926621139061) (lf 9597722763) (lf 9597722763)) (node (lf 1908913) (lf 3342701) (lf 1908913) (lf 1908913)) (node (lf 140200551866543) (lf 6863008537417445982238) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114587343) (lf 1144046255204073556) (lf 17114587343) (lf 17114587343))) (node (node (lf 113810124955783) (lf 9445872513899808129212) (lf 113810124955783) (lf 113810124955783)) (node (lf 8855301943827497320592) (lf 927828389891694622) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 127007486189767) (lf 9371810775139363586092) (lf 127007486189767) (lf 127007486189767)) (lf 16577781959)) (node (node (lf 14563844233) (lf 141304358904033) (lf 14563844233) (lf 14563844233)) (node (lf 1107989974287311026) (lf 8855139796094808195088) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 8781650092016033906830) (lf 1080962874132299828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 69826438324303)) (node (node (lf 8191210140627843104910) (lf 3195187) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 95509714830349899516968988) (lf 711654508668895260) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332287348809) (lf 8855365002464456196160) (lf 53332287348809) (lf 53332287348809)) (lf 16577880243)))) (node (node (node (node (lf 1597573) (lf 139104664576181) (lf 1597573) (lf 1597573)) (node (lf 15100813471) (lf 3547567) (lf 15100813471) (lf 15100813471)) (node (lf 9298023808194401697964) (lf 864776895999770652) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16711885001) (lf 9372081002112122585152) (lf 16711885001) (lf 16711885001))) (node (node (lf 81000833945388945089052676) (lf 141303956054201) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12685025453) (lf 3162487) (lf 12685025453) (lf 12685025453)) (node (lf 96718788228421268288176160) (lf 9150449838557864919070) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 843877) (lf 1458226) (lf 843877) (lf 843877))) (node (node (lf 97317584773261) (lf 141304358887615) (lf 97317584773261) (lf 97317584773261)) (node (lf 1089973376620322962) (lf 1008913531800387648) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 13490512009) (lf 7527136368864564609070) (lf 13490512009) (lf 13490512009)) (lf 1941739)) (node (node (lf 33537051025429) (lf 3318163) (lf 33537051025429) (lf 33537051025429)) (node (lf 11585104751533025091610) (lf 8264925050528321617936) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16175079569) (lf 8855355989767643299894) (lf 16175079569) (lf 16175079569)) (lf 9372026984762366017710))) (node (node (node (lf 11074183301) (lf 69826975260759) (lf 11074183301) (lf 11074183301)) (node (lf 15369347237) (lf 3178841) (lf 15369347237) (lf 15369347237)) (node (lf 34638576148527) (lf 9371864809538799108124) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056403) (lf 1008918473160163404) (lf 2056403) (lf 2056403))) (node (node (lf 7527046286980775231620) (lf 9372081034555501134010) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026184060943) (lf 3506559) (lf 61026184060943) (lf 61026184060943)) (node (lf 9445602264933595545760) (lf 8855364983772758523934) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1990887)) (node (node (lf 945853788618653843) (lf 70927023841393) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 134702322573461) (lf 1008918479804039244) (lf 134702322573461) (lf 134702322573461)) (node (lf 6241755149) (lf 9150512897748741242926) (lf 6241755149) (lf 6241755149)) (lf 110016382146554406048989228)) (node (node (lf 121506840682637) (lf 3375377) (lf 121506840682637) (lf 121506840682637)) (node (lf 12550824091) (lf 8855301925681393827856) (lf 12550824091) (lf 12550824091)) (node (lf 6241820693) (lf 8855301948771138011194) (lf 6241820693) (lf 6241820693)) (lf 16175194349))) (node (node (node (lf 13490004103) (lf 140204310421719) (lf 13490004103) (lf 13490004103)) (node (lf 860169) (lf 3539297) (lf 860169) (lf 860169)) (node (lf 106115691405487) (lf 6715398556030482104350) (lf 106115691405487) (lf 106115691405487)) (node (lf 16980353181) (lf 9150593980134220103758) (lf 16980353181) (lf 16980353181))) (node (node (lf 81605370723237347941498886) (lf 141304224719069) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3288719377) (lf 900805692213190684) (lf 3288719377) (lf 3288719377)) (node (lf 1459221260487163908) (lf 7084360466799689891884) (lf 1459221260487163908) (lf 1459221260487163908)) (lf 16443547813)) (node (node (lf 810733704834072708) (lf 70926084087873) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3691405351) (lf 139651063988308) (lf 3691405351) (lf 3691405351)) (node (lf 13893198023) (lf 837768492375031860) (lf 13893198023) (lf 13893198023)) (lf 9298240007368016167084)) (node (node (lf 4228112399) (lf 3211553) (lf 4228112399) (lf 4228112399)) (node (lf 68723839311925) (lf 9150548910053085855760) (lf 68723839311925) (lf 68723839311925)) (node (lf 135804250415303) (lf 7896107289032050409536) (lf 135804250415303) (lf 135804250415303)) (lf 8255365235))) (node (node (node (lf 10403045515) (lf 113643749955258445950943320) (lf 10403045515) (lf 10403045515)) (node (lf 12550791341) (lf 3260783) (lf 12550791341) (lf 12550791341)) (node (lf 140200551833759) (lf 7600878300367170224158) (lf 140200551833759) (lf 140200551833759)) (node (lf 70925010280481) (lf 9298239994716249522262) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 7600770206283894702214) (lf 70927023825007) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 63225610018867) (lf 864785690750451747) (lf 63225610018867) (lf 63225610018867)) (node (lf 118211393151111) (lf 9371864818334892130348) (lf 118211393151111) (lf 118211393151111)) (lf 8121098345)) (node (node (lf 101165808386184) (lf 141303956250849) (lf 101165808386184) (lf 101165808386184)) (node (lf 8120639543) (lf 6346391609265000529936) (lf 8120639543) (lf 8120639543)) (node (lf 13893214353) (lf 9150593965840568942644) (lf 13893214353) (lf 13893214353)) (lf 110621361578709332567834702)) (node (node (lf 53328528793629) (lf 3326259) (lf 53328528793629) (lf 53328528793629)) (node (lf 139101174472891) (lf 7379472334386467536924) (lf 139101174472891) (lf 139101174472891)) (node (lf 66526963769429) (lf 1008911876090396736) (lf 66526963769429) (lf 66526963769429)) (lf 68727597867123))))) (node (node (node (node (node (lf 286725) (lf 66528305913909) (lf 286725) (lf 286725)) (node (lf 10625612834976808796176) (lf 3277117) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 139100906021021) (lf 810733700471226396) (lf 139100906021021) (lf 139100906021021)) (node (lf 12691900403601495457864) (lf 9298122889031309770816) (lf 12691900403601495457864) (lf 12691900403601495457864))) (node (node (lf 1155085) (lf 136905775554793) (lf 1155085) (lf 1155085)) (node (lf 15772115083) (lf 3457393) (lf 15772115083) (lf 15772115083)) (node (lf 9371810785588751483038) (lf 7527109338470707314718) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 12987084341976316444704) (lf 9298240000213807661152) (lf 12987084341976316444704) (lf 12987084341976316444704))) (node (node (lf 1187857) (lf 69827243663423) (lf 1187857) (lf 1187857)) (node (lf 63225610002451) (lf 927840484519739427) (lf 63225610002451) (lf 63225610002451)) (node (lf 8486430125394151096454) (lf 9372026947921477763116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16712016101)) (node (node (lf 972878685320413320) (lf 9482770504547611443392) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 16711622839) (lf 7526983229984559317008) (lf 16711622839) (lf 16711622839)) (node (lf 15101190289) (lf 7084387493895012302902) (lf 15101190289) (lf 15101190289)) (lf 110621361574202983892762670))) (node (node (node (lf 1597579) (lf 9298276040563618513076) (lf 1597579) (lf 1597579)) (node (lf 106113677893777) (lf 3293509) (lf 106113677893777) (lf 106113677893777)) (node (lf 1564735) (lf 9298023790048298139676) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 7896134315027861192776) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 112710479093899) (lf 9445854497302006923448) (lf 112710479093899) (lf 112710479093899)) (node (lf 15906218149) (lf 3309943) (lf 15906218149) (lf 15906218149)) (node (lf 106115691389089) (lf 900806792530427934) (lf 106115691389089) (lf 106115691389089)) (node (lf 942183) (lf 1933420) (lf 942183) (lf 942183))) (node (node (lf 6493974569610265067656) (lf 140204310388927) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 64325524332597) (lf 1144019866924613667) (lf 64325524332597) (lf 64325524332597)) (node (lf 5302231115) (lf 9150449847353957941294) (lf 5302231115) (lf 5302231115)) (lf 1925323)) (node (node (lf 51131384569877) (lf 3195149) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001528627387) (lf 8264952072126085890064) (lf 138001528627387) (lf 138001528627387)) (node (lf 1080987069697294480) (lf 1116992771199762486) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 1974385))) (node (node (node (lf 2617368583) (lf 113039213253971786519593014) (lf 2617368583) (lf 2617368583)) (node (lf 88859811120685952352403462) (lf 3440987) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 34638307647519) (lf 1080949679992766492) (lf 34638307647519) (lf 34638307647519)) (node (lf 9224371956932425629850) (lf 9150593979034708475980) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 43431850270731) (lf 70926889492541) (lf 43431850270731) (lf 43431850270731)) (node (lf 105015240155279) (lf 3309953) (lf 105015240155279) (lf 105015240155279)) (node (lf 1663171) (lf 1134993975838146590) (lf 1663171) (lf 1663171)) (lf 1089999768121016514)) (node (node (lf 10182981046450943836164) (lf 70927023743073) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 134702859460757) (lf 1117005965339246627) (lf 134702859460757) (lf 134702859460757)) (node (lf 14832738445) (lf 8265105211006091182126) (lf 14832738445) (lf 14832738445)) (lf 139104127639757)) (node (node (lf 121508719730829) (lf 3277077) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738222026797) (lf 8855337954478412857360) (lf 35738222026797) (lf 35738222026797)) (node (lf 65426915254343) (lf 9150503897146556252218) (lf 65426915254343) (lf 65426915254343)) (lf 16175177961))) (node (node (node (lf 1646729) (lf 9372063017957968363734) (lf 1646729) (lf 1646729)) (node (lf 1368201) (lf 3309923) (lf 1368201) (lf 1368201)) (node (lf 106115691307167) (lf 783713202218582046) (lf 106115691307167) (lf 106115691307167)) (node (lf 8523604047) (lf 1117010363385823316) (lf 8523604047) (lf 8523604047))) (node (node (lf 96217938927759) (lf 139104664527069) (lf 96217938927759) (lf 96217938927759)) (node (lf 16174686383) (lf 1080949679992365084) (lf 16174686383) (lf 16174686383)) (node (lf 43435608825863) (lf 7600923344060025405484) (lf 43435608825863) (lf 43435608825863)) (lf 7986798663)) (node (node (lf 1252047979033116690) (lf 116061638501487749844697152) (lf 1252047979033116690) (lf 1252047979033116690)) (node (lf 135802505339063) (lf 1144046255204073507) (lf 135802505339063) (lf 135802505339063)) (node (lf 13893165199) (lf 7527172400960118521908) (lf 13893165199) (lf 13893165199)) (lf 1957999)) (node (node (lf 105014166282383) (lf 3309861) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570810909) (lf 9372026932528314974224) (lf 68723570810909) (lf 68723570810909)) (node (lf 1108004270019068102) (lf 7600977398250670227520) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 111830139851395719213236274)))) (node (node (node (node (lf 155659) (lf 112434676557187077582389300) (lf 155659) (lf 155659)) (node (lf 10625756967207516225552) (lf 3211583) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 139101174472877) (lf 7084387479601361141788) (lf 139101174472877) (lf 139101174472877)) (node (lf 15101272279) (lf 9298167925027583557696) (lf 15101272279) (lf 15101272279))) (node (node (lf 42333143932939) (lf 141303956299993) (lf 42333143932939) (lf 42333143932939)) (node (lf 128655344107658) (lf 3424627) (lf 128655344107658) (lf 128655344107658)) (node (lf 35738356260921) (lf 7379562407478526738462) (lf 35738356260921) (lf 35738356260921)) (node (lf 15101305049) (lf 9372063014101892137072) (lf 15101305049) (lf 15101305049))) (node (node (lf 10035244966473436856328) (lf 115457138711701987074490430) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 92487031319405306755432466) (lf 900825483422728227) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5973286983) (lf 9371765740242601426990) (lf 5973286983) (lf 5973286983)) (lf 16712016073)) (node (node (lf 12550643867) (lf 3195139) (lf 12550643867) (lf 12550643867)) (node (lf 1581241) (lf 9297870661063897497616) (lf 1581241) (lf 1581241)) (node (lf 13758963857) (lf 9371783759039157452854) (lf 13758963857) (lf 13758963857)) (lf 140203907735727))) (node (node (node (lf 1409392645) (lf 1135043461982748852) (lf 1409392645) (lf 1409392645)) (node (lf 8265006124671624773776) (lf 3227975) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 69823350956091) (lf 900805693018800156) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056413) (lf 1080973869248577608) (lf 2056413) (lf 2056413))) (node (node (lf 112711552868493) (lf 17114833147) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915728511117) (lf 3449251) (lf 103915728511117) (lf 103915728511117)) (node (lf 106115557105825) (lf 7896125284738862252062) (lf 106115557105825) (lf 106115557105825)) (node (lf 942115) (lf 2097280) (lf 942115) (lf 942115))) (node (node (lf 221203) (lf 9445881521099734106302) (lf 221203) (lf 221203)) (node (lf 101716973740181) (lf 109964249694280) (lf 101716973740181) (lf 101716973740181)) (node (lf 15772278987) (lf 900815588623450158) (lf 15772278987) (lf 15772278987)) (lf 62129722662989)) (node (node (lf 86322065875085) (lf 3326221) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107355) (lf 7600896307069098344464) (lf 12685107355) (lf 12685107355)) (node (lf 16309215443) (lf 8855401025763917086774) (lf 16309215443) (lf 16309215443)) (lf 70926084202545))) (node (node (node (lf 13355786375) (lf 113039213249465437307715638) (lf 13355786375) (lf 13355786375)) (node (lf 15503646887) (lf 3318163) (lf 15503646887) (lf 15503646887)) (node (lf 96111964126363120197550110) (lf 9372026939125384740892) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8389402717) (lf 9372026965513663807564) (lf 8389402717) (lf 8389402717))) (node (node (lf 43433863553039) (lf 141304224768245) (lf 43433863553039) (lf 43433863553039)) (node (lf 16040452263) (lf 79170474631184) (lf 16040452263) (lf 16040452263)) (node (lf 5167980549) (lf 9371954882630858309662) (lf 5167980549) (lf 5167980549)) (lf 893029)) (node (node (lf 10182981059645553156100) (lf 70926889590881) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 9002857884217955877012) (lf 123158389325908) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1695823) (lf 9371954891426951331886) (lf 1695823) (lf 1695823)) (lf 139104396091565)) (node (node (lf 8117414157133615939724) (lf 3211543) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 33539064504349) (lf 927820693713305616) (lf 33539064504349) (lf 33539064504349)) (node (lf 7986667603) (lf 1135009369000935482) (lf 7986667603) (lf 7986667603)) (lf 17248952497))) (node (node (node (lf 1812062219) (lf 9372063017957162926262) (lf 1812062219) (lf 1812062219)) (node (lf 1908901) (lf 3244397) (lf 1908901) (lf 1908901)) (node (lf 105015911309471) (lf 9150368773764572102686) (lf 105015911309471) (lf 105015911309471)) (node (lf 14967038159) (lf 1144037459110920276) (lf 14967038159) (lf 14967038159))) (node (node (lf 113810124955787) (lf 9445872513900345131228) (lf 113810124955787) (lf 113810124955787)) (node (lf 12953460881) (lf 878307491057238046) (lf 12953460881) (lf 12953460881)) (node (lf 12027736550504451858438) (lf 8855301941074556616748) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16577847527)) (node (node (lf 10805747849) (lf 141304358969585) (lf 10805747849) (lf 10805747849)) (node (lf 135802505322663) (lf 7084252365015470014480) (lf 135802505322663) (lf 135802505322663)) (node (lf 131406606491847) (lf 8855355988668131672116) (lf 131406606491847) (lf 131406606491847)) (lf 69826572574799)) (node (node (lf 855771900802187406) (lf 3457321) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 95509714830349899919687708) (lf 6420178592157042720796) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 53332287348821) (lf 9371864829330008408128) (lf 53332287348821) (lf 53332287348821)) (lf 16443662515)))) (node (node (node (node (lf 1106053) (lf 112434676557187076642734132) (lf 1106053) (lf 1106053)) (node (lf 123705863954589) (lf 3350935) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100905971869) (lf 7379562406379015110684) (lf 139100905971869) (lf 139100905971869)) (node (lf 136904298930377) (lf 9372026958916594040896) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 42334217707533) (lf 141303956283609) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538124849165) (lf 3277173) (lf 33538124849165) (lf 33538124849165)) (node (lf 70922862583841) (lf 7896071241543333707806) (lf 70922862583841) (lf 70922862583841)) (node (lf 141302345441441) (lf 1163278) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 10805715087) (lf 141304358953183) (lf 10805715087) (lf 10805715087)) (node (lf 1089973376620331187) (lf 107215269298240) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 12101532535098123534344) (lf 8264979110216524578862) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 16040960235)) (node (node (lf 12550627467) (lf 3260675) (lf 12550627467) (lf 12550627467)) (node (lf 34638710399027) (lf 7084333429808762830864) (lf 34638710399027) (lf 34638710399027)) (node (lf 16175079625) (lf 9371810780636921724982) (lf 16175079625) (lf 16175079625)) (lf 131407143362735))) (node (node (node (lf 10000343173) (lf 69827109511223) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414894044026257412) (lf 3424585) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738356146207) (lf 8855355975473992138780) (lf 35738356146207) (lf 35738356146207)) (node (lf 2056415) (lf 9298239987019668127816) (lf 2056415) (lf 2056415))) (node (node (lf 7526974222789667537028) (lf 17114816755) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304812884109) (lf 3416479) (lf 130304812884109) (lf 130304812884109)) (node (lf 141300197630113) (lf 9298077834343338311710) (lf 141300197630113) (lf 141300197630113)) (lf 1990885)) (node (node (lf 14161191059) (lf 9408965512754617893054) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460787) (lf 1144024269602144328) (lf 134702859460787) (lf 134702859460787)) (node (lf 7315497035) (lf 927837186387722286) (lf 7315497035) (lf 7315497035)) (lf 68726792233005)) (node (node (lf 103914654638229) (lf 3260687) (lf 103914654638229) (lf 103914654638229)) (node (lf 138001528610995) (lf 7600923328666862616592) (lf 138001528610995) (lf 138001528610995)) (node (lf 7852466261) (lf 9372026953419035902006) (lf 7852466261) (lf 7852466261)) (lf 13577380161132188991536))) (node (node (node (lf 891803995215036551) (lf 140204444672183) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 860209) (lf 3473761) (lf 860209) (lf 860209)) (node (lf 96114251527134608588390430) (lf 7379472335485979164702) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101304989) (lf 1117005965339295822) (lf 15101304989) (lf 15101304989))) (node (node (lf 43433863667727) (lf 139105067245757) (lf 43433863667727) (lf 43433863667727)) (node (lf 131404458746023) (lf 810733698323603484) (lf 131404458746023) (lf 131404458746023)) (node (lf 1459221260487196744) (lf 7084333445201925619756) (lf 1459221260487196744) (lf 1459221260487196744)) (lf 16443580645)) (node (node (lf 12147990677) (lf 70926621089889) (lf 12147990677) (lf 12147990677)) (node (lf 7986421815) (lf 138546787287075) (lf 7986421815) (lf 7986421815)) (node (lf 12322920488879339946054) (lf 9372080992216517935150) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 130307497500845)) (node (node (lf 2214846479) (lf 3326231) (lf 2214846479) (lf 2214846479)) (node (lf 68723570860061) (lf 1116971880478834704) (lf 68723570860061) (lf 68723570860061)) (node (lf 135804250415315) (lf 9298239979323086733370) (lf 135804250415315) (lf 135804250415315)) (lf 8255348851))) (node (node (node (lf 10403029131) (lf 66528440393817) (lf 10403029131) (lf 10403029131)) (node (lf 1515657) (lf 3162479) (lf 1515657) (lf 1515657)) (node (lf 140200551866527) (lf 7084369466302363254814) (lf 140200551866527) (lf 140200551866527)) (node (lf 14966972575) (lf 1135043453861691476) (lf 14966972575) (lf 14966972575))) (node (node (lf 113811198697607) (lf 9335178535360133824700) (lf 113811198697607) (lf 113811198697607)) (node (lf 1466419) (lf 86867056025630) (lf 1466419) (lf 1466419)) (node (lf 113812943986823) (lf 7600959372857044434988) (lf 113812943986823) (lf 113812943986823)) (lf 16577781927)) (node (node (lf 14564139157) (lf 141304358904001) (lf 14564139157) (lf 14564139157)) (node (lf 1107986675685277862) (lf 9150287701274697891856) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 13893214409) (lf 1116991671688134708) (lf 13893214409) (lf 13893214409)) (lf 61030076637231)) (node (node (lf 999903581619609742) (lf 3227955) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 106115557187765) (lf 9297870667660967264284) (lf 106115557187765) (lf 106115557187765)) (node (lf 66526963769431) (lf 9150512907644345892928) (lf 66526963769431) (lf 66526963769431)) (lf 16846315699)))) (node (node (node (node (lf 1138823) (lf 139104933028069) (lf 1138823) (lf 1138823)) (node (lf 123708011454623) (lf 3178821) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298023808194401697948) (lf 7896071240443822080028) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1117015867454570696) (lf 8265060189303468556360) (lf 1117015867454570696) (lf 1117015867454570696))) (node (node (lf 81000834017446539126980612) (lf 9445854497302812360920) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686285) (lf 3211639) (lf 11879686285) (lf 11879686285)) (node (lf 96718788228421268019740704) (lf 9298023791147809767454) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 876645) (lf 1540156) (lf 876645) (lf 876645))) (node (node (lf 10805715085) (lf 141304358756543) (lf 10805715085) (lf 10805715085)) (node (lf 1482805) (lf 1080971125838446656) (lf 1482805) (lf 1482805)) (node (lf 15638143177) (lf 7600923345159537033262) (lf 15638143177) (lf 15638143177)) (lf 16846282987)) (node (node (lf 18143888187405) (lf 3326211) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104751532957909018) (lf 8855220860888101011472) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1080987069697327304) (lf 9371873831031705026614) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 8855513644349823500462))) (node (node (node (lf 738671712145571973) (lf 65428660084791) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 12148056197) (lf 3211609) (lf 12148056197) (lf 12148056197)) (node (lf 34638576148511) (lf 8265069172313467502620) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728667) (lf 1080976068271833164) (lf 1728667) (lf 1728667))) (node (node (lf 7527046286980976582788) (lf 2072701) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 61027123585039) (lf 3178881) (lf 61027123585039) (lf 61027123585039)) (node (lf 9445602264933595480224) (lf 9371873817837565493278) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1892547)) (node (node (lf 1220629) (lf 70927023841377) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 1080976073842098252) (lf 103916265447573) (lf 103916265447573)) (node (lf 7315496973) (lf 9371873826633658515502) (lf 7315496973) (lf 7315496973)) (lf 110016824881924623630434348)) (node (node (lf 121508719763613) (lf 3457297) (lf 121508719763613) (lf 121508719763613)) (node (lf 16845856947) (lf 9298023783451228373008) (lf 16845856947) (lf 16845856947)) (node (lf 7852433429) (lf 9298023806540972556346) (lf 7852433429) (lf 7852433429)) (lf 132507192107185))) (node (node (node (lf 1122437) (lf 140204310323415) (lf 1122437) (lf 1122437)) (node (lf 89464347826477860477239304) (lf 3162467) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 106115691405471) (lf 6862972508620426952734) (lf 106115691405471) (lf 106115691405471)) (node (lf 1135030266232406172) (lf 9371954909019137376334) (lf 1135030266232406172) (lf 1135030266232406172))) (node (node (lf 81605370723245044590043146) (lf 141304224719037) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 7583703057) (lf 918820090991108124) (lf 7583703057) (lf 7583703057)) (node (lf 1459221260487196676) (lf 7084369473998944649260) (lf 1459221260487196676) (lf 1459221260487196676)) (lf 1099008067021611172)) (node (node (lf 5838725139) (lf 116061638510497148659695712) (lf 5838725139) (lf 5838725139)) (node (lf 7986405427) (lf 1008923970718318627) (lf 7986405427) (lf 7986405427)) (node (lf 16040714443) (lf 8855274923874838855732) (lf 16040714443) (lf 16040714443)) (lf 8855504637150434525356)) (node (node (lf 6375596047) (lf 3244321) (lf 6375596047) (lf 6375596047)) (node (lf 35738221912093) (lf 8855446040869469945872) (lf 35738221912093) (lf 35738221912093)) (node (lf 135804116164807) (lf 8265042170506912530496) (lf 135804116164807) (lf 135804116164807)) (lf 7986896979))) (node (node (node (lf 1171595) (lf 113643491687329514818043960) (lf 1171595) (lf 1171595)) (node (lf 15772016813) (lf 3285391) (lf 15772016813) (lf 15772016813)) (node (lf 140200551768223) (lf 819741999237611550) (lf 140200551768223) (lf 140200551768223)) (node (lf 12987084341976450695256) (lf 9372026971011221946454) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 7600842263877932630150) (lf 70927023792239) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 63225878454323) (lf 878307491996762156) (lf 63225878454323) (lf 63225878454323)) (node (lf 127007486173319) (lf 8855446056262632734764) (lf 127007486173319) (lf 127007486173319)) (lf 7584161865)) (node (node (lf 118757994430600) (lf 9482770506747171700960) (lf 118757994430600) (lf 118757994430600)) (node (lf 8120705081) (lf 6420178585559972954128) (lf 8120705081) (lf 8120705081)) (node (lf 15101190345) (lf 9298167918430513791028) (lf 15101190345) (lf 15101190345)) (lf 110621361578709332567834670)) (node (node (lf 35736342749201) (lf 3506491) (lf 35736342749201) (lf 35736342749201)) (node (lf 103916399665309) (lf 7527046286976412385308) (lf 103916399665309) (lf 103916399665309)) (node (lf 66526426865737) (lf 1080969471202066496) (lf 66526426865737) (lf 66526426865737)) (lf 66528306159701))))))
set_option maxRecDepth 524288 in
private def p529932 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b3c7888ebd0a6a02e278cc5490f92169278bc50d0dea13140188ee71e2e3a9a0c8ca1f1e1a3c2c1618053098a159c7608ead0dea141c2868f0f1e12064474a82b900623c5e7898eab0da23b0a789c7e90db21b1a0c8c053098a159c7608ead0dea141c28d8a1f1e160b3428e82c30a1a3c2413d82930a16177475285e11dfe3aa403f8113055a03f475387150d9e3c4401581291e2606440f94f1380a613142b386f50a0e143428585dd1d4a287c3678f11022603f44e085df0bc2078c78b80b70a6a151c2a18ec70c8e3aac3f8888b1e253c5e0cd81b51d3200cc78ac5b9028d3c4e3678a6b143e135c3a085b9117e3a641a188289e2300b401c84dd0b723a62786cf0b00a613142b38ec11d5a1bd4283850d0a16177c2f0807f0d821c74392872704fe3c1c7538ee71d2a044c07e8f0d03e6191c2a381bd01753c360c8818b005602ec016853509b53c2e02984c50ace3b0475686f50a0e143428585e100fe3afc75b811305223a5438e8f0a9de73bc402984c50ace3b0475686f50a0e142c28685c100fe0b4475f81131d2a059c4e689cf131a264450f89f51dce3a9c38e8ef29de3159c029807f03aa3bc408282d11d413c2615282a71e193ade2b380531d6e3afa779cef311f6014c26285671d823ab437a85070a3a142c2ee807f05a23afc0828291022e0e541d9846f030a3a741c98235026221a43e983109de7014c26285671d823ab437a85070a3a143428585dd0b823bfc754807f1de63a841688ebf020a045c2cd81d5030a05fc0b38367139a263450f8f09052211dc6878d9f0ee636da779c053098a159c7608ead0dea141c28585dd1d4a147428685c11dfe3aa403f8ef102ce27344c68a1f1e223a6477980330b721a7426e4f1180a6159c2628ec11d5a1bd428585c100fe3bc40b389d1132a28444e6898d143e109c283851b0a3a14342f08f091d7205ac22b839505220a3c16182cd1e1e3a7c24983971d363a740b887f504f608f43634f0f85520aac786ce951e173b9c7534f0980a6131403f871d1d4e3b9c74a811300723afc015827f02a202d2783c6c90d9e3c163638efd8e3a3a9a779c9d1132a29ec4e6898d147a287c75285671d3205fc01985b9022e180c26c84dd1d7e19ec29a869f05763c1c2d24ec19dfe3aa42b38053098a01fc77d86e31e0a3b047508ef11212059c4e689d5131a267450f8aa7109e1a843e98efd0a0a142c28685190df23a947798e9900663c0e2dc84dc9dfb3c0c3398efc9e073bfc75486e31e0a014c2b38efb1d823a84484807f1de2059c4ea899d154e213c3ea8eab109221cc3e986ab13a2265453d8a1101fa041408b811505760b3474d84570efe3bcc24b8493091a1e9c0bf8eaf1d3e183c46f89889dfb3bfc75486e31e0a014c2b38efb1d823a84484807f1de2059c4ea899d154e213c355884913a2265453d84c51dfa146430785070d763ae40b58f03072a039c1484efd9d523a8448486e310623a942f2863f03e6045c10d8ebf1dfa0aec783c7a70efd3c16418856700a6131403f835306be0d8474e8ea107660b44082829103da1aec360850b0a0e0c7428c813b0bc93c0e48486e30b4e16843d38f03051e0e5422c8a11142626544cc8aa114fa213c355877e9e0714d43d386e305261d4475387150efe29dc53d898d132a29ac550873d0d42213a780c009001e05b277ec83110e621e475786991df93bfe2b3807f1dd61bc416a87231d7e166c3cf4efd930e262445789369df713142e085cb0a0a3be628c8ea49def068c098802f1deb0c840a24ec185a201fc75f81131d2a014c2b3810503da075408a81171dee059c4e689cf131a264450f89f51d821aec35e86e10de21be41488ea907660e8c77a8e9d1d3e3a6411a87e1025a0c841864ec19062131476085070a1a184c2f281850b5e16c41c2838b1dce0c647538e9d0e3a08d43f0813105220e541884ef7898a0d4c1af8e9d07660a4435d86c11d82141c18e83170c2604d41c581809deb3bd41a9835f06c23a74750813507660c7277ac56700a601fc7798ea105a2041414881d5072a0ecc0b38e9d139e08d43f08131132227d41884ef3906201fc21389091de2059c4ea899d154e213c3ea87e11d563a7419e813506320e141bc4ef18ace014c0ea81d901fa045c74d416b88b228444ca89d102cf059c005816a90932124353884c902322fc2dd880d10221b341958eef9d4e238c74f4eed809213b2775c053098a15cc37885069dd31b8437186e71d523a8c2b984c500a6141a773c0310a7e1b3c26d4ee58d3a1a943a04ee38d421aac3a04ee186a60d7c74e87ef1dbf0cf409a83189dbb051c40381449db71f5443b85cb10913b5e3fa831d06da3b5a76cc5c902c93b5e3fa831d06360d94199827a9dab0a4c39480870a9a14ac04283a9051d3b4e15d82bf1da30a34767c07f1d2d3b36191832b1d3a3a6409a803900553b2e11a87db0d613b261d78083051d3b1e286851909ae16dc7524ec58082000437a84c51d86141c2b380451d2d3b0e28685191d4a16dc26e4ec1898a142c2c185089d7f014c2b380fe9d7b135c26d85b9005a3a640da80b49d77124c0ed84549d730aec03f829101fe3ade0828117032a07ca052c29b034a02860508003014903860838113023e3a5c74d82bf03b6037e06f800901c13ad629a853f1d671694758c1131d29) (q (ReplayFast.packedGroup 6 0x413e238831aa05704d419e902aa09b1964412504b910a1fa41a388df104d405e80b8e9ca0932acc50750479d0e39f42f78e72a08b17bc6d25043898a1b1a378c6f11d5106be0d78e9491470d4c1b0835f062b3a8418a8e9c913f227c13c88a281fb03f474b5041901a40fe5128a7f152d40ee09a8e9c9f1f1fbc7c74fc19f8227324ebc98d13e521c64eb903b10191fd63fa8870a07b27f4407903b93422a6a0f2c1e51d3540e65108991147e181a81bca9d206b2ac450f49f7954627da819c1c11d2940c64db902f94fe284a7f9cff3139940b63a18a71933229c2815c3b3063540a67bb8a9ea04f1fc438c88bc8ae315c474b452d8a5614b414743ad8fea0eb22b8c0530dea13142f085710a1540964ca89d102c506de0db8e9aa0473a741b5831493ab0a4c3a1499d93aa0c344ce89faa043273c0b442ad872a01e438e82ad051d407e1a388df10510cd609a87f5066a0c6280ec7e9110a21a280dc1d702c50eb609a833506360eac1d68646a0330dac7b883b5076e191a80bc4c500ea014c78f501583ba404e15f80e2a02326344e68168a01f00140b4500d83ba058a805cab11399402626280530ae6142a088c1111d2d401e3d2857b0f39401633e8608a00716dc36884d6a0031f5443b884485a73aa41698ea09fdf1c4c0c84e5d9cba27327abc7d51ead238e000816880ff0a4c03f8fee82071c7447182ab0eb90406080801f02053ffe36688c90536068c3a08ffd81423fee53989ad949e26b27fcc00500023fde0ec81649feb0e5c253498591c612cc4c24ff3956229aa7f8c2d505260a6c74a80751fdf1c8c1464fed85761c8c3cf4feb800a000c00081651f533ea40714fe98e461e6a7f3c2a91d3d290e4ce8a429fcb06141b3839310d13f8e4ea8a4f154d3f864c28eae930f261c7574f999f3228ba7efc075022206d405b4fdd9e6a29827edcab114553f664b28fd793c6293c5634fd5841e273455889da9fa70b5474b4fd1826e04cc3234fcf88a63f364e88aa314213f2e7e481688f7b1ef47534fc99e86274a7e3c8891d4926c655889b09f8b01e40154fc38c0e28ac7e0cab11479247648e8ea09f7f28cc358899d14cd3ef674f83351d393eee37284ec9f7301dc0d781989f6f26d47dacaa3145d3e6e7cd8786937326e45278a809f6707540b24fb1855a0aa47538e9f0d9a2324191880e9f5f1fd474e4fad8e7a1ce414988bf08493dc609a8f709f073e0c74a487186d621c27d5c1631f5326d47d3caa313a13e9655481691f4726844eb4f5990e23ab2253c007000a3d62244c367094e12227d0c11d05da02d27c2cf851d293e7e552884e9f3b2ac45484f9b95423e665518a7a9e5301e41548f289f2f27ec7cacf7502d13d663ed8f589f2722fc461841f094a3aba7c8ce9d1f1f04d419a83a106353e3629a87389ed71bbc7b54f8b8faa1e943cf88fb123a1e9c7578875118a21144b0869d07b6203a7c4c3b31f093e1e36082909f0b01e439182909f0701e41484f818faa1b347bfc99114c21ac27bec6e10dea13b47514f7b89460cd41d0841a9ef3273c7bbcab313e90c5609a833507420c527bac99d13a93dce38e81909ee31fd418e4f6f803e1c741d9828e9edb26744dc4f6b924e1e927b4c06b1ecf0ab474a4f6582620c840a54ed982563b627b1c39706153d8609585c902d13d7e010835306c23d7618c87f51d593d6e1b0816c9eb30c8c1874f5790ee212a79dc01f1e753d561ac8168829f1b044124149829e00140a44f53872a0a42255c4ab1d35223e4478eac9ea31c5c3dd875c9e9f0c940a54e619342267a72ecab11349396e0d281a31d3205cc74d4df78d4600bc09580149be7396c6fb8e5d12b237ca6fbc95712ba37da72dce611cb6256c6fa4f4d862a3a727a5c2f305de34ec4ae8d1e9e7f3cfc7544f49825605327a3c84f1e8b2a947a1ca7f14613d062448ea09e7f1c5c3dd87a09e7b20947554f3b8e3a0a3279cc6971d353cde0b98e989e6b2acc5164f339d3a0ea474f4f3180461bbc7864f2f86620cec13d4f2d805e0052795c495118a0fb2791c50d0a9e17042718ea3098a014c2824ef180623b9c29f8a29014626be4d089ae9d831bbc2b687bd0f3d3ade36c87c911b61d720c8c07f05a20ecc148411380fe131402985671d823ab437a850b0a0e17042ee85e10a1a147428d8ea51de206441a98f231d7e094408381170232044c74d8e9500623c9450f8a23144a26344ca8999139a26a44e38f271d323cac146829105263adc1d983a31d3a3a7c09881a302ca002404d4f2b80620d4c360871d1d4e14fc7908e9d02620d640b28ea10012027404f81a305263a7c794c3a305113c9e018812b0b72067c0a34f258a1a3b9c77e8f169e470d4c03f82bb05a20b0c1668ea106b23a743fa8f071e423a6409580330b72137450f8a21144a26344c88999141a28fc4e38607028e052c439831f10d20c5c47d8395075211541ed8e9e9e4304d40158319007a0cbc13d41919de23b0475680530ace131437a850b0b8206440b34f1f826a00aa78ec29b01453c6e3e48ea69e1b1fd43634f0b920a125422b4ef3917e1d020c8cef31d423bc402984c50ace3b0475686f50a0e142c2ee8ea50a1a178477f8ea900fe27344e8898d132a287c5088f0b05763c340c8828f072a11644828eaf1e2e3a5408980fd032a07cc34c8f191d4e) (ReplayFast.packedGroup 6 0x1d9435a8760893b006c01280b48937126c129849c81e70c4c1b840ed81e603b40154c1d86a60d6481d8b3e982317246088ea290df1aec360886690d721ac35e886e8f371f0c3cd4c138ace141a608c4c50b82172c28586f58dea3ab2604c54f09d213ac3728049180f3aa42b68e96967f0d641b08f5d1d391a5e34b866b167d2f4e3178629167f24cc3778930967b1fbc4134437967a2cfc602843717f12cfe21c843b17dd2cf66148c03089a2fc2584c2830d8d2c165828c1107b63572582c3c9078a301a0c6c18d031e0a42412c36b062d1d261c281828e0b1b2436786d11d4e3aac3a787590e92236c4748eaf1d3e1c1426684d3104a2c1459e894b12ba39c473a8e2f16a62c2259eceaf104a2c1424c8e9b044a39ac4a48b4f1cda38b47378b0990320e4c69d4b0589323a6c112895b12b239aa572cbd31d39209675784991d361254750882512b625644a28e6b043a08ac73a8e2f1986311c1e48dcb0afe11d444448259d5e2b944ae8825160a20847364b059ae60f6c6224ae595ca35d41ed8c4695cb208473848259d5e126474d822b043a1254750894915ca20847188e79189233141e488251b992b965728c4907b635da572c61b10320e4c58283db189630bc5728c12960b2c246bc8c131ad11c163678ea70da23aac46d8eaf11d23a7c24c8e9b0d922cf4112870509a238fc4ac8e41104230d41ed8d6c8e0b3abc24c8e9b044a2c1460e8b3f1c42302472580670c32207475286c710f21c1475686f50a45307675784991d3608ac10e8225092a3a844a489591ca230e465a8e230792371c412c57f08ea2092582ceaf09323a6c112861b10320e4c4108c09129230741ed8d71160a304c6b34c1d987a2b846158c13983a1b1a604cd6f07b630da59ec6cf1d4e1b4475588db1d5e1b245e88819072630242688b3d167e391471086c7129618743878c131c9d2cf61c98eaf129225747248e1f167a34ee363861d183b1c3c609c853114d302671f895d1c792f4e827831897a32f44725895b1c892f464ac895d1c8d2e865d08e8f12963a125d0c95b128a3a225bacb7318120f246af4b73878a0f6c609488983aa040474b8889173e035c5e84889819a032c69d482583aa040474b882517a6035c5d048258196033469e47c99576276238ec395051d05ce1a483431d3e0c7c74e86c90d9e3a9c0ba815902e6055c74d871d0f921f2c3e38eaf098609ec24c907d1d5a1fa444486f7104a1d343a7874516ea3c4c0d18027132302f474a471d82e61b3c75383430d9237f438e869311b641bc4c4897f104a15142a086c10fda1fac75b82e90972247c23484610c8e263604182908e3b1b3c753871d0d9237f418f81731d363abc83e8ead0fd2209445f8e9f0932055c0ba81310d9e3a9c1a483430d461a846f4835306b23a844c68e97008a075c4c88b730ebe0a4c83a8b7503463a54156830f07da2fce4f98ab114012dd660c84d318392dce2a485790afa3a540d1810916ee2dd44ab8b7293233a5c3678ea70d921fa441288d511ce22fc0b98e9b1d3e3abc24c815302ae05640ba834906860c7c4c8886d10d61afc37a86f70dde1bac49485b31d46015c754827b0056155482185490a823a5432381a303262fca821c6c90d3a1d7c83c82eb09da14342d1498d863e0d0c1a4817502e637f474d8eaf20fa3ab43f48de906b23a841a986cf1d4e1b2441288d511ce22fc74f849902a6055c098907f131a2644436886b21021afc49481eb0b66191c2a080810a65264674d8e9f1d5e12643678ea70c26183c2cf85a70a9241c4839907b1d29263635186a10d3a153c2b3856b0ac23a8c4c685c10bae13c43238a2d00fa07ac0cc8991072a27d4187498d8ac215ac35186a110da21ac35f86f70dd616cc13d864702320b1c03e81eb03320e54230830f05ea27cc149898d14020fb26f4ce9b1d3e3abc24c81310d9e3a9c36486a30d421a7418689f51322273c516901b1d2e41fc0b1816903aa07642e08ea120863a8c840854f09da1434268861f0af21d7c83a8de8a103420437b86eb04f604641638100a10321b4433836f08f6040408c827b0a3e1c42821c6f5208541fe020804b1d46131437a85dd0ace142a83ec1310d461a8434e8ee1061a27d44c889cf153e406c74b907d02d2213c02588ff1d463aa428c8eeaa0fb406c74b85d31d4641f42b38efaa037011480d507d8082014c0b181d71d2d37f60b98e9b02ae1b3c75383431d3e1b2444b861d0c36208475784990e3a1d6c3ae854920ea3a546fe907b8346134460b50798d921a8c3508a2b145a26344c88a0113ea0c3c1568e950e3a068c3af829307e90b461688e96a0ef3a4c74589511d1d41d617484c288bf117c7504f239e463a5a6f4cddb099a37a2839ceaf1d3e3a6c24c90711bfb37f46ff895712a238044108e02a0e30bbc261506f91b6225c0a7c14f0eb541b609c813b0c8d41ae3f786c68c132a744c68a3d0c1141a64d089fc894b1294750491d923a3aa2833c9d7143d41968088a6aa0c70c7c7cb830ca0c329bc82fcaa3152926ee4d089ba936f40fc4094999933226da82ec3b1075e191a82dc52b0a521e6a82cce951d2e01d405a49d18b8205a24cac9d1041226544ef505783b2058a82ac1d502c5414e3cd8ea89f3b3e744f950518db223a41a388269b6736cc42b8e84826b1fbc19e81351dbe))) (q (q (ReplayFast.packedGroup 6 0xbdc1bb437b884e20c417b837a86270c4c74e445b88b63a82238c4711d410d8e75083631d390d9e75683671d4111be2378ea086d33a841b48e9c86db3ab41b68e9c86df3ab41b78ea088f311e4750446d88da3a8223dc47b1d41118e2318ea093032604757481190223aba775cea31d523bac74b41e79d423a6c0f38e9685b33a8475482d91d2d01460288e96809b013474b40539d2e014c75145058a0a3a8a1bcc42710620de20c2c5ed03f606121b8c42705ee0dc21a5c2f7078604fc1a5434d827e1fec17b834c82fb07ec09f817c830f07ec2f6813f030d06060fd85ed027e06020c1c13f0bda060a01fc13f010e00fa25bceaf096e3a6a3e7c7cf1d5d12a674d84a91d4112be74f84af1d350b2675482c91d2d0b061608ea08f8b1f1475447cb8f963a9a08ece9b023a3a52092c1251d35046608c8e9689633abc2588e9e8243048474a42c79d420b1c74b42c385863a5a4c1c9831d5d209e4138eaa905b20b4755482f905e3aaa414c8291d553d467578ea91ea23a9a210c4211d3d107e20f8e9e883b107474f475d8eba3a9a3b1c7631d4d1d3e3a78ea68eb31d6475347518ea23a9a055c0ab1d290a8e1518e9e854f0a9c75342a185423a9a157ce9f055e3a5214ec29d1d3d0a7e14f8e9485633a9c1588e9485673a7c1598e94854b0a9474a42b59d2a0ad475342b7856e3a9a787cf0f1d3d207640e8eaa86673a741998e9e86733a7419c8e98867b3a7474c833d1d550cde74f8eab066e3a72797ceab1e5e3a72197ce99065e3a721a7c2f7027e0f0c3fd834e8803100474f4415882a3a7a20bc4171d3d102e2058e9e86a30f0c09f87fb06a10ffe1ff8e9e868f3aac74f83471d31104e2098e9e867f3a6419f8e9e8813102474f415782ae3a620a9c1531d3105c674c81711d35084e1098e9a844b089474d422384463a6a0f2c1e51d4105ee752817b1d3506d674d8e99036a3a52088ce9b02223a5210ac2151d3508861108e9a83773a7c74a81bb1d3506de74f81b71d313cde74d8f371d491a463488e9a8d333abc34c8e9a8d2b3a6c34a8ea4822f3a6c08b8e96914b17b43fd883111493b5e7568e9f1dae3a7236fc7fb0e521b7a291c5ed09c2148a790ce991e423a72281c5031d45187e30f8ea48dd71bac75646ef9d521bbc75646f78dee3ab237ac6f51d451bb63768ea28de31bc475146f38de63aa2762cead1d8a3a8a3f4ceab0fd23ab27d7cfaf1d59249e7568ea1124e3aa2798cea91d5a3cc474e4fc79d563f1c75645dd9d46177475243ab9d3e0eac74e432d9d3e0cb474e436b9d5a3a841b58e9c87433a7c74e83a11d413ef67de8e98a07740ec74c479f8f3e3aa23adc75b1d4d1d863b08ea68ebf1d7c7534eb39d663a5a75aceb51d2d3af674a8ebd1d351d1e3a38ea69dab3a7c76a8e9c8a973a542a58ea68a8b151475345418a823a9a059c0b31d291d5e3ab8ea68ea71d4c75340b181623a522a1c5431d29152675385491d290ae6394808707860ae249ac9390ece20c421389348df713843b388310df5015e06084e100ad3b267648e9e85573a9c1558e9e87673a741d98ea083233a8474e81911d2d0e8e74f83a31d410b461688ea09fcf3f9c74a4f679ece3a9a391c7231d51044e75181131d2d396e72d8ea49d733a5c2138eb89d833a9c74b8ead1d823aa22b6c04b1dd90b5600c801705aa15b407f509b8ace426475150358096143c76c83a989ba40d44e642a980320aa41d48288a133143c2e390728a3316a42d2850d0a32153c7768ea2a12f04ac0b18e3f028d0c6e00e801b0032005c18f8ecd06361fbc7555095849e09ec3758378a12704ac84590919c7e052a847c12b20ad423600e80170dda141a845c12b20353d762a785651d461b9c2e984f08d271e9c3498f5d0b3e153c0704e218dc624243bf40fb8032005c07d8ebf03aa3884751508986d20d8c13d508781f63a5a1b2c36506da09ea842c12d064a41ec735814ca1072ac44e0508187020d4283ecf9d102941ee11a812d0fb60c9418645dd8bba3ab24e5c14b134326844e55079863e0c9418c507389ba3a14604504f88fa24c432281f4a087137474284e892ff25fc7574c45846a311280ecea51ebb1e9c3d585a90d263aba776c4dd09da3a167ed8a1e9c7b38f40a54e6f8c5218b42ba4e6d934228d2735c9d713810ede74e83b71d41392e00c82bb0519391e09581471c8305a471fd00b138138f61f3873a86330c6474e4e31808a04ac717c1d702c938b61b28e9c9c4704ac02585d31fed3886025816c9c3f40747564dfd89be137429a850f0b4237a63498ea49b9b0064167828c9b97231c6ba4425884a3a7a6e3c12b009607640b18b3f86a62cfa6bcc49703b2082a6bac7150f561ce26b8c7db025a0c9440a8f9d061d35be558898a9adb231c24c8c2690d321a4756446188c23a826b4c35b1b71359e0ea80fc90cf219c7564d5f8e2a1eac463873a90db21b47564d5d90ea204a69ec6e709d934ee2b2852298930c6c74e4c358dca30d2285c50b1d4531163f086b098731ad4359890912021e6e754879b1d5d11ce2398ea0986b1554776445d88ba3a82211c4231d3d248e75689231d4130be09581c1808a005205ec02d006602f40e08e9898571c24386875e8ecb131433a86710a050ade74f82b71d2901fe16a807e83a7020c0c7828e8393074c31881c88ec3) (ReplayFast.packedGroup 6 0x3a7a1a4ceab06923a6219dce9d06763aaa01ec03d1d3100ee01d8e9485b71d9c060842705b506e674c81b91d3506ae74d81ab1d2906a674d81a91d3106be0d78e9883633a640d88e9e83873a640e18e94835b3a7c0d68e9a8807100c74f41bf9d3e06fc74d41bd9d3606f474a41c79d3e071c74a41c59d32071474f41b39d3e06cc74a415b82b63a620aac1551d31029e0538e9492d325a4757496b92d63aba469ce9f11a63aba468ceaf11a23a9a479c9390ff60f0c47948d79d3e235c75548cf9d5e233c75548d59d56235475348e79d4e239c755481990323aaa203c4071d3d237e74f8eaf11be3aaa475ceab11d63a7a476ce9f11da3a9a20cc4191d3d23a674f8ea711d23aaa46cce9f11b23a9a202c4051d3d02fe05f8e94817702ec74a40b5816a3a5205cc0b91d2920ae7558eaf1d6e3a9a09dc13b1d3904e609c8e9c826704cc74c4137826e3a6220dc41b1d3d07d64158eaa82bb057474c41ef83f6030421381f4839707ec060842703dd021e09f808703f6072a0e4c13f010e0f0c0fd81c88c331864752461b8c363a9230ec61d1d49184e3098ea482ef3a640bb8ea482b3056474c415182a23a620bfc13f03f617b40bf42cf859e3aa2166c2cd1d2d0b5e75082d71d51224e75288931d59221e75588871d5905be74c816f1d3505e674d81791d4900d601a8e9482eb3a640ba8ea4806f00dc74c451b8a363a8a290c5211d49147e28f8ea48ff33a9c7558f131d591fce3f98eac8fe31fc475647f78fee3a723f7c7f91d391f4675587ef1d391ee675487b91d4d1d163a28ea68e9b1d34753472992721d9c39487d08f8f1f1c75347c18f823aa240fc81f1d55208e4118eaa8daf1b5c75546dd8dba3aaa36cceab0db23a9a3aac7551d4d1d2e3a58ea68dab1b5475346db8db63a9a05bc0b71d2940ce74c90331d3d02b60568e948a8f151c74a4ecd9d9a3a52788cf111d2900e674c80391d2902a60548e9480f301e474a40759d2e01d474a46e98dd23aa23dfcea90f7e3a9a162c2c51d513f4e7e98ea8923b2474757455f8abe3aa23c5c78b1d511e263c48ea88f7b1ef475444f989f23a8a280c5011d451be637c8ea28a3b14747514ec39d863a8a02ac0551d45013e0278ea28a0f141c7514ef99df23a8a77fcea91d463bfc74b44c5898a3a8a774cee91d2d0b2e1658ea09ebf3d7c74e4ee19d323b84755413d85ee04fc09e4ebf9d463afc74b4efb9df63a8a477c9390e521fec47748f192720f0c3fd872911e11e4e3c98ea88e431c84754471b8e363a9a38cc7191d4d1c7e38f8ea88e2f3aa438b8ea69d8f3b1c7514f259d5a3c947514f179d5a3c5c75144c392720f0c0fd84c288cb1194750440f881e3a7a1fcc3f91d3d130649c81fb084e1302206c40d1d3d0fde1fb8e9e88d711ac75044bb9272109c1e184ba8437086c74d421f843e3a6a250ce9f09423a824b9c9731d5d0ff61fe8e9e897307ec21383c3097112f649c81fb084e0f0c25e44bf9272109c1e181fb097d10462088e9e845b08b474d422984523a6a251ce9f1d36128c75044ad9d5e12b474f43fb87f63a7a4bbc9771d5d119e2338ea0896b3abc25a8e9a88d311a4750422f845e3a6a4c4c9891d5d24567578ea9122a3ab2472ceaf11ca3a7a470cea711c23aba4b7c96f1d5d3ce67578f391d4925e64bc8eae89673abc74d84b31d3d1f363e68eae910b3abc75688851d55236e7578ea711b63aaa44bceaf1d4a225c75548dd9d5e2374755488d9d5e2234756489b9d5e226c75249199d423abc48c8eac911f3abc4478ea48f773abc75487bb1d4d12ae75784ab1d41129675784a51d3d3bbe7778eae9e333a9c74a8f191d5d3c6e78d8eae8f873abc3e18ea89bd337a4757448189023a82082c1051d2d176e75685db1d49178675185e11d59245e75789171d59246e757891b1d51249675489251d5924ae754892b1d4124a675089291d5907b675081ed1d2d247e750891f1d5d1a363468e9a83d33a6c0f48e968bb33a8c2ec8ea48ad315a4754468b8d163aba344c6891d49179e41885ed09c2179a47cc9390ff60f0c39488f891eb24e439483c311e923de39483c30ff623da2a6c0870e521532113c2271d35039e0738e968433086474d422b84563a6a093c0c1010e07ec093412382463a6a057c0af1d29047e74d811f1d293ac67588e968237046c74a40e581ca3a5a08ac1151d2d12162428ea08917122c75041cf810e0f0c0fd81ce83a304fc04383c303a107361e1813f03f607321e0c42707860bdc1e047958f2a3aa227dc4fb1d451e363c68ea88f331e6475444f589ea3a8a07cc0f91d2d1e463c88ea88f2f1e5c754456f9d5215bc751457589c21d9c060857481eb03d474b40e981d23a5a077c0ef1d2d13fe27f8ea281d703ac74b40f781ee3a5a27ec4fd1d4513ce2798ea28acb3a8c2b28ea889ef13dc75145739d463aa42b98e968ac3158474b455d8aba3a8a2b3cea30ace3a5a2b1c5631d4515ae2b58e9681ff03fc74b431d863a3a7218bc3171d39121e2438ea09e7f3abc79f8ea68f3b1e7475447a18f423aa23d2c7a51d511e8e3d18ea88203040474b4f3b9e763a9a070c0e11d2921ae4358eac8a131424751486390c63ab2432c8651d59215e42b8eac90c32184756437590620bdc213837488fb11f47504e2d9c5a3ab21b9c831084e0bdc1b943779062)) (q (ReplayFast.packedGroup 6 0x2e4c33981f10b2a039c6778cd70ee61e7a268cce90c2a33c433d865b09a22e4c2ca80ad19de073c043895702ae262466e880711bd13466748ce30cb6134430a908919ce198c29a864b19e21c042d787d30cf62bf408380590402169c62a867303e207cc8468943129e33d467988ad10ba11fc32385eb01023afa846c7a70f8619fc78d871514aa1cf45578a6b146e2ac428b8a5f0dca1ac2844ccf10cf615ec2be866f19de2e4c4ab8205040226245fd8c550cb2062c45bc5790af622dc2bb8ce30afa2e4c67685290c8e16bc3f687f319d233ac840820118aa174c0f88566a10317ec2df8f36916f33bc67688b1116e33cc4a88fe08f671fac323425b84a6096c3da47b18f62095c3d9507f80a20de283ac98f002941c6750893703f224c4603906f8f86169a750c47d08ee3a8466f47a38f460052827c88114aa3d765578aac8c7718ec2ba47a39e6a263a3d0c7a30d761e82757ccef19ca33cc3988760845708ac6788eaf19d617cc6744eaf89f23a9e67185ff19d108ae7538053009e007c00b8393030a0874115822518aa2e4c05a8bfb019a0254673857919c93a9e6768ea71d5b33ac755c5ef19d13aa61f384249d4f33b427c8ce31d4b17ec6744ea399de1aec359891910a61eac678875f12ae3a7e2bc8cec9d2f3a5c37886f50d7a1aec67a89090ef6335c74f8b93019a31542398479051e337c0128ea186be0c7274cce9919c93a5e37886f91d2e2e4c74fc5950b363a766728ce31d33132c6744e97819e033466b8c5505ce0b6c23f4e95831e101c32e81cc9cdf138c2814939949e289a418c7e910cd1fee02584ec85ab3aa416a8e968ecf426c74b42a99d3e3a741548e948a331464752431b9d3a0c6c74a4427884e42521b2cead06ca3a72349d08d1d4513867ae8ea887873abc75286931d2903ee07d8e9683f73a848448e9c827f0f0c3fd813f2101030649c81fb1062030482742f789c21d9c0608e6e82e73a6475282f71d560f0c0b94dcd9b9a3aa260ecc1d1d3103ce21380f295cb2b9475048259d5a3a844128e9c9d3724e41e181fb20e121be4378eac97a724e42138bd28d2f109c74d86971d49053e755814f1d4d1d963b28ea2985730ac753506d927207ec1e19074817b3a7c05e8e94a0d73a9474b907f1d5937f67578eab1d4e41bc75240ed81da3a5a609ce9718263a8a59eceab167a3a7224ec49d1d291d266fe8eae80ff3aa403f8e968bdb17b409f87489a773aa42f68d3a9b6736cc756505d9d3a41ac7554f0d9d3a3c347564fd19fa23a6270fceab1c3e3aba451ce9f11463a6280cce991d3a3ab480c8ea0875b3a647568e9d075a3a7a811ce9f1d323a848118eac866b3a6474e8ead066a3a7a7c7ce991d3e3a747558f8f1d41401e8038ea882073abc74f81031d4d40ae74e8e991d4240ac7554fef9d423a5c7f78e9ca02f3a5c74c8e95202e3a8a804cea91d46402474b45719d5a15c4751505ba0b63aa2813cead204e3a9a09ace9d1d323aac09a8ea0a0a341b474e504da09a3aaa3facead1d421fd474e501f9d323a7c757901f1d55412e74c8e9f1d56414475342ad9d2a0ab47534ff1a0ba3a7a7f6ce9f1d563ab474c904b1d5d3ee674c8fb91d293da67b48ea689133ab475084891d353df67be8eac9ee33a6474e8f711d5926167578e9f1d4e261474d4f1f9d323c7c74e4fa19d363e8474a4fe583f63ab475085ed1fc93fa67f48ea89fbf3a6c74c8e951fbe3a5a7e2cfc51d293ec674b8ff11d513e2e7548f8b1d413dae7508ead1ed63aa27d6cfed1d513e267508e9d1d523e2474a4f859f0a3aa2794ce9f1d2a3ca47504f939f5a3a7a7c8cea11f263a7a7bdce9b1d323a8474e8f7b1d3d3dce74f8e991f223a8218ace9f062a3a627b7cea11d4e3a5c7b98e9c9e273ec474a4edf9d3a3a847b78ea6843b087474d4217842e3a6a34dc93903f617b434d4931927220c4213893083e707ec21381f283f3109c06081f883e307ec06081f083ef07ec21380c103ed1a3e3478ea492eb25d4757496d92da3aba497c9390ece109c418892e926f1d9c2138831126d24ce49c8767084e24ca496c9390ece20c4496447788ee3a820f5cea103d63a5a0f1ce9b03c63a5a489ceaf12263a82488cead12223aba490cea912423ab203bc0771d2902060408e9680fb01f474b407b80f63a521dfc3bf1d390ef61de8e9c875f0ebc74f43b59d420ed474e43bb87763a821dcc3b91d410e9675083a51d3d0e9e75083a71d3d0ec61d88e9e8f1f1e3c754447f88fe3a8223ac4751d4103c60788e9690bf217c75645d79d4a175c756485d90ba3ab242ac8551d5917ae27088310bd518363068ea48c1f183c752460b8c163a922f2c8310bda17922f1c5ed09c2178a2eacea30baa3a922f4c5ed09c220c42f445df9d46177c756448389063a82454c5ed0ff624e445448a1927220c43fd88a0914f24e441885ed114d25c64b88eae92f725ec757497d92fa3aba42cc8591d59216e42d8eac90a7214c756489f8bda1fec4188939113d185630a8ea490a3214475646178c2e3a92308c6111d493ade74e8e991dbe3aaa3f5c7eb1d551fb63f68eaa90432084755481b90363aaa44eceaf113a3a9244acea5112a3ab2448cead11223aba1a1ce9906863aaa1a0ce9f06823aaa198ceab06623a72445cead11163aaa44cceab11323a921a2ceab068a) (ReplayFast.packedGroup 6 0x339c67a810f0ede33bc12e8f1b0b1a166c05f8b930ef6335c2938ced0a4a25e44478891110a33cc464872b030606da395caff0402061c62a815502a240cc08480ec8a4b019c2ff8ce719ea043c3b78cef04ba3c6c2c6859b017e1dec66b82e70e1a149c4c1865d0626062c109872b039e01e4292472b8a4e09744c18cf10bfe339c67a810f0ede33bc78d858d0b3602fc3ba877915fa237c20b90a90d9a337453588010aaf2ac452f86b08a4b073c222c1cd02aa02e2189c65d172617fc6738c55019a11142258ce119be22d4203818f078223dc1428365062603f436e8017048509762ff8ce719ea043c3b78cef0ef6335c173870d0a4e33b449f894311fe1ca46798cf10e8a2bfc30e839311521fe467488590e55043e2938ced19ea17fc6738aff021e251c49f894319de33cc678858d0b361c345c980bf04ba18741c982131152229c62a8819103e1bbc06686c70f16040212ec67d0c39043e29387c3130e18740338393030a22dc2c78b930f8617fc3d08ce7021e084c62a80cd1fa5043e29388b700ce1f0c4c3861d19de163c5c982df1fc219643878ced0bfe339c67a866717f619443418a5114ae2aec5448a39137e2a1c3d887b504ba043c291854d0a4a155a45bc5270f8617fc6778ced19ce33d43338ce50b4a193445b811f0d06295c5448a870a7e1ec245bc5ff0f86149c2d280650a4e1f0c4c3868b8c3a0e4c0c2455b8e1e148a293c5ff19ce33d433388b70d321a2c4be858b0b2e16646728eaf19de2e4c05f852712f61dbc16f8cf10f421bf43da8a85157628e455c855b019a31540c581ef08f242ac487497d916e37a467a85ff19ce338c838876f12fa33ba838cce3116e41c46f448b7916e33bc2c885971d39429e67185ff19ce33ac2d784e30de902fe5c980bf19c942061c988a8916f33d42ff8ce70ede250467888b70b16338c737860d20e3143c74fc5ff15fe08ac37885069cdf338c2ff8ce719d616bc27186f0916f17fc3d38ce719ea1dbc49e8cf30caa25046788ce519d23a742cc870f0c2e0e4c45386ef20a622cc38b88f50a7e16e481980ba8d0b1acc35a90528bff429c67785ff116e33d44a3868519d922de74f85ff214e33bc33a88af116e1a1467689571cde33c41c38857125a24c44508c070f3211f43878cd718aa3a74065857d17253a7e2ff90a719de33cc75789511d3d22de66f86750bfe22bc3428ced1cde22dc4998c070f32335c21e844719c23154751c19503f122de2ff88af0d0a22dc7518e9d0cb223bc3a94ea399d216dc2ff90a719de33b44ab861d19e122de2ff90a719de22bc3428ced12ae33c433a8ce915fe22dc34387ab125a3a8c42a86c719d61d1c2f7861d1d3922de360907117f622bc33a85ff214e33bc4ab8cf110a224b43cc90810afa196445b8b9311e60e9410281e5090142068538ce51d3a1d7c2c1853f017541c64578cdf19d217fc32e868519da39bc4798407082e338466e82f90b7e0c52737c5ff214e33bc4ab8cf1115e19d46748aff103e2064343892d10aa3f1c395c5ef19d51a1e3ca87930d8d1a1667485790afe33942658ce2817f2fec04a80bb8176006405f45ff99d21a1c671872b214e17ec2ff8ced0d0a33c2343c6870e5615fc6768ce90bde33ac33785e909e51a1e395868719e233a42fe85ff21611a1e343872b111a39bc033852309e53aae31588f69cdf1cac6718eab0af239ba755cce30e56429c757897b1cdd1a1e39590a719d641c46788eab19c617d43434eab8e5633ac2bf8eaaa0e317e42fb90b08e57429c6778de919da1cac2bb85830c26187477c8ce5172633ac67889870c9a0b7c33086fd0cea19fc52a8a57155e2a2455689bf150e1edc29f872f19be267c08785d304b2413a397c37d10762202395cde919da429c395872f130e19d4838891903b231540fb81f301d2062c5c9820517f541c66f490a70e5e261c4c488af0cea1cac67690b318aa41c40fb90aea0e337a4676872b214e1cbc4c489870cea420467590b318aa22bc23b847f20e207c40c98288a0e319d467690a70ace03a40f585eb0b52134626885b120e142ce1008b930afa3a72840cde9214e1cbc4c38989115e33c4395883b2102337a857c937180d420633a85d30ace15940eb893708fa31524cfc20504022fec62a818b03e611f2397d0a719de338c37f8de919da223c30a8ceb19d21984325867f14aa2abc51b8e9d0afa2e4c02c85d30a2d1cae6718de919da1cac44b908119d11cae79b8ce31bd2429c6778afd130e262433a90af19ca16a408b811f04320884035802f18aa2fec61781dd034a267c48c891d11be3bbc50b86e30faa1cac3978a6994d21ac2857cde919da18848538cef0afa14a45c98059215d42c6676857f19c51a1e67686858af225ec75746218d0e188434250af85be1bfc52a8a57155e2a2451b89bf150e145c08685750f6942b623e893510ad413e827867ea15720dc66f50a999e233b43d38cf512863c6c4c187150d9a22fc39d50a78b02338c2bd8e98a14b012c27850a3934e428655989dca13f060c0a94ea999e63aa45fd509d80723f123d9c7ed0f65426e00b801f0169425635e8f3ca1130d4c8424eab9d5633b2754cea919b925f64be8ce90bfe33c2737cea519d922b65278a728b5f338c6738aff1cde33aa268c6152112339c36086bd09a22fec0fe820518aa)))) (q (q (q (ReplayFast.packedGroup 6 0x223c129c4f30b6e3682115c88f123221aa0fec4ab1e81043e2e4810b809613aa05fc10b0bba03b44318cdf06fa217433880bf0bfe339c309860f19c633a467687010cc6192c4ab894f19de33cc457810f0aaa24cc0fe85af01da22bc6768cdf017e17fc5c985a1040208143a6865918aa2fec47a8477082e338466e82f9062d07f6340811714aa1684557874d0cb22ab4477887e821f17fc673866301da249c3c78cd7088e10f462a8ce1032a07cc0fc86810432295c5c98a8900b20b744df810c821703b433880bf0bfe339c43c86130c1e3a74676810b12ae33cc67788af0b2a24b44988b930f1e335c06781011dd607ac0f384d10bd5042e05f894f129a33b42c88cee817f03b405f896d12d233b4678822b0bfe03b405f896b12da042c28685a719de339c087877319ae0b941298a55155e2ab40fe8cdf049211ec16d811701ce076462a42538bfe03b405f896d19ce33b4331867f0c9633a20fec0ed017e25a4678837d12d633bc2ff8ce7021e1dcc66b876d0ed21bf44b68ced115e22fc57e872f1106220467587d50da219c4358893719d2297c23f88070b7e2ac462a8f37140207f41fa88a2821f02fc076896b12da17fc085850d0b3e19646738ced0cc625a46788cef0dfa22bc48e891519d2192c33f8a5514ae2abc5448aad150e096c3d88883100e16fc47b8cdd02ee3ef41b0837519bd042e2ff8ce701da02fc4b68ced0cc625a4678896b19de1bf467180670a3e3be43098ce919d6192c33f8a5514ae2abc5448aad137e2a1c3978cdf070a042c2c7810f0ba62452087cce501da02fc4b58cef12da17fc67387730aaa335c08c8eb5049209ec77e86db0ebd042e66f80ed017e25a4678896b19de1bf44b68ced117e23ec2ff8ce71726169416f85350f6a1edc3b987690aaa1b3c66b874108f629ac5378ab11546283451184571dce080408540bf81da17fc673810f04b237a44c487c31e36094c6718ef90b1a166c2aa8ce5017e14fc03a80b9002e03f407f818b0cf2084c0f9847e84a709646f48ced0bfe339c3318cf30c9e19fc52b8a89137e29545578aad146e043c4c48f1b0f8633c40768afd0a1a1c04367825d1726168402c85350a2e423427185550ffa33ac441867104a60df4086899f19bd09762ca8e9884b3043c67880ed04b233b44ba8eaf0b163a9a12cc10f19e208ae2fe8ce8821f03b44b88ced021e338c30e8ead021e338c30e839300ce06140878ce301da25c44b78eaf0c3a1c3c1c98855114a33cc12c822b19de163c5c982df00ce33b432785ff19ce198c3418a5114a6295c55d8ab7151228e455a89bf04ba08bc754909f10363a841b0818319be0dd419e425d972617fc673819b0426315406680fd0ab2042c03486231de2233212cc61d04ab019c2ad410f81da25c467685ff19ce043c271863319d5043e286810f1cde3a7c30a410f99e633a4076896f19de17fc673876d0ed21bfc4b88ced0c9e198c43988fb15fa17ec44788970cfe1f544048a5514ae1ac45578a8914c228dc5438ab30a2e2a7c12a85bf108e1edc46488a281db09740768ce30a4e33b42ff8ce719ea199c57e852519e2261c38086011e36043c674864b0cfe413c52a8259155e2ab443e84cb0d9e1ffc846410f99ea17fc67385270a4a261c3e1877b19ae03b46768cf1021e20dc66f890908f231541008b930b5f165474e452581da338c2938ced19ea17fc673852519de1dbc326452581da338c2ff8ce70a4a33ac2d784e31d2e3c8a292c0ed19c6149c3198cec821f03b42938cf50bfe339c57f810f0432169c12e87c30ef6335c292890908f2079c66f8555106e210c74b850719e233ac11586148a4b149c67685ff19ce33d4333810f04262fec32880ed04ba1a0c52a8aaf155a338c2928cf10e02180479b887d0b7e33a2292c0ed19c6149c6768ea5111d09760768ce30a4e33b467a89430e5633c431990a6821f03b4671852719da33d408790a70a4a09744a1863319e1149662a85ff19ce335c06b8313822e040212ec0ed021e429c2938cf50bfe339c12e8cef0b4e261c7f0859f0ede047c42c86590f36416c2a6871684bb0c4c62a85ff19ce1f0c12e852517250c4e076810f214e3154671852719da33d4226844b19ae337c42d8cf1130e260c0ee860105ce3c6c3e6811702f20c4c117410f98aa149c67a872b021e1134484844b19ae1f0c66f8987070e09241bc410f8e5631542ff8ce70e8a09745c980cd02021cac3a2825d021e2e4a12ec25d023d1d1639580ed19c6149c6768e6f0f8618cc4c3472b81da338c2938ced19ea250c47f8cf10c9b39bc319cea50c29189631985e884bb33d42ff8ce70ede33bc2ca8f1b0a7e3392087cc550bfe149467340ed8bfe339c67a810f0ede1dec6778cd70b1a166c5c980bf01da242412e821318aa149606682d084bb33d408780ed1212019c2ff8ce70ede33bc2cd8b930ef6335c2938ced0402315423c8cdf106e1a2c67840ed80ce09742938ced0bfe339c67a810f0ede33bc2c68ce50c9a166c05f8b930ef6335c3338aff0a4a18941008c55031611cc67088ab121a2af452d8a590cfe03b42aa8e970456142c33981f081db05fc0aa815101d91896292825d0a4e33b42ff8ce719ea043c3b78cef0b1a3394326859b017e2e4c33386830426294462a8abb019a276455c81e10c4a2432292c0670bfe) (ReplayFast.packedGroup 6 0x41f41854ab9836e06ec0179084956f24644c04ab581c626c450f4aad917224ca54ac7db046a0c8c46282ad101e3e74185497d807225f2543c88f055a1caa542cefd1ece3b4a3c2c8c31ae91e0e3c186a50f09297e01c8f1e94a716fc26e4a39806630ba50dc535132127661c28370939301e414687b1853e1ec24dbc1d71e6d0ad61698f8485630ac415a827a933f06bc0e18fd10c8e1fcc2d9497da0660adc4c841c180d60702455cefd115525ee0ec8f3692eb124c79b49739e6631224b8c19b028d25b61928faf20f1243e3ed832510252436447822b121e21b20a9c1530a1a25b4095890d066925b60a984f509e61fa4436888b1f8e14740c14969856e1d82487c3591f5d243618f832506563ebc466cf33062d22de50e8a1a91570e541cb888185560a3a328c651153120862df80330da226dc26e48099546288a292c325066b16fc01986d102960be626e828189a2271a129c67701de064c0f74197838a197a0a9c15304a613d4279857f0aee16042b285630aba3be412c882105020be43f98335101212947f088e50c8e064c0cb8484866b3be43f485b70fa61adc3608851123221ec29287ab1ce10be627984f504a6054c77c825910420a0400c80250a360cd47ac886d1232220417c903302b920863f889231eb10a0627984f709ea094c0a985770b06159c2b18ef904b2157428d82811eb221b448c882111030d1c19f88a8904313cc27b84f504a6054c2bb85830ace158c12c855d05023d6448c886d066a208417c887fa06602da17ccef90aba158c28d85670b0615fc1d182f9036e128c20f8393115223ac7e8815c85f3042433e8bb105f22e9a410c4c509e613dc27a825302a615dc2c185670aca158c77c82590aba0a047ac891910da146c2c08335007220845588a1f1e4920de474882c904300e4035802d046a262c1c988a90746208418181c09043206c3d5853f1b890a0619a82350fd20a0436084c5005604a47e88045038a02dc0188f1700d6200600a87b59ade287a140c6d1046a00b401c8ec300d6287c558898b0262070212cc3590669054e27a84f709e613140a98faf1d6e40ec7b88f5910da0c643878339071a0964454896f12d215dc14081591e3d0a0614382811e1a1b7c3b0425982a613cc27a8faf04b1054e0a98ef88ef33d9c146472b846a21cc7e387db06462314368903d061d12a6407896115262acc560415384a60d6439584f509e6054c436886b0fe21fa449385770b0220041c784f309ea1cac129835902a621ac43687e90aee249c3f8858110021de40b841538e5613d427987b50952054c12983590e5619d449188510ef206e627984c50afe160c2ae822f02a206e40d487458b66191a254c70f10e6094c1ac872b09ea13dc27984c50a1a12341c88745115223ec493885108d2147440d82510f56231c4b08185158612a4551827b14461b7401e83491e12090a40dc6d91e09054e12983590e5613d4279815308d621ac1c8874482a715fc0a9480990d61ed61c9874482a7094c1ac872b0cee1de40f284f509e613143da817104261d14493892308ee15dc2c0855d10021fa44368153103620245ba87ab11ce191c7e885b2903725544a983dd1af52026404895d1afe0be46e9480996e6360a400c51b0fb6231443d88a910da1b0435b85250f5623c474647b584a60d6439586770ef213d427984c50aee16042b2851b0aba07940b882130e8a248c23b87b50fd221b40a9880905f220046de48099ac620063d5825a82a7054c41085b30cbe191a3dac87b115216dc700477989ea13cc33e84990afe019c0c2839310da383443d87e88e8b21ac7ac870f11521fa2395c25309e61cac1ac822a8e5713cc27a866704a61cac3a2887311220d6448c87788f630a9413d477b8f4e1e023bcc13106461f6c11a84f7098a019c0c284ab0ef20e5418789fd142e2a6c3bd477986461f6c2a784850906075410981e7057601143bc815302b200ac03480e3136a2a8c54a877b8da2204a3bccb051ac11d16279825310d60d6448c472f832a0f02395c4f309ea16dc333470185a61e7237ec6b71eb11a0e767802a8ccf1fa4442886c8cc727ec328c14b0c9f293c4e4464d9ece1d8a319ca7f008a188e4cb80148ab714342acc6d10b7e00cc83d906709b9134653f8a2487c306ec05d437d856e1d8a12ec025016d094e12984f509e613142bf85770b02159477c825d1df213441be85b70ab23ebc7ac886d112225a44b983e11b3636a4398860087c316dc1f0832b1ab236a41a888c904721d821f0d03b063236446d4815707c230322accef909a20df42db8da31df216dc28685f70a4e1564191855b1dde180615587608b5f224413d455b8b6e156c43689691b361cc46d4455b8b6e21446d345598fb61b4477c85b71eb21b0435b85250e2a15643b58ecb14ce297c5278ab1144e2a447638731101915662db8daa8a4f1f6c11a86d110262a4454b8ab114fe27cc512830d000a1372268cef90a361342292c6d11df216dc3ad875f117e203454b8a7f144a3c5c7b344d190f616dc8408da686fb16dc6d2425d8fd23d6412e886c85bb1b643ad425d910a21cc12d87ab208a36ca129c4f509e61314129857f0b02159428d8ef91b5a36bc4ab87ab12ba36c46c983911152096e77e87f884b31874436425389ea13cc12c886d0fd2094c77c4259910a)) (q (ReplayFast.packedGroup 6 0x105420b8345017614fc5e850f3869608e411f8afd0a7e0a6c67d4d6f8d9e012c2768a2b1562287c5358ee70e7601d401c8d6ea1e31c543f486e51e7a43b6359886711f643ae3be90e994f62a8c873ca2f0ff539b640e85810aee054c2a7850d0db21fa4372814f03ea22fc474838b21da429a4fec9fd1cda13b2853c31f1e6e012c24c84ed14562ac450090eb05260fd41f681a3055920760a986e50a9e3614309881c9b0b23fc38a86cf0f5631146c0d0a70ef9207647f856b0b0215dc2bf81530db243a436087eb05ba1d7c49688e9103a439c87883211b023612878c1771e6e174c24c906d1c1143a62b0856b0b0215dc87481529b03255c6c050ef9d123a3c4a78e90a1d31b640fa8f3d11aa23a4473838b21d243b61a5823921d73bf43af50e98fc205647e881570ba60d7c025904ea1cf174c73f50b9825a42e25e8cbd1071637ac1a5840ca1cb36cc53550cb8e121bac36350c9864206940178144944b23ec4c1452791b6225c4bf44f791b625fa279c2bb0f0106e615b8d6282a713cc27b81530aee159c2b281b90a4e2892733cfe71e660a3c3608c48944b3be4371851d098a14342db88770b9628947338a9d8726060a512c6d10faa40ec84e803109ba287c5128ab114fe2a7454b884b10260d4c1b0831f1e270ecc7a64ce790260c8c67349cd917e2032293c6d11df216dc43b87d50a1a0d7c870852715660c8c4c78a211526070476180791e2602f227ac3b3063906e677c85650ace054c27a84c50a1a01142e590e50fa2432c36781b9025616e401984dd143e28945588a7f139a271c0b4814b06a60d8418f83b3062d06e62b2854f098a13d40a985671df2439486587150fa21b8c770903b067a3adc6248395037224240ee82bf21921e1a0dccef90ac614741db845b08de2c140dc50e58dc608d43f0813106be4384559898f13ea298418881c1055a438e38a86cf1889070601881c0a1c30d7c09885cb008a408286fc1d5090943761d98288a1b73b3c77e82c305420a3286cc7190fee0edc46890d7922622f286ac5bb0c0d434e5588a9ca1a304ac0cf8edca19f3d9c1478f33219b0cac19a50cb8fa2206a864c459205f40bc53e47458fa241443a250c79fce02d2862c2ab0515430e76788aa8cc708d4331830ca1831f8411a8f3d105a21cc18f884b20520c3285fc8971e7935063d38d409da30b4477e8ed0a17b114c506cab1141942ee77e8f529763079c5d850b9846a0c840d0830d216f39ac0a250b591fe1df2859c17b04f52a5643a8a94a163128c24350af804a421a855c4ab130d42a618f81448a973bf42a550a794f6298e5518a62a14327dc508509f91b60b72846c7a71311420682f8a7aa0f31f84371890906b6211c814907aa0e30aac146506780d60272831c4ab1305269e55989a6a0b716ec43b890f15222ac44f9835f20f5413e098823520c60572824c89719d941161b08c2ea07b07e409c8195063940360ca81ee9f1301e40968235061a0c4419083951b553d8e0d082069e0b0d1c46f901f1d971adc4174ec78fa23ada757c72313913ab60da81af03e12676098823502ba0c7c4ce81629d533ccc1474ea7858a2722752c1d701b53a8647482dc8a973d9c2a5437b863e2a8c4e2814486eb0dd4132837a8a971b64473854b0ec53a7e474875c9d3b0c7c20d4e99872a0ad274bc1af0386191a6d1c1b702b935360c981f89a8f0b4c7c44d4189563ce44c44d19863e0cac1d08f4c99c30b4c1454ab58fde16ca53bc3b70fee0c722f9c2bb00f20a32212c1bb0849054e27a84f709e613142a7850d02a60d4c670857f0aee160c2c085670aca147428d8ef904b617cc1b5836d1c5a01140ee82bf14ee3b9c0358ab494ef07740228e7117f6066c0198a238b72425a2f9ca231b461fa4442886712220afc1c281dd06e209240c285f319da0e5c53b872f18d217dc6374ced91be12cc4c445f39a9a351c2f98d4094ef34642fb8d14831f063c1e04a2384b614343d58a2306de0d9c53b8c55806233b47734a7780f229dc160827b00760a9405c4a779ce201e479489c90e4a29dc33e8c549ce301e405b80bb00760a7c13d4a77918e060c743803911ea197405b4a238f561b3c15f8d910f0629ec53b8aa31562288c5358ee71e2201e405c8e6f8526357c7f34e019e660a226e9c31f105936463f488fb120a36426d9cab114ed36be03a8111035602da6d6cfe7051936ae7f3828e9b4f236c79e4da58a5e3e0a6d1c7e9110a24644334da18e461b1a6cdc7e9110a364e48a88669b2322144334d7f8e2e1fe26bdc6d90d8d35be14980b89ac723a43b04ce182a613dc262854f0a1a3be42bb85830ace159428e86d10b6e33841b5804503ba0afc6b1803100d62ad426e4d638bda2fee01c8bfa85670acc157836499eb0b8416d4ce18b6e1b4428e850d19c233d41a985591ac32c140da4d5993ea41242274ce18b6e1b442868ce119eb00c426e8ced943e2ac44c581c1846a04c40e04ce98fb608d41918f6299cf0aac3b088bf1dde339643d880c99c7076c08480de99c314341a9855919bf00e466ec079016d31562f681b4985f01148064c0d8656052a5fdd03b1f892ae60cd81b70b762ae25d8c2d1210d2e9e2f9880e97271c8c3ce4b7584c609c41b84b73a142270a582c38503092bfe0cd899095fb01d405c4abd8d9a1f6c11a83971192) (ReplayFast.packedGroup 6 0x1f4479e882912fe1acc35a833111f6218c3c382bb139201441284ef5917e25fa6b7c0fb007e2d9c87581530a9e14342bf85770b0616042b585610fa21b9487488dd119e35bc82890fb0c8e012c27690e702561f4418f8ef4a1d7225c73d4e8186d608aa5b3c5770c263a04290851f0ac215ac2c085830afe00fc07d81530a9e143438a87d121d222fc46e88cf144e414403a90fb2202191c5b390e7877a31225b3c715144e1f4437283310676439c5518a7b16ce1e1c15d817d1b5f01d46d781e3002e421a5b3c8fb12122d9a874c8970d9e1c543e886e51e7a20a44bf89890d6a0c7c19e88fb091a00cc8738aa3140a29ec3be87870576012c2768a2b1562287c26d8ee70e621cd41f683951f0536066c086b09d0300fc44b80fb1cf71f446d3c6d91b4d134e0cd80b6807f03ec3e881530dca153c286803f066e20dc38a87ab09a61df447f89050742209241bc6d9106d3986730801494db1bdc86d827a876b2acc536403f8aee160407d81530dca153c286910f117e00fc38a87ab0d9e289c03a83b51f8e39ec2e084e9145628bc5588aa314d629ec6af877d0f020a4c48282bb21b939ee3d587150dca134c3be892d91f624141b5886a89a71b9487443b58dca23fc875403fa21e235436c80fb0fa215ac28f8521007e3f1c0fa833106763dbc86d893304f60d9437b886884df0dac1da831c807f187488788d50ad624b447f856101f6239c82885210a3e1b6413787d103ea0cc419d84d30e261d7c7b78ecf21b63d9c24a827b097600fc0288b290055134e88788d50ad615fc0a9854f0c2624b447f86e509a6174c73d89571d012d9e03e81eb076a066418e81fb058e05f4111848689a73a3c5b38e4f1cea1df473f883309a629ec531ca630d61443e2c0910f118e1eac38a80fb02a61b942a7850d0afe15ac743911b1f8e3a344a190eaa237231c3d588ff1d2224b449a88b90321443e07d87d10db2187479e4e839cfe3a0c4a88e7a84df03ec3e8903b067a312479980fb0fa20cf481d8c490a1a09bc45f88b5221e1c5447a8a270386444e01c815ca21f1f4419e86d91ae718740fa426f8c3a20a207dc1530dca15fc2bb85830b0203ec137910f222a1c5488988bf11be054c2a7850d223622146b94d77831607426b9c32102a6153c28685b90066440c3678a27208608fc6b985f71aed446e3678fdca233271c0a55117938a2a8c50251158db2236c77e875a9e6b3cd44fa510f84de03ec2b0856b0b02160c2bb81530dca153c286910f0e2a1b3c7ee87e9222622fc46e88cf11be3f4488a8a278d9e3b9c29f829b115b289c4568740a22b08d403a803915fa02dc8808293033613242d985c109d204c40258a2b145a28c45588ab314fe280453089d30d6205a417e830507e5444e137850d0a9e054c37280fb0aee160488787150d9e3f7444287e9221b443479e4fdd8b8e31147ee84e8a21f236c36c875b0d82095479e4e4d83c608ba137c50d02a615fc2bb85830b0203ec137854f08161fa4722c7150f56443c7264cff99fe391404b8bdea107420c515510f8dca16e401986cf0b92410a726c1530a1a440c8878e4c90ff01d401c887ea21f22fc888807500722bf405b910f083144463678ee70a7e289c4568738a21f00e457e8fdf20da19f424c8e0a9c9b39344638347105a443638490f69c9b3934743853f0cfa442e01c8fdea2133d9c768510780961e8c087510584720d2a881c27704f2148a880c0391d2e02da87fc27304ea148a137c15301f6095413750f780ce148a137c6d90a1a153c0a980fb08161fa42c08577029e07d447490f700ce0e2c1a5826f0a4543f62dc80331ec943de2c085770db2053c47488bf0a1a153c0a980fb08161fa40fa858321ed43ee26485b2a1ef0c7c098804b021e28ac5168ab11566280450f898f13ea43c487a90f700ea3c4487cc157016d43de11a803109b6005477e8ecf011e02445e883f2a1eb08d4350830f21db3bf47678bd185a23d4a205c6e50fc221e447f85c7108a3d1427440fb81f6102c46f88cf11ba15fc2bb8581103a1b3c38a88970ac215ac2c181530dca153c2868bd11cda04b4019832121da17042748a2b145a2ac455989c113ea43ce8788919130e12ac0d08144a1e308d41cb8359061143b6190812d0fd21b942a78ef50ff508fe1a58239047e2bf277ac03314562ac44e08a1f028a3b9c0cd81a100ea02ec05b8017003600742d9864703c6421c13e81989cdb15842b585830aee054c2a7850d0c2635be02584ed14562ac450f8ee700ea00e405b8c3b9d2e13244cf4bff83423bd2205c57f0aee160407d858302a6143444b897f13122074372854f1ade1fa448c8f3d10521acc36e831f071239b41a58ced0816102405d853f033e2ffc61d8733186d39b63f48897046a407c1cb8e6d0b8213a40988359146a41a41844e6d90da3cdc5ba84b89adf1b3c38a86e517a331145308ab3145a174c604481d8db237f207dc61d0a42147c2c085830aee15fc11a81530dca153c286881d1cda1c5436787ab17a217042748131145628b45178a3115622acc5518a7f1382287c5358a6114f6274c77386b10efa1e0447d8905057635bc45f873b052602ec57e819b005a00e407d82fd028935be3f48f3d10521acc35a886907020dbc4e44bd18f561c543f486e521e222fc6b78bd121da07d25e8c38b21e6))) (q (q (ReplayFast.packedGroup 6 0x242e0258f60920f0d7c02585d31f9613b2426c9d302d1102e3f082350dce04c41af804b13fa0c4201fc40b0a1a054c01f8c35146229fc4e98a2f154629ec4da8a2d156629845158ab114d6287c2c085830aee15fc02486e50a9e213438a86cf1dce37dc0198eed09b616e42da85bd0a6e3c247e38da5057e1e1c483890b1eb607740714f5b802201bc3588a8f8c4e1f9c5238aaf151d369603c87150fa20bdc1b583b3062e0c7419b801b027202dc87181cd1abe3692784c7150dca153c6fe8897009204ac2e98e311b4a3bd60ee8f5a9b4b1b942a783b30956261c47d86750f0e15d415d8da49bfb1c543d590b49bef14340a9803f186a213438a840b0fa228c453f89d3145e2a8c53d89b500921b942a7833d1d6e37f41b58df7057e17042e487871ae61acc6c84dfd809235ec2e38df78fa237dc80a902a9bef1f4475b83531e0207748154d7b8fa23adc1a98f370ba628e60eb8166909b14340a9803f186a28b4559898f14562ac450f85810aee012436c884d006621f40358a390b7237dc26e4a3982a600fc2bb85810db2153c2868c3508161f44426887d1dfa0b7447481a514562ac450f875f1e120a8414988db117e280428f852114723f1c1b281f51cda3cbc01486f71af528e647f8c3514562ac44d281a500d600cc04d8a3114fe274c5178aa314f628b4559898f00921b942e98a3902561ab43c380cb02c9213620587d10a1a054c01f8c35146229fc5528a2f154626d42c085770092153c75b8ef500d621343e88eb706a60cf436c8dfd03ea21cc7e388ff0ba6212277ac40b0fa23adc19e86d90a1a054c01f8c35146229fc5528a2f154626d42c085830aee01242a780391b5e35cc426c84d202a0daa426c7d11d6e0d4c37285c7222a207643c88ff1099102e0a9803f00921b942a7850d103a3f7c367840b0b7200cc776440b807e054c2bb85830a1a30d47ef8a2b1562287c773881d0d9e3c4466e840b0b0215fc81985c9186a28b45598a610e2a1b9411a86b1146229fc4e98a2b156229ac500804921c6357c44280791de9438e14990a780f202e27efc50d02a600fc61a8a2d1566263c2c0857703823cb636c887c9b5f01a47b480b8903b102c11a850d02a600fc61a8a3114fe274c5178aa314f628b45598a6113ea263c5158ab114d6287c50085810b0615dc2bf80490dca153c2908fc7103a1c543678ee70d6236bc2e0866f0aea04c429785311dea38c451c8f2d19da0c84878891921553cb638a87ab0efa1e0447d8905057603440628ba11f062ef422f8b8c9deb04c401c80b9016e0a4c0cd81b52066075c6af816d06b20bf418289191dea0fca6d7cc3514562ac47e38235146229fc4e98a2f154629ec5168ab313ea263c4e080490dca36bc0968033002a3cb47ef4bff825a2ffa7efc7e91fbe237c6768829068205f27efc12d064243ca796c7150f561df43c088fb120a0344062886b17422ef42328b8c9b5f1c547e38f370262406c1a9835910d608ac47d8b618f561df240ecfc70fd230d45168ab3131e1b942a786d9103a13a611a804909d121f677e8f670ebd207640e86d920963cf40fa88bf214d1d9e0358f2c881714340a9803f186a28b45598a610b0215dc372854f21c61d9c20591148ecf054c372850d007e30d45168ab314c2438c5188a7f154a16042bb86e5103a23fc07d44e9825a00cc00a8efd1ed21d7a07dc7e10ba60d7c427403f8aee21f43b3803f01f6054c3728b611b5e153c28681530b8213a45158ab1143e43fc88186cf1dce15fc2c185811e223f7c2dc803320853f7e44287d11d6e21fc7ef886306d612e44c34e6d86320c7418f839507e539a63e88f3c96c321f438a8767007e03ec3e881530a9e14342c1856b0ac239a445f88dd119e237c513905116c22ad62648ab496c301d482891010b7200cc5b04e69807e1d9c6d780fb110a054c3e8910c9b5f21f401f80fb02a61b942a7850d0b8e13a45158ab1143e1f4428686cf1dce06247888eb71b5e3f7a722c8cf0c8d36be0338b049adf221479e4b67822202da43ec76711b615dc2c0887c96c32d840874767807e03ec3e881530a9e14342bf85770b0616047228766925b28c453f89d314562ac44e0804b02563d84555814490fb3bf416e47678a9e14340a986e50ece17042748a2b156228f407d87d1007e15842b585810aee21f42dc8033125a2354473905116c12d8e1de864696c328c453f89d314562ac44e0804b02563d840a58aab86a60c7c18c492d8b721b642e0850d029e21cc303476781f61f4401f85810b0615dc2bf81530a9e14347228153007e03ec3b385610ad616042bb887d0b72095436c87d1029e24b446a88e720a243ec323826f0b9224cc734487d8db21f4419e825503e91d9e01f80fb0fa2054c372854f0a1a21e447f85c709d228c453f8aa5109221141a986a11d6e06262dc80330ecd00fe07d87d1007e225c0c487a9866e19fe46f8828831300fc44b80fb0fa2054c372854f0a1a2d9c87587151ade1704337860b0bae13a40258a2b145a28bc5188ab115662a8c53f8a1f14c229ec4e985770b0616042b0851f0a421b3c77390e711ba233c82886471cda062401984dd09b616d42de853704de36bc483890b0c4e29145238abb155e29445558a8f0cfe1f9c3588b6116c61ea443e4daf8f0e0aec1de8daf063a43a61a9908ea1cf) (ReplayFast.packedGroup 6 0x280450f89d31af615fc2bb85830b0215a42af851f0a421b3c01984db0282225c3d488971af61e5c35986b50dba351c03c909f226e0c7c198882316c643e44c4873713923e142468251072a005c26983eaa26f1f44414831911ba233c828509f80920d4c2e981dd025605b25b1c0790dba1ad418f8331104643e44c4828d1f0a1234517c293072a0fb23cbc8970fa23f7479e81f511ba233c19d87971b4243e42648b631f0905062bb857f0b06054c87981c10a1a153c02486e709da28c453f89d31af600cc2c08d3b0d9e1464290851f007e15a45178aa3142228ac5588a01213e1acc35a8141225f3ccc6d5c0791b5505063e888c71a8e01e44808495225e0aec16782c50282006c797904598920c641ca835308a1050687180b703360fd40a09044a25f1e747c288bb126143e616782c504f5427e2bb857f0b06054c87981c10a1a153c02486e709da28c453f89d31af600cc2c08d3b0d9e1464290851f007e157c2b487d11fba427c19b81f5105a184446b88eb20a2312487d83ab0c8d427e2a780490dce13b45188a7f13a628ac5588a010fa2231c6a38079092a1c8c3cb905d0052007487180b7033639b41fa83530282263a7eec7d10662226644c81f48f2f1aec3798797139134ee36c85770b0221f2622c499042129863d3897e93eb04c41af898f8ba605a23b3c35f185d0df63dd898e84ab23a41be41c182a643cc024803f0a9e14340e082550dde24544428d9b0b8213ac5158ab11402287c2bf85b30d9e3b9c3098f110aee160c2c0897f130e22fc46f848d21c601e474c80b703360fc22d9c7bb09ed09560e0815321e6012401f854f0a1a1b9c2768a2b145a2ac45598a01143e27d42d985770b0616042b4855f131e1b3c7738fdd1e2201e405c80b705263c3c0cd89f3038606bc3d98767063e095462a47679dce3a64367876707e6001439684da931f1c5c84f45b38a1a054c2a790f300921b9c2768a2d156629844fa898f14562ac450f81c1007e225c2d988df1a761b3c7738c450afe1604389897f1fce01e43cc828c9a771c5c36c9139068e20ba2d9c50d02a6153c87980490dce13b45168ab313ea28ac5588a1f038200fc8978ee700f215dc2c185690abe27cc01c85b3016e1fac3f68e9693e704b419087668b6701e401c80b7038606bc4f9889703ea20a435c88cf0c8e3f4430985b293e701e43dac03921f11d9e3f08235226e0c32205c1d702d9070601f87b52296054c3da840b03822c84367803f0dde1fa411a90f30092153c2868d3b025a00cc2dc87671dda137483986a7143e1704558886d10ce27cc1a987931f1134ee3da840b03821fa41a38c55807e07d43848d3a8f6b102c0e08b21007e1bbc3f4823502a643cc024850d1f8e45042bb85830abe1c8c62a812d22a21d9e77387b50ecd45467f38079051e02ec20383ff105131567e387e9068e20a446b88eb1fa23154889d03322252c8601f85770b023a820e0c1c1164200fc8a54b2182a607042c0910321fe00fc2058723133e125425d8b20a29f385470789571c312c862bf914f16422c742fe8b16a29f00fc39187e9219634ea8a6c49508a1452e3878d3b80ce34ea4cbc7170dde1fa440d899f092a12ec58f8b2112ae2c72274c64700ee44020e0c03f08161fa411a815321e601242868fc709d2231c2bb85830b0207040968321228e1c8c4cf8397092a0c244fc89f314fe2ac44cb8a010ece0fb41f79149852644ae0cd80ba83833f1c3f480490a9e04c48a38723133e45248a5831f225607028a5c8c7046a0e5c24a83110d561a9c51384ed007201e451590e3016e2ac40cd8a0107e1267e377914a8383157c377914113ea27e45598a7f145a265c60481c10b8200e403c8867016e24844cf514982621bbc8a490f12297249c380514993f227cc53f8ab1132e28040e080792269451e377835306b24516493886889d3102c7e3803f0dde1fa411a815321e601242a7850d0e2e1b642bb858105ba23548a1802709924514096832109d2263c4cb8ab314fe28b44fc8c0909da1704353886d06a60c328a2c03f0abe160c2bb87e90dde3f1c8a090f302a614346b99101063e04c40e0898f132e2acc53f8a2d13f2302487885c1124e219a8a1c7170db21bbc3f486c6a28319bc33a8866a27f0b4c7944ea18e2e3a8289ec70f114d44ee47d89491741102e205912ea2731f8411a8049025a00cc3b38015056e01a47c4828f06b60e8a205c50d02a6153c87980490dce13b45168ab314c227d45158ab1143e00fc3678ee7188a1c4c03c91391fce0a3c1ca840aa273143450f8ee700f2280446385770b0644e4190803921c602dc0cd81b509320fc474cc3971d3144e603c87e1046a44d40968f89226f0c3c1ad8e98a26b231c01c90e3016e066c0da913389320fd2898c109013544be28681530a9e43cc02486e709da28b4559898f03820ab4205512d80f20a3a895c6b903e944a67e391278fd207d2892cfb1118e1d0a891c8b511e944863f48f3ca23f1fa488ecfc71e79446e32c88f49aff1bbc0148d7ea22b24044234837866e20da887c8d511ce191a886c04b02561e8c27650f3807e301a875c873112e439e4808848a02b04ac7d94f098e463c227efc2ab0ec53d867678fd320e13d6e155875c935729fc4d549078dce04c44834f099fa60a426fbc7231fa636b26d2c7230519)) (q (ReplayFast.packedGroup 6 0x2c5e462880e89d3157c27444d389a640cc0a0cfe70281134e58b8a590072153c2868153007e1b4411a87db009241d474c88c9064604c412385830aee275c7dc8a0107e601e426950758dca1c547504ef5941628a2750cfbf09d92c5e58b8c069ae71bbc3f8892110cd2c5e01f87db046a1b440a9850d0a9e1b9458b87151efe35ca58bc07500722c5c81982b7016a03ac3bc4d73945a1fea58bc1530dca00fc3ed850d0a9e0ab4191843893fb1ac44fc44398262012c4fe8246801b00fc36881530a1a153c37387d5106e10e401985bf09ba3bb449c800b001a01244f780750e262c5c8668d3b9fa631567998290962f00fc36887d502a61b9c28680330b7e137449c854f1dda00344f78713009201d40058715219d10e641b803f02a614342a780391542296446485830aee3ee458b8c551a8e01e405b819b0dce01242768f43154a28d47d189bb145a280c3ea86d10ba62abc0ee8361000a003c427884b1dda038c21c880707e931562a7850d02a61b9c01f86d1106e2c5c02484ed146a3e8c51680390aee29642c187d50e2a3dfc03c80b7036a004c02485d31c5d2c5e28f85210aee160c01c903b007e1f540a9854f180e2c5c57e4b21877e0c7258bc6e70ba642947a18aa5053e0a945598abb92122a22559c191076607ec360831c9563076c06d4aaf8092174c77a4aa3946629ca550d03b15273ef48894a8d85761de2544c361109d296601c85830aee28ae03c8f670171285e7bf89ef145a24e427689078002137241bc1530a1a153c483437d8ebe1d6c14988bf07e507067bb835b19d105062c18577017500fe50b8141038243cc01f81530a1a153c01885770b0220dc51585b906fa3a843678a4e86fb28ac879814100d614340d2837d05363bc21bec54f02a6070401f90f30282285c2bb8581106e28ac2dc910321fe450c1be899f0976125458b4a2b82a6153c0e0803f21e6050450b85770b0220dc88190ff0afe1bbc3e8850d1d8e0cf481d8c49021e28b450e8ee70db21c5c590837d0ebe265c13e88570f3920de018806b00921f442868fc70f5229645158a7f1402287c77386d9106e1c5c3af8d7f034a12543ad8293117e29f253fcfdb09da1aa4095898a94b301243e8833d207631240fa88290db222fc29f8ee7143e20247ed8a6f09da3ccc14d8ee4942f16042bb803f0abe15a40a98a590b8e153c28690f300921b9c2768f43154a28b450e8a03028207043e88ee70db21c5c1be8ea10ebe1d6c43c8293117e239c46a905114ca285c0d2870514f929963e88ec720560d4c8734a4b8136292c04e4a598a9e14340a990f300921b9c2768f43154a28b450e8a03028201ac0e087d1007e15a42af85770b0215fc773803106fa3a8436c87170eb61d7c45f88e711aa0a4c8288a59034a39b41a98a7d14ca21cc2e9910d0d5e212a53ec3f107ea0e54533c31f189129961a986e72276174c8868a5b8d5e213a52cc7d1067a35ca525c2930a6a1d7a0a0c1411a76054c28686cf149600cc2dc8a4f8b9241ca526c1dd061d292e0e0833d02821f4401f914b18a9285e01985b92131285650b8a149417285c50549e5942e279200aca4f0029278e52789e29467293c51946b194fe1ac2311ca7f0c4508ce53f8232949329fc53e49939546264a4cdcaa31335271655189c4948f2a8c5504a3b956641d2510cab3152528765598a2094072acc50149c39566270a4c5cab1131516b655885ac934728744d14073943a01ca4f6ca5b13d928de52d8a5884bf2a2412f49bf951226fa4f3caaf13cd27c65578a368fcf2aec54687e68d63299435849ef94ce1ac2313ca4d0c4d27b6525862693d7292431349e9948e189a2d6ca3b0b59097e4f7825e93cf27b412f49a393e2097a119c9eb0465266e4f482328463279c1184073934601ca00ac99b0029264e4c980149317262c00a477980f23bf43bc50ad8dea142628481530a15291655d8a450c4d3e2e7c58f6a99cf1f6c6734eb9857e3ae21e1c7ab0785198e09686628e571cac4475035806640d284fd14f131141ae8758fc6903b1b8c40e5017805e4342486c35312193b5614d8ed4818319e4060417382e60cf20a7c6d9029d35c611a8d709f2323247c849f5809627d212ac6d904a920de3e888369bfb1b8c6fe4fb98536438a6d7c06b1b5d03ee37380fa9f5b04c48784d19864a34623c2c6cd0f0936464848d909ef706dc7bd4ec18e2e3b0205ec03101793bee33c90ac9db3174c77d40f3870203ca61cc8fb1871304e2628c12861f012c76c4237857e3eb2118c231046d091e11a830e846708cc1234309846a0c22186c23506190c2e11a830a862308d418847a99f5e1ea24cfc723133d09be09c826e9b371bbc6cd413382663ee2804c039202d3d7e1ac8f5e8a131314284450b898a142a282c4c50a0937363918dcc9d6f01148354533898e14ca283c4c50a0d140e262850296c71bc48044a2b8dde012448a8d9b1c3e17041a984eb03ba04ac51a8fa302d91e5e19b87d103e90506290851f0f2e00fc0e087d102823f1c3d4815321e601242a7850d1456170427581dd025628c65188a7f13a60592515c7230dde219c436879906da38b44e447a98dde0dac8a24797828207043e8815321e60cf475b8d7306da1ae4033805717f5050669d81c10fa2054c8798049007e153c28686e709da28ac5188ab114fe) (ReplayFast.packedGroup 6 0x23243ea86cf0dce1f0c6f4917922fa167c090815d0a8e0c7c8c08873101e2a4480590d302ca45b40098556a303187c8bf88f712fe262425c891ca2ff18dc31e85eaa19b4334736517d8f8637a48bc80ad0b3d433637385d309de28d48668fa31e6e351c0eb836102cd39b68bb917d0a1e39b28beceb1154205dc79b917911f21c8c8be48f991f218bc478517d90ea3ec44648d0911421c0c3e0917b9fa61e7a684c4991a1241b470c51798f8637a42d34e6d8ba63ac403a91770dce00e42778a2d219a39b479b85351a8e3f4c05b85a1020206bc34481f2a2ef15243de85a3023645d62a487bd0e2e21f435986b70daa1b6c3cf916921f145ce7b485f2a2e3247479f4e6d943a2a847d880750d9e232473690030e463f4c35f86e90de605dc52f804d139139b63918e6ca2df0b9416d516d8d4a212c1b08d46a2d723dc4c15169a0760cbc1c28318a2cf24543cd51658c6e18f42f15161a1f21e7a8a9c2c505192aae3ea884b1556203a866cf43154a351c1b08f569e9f0d9418c4e6d876a1d0c7e98d938f4e1e7a21ccfd30f4903de3ed83231d32091a006c03f02a614342a7800d01ee10e402584ea9a773b3c53fcf3305561fee77e828e89d71b4401885bf09ba287c7ed84ed09d61b8435386e50dce17047d78d9314fe1c8c03587fa94ff1b442df84dd14fe287a3fdc0691a7510e6286803f0da200340188f4f01ef00340189153087240ec006803f02a614342a780f70a7e3b9c50f88091fb629bc3fd90cd009213b473686e705363ebc8aecfbd12e543362a7850d02a600fc006843901ee1fec773880914de287c7ed853f00fe012c736c4ed09d61b843738ee50b823ebc46191448ff73b9c50f8fdb0dca1fea07bc54f0a1a054c006843901ee45848ae90cd007e1b44024851f0a4216042bb85830dde3ebc38b903b03ba459460484ed0b821a9c8a29167136a26cc82f8a031cda1d7c3b086db117e45a4436886702ee3cdc1b2879905ea0a2c25e83fca2d31bbc7d78873112a203c87c831f0f3a215c18c4e6da0760a4c1558f211cd9459e5588f36a2cb1bbc7d7871700d600c43688a2d146a280c50e89bb09b6038c06d80950576025c3ce89151cda1d8414588bf1e66458e24a8a7c9cdb3ebc15582a1054e23141b28e6ca2c3003407b8153009214342a786e709da28d44dd9160956301ac0848ab0a2c301248afcf371d4b01ac0848ea4a2bb003407b8153087214342a78c35146a15dc2c085210a3e26ec87382bf19c63cda873cefd0766456c145875f05821b6c873515b9dfa0a8415390e7a0760ecc0fd8f4d063a0cbc35e827b05960a447cfc01f04a103de07b8c069e43068c79b40f788723e7c7d785770b02148428f8efd21b63b3c873875f051a1ae436d80f7059a0d9479050e7a1b63ebc81d82a706ca3dc418c827d065e09ec02886f704a13e7e0a98439007e14342a787d50dca012c2e984ed1ede3d0c1b089091f3d2e1e08481ef03b62e1a21cc235001a00c40a9850d21ce012403584391dce287c098898aa2af232451350eb80d6037441bc1091e6d10e621c8717001a439c0358153009220dc11a8031007e14340988e61002a15dc2c085690abe28d44fd8c090b8243ac15587611d921d7c46c88ed0d6e3f448aad0fb0c8d43ae1918fad133d439e21c8c069f8724543ce4439846a003401881530a1a10e40248c3500d628b40988a3a96d71f6c1918b16887314340a9803f0da200343ed854f0b0615dc2c08439046a1b945278031009604c42768a2d1dfa3b3c1558a1d14761d8414784db01160244047840716d510e62868153007e1b4400682350fb61b94527854f06461b9421c8395072e296677e8ecf142d293e7738715127227ba50bc2d10521134e098835f0619003601f86d102a6143400685b709a600cc52744d382a600342bb8583007e14342a7803909a6296450b8c0700923f0c8ab8a2d1406456c84cc03911923ee48734a1794b2134c01c8153001a15dc2c1803f0a1a153c3728a1722aa00042768a2d14064264875915ba066337284cc03900ea2bf443f80b7052623248684a17807e16dc0a986d10a1a153c3ea9099000e285a8acc0490b9238ba8abc1530a1a153c0875153a2a6054a7e1c5b70dce171c43b8fc309d945560a9800d22a700fc2db86d10a1a293a253ce99229e3e74253514f8fb60c8c8a5c8c91029285e3728715142d3df67b38afc98770ab4253452590e6205a0a0c7150f0d0036286803f0da230ec01985bf09ba28a44d08a1f1fb600340a9854f00963bb42758f7d0d4e1b942e085251f5e364c8718140a28b24544478866a27304b419282471cc20e540348f69051d3d3e2df84dd145226840968f4ea26f1b9460350e3825625c26c9c6d1006616fc26e84d1152e0cac410881510e623146c945258256149261dc4d31542003401c803f02a614342a7804b21c6296446490eb0b0615dc290851f0ad2157c7dc8c3b016e007c0138bfa987700e48688a011fb613ac03c85c101720a9414f8c3b06ca43ce1df8f70a1d700fc464803902a6143461a85830aee28b47dc8a0321cf3374868d03b1f5e066c86881b4a1c7054c02584d3154240ec0068faf007200fc286854f00ea160c2bb8c07016e02e488586e503360a4c2768a2d14063d9c46490d19cda29f4249836aa19f06540f950cd8dde249c3d486110fe9))))) (q (q (q (ReplayFast.packedGroup 6 0x7dc80c4ae5893246046f140ad815e1bbc7d79169122a223c434836d22ce1f0c6f491790d6a167c08d871101591406550903b007202bc7d791691e6e2b0c46480751f622b9424c88f9165a2d443e287c1098633cc5928e0314be132c02680511bda09ec059850096a33ac479b8b2d0932169c5a884bd124e2d5616c87a096a337e4271860f1c0d2cb624c8cf920da378a572ceb122f12b0e1588499118a1c5c377859d03ae1ef42a490530b3e168c4928921124e1a3c74d81f712f323cc64f459d9d621ef42a485a285631c5c37787bb122a414a057c03920762cb405782b11d8e0cf41c2815d036a13140c2804f1f890ac605785cb15ca1b8c55086d10faa16dc43b82b10e2a23244068a9121a6155c8008b4116ae2d5447f876f12f22d42158c0af165a172c5729009098a2a8481d82b110ee16dc3ea86d10dc600e40da815d063e204c5488a9921a6290c800860511fe19ec08f8f18856321dc2db8549056216842d1867b0f4e3c6c30288ff118a12644b08a43158d0ac681d81210ef23d9c84e824b05b63b7a057cb2d154200e481d80af067a1f440ae8c4903860ac42ce9123105220b430a86b30a05167644b8de903ea20a430f86b30d6a22d42ea85d90a0e3a5c00f85430a65116e53583b7a016059a158d03b015e1f4419e8c491d8e2cb479b817715ca2a8454686d903ea185444b850311fe126437c8379026a116c2368d2a815f2cb479b8ae50dc62a843ea82b1119245b428185c115862cb48b68503154213141588bfb00aa013c81d803902ee37a405787cd0f9e167413d86b70672057418c8c490c2a070c1bc845b076e11c48b540af965a402479b8aa11bd245b428185d9098a2fec02a804f003e05dc2d3859f020e02b40578eab11361c4435a917587660a3a8b6cb2d1542131457282b117f6013c79b88c902ee1acc37c86ed0b3a21d43d5849911f2228470c8e8d1ac30bc4261459d807205dc2ce903b1bd216842d387cf04f60ce40ae80b30485167601c903b024209ec19c815d0156090a056c03920760484056827b0a030ce40ae42b195ca2cb48048a8d0faa40ec79b803902ee1b8c55081d70a92461443a88ff09320ac428185070b82007c4228aa9142a3d9c77e828f1dbe0e5422a42b18a92461435986bb0df21bb445085010a0a187c00f804f056202e42ce875e8a0313142808fc495cb2cb401c903b0de2141c0278ae522da3b1c19e8d6102b945b65728b2d0de2141c020801f0a0617048048aa100721b443ea85b710ee45d4464880d15222a5c54c900b21a613445388a4322da45f40da811f016a02dc8c1c2930a6a1d028bec1d70c0a059433d867d000a1f0c26f85350b3d45d659686f10a0e013c8ba4ae5965a1bc428380550a0640ec0bb917d1d8e0cf43e8837915ca312430a846d03ea1ad43d2517da3262cb437885031e6e05dc55088c922fa21d447c8615230545f659686f10a06176481d8f37007205dc2838055009e402455087c322f245f4083812102ba3aac30a8339123a09ec3428710a3272cb43788507008213148c987170db24172596c04b1659464e59686f10a0e0154281871720122a840bb8f370bb2075c3de854920a61e7c8c285a30b3e21d424c81071d361834755847f1939464638b87bb123a414a755c1d709260d840fb837918ee2e0417784b89687291c5084b2d807240ec3738b2d1d8e0cf40ae81b51686143c2e384ef146a3e8c736c353160a059c08d805b03aa075c6bdc07501f92d0e5a18b2d1cda1b9c2e98eab1af615544e98f4309e13aae38a86cf20761f4419e8c49072a00e40ae81b503363b1c1a98aa11d623aac3d588ff0932463453c89cf0efe059c8c7c2bb03aa04028c6c8c714060ed41f8918b9aea45fe29a8fb89d573ac403a81751d8e0e143e8833d112e37a40fa85a70d721b7436b87cf14be014413d4b43965a0cf476383530fa239b437386d903ea20b446d88ff1686143c2e3881d1a133d142774b4390e63b1c1a9861b0ba621242a48aa70b423dd46bd8eb0965b39b437386d10faa342438a8b430b6e143c2e38b2d1f7e13ba5a1caa11cda342438a86d11e6e462c2aa88c90faa1b9c2e981d709e228b47bf8b4916862bd48bf86731d5617aa8c5cf3715421b4403a8eb1231323243ea86e70ba64624561c8750f5623fc24c884512c2291c56151898e2a40ec6f485a10b4e14d43d387cd0f9e1ce453590d3157606441d982d10d82312418e80ff067201340fd51859e3645de6f4859e9a131f5473686e7154200e42e9917709de13c4287855502ee342479b51779e862a9403c8f671dfa0a3c55d83b29a1315247588afd0b42168c1498de90e9e1f1c43a88c511423422736caa1007240ec8bb8e6d067a05740da903b0fa20cf46248ec7070a0d4c37385d3230a143c58284ef04ce046c51a83791f4611b4237816703ae04028c2c5d320761f4419e8c49072a06d40cd8ec706a61b9c8be88c709324614278918903ae35ec8058fa713b6284410380cf089e351a8c4c499118e3ec47588a7d1402402c0b381d503b2461e16c8100a30b40ec3e8833d18920e545168a3514063e8c1f88d7b1f614336391912c9cdb43342878f3702ee2a848bb88c90ba639b443a849911f2460c4508275098618547035183893238648c0c4bd1a8d39b681d90cd0a1e3cdc73681d70ba600e40bb8aa122ee) (q (ReplayFast.packedGroup 6 0x3dd41318261154e12e415c906b19e202fc67551d59702174c19e87d10db207d443988971e6e40ec19e87d118920e547638353093240ac53281d912022aa450a845297032e048d280a6a3a73d5c8e2880ca3a313bc7a28f5697032e0479b51cf91f621128e6c2bf0f050f9e368803109be28a426889af152e204c40683e507ce028a79fc87511f63cfa8e5c3b3238d47262aa871509e22a8c3a051c78e460b4c14851c594422a7a8e1c6d109be40fc40a51c191fe21128d2c5cb234946fe5058a9aa37b0a4c04d51bb87e226b450451b987660a428dbcde923673c6c2d351af9da60a3c1ca8450a35b24c43e14b81814e174c5c091a590ee3fba8c4c36103b246b47ab4fff8202041c04d4fef80621b442db850f1f0f40e426e4b818ba6012c37380a7234a3e1c035810903ae3edc2aa8fef06c2124c0fb8c7717020bbc0bb84b89fdf029c084806b0faa40ec01886d105a6469c43a88c509323fbc14d853f013e0ecc4d48f4d20be0c7c4074fefa0761c5c3de91b30f3e09c413b8ffe9f0f46942e987d50dce40ec7f78361092607648c48abb12122aa450a845708a63b3c15d83951f0e0c728c4cfef06c246942e986e7235e1f0c8bc811502323ffc391917a9fff40ec35e86e90de641bc18c4fef9ede1b4405391b51fde14fc7ff8ecf020e46228dac723032146ce8d388750e2e1ef43cf87a10d7a1ba418e88a108c211dc64e51a5814e0d4c8d291b30dce012c2e9806b0212075c7db855503461f5401891af0f8637a42cf8535013a269486989b1109e036447d82bb0f413ede2788fb701b546ce37380a70346174c1a991a500d604240eb804b02ce274c8058f431332276c27880d9040e155415d8499234d46c647d8452a35f07643ea8875109646b65538f7502cd46a63688ee709b614d48c251a586a6174c05381a30faa1b9c8d2849303b2059c8058f7513b62a9c103884f1576041c4809178a34b0d4c05381a3234a1b448d48ecf1ede46247f7853f2357041c7ff51a985b2174c02587d50dce00c436891a710ea23144258aa5154e2a7c4d58f751442059c40684cb02d207540078101020e02728d3c91d0f861e828d2c5d300961b9c05384ef145a28747738f6e849f093c02a8506a3470e14133805b06f21bd428351a18e4636843d2919f8dba1b5c87c519d8fa20afc815519b85c612e28ccc93914e5465e29a85a0a32b047c05d5193919220328c0c3531ead241e5488a971fb6134448384eea2fb047c8b6c6950b4107de0fb8639039545ae03d8532a2d314d426f4e6780f2399a837c32f067209ea755c89b0e2139f63918daa8f731b543dc87109c6f19144994e2b9abe0fb4712ca0b14e9379e17484ba9a8729bc39e4d2f89a22a5c4048a6f11923b8c40a4bc39f5e40ec1978b2f9c5a0c62572c4d70a033a1427740af918a2032056c36103b205b2053c03920762a840578faf22d202b4763833d06a60dac1b6815d1892066c0da839509260764280818500c6016c608816720163e9c4ed8a110416113c33d867d057616842d380a70f860afc07f45019f8e05d40fa86b30d6a1ae436e86d704f642744e482c300ae1402056c039015e3ebc8b48aa1015a16dc57290090dea140c28385e10bbe007c0278055030a06d4597811f016e02d42a485430a8e232480c81dd057e33d46a18c6711ee19140fc4b2f807202bc7d79169015a16dc57290090dea140c2f08507009e06140da801f0bbe2a8408f80b70a92150c2a388c92032077459188f9092a331c10d8e0296471a648374ae5815a16dc0578faf22d2143c7128b2f15ca1b942aa807514be012c2e4804d09de0614516910b143a14d48014ae5815a16dc2878b2f1c4a02bc01c903b0dde2b9459181b5023e05745e18339019a033c6538d2f043a169c3de87c10f161b7c7864b23815a16dc2878b2315c9358645a865511e52c8e2e481d71c56329c33985e30c7e07c2572c0ad0b6e143c59780af1f5e45a403a8a5f0b9201340c28111221614d48018a1d147e181c301887b0cf641ba056c0af015a1ffe37a8500815b02b479b80af1f5e45a45508ae511921ffc0eb855516461eac24c88f91bf235847314b238aaa1b94025888f1bd2187c2e084f1146a26ec7d1816702ca0d4c0078f7101c60afc1d947ff954202b457288c90e2a3cdc36880af1f5e45a47588de70f5623e471b8e7d1ac22a8447c8f3709321eac46487150dca1b446fc8e031646138c2658e071aea37b42eb85db14d60ed42a185472032155c56089050ffe258273ecaa1015e3ebc8b48f371c6e12642d185a71cc638542a185470d12138c25e8e7d0bae406271bc4991bc6358471b4de79d6201d479b80af154200e44478de90b42169c30f85350a86151c3d385c10bae176c39c901914d629d424981d92016282c0b38353183a3dc418f8157072a02d414983ec95cb02bc0568f371f5e45a45508ae503ae15545468549230a2fee24c8bfb194a130c74d82f10b4532966f884cb1bcd2fee24c8ca51a5a376425e846696a33edc61a4ae59e6e00e40578faf22d22a847588549230a2bf42d188c5093241b43a78ac39c06378c2658dec815b02bc37780ad0a03177428140ad815e3cdc7d7916915422b0c4648501015a126447c8ae516a212f4261892705c60bc43d04b519e6e075c6fc8e03193e138c2658e071bda175c2ed85430a8e) (ReplayFast.packedGroup 6 0x1d743af83bf05ca196447991b6a3eb40ec8fa8318a3ef029c057811300d6194c3dc86e30faa1b448f485030a0e170402791f307663b7c8ad87c723ee1b54388831f10e6226c8fcc8c511fe203c8e28844a3ef40ec62486b70c2a1c428f9c0450dc60d840ee82bf15762a945548999142a03647858107236d1ee632980af0de2141c00f91cb00aa013c28185d90baa3bf481d87bd20a61e7c16291f323ee0cbc83783790f720c7444d87f7126147de05786f10a0e015481d8f4d23eb05dc1bc51f3992e0ef41df8647126215148c251f18fde1b1a329c0af098a2f0c37a85030a0e17842ef801f009e015477e8f0d0daa1b6c13d82a1051e3cec1de83bf05ca0b9c64b85a70b46194c32351e9a07602bc7de8f3305563bf4624828f0d7a397600f8506966b05740cd81b7013a075c72e8166960f075c08480d8815f40ec0578fbd160e1f444b94b07815e3ef4053903b166a2c1c8f48a1f23d533ae81d8fbd1e663d341a98f57154e3dd462486c119d606447c88a39036d33ae81d8fbd1e663d341a98f57154e3dd48c48ceaa3df0d4c7a651ed8d9a230c3d5873aa3d7143c77351e9a1a63ccc7a68c4906a63ebc37391df8b963d5a8e8d037108d2c1e81d80af1f7a029c59a91d10dce1f547998c490d823d341a9853f00621b342e991df032247a438a8555214a28b47a18a1d1efe2a9426f8b07100e212a8f4d03b1f7a3ccc62487f70fde1b0435e82d323961e9400c8083010a24ac32381c502b9477e8e885d3009640ec0578fbd014e1b9c3ea8f3318921b0435e8f4d06a647948f391df1575479e3cd91790f8623ec083879f109e0aec7e98aa500d607744cc80d8a3cb1f5443a884b23bf2a9c7ba91a4a3b30aec14851d1815e46a67de903b23512cd60578fbd20762cd48d4cfaf12e5469679b916383b2059a713c17506c9379e829879f11f60aec22c4ddd8dce228c02591d0966b029c8d287d5015e3ef481d8f3318921adc5998875166933e64dd8aa8966b02bc81d8fbd1e66312435b86e71dfa0aac1478ecf16660a2c15d8f4d06a6174c4258aa515523d0c50a90a50aaa0b4c79b89010a012cce78d81028a03076424b845684c3076424b8452815f029c13080af00962ccc14d853f0a0217242878ee7143e20247ed8a6f09de1b843728ee50e46231c8b34501814e14fc367903b1f5e0cf4763836b1f8e20a445f8500966709840578ec706d60cf45e18faf0db233c42e4850f19f2125477e8b331c4e2cc46ee91430976155486d4b33892a218c432885b0ff22cd45888b37128212ec1788b3299f31b6444288db167933c67e381f4970321ec40b421f8d9a0a6c01885b70a1e14fc69784dc81cf1bbc8ec40bf897a087c07340af84c2029c02580bf0b9202ba596c723122a10e2057c0310da216dc28784dd143e13447ed8a9709de1a9435386e522ae0ac443d80ae8a03140479b4a7d8d2a169a280c1a314f902fe0538f210a0209848ed8bc3014e40ec05f84e31e6e1b440ec8b81165a232429f8a7c9703124c46284bd1bf2306c8ef8c92965b46148db85350a8a2cb205fc6d104c2476c053903b017e232429f8f3714fb0a6c7d7849314fa281c4d58a7101421d043a181090e261c543d386ef22f502fe13091db00962f0c0538b81017e3cda64bcefd010a300e2a0853281cf12ec17882ef0b4d02fe8ed8495118a3bf45e180a703b212f460185db01ce19ec347860d017e0a4c8d48c1f83b212544628bf1184e07cc60bc64511e502fe2ed8bc323b612f40ec84951f5e40ec8b18a01141228344f1820d020e042476780bf182e3dc4148835305763c2c7e94c17877a09f40f98100817f02fc67840e7814e23148ed849503b22f0c25e8c030062305c14980e69807325c60f91df1c0d039e8ed81d91dfa029c2ed8cf90a6a167c2d087bd1da6039c0e981cf03e6197464f40e783b22fc460181f701cd33e62ed91db1786029c0ec8efd19f2306464881d303e533e677e8545165a169c3a691a9184d305e8ed81d9092a3ebc053903b22c628045038a09201626ac4f1820702ca041c00785a10a6a028a5c0c04b056246148db86e50a6a15140838b2d022e01ac0ee85551f6d2cb60838efd0062124c0ec8b2d01420274149806900d60a3414790db01ce0ef425c81cf17e12cb64d389dd040d140613091db17863ebc05385010b822cb4464829b22ae1c54377914511f2125467c8de71bc52cb60538f210a021704053826123b62f0c79b8efd0926076459682931702124c46284bd1bc6305c32e91a983a6073a5c0c031235246dc514810713ca081a596cb81165a478e44791e19bd2187a596c493118a12f45968c8f23bf19740c581ce8a03012c05391df22ae3b9c3528500a3bf029c13091db17863c840258efd23c23f6c4d884ef0dc21b9415887bd23be1e7c34a82bb1fa6169c03581dd020e03628f0c031143e46a479b91df892a076425e8c8f1bba305c0c5867303e547760ee80d8a2c723148b151db86d60ecc7b851d98e2e3c328ebc9270e2e47563de905297fb1bbc493871705b21e925c0c49317fa305c17484b884c32e0405386e70096174c130850f09de28b47a18a1d154a3b9c36c87d1067a07d4416887314ca236a675c35302e2059c1bc81d503ba09240288ecf020909865c080a723aa3cdc2e987d11d8e40ac0ec849305360d4c0bb816706f2))) (q (q (ReplayFast.packedGroup 6 0x2604910524f895a492a4c0c3230b6e0e5436887db0262011412389fb13ae3dd45488815102622fc462887310ee1bd428185c1130249360ee835902d9260622e84751e362602910c0a700a6141c37092210de9492e03c92498a9225f291fc359062148de07191e1a0621152256d23f006248dc05382350262012c256806b0aaa28ec4d9915e895b029c3ed84ad064648dc3689241009604c491f86e51dfa08d49228359072e3eb439589f913ae3ddc7a186b11402283c9238ed30eee0a4c2788f2b0b824782923d14d236e045c0ec8493089d4536482914ca48b3b3c1918efd0fb63b44168829305220e54123872b13ae280479083f307d622fc462848d1bd224644c152438bae176c32352418dca08d42e984d313f23ddc7a186b1153e42943ba80faa47f00c491b923d8dca143c41b923b943e3f6c91cc04b0b9213ba91bc0a7095a0c8c3ed8235022601ac01892310ffe04c4022923589a648ce00a89faa46316dc01886d100d60c8c3ed82350262011490486231cc226a44fc8a971452091c409881509be21ec1eb83d50a6a3c6c04d81070b4548b647d88ff11a222f2910c7db0b9621dc269835f1eee2a7c42544ad9dfa029c1559221095a488c916522f8da2143c2db8eeca45b1554024806b046a04c40189209131626d450f883721d512b691682ab1dfa3b3c14682cd1da23b4c05388ab21b648843ed813106b20c444fc8f7709a2283c0188837245e3c6c5998eef236e223c6f486d50db604544c484ad04f548be48285011e6d20de3688836a45b0aac7678ed1014e22ac91087db244b0d6c37281310ba62aec8148310a4430aac77e80a70fb6488491286f50a06141c2e0801f008204c41478395074648ae0ee8359245305b4913cf790621489691082ab1dfa029c3ed80310dc6488c0358235026201141af92090c4626d44fc8aa5160e0c440db83951d3a0a3c251801f1db22aea911c2bb057e0e8c14552218556029c3ed80531d9e3b44283850511561b8437a85c106b62424427921f953e3ddc0988310874f234c1d34e9d86220c341ca8e9ca43b0e547c8521b90f62daa7c5cf8b07e548660f28198a42f047c66e5215823e48040eb89b524273e9c0b252118fb6170401c835f209d483e149920d823e02d286bc8ff0efd0e9e1d390d6a417398451484dea41300c44c952079f4e05b2902c7a70b4d47fe25291fea4071e9c39d4ce58d9a339282cceb120b14806083811f03ae03628ffc88f130533964618ce4a3fb3ac443f51fb918620528fcc107020147de37386d10b9621dc2db850f120e204a8f4ca7d23d147d643a8b6aa3d3027c04d853503461a542cf4c3b8da20c8c3ed881515222a5c4eb84d1187613728f3c1db01b147967ab8aa71486181a8ebc9f9233b3d0c277515d8c8e44562eb90fa838b1e9c53e41b1836207143234a7d820e042453e4ceb90ea445241bc5b70a1e1372127c6ef23ad02be0428646814f20dc3e8902b014e02bc763824f22b90cbe34c85a6814f40ec41b87d1067a312419780a71d8e0d4c05784c517861bd41b585030a0e1704431885b009e014c0ee8f3323421c5422d8b35917e20a222dc29b0a7e1b3c22d8740906f0cbc0538b350e2a20dc8ad8837233a21dc2e58b350dc61f5419786cd20763ef47998f4d06a63d5c54f8ceb144216dc406519d906e0cbc59a8715014e3ebc532915b8536232436680310a7e16dc3a090d9a332137a41bc0a7065e20dc14d88c9166a02bc3ff86e30faa1c5436680310a7e1d045358a730aae26b40088f21014520de05787ff065e029c53286bd0a06141c00b883700a52cd619780af014e1bc43918eeb0a0e01ac00f80552396077486c915b166a40ec7de8f331e9a45761c28378a2b7029c19780af1dd61bc42818507002e007c86c8837053623248e583610b8214fc8ad8ee514d6402c8d2515b814e1c8c05786f10a06141c00f90d923960d843ea80410b8247948f3483780d614fc41b50d9815e3bac3788507003e472c0ee80a700d61c8c1978faf0ffe299459ac29b11921b34018853f0b6e137c50f8a29101234bc50689af14de0c7c05187431ebe0f3c3d38de694cb40ec8ae48378062170481d8fbd1146194e41b8b34865f0cbc32980af21b2172c763824f0eca1f44815890920760cf462483951d8e0d4c36c837902260e1c8ce81dd167a116446d8a1110f2291c53250d9865e1f448158653015e3b1c12786d91fba0de23b2c6d9098a1bc438b905c8cd3131437a881a865f194c1978877015e172c2db87d50da2029c01891e920761d9437190d907663dbc03583e70a6a462435e87ef0a06141c0278edf0bca456c33487c70b3d462643b87d518920c7418f8353102647147ab50d98dc621dc2e585b70faa1b444849001154a2a7c2688a2109be203429a88c51e36167c8c486988ecb21dc2db8efd0faa1bc477587bd0a06141c03590530f3e013c1f38765058a0b4c29a85e50b46167c31e812712621a623dcc9b113490cbe05791f70dda0cbc3dc804f22b63b7a3dcd03b23ee1af419783b318920c7c05786ed192e1ee477e86530da247a426285051db217542ec91f321b246142a28647010600ac147803722b547ce37187d510ea47e2197c0af23ee1bb437c86bd0d66029c089806b0f723bf432987d523d240ec8f98ed9009e47d4197906f06f20a843e5831d1e76) (ReplayFast.packedGroup 6 0x17240228131046a00c431189d30ed6093a931c0450262274c4fc925d1c5e0c440db8395083d498648c8e1ea4bf1bd4281525d808a04c43b58e2f094547d63f4882c895b1bd419f4471872a108a19fc0530a0d087e05384ad067e11c410f86cd24be47d4377925ca3eb012c19187db0ba6134c92089d724962a448fa525f82620c8c39187db1d9e3f4c1488395048e27ec7ba925d13ea1bba3bac80909bd087e10f80a7095a0cfc23887230fb604c432986ef1ed60d643ba81dd24be00e403c8fe720660a3c05a8991072a0c447bb8a0f0b2a379a92fc359009604c411a806b0062491e311902d93a630ba6eec359026208d4926876b00d201e46d489d28eeb1bbc39186cd0fb63b3c7e9828d05221e943cf82931fce0e5448a87a70a7e0c44461902d13f1194e02585d306be49649268069004a006403c853f006248d418f8652894f0c440ea8774843f11c419f84ad0d9a029c2db8ddd0646087c8a784a7152e134441b4ddd88e20cfc25680a70a1e1c8c3ed8131009617246ee86ef1ed60d649238ecf1fa60a341488f0f072a287c4eb8310a4bb232419186cd026249747b5839706b23eb44fd89d71eea28046178f6b0e463f4c7d887a51e56245292ec7230fb6134c4eb8f7715222a7c40780fb10ea23ec3cd51e780d604248f351538e460a748a9525b93ce27a292cc1310e463b3c7e9922105220d641ca8f8b9f2e0c42238c33f0e4612b405387db0de23bac28185070b82007c02084710ffe0d7c92683231192490426982d3238e275c7bb828d072a28045488abf153e0a4c7c5524d82621c8c11a92210ed6274c4e78f7706220e541478fe700d636a6018862288e31bc42838041003e140c2e08eeb0e4616dc92382d3238e3dac91087a507760d7c464891d08e223c46d452478b6e1f6c1ac876b139e3dd45108aa719ca459c3cd88fb1db549067d68f790ed548861d191c69ed71c8c1698f6a8ed704c4926433f895a029c19f876b235548462e084f0a3571c543ed82350d9a1b947bf8a2d0d6227e45318a7b136a155c5488a6b0262012c72c832311923eb4269830d048e203c1a9839510e646ac15d82d10aaa13c43c385c111f621aa8d5c0791f060a2435d86c1052621a46af89189cb301e401c8fe7206602d40839059023e15540eb80e101be1dc615d8f288ed70cfc25686cd0e2a029c3ed82350dca1ac44e9855714d6287c534853f006247ac3c28de90ee2223c79b861f0262012c2e08e6102ca01ac0ea81d90ed60b448d581008ee312b429f80a70ee20cfa402c5c10c3d1dc638a87db046a1b343728f7f145a1ac4552855714d649042e9835f01f64294425876f100a1ce23b5c1310ed60e8c1688919094a1db6241848706a607540b6476b82623d5219fc4ad0e2a1b3405387db046a1dc403c813124221ffc37a85b70a0617842ef833f064623248a78a91152e2a6c51089d70aae29c45058ac1048e3eb43b68e59123244d4149876b0e7544d603c80390e3a264439387251d2d396646487150f5621ec8f69135078e047c33e89668edb16dc38a86cd0a6a2a5439c89190ed71db43b58e58867f484437a8507009e00843ff877100f200e47f39033016a444c08f833f030948460538771026201e425687150d9a1f6c11a86e306be1ac44fc8aa509a60c4419183951fce40cc144828f24421aec02285030a0e00849084771895a1c5436680a70fb608d429f8031248e287c53584df0b6e1ffc1af86e314c61ac44da89f9154a134c403880b1096211c39c8ed90ede1dc4089804121d5491e11a85570dc2141c0208053026201ac4c5522b952247de80581649e7f1ad41474a958f0a418467244ad814e3bf4256922b248e3cfc01c87791ece01e4169828f23ee2a5437785490f7a26443b09053115e063a92bc38909752a56368835b152a493e2a49184a46304c455751f786461f6c2db850f23ee30ec46282b09e7f12b479f9231049d3cfe05387db095a48ac923832300623cfc03580492469492e16991a6a46b08d40989234a48f3bf425682ab19c2492c918c0a7095a48ac79f81dd0262012411a806b246200c49048a3b136a1ef44e78a7d155e0364377823699c30e8c6705231814e12b49158f3f00d604c402482350062398451488369e7f3bf47678fd3051a0a4414982ab072a0c8c3ed8131048e275c7bb8a01153e48c437385d306be03ec79f884aa4630ac47958f6aa45712b405387db0de23bac28185070b8248ac7b380a70fb612b477586f10a0e140c2e0922b05560c8c0988041046a01ac91887ff09a600c49195231814e1f6c2568eeb0de2141c28185c1245648c4155522b8262010400f8efd1e760a3c1698395245548a60ee92288eeb3de40b644ad9dfa029c3ed84ad00721de47b3807905760a3c1ca8775249e0c8c92385550262091c4fc8549133202e4929c107023e075c06f5247814e493c1918efd095a3d9c03c828f072a1de415d82d124a6491a92aceb115f9491e1ac8fad1eee283c9235253895a1de416880a7249e0c8c3ba86e50a1e260691c8f351f591dd677e84ad1ece01e414783950da21de415d80a70fb608d4098924f0646091c4fc8f77153e283c4c087ff0dc60d7c35892210eea2424928c1dd08b11dd6239846d08ea3cdc0eb8c850eea31f2910c6e300a60b4428285c11575260605383231dfa3d9c03c828f0ef2)) (q (ReplayFast.packedGroup 6 0x29c767874f1dd64a1c3918fd31dd20a441ca893b015b0d6c3f08eeb0262012c2e9831113f63ddc7ba8a9f015a03ec08b89011645475e3f081310096174c8eb831092773b3c3918fd3051a0a4c14883950fc204c41af85d30622275c7bb8a01153e03ec425924b1e42251449d83f08e9f087c17d800b014e39643ff8fc70262012c3a792650d9e14fc9448f371bd2068c0ec861f188a17048fb528985360e5c4638d5f092a29d45058f2107e149961ac83971f8e1fa476786d91dfa33c479e831f11b63eb4482849513ae3ddc5008a0f1ab60a4c8d7474f85f639643ff821f1f8e012c05381310fd23b3c00582d124ca0e54790874f0d9e14fc622900b24d637a448c861f02ee05d42e0816502d207541a981050202387c02881190d661bac678834904f549ae14d88c71abe29cc53a89ad141602841f881070932079c0804c458e2a0a6c4d28a6b0142357c39e81071bd248123a7c21f1f8e1fa400586d91da233c479e8293063e22fc46d874f0eb20fcc2d1859f1412041c08b867b13c63112932c2fb043e1fa4767800b05220a2435a8efd0e4e33c41a482b905d60bb42d385a30d1e153272cc00b014e1f840898e591dfa49941cb9224a4cb1f8476782d102620d7c14883951eab0c444fd8f7513e9356e7e387e90db233c479e831f117e3c841f94bd18926115217dc031014e0bec2878f5500d6356c0538bd124d63d54035926505f549ae17d850f1eaa49ac61a4f5597a2087c00580a71eaa4a1e37787e91d9e3dac3918fd305220a343cf87a505da248439781050046206c6d086dd05714a0e335869a9eab0bec372850f014e04c42e4804b247228b451a8a1d1f4627948f58f5525054a163a785a2a507436c10f86d905f6012c2e480a702623b3c5e887e900160b4476882a71f6604140808023009a014440d86eb250609ec44288db0686209a941c107022e068c33e8c44a39f0b4c8b887a110f2473a5e8c2fb0b961b9c2878bd1009213bc935c0a7006201ac3198a3497a30bec053850f0062002c5e886e70fc208d4098835f009648e45168f7714760c440348395072e471a5e8c2fb0b96029c37387e10a1e04c41af9239145a3d0c767926b1eee2a9477e831115762f4217dc21f0062002c0538235098a0bec3f486f5095a04c4022850300d6188c00a85c113a629cc3b58e2f2506206c783853f05361c546af873d0e82221425587a70d3222fc4c45283814e12b402286f50a0617040358131006208d431189d30ed63daa924c06b226147060839204a33b151416e51318fc2011491a482f80d6068c898465390f24702005c21f014e0d1c005882f007240cc8898177004200940ba92490d9e49cc32987e91f8e33c4414901f0d6a1b7436b919d1fce43e4146519d9fce26441478535233a0e8a93ec9b901c5194e36782350fc227d437389d30d621c5432952738a0e141435986bd0c2a07d2924c21f068e20bc8898025249120be10f800b014e00c441792730ffe1fa47e38049209614fc93e8f6b228e4a0603582350262491a93fc9cf185d49f61a387e919e21b247e38829209601ac93a863314e949ce41780310016029c035823502620d7c0228a3b139e368e80d8f36905f087c0058347105e1b3c29f8ecf1b461ffc3f48fc719e220a480f86b5142e46747e9829124b31014146519d8e2a1b9493a87ab14d636cc482877f05763b4c2028290942f3b3c1d18a169b4720bc29f800b014e1f846d186531cb33ba40538ddd8fc21b3c11a87151efe273c4fa4da39dd2029c3f0821f0d9e0d1c11a8eeb067e1c5435986bd0aae20b45359274905f087c0058347014e1b64474882f105a21cc7e388970d7a1f4c774833f1b46003c03482ab1da222ac1ad8901062240a44234da3843e002c1a386d911d220b43e9882f1f8e21cc01880a7046a04c4025835f0ba63984554884a8017029c6d1927300164964024850f0b9239647b58ddd0ed61a9c8ce89d29cb3143c61a8a351376396292cd1f50017368c00580a7006247ac514925924f701ac319527980d6066c0db8109013949666d1800b23d6287c7ed850f24b2029a93bc7ab0efd49d645f8d7511bd496691c804b0b921a9c3729258a4e7368c287800b0d9e029c11a87e10b961b9c935807924e601242778a2d1efe1c546ee9220a4e7002c6d1926b23eb40cc7f391f4a4d71b9c91dc50f247647aa6d1c21f068e029c11a926b0dea12b409885070a06005c01085c122260114018806b1476273c7178da2a4d7002c36780a7046a1f842e582fb00f23f9c819813106be47d4022924d0e2a1b8c35889d313f2497474e51f5807241626adcee7109b28a4319c23502620c0e0228e6085f7044c03580310b96029c11a813106be0114426400b843e3bf436c88e905561d8c2a4821f0db223a41a391f5043e18cc28780310db223a41558347014e08d43f085cb0dce002c024806b09de28b47a18a3b154a20bc439884b06b60bec18183a31ab5002e37387e11dfa3b3c768828d11560d6c7e98909109e2a9454f8f431eee002a319cefd043e131431992638dea1fe2319c21f006223a41a380a70b9649ac03587e1046a04c41af863324c549c626884d924df14d47ef400b8622002c277526d848609ea304c879103a19f4304526b843e23a436c8347067e1af441652698cfa083a933c13102d12136311884ca4cb) (ReplayFast.packedGroup 6 0x12f61e684ad0266087c3f4800b0db20ac45fe849907c607b42878fc715fd0f8e25e8271097d07b65889142826704cc79b83cd02661ffc0f68555014e087c7e381310dca075c1f18cf7809637a430f85c117f728c427843e387c61c5410f86cf02660f347e381ed0ffe155402586e50fd20bec01c800b0f562fec6528a6b1fb636cc278877d0f02170447d82bb10ce21bc0bb81750dee1bac4e44ca5918e462c6af4c2d8dca3f6c6d984f10efa1e042e088fb057621bc7c14bfb801612641f187ab079a04cc3ff81ed0aaa30b40bb8bfa985b12642ca8df502ee3a6a5fdce9b194a37621f1c133043e0f340f681d70ffe15543f482fb00161b64546854919e246141a18bfa83db04cc79b80a702660f340f68359185a1c5436787ff009604c417d80390016076475883e31bd2169c2d081630f4e14d44e989cf14e23ddc39e873907ca3eb21f1c49306b20e5c48282611422284c50789f714e246347d683e31abd07b60998f37185a1c5410f86cf05f601d41e681330ffe3f1c02580a7026200e40058eb103da33dc6f4861f0b4e16842e085db0bae1e9c29a85431b460a4c82c82d11d2e1c941464da38e7a29ac8058d2d82ca07542534cf79d6201d4463849919ee0084696819b1b460a4c6af8e2507e1368e46380750fd200e405c85351aea29d450583ef063e0b4467886b5051934b6463803920b20574149831f1c5533de16880fe83db0bec7588075079a087c7e387e900160e547c582d10d761ad439387250512040407f8cf11e7a0a7c15281ed009a01441a1827b0e221f3447a862b0a8e4402616c3cd043e04cc7e387e90db22bfe79e82fb00723ac42a4928515f90f7e35d86eb13920b0413d41e58caa448a099c0a702660d640f2850f0dca17240259239146a3e8c93341e5814e04cc1ac800b072e087c1e687e905f600e426284ad0dea011415f81dd0a0e140c00f85c124821dac8eb89d31f4e1a843558a711422113c40d83dd09260f640da8741023e14d405b4133814e04c41e682fb0072002c10f8da3008a04cc28785550dca172461a8a2d146a0ed47d19159036a30b40f286cf00f2047c05b80b50a6a0a4c8e48d5f117e221448c869920c5079617d800b055a2a346e18d2d1ece117467b83df1bb104ce6d180a70262087c1e687e905f600e400584c50dea141c281801f009e01542e085e10bbe07941a9926104b61b3c57f81b5023e02dc05a85470a860a7c1528e59068609ec36b8b090d8e04cc39286469cb31fa40b8827b0dae221c36388270e4a23d257fc7ab118e1c5402281d70cfa126471789d3201629c44ed8d5f0e72082c149853515fd079672c83cd0dea140c2ef85e10b82141c027801f098a368c053821f0fd20bec01c800b04b61b3c779888512323f940da86990956047c4c180b7045e2374467854303ca191a779c045026200e44638ef3036a047c05b853520ca35d2779c1311472075c33e849913a6273c8058a711eee276c6af830907c6082a72cc3cd0dea140c2ef85e10b82141c00f84c51b4601140538131043e1fa417d803900160e5415686cf1de60d4c9308e5914d6402c71781b5023e02dc2a385430266191c39289230d8e22f440f8868826707940994ef38016029c17d83cd0dea140c2ef85e10b82141c027801f1b460114098821f20420ab438a86cf00720ed472c8885123244d40da811f0d3212ac66e80b5130614d41498ef2a26b24643f48fe49cb30ab44638d5f1aea0a4c29a91349b47029c17d83cd095a172402586e50a1e48e451a8fa302623ecc75884a785a20402205c30502d10f361e6800b014e0bec74c87e102620d7c18889fb1eea27d400580a705f63a643f0813106be0c444fd8f75094e011449d86f10a0617042058f36879b129c49d80a70fc204c41af83cd062227ec7ba8da287a323fc42343cd814e0d7c09886e312761f8417d800b046a0ab436787150d62155c4fc8a6b061a0f441e687410e76357c29a87a722ed129e72c800b014e129c1cb80aca1830e5c7aac90906b63ba43f08131244a0c440298f770a0a2a7c2e0884e894f029c3f082fb00163d5474c8eeb05b23ac4080813106be174c02584a69eab3ba410f82fb014e3d5419f8053218217042824f5586be04c43f08ddd055a3d52860c35f02621f8411a86b30d761af48608f8b062227e47bb8a9f109e23fc46d921f8d9e1c543584f8b872a0b447c1493b814e1f8400585cb12760e5c1ad8f8b23af04c402292289f17029c49d835b00160e5c2e587e11dd23e2c42789091dd6143c3a744398e4610e27cbc7170f76414a7c5d21f014d24ee49d800b014e0bec7cb8f8a92773e5c775850f12753e5e2e580a705f6475c022835f02621b8c3f082351f2e0c4415686cf0e2a3e567ca89eea3af1b8c05387e105f608d48eb850f0e9e48e41568a2d0d9e1c547bf51d785f63ac403a8039098a014c07e8505005607b409b85e49f173a642e587e102620d7c0228f8a9277002c05382fb1d323ba4775874f86be475a17dc21f014e08d401882fb0e9e01ac49d87ff0fd23f1c02481310c4628ec4e989b3233a451c6178f6aa33b01242aa915ea2db443c8ce86469e8f13c47a288449e433d1c278493b814e1f843a7806b05f600c4005823502620d7c02292350c46262c4fc89a51e420c441e6882f0146026c29a810722d91d3e10f82fb0016)))) (q (q (q (ReplayFast.packedGroup 6 0x1fa40cf83cc9b4b3f4c6d2472d8e5a04543f08ee9046a3d5490f92c90159487e36787150d622a942e98aba9eab04547678efd055622ac1468f551fa547ee019850f0b7249c2396c11506b61f84774800b025a08d477580530a0a24242e0884f154a2a7c7bb92cf1d9e487c455408f801600cc08a86d10b7e1f6c192808f0e5a12b496e92e302220d6483d89f913ae134454891fb0e914b8e00581150e5a4b2c25652e18cf224ca96ec075025a0adc96e88ab048d4b7601989f913f6134432784df029a14d40cd8eb10175421628783348e5b002c19287db0b7e1b4411a8033022a3ba41ad907b13f2275c7bb84d10d622a4454f84df102a477c67585350e5a4612047c00b022a4214256808f25b94b7e4eb8246811f16fc368823500660d6483d89f909a20bec04784dea5bb0c942df86d1025a00cc0a689c709a2137c29f8ecf257542163ed800b0b7e1b4401981151dd20d6c842907b033e27e47bb84d1153e137c675853f23654b6e774836124723f2448552d9920221e442452d793a6242a5c0c6cd11862e0296acfa314d14b4e7998f08a5a30e3c26052cf8fc20d6c18852cd8b76052a965c04b25894b261ca8f099d9e3c22963d0a106214b161ac908f1ef241ea961c20b040e19ec08385a0a58308d409692bf8fb60c9453489a102894aee09687db064a22ac95d814ca57b0844105810703aa3fca95dce6b048d4ae63d387ab065d4ade35889f920f542161ad908492e71f444b952b5912e187a959c2ab1dfa1d8a958c7f321f54abe447861e958f067c3d5871511864ac43c291ed012e081c4ef89e3138a2b1c95752b194de0ed44e28ac1255f405c4b043ab87560c72956ce6115054a96952877e9adf1fa46b752ab85260a3a219c90b061e21ec2198960a55300bc0cf929f1c7e3fda79cc8fb2552223c79c89829fef04ac7fb52a99216112c18752a786c203f407f81d5057605b47108a4913a54a9639e92a385263b4a94cc361154a2a9c5248f751c42059c15d81d5020925ce19b8972a52b012c095830f02ca058c2e085d306a608aa830c9d720f54046210841b117e237c18f86cd0faa20548308738822b04548e441e58a923c6c3b04115a526002c0178115094a067c71586cf0a7e07947678a1705a20e8c14486b50d821c4c0958293254640440ea9295206a4a62808c04b02021204243810706a6246405085d320222692951c6cf117e237c3a085bf21b14a863f08556a53f04ac0a3529d8526028a94dc6bd0d6616e494cc5bf217d46ce34c8117236544d6017913501394a5e35a8a16a52b0754025812b028e425c4e083532016405418785c10ba608aa08ac1152527079c1688312a5233b3c9104115822a47228aec1c722b940d62dc90349f430dac1d08fa0a51f0e8418e528da4ea20a2945c2af15f94a260198825063e0cdc2df814aa50b1b3c37280b7016a14d4149873d14d629bc6d988090f02138c26d526791f61dfa930c0330b7e4212914c14523f30c7c0fa51c985a23ca28c6c3a1066e462e3e88c48822b0454005819f005e38ac0f2812b00960b448c581d51d9e285c7b583a305121aec36087130f560a4c367853f0e7a29ac537900b138a40541878163028e17041a985bf1f8e21b28c5c2d123f238ac7678a1705a23dac1d182890e261eac8c3c2931ffb1b3c29f8ffd0e7944d60a39065938a26a208ac2d10016067c01781e50256012c2e98115020240544e789c31d9e285c1d18145244203fc360831f11fe00846e18c48822b07942e9800b0096067c71581071d9e0b441d182890526045480a89d3156726ac29f80a0822b3b3c91088ff1b860b441d182890546045408c810500422acc13c817ca0c70c7c0cd81449fe7005c00c80fc9f433ebc18e4ef38b8217244358895112609ea72cc3a11f5e0c5a715c2ab1da1376643a87d51089374e29a809c9b8703ec7f189f49b471b6479e43cd9ba6051217dc12b0096188a0f2c33f0d76285a099c075022203f2053c31f0295002e17d81e51e6e002c099811f1645002e17d80790016370c6d188c7079a079410f81b5014e04cc74c8039023e02dc05a8535052601242e4835923ae1dac7f98ee28e5f1a9c18843cd879a079400580a705f604cc0888c770dde3f4c21c8f85020224843974c7783ce461a10fc2fb03ca06d400580a702663a641e686ef043e1fa401c84c51dd6141c2818045003e013c02a85c10e463dac6d0835903ba1dac36e86d71f4e28446f381711f4209ea25ec50f1e6d07961e681330dde0794391916683cb087c6d186cf097a002c05382fb02663a641e686ef0fd2126446381e50ffe3f1c8a380490262075c0b189d3139e3e9c5388f7714220c443918f6b0d56379c1f181f70f4e323c64a84cb0e7107960058da3118e126405382fb02663a6433e8dc307c631dc28781e498ef12f40ed83cd02661bbc053850706b207dc0278b0518ed370e09983cd1ed536ee02292009b470bec099821f0db21ef42a4887c897b04cc1e686ef097a2cb25fec6b51e7912f60058133097a3ec410f86cf079a12b405382fb1d321fa44638bfd1f8e451c098804b1ed60764758816313a6273c6d18a711eee1e9c18885a30a6a3b8a6d1c9d3139e29c47bb873b0d560c425fec00b097a231c24c83cd095a029c17d81331d3219f42878f6b07c607966f18dbb03ca377a57fc65511e9) (ReplayFast.packedGroup 6 0x329424c867b25793d4e7818f6e9e73271c4e18a7113ba082c103867b020e2b1a781c8e3001604ac04781a106561f6c9658f031ed61b9401986d1028a4b044e0871313ae3b3c1688f53048d3c0e2e9811491c7002c095808f03420cac77584ad067e014c2828ee90faa1aec2e08115006605144e090d31576064208ac12b09a60d7c4fd90b91eea238a047c08f022a4b4a6b3c0a1206a300e7af8d66966b00cc2878f0289cf002c563861f14d61704219d00b1fed0456396808f08660cdc6018faf02260454372871509ce045c9528b351c02237c44284b30d3233b44c187a724cd380638a890524ed2cd63678a7b14f23ed41da867f1f8e1a5459a8ac68cff143c91c44e782261cb40478433066e300c3678faf022a002c0ec90351f8e19fc601871502261b94396808f0866012c19b8faf022a002c48287ab092e139c03a8eb125320764201877f072a29ec18b8fa721d1139e36781d9206a3f1c372833709ce37dc35a8b3c8867023c21992d2958f169c2d087a71f1910ce60186cf0e5a044c047811500161b9438a8ac7022e4a9c50f8a1d101236cc8058ac114de10cc25986990b4e16843d385350e7a1ce414988bf1e721dfc15d8ecf1c0110ce00589050f56230c219928d0f094a9e00585bf006620dc26f928d8d2a465a563c1130016300c367872d022a076481a928d0b82478c946811503b2300c38a81130dca002c2df808f120a1eac4618497158e01d475892a7143e20246d98a6f0efe47b415d92a985263802953cc030f560454482871502261b94367800b0066137426f8f230a6a1df42d08db30cf62afc4b2528d98061c54089804b001616fc3678033022a3fdc95489d3139e3ac42688a711386137c3a491ed21c614d414980baa3f704ac025898aa05f012c7fb456d80661b442df856c8e5b023c96981130ba60454601902f12121c54774808f23f61a6408b85a70f4e1cb43e8833711be4a9c1b08a7b148e212443988288e5b0454774800b0b7e1f54396928ca3f747ec08a808f0fa20d8481788df066e300c36781130016028444b8828a3f704540898ee900161f548fd528da05e300c3678113001600cc3a484df0a7e3ac28fdce231fc62aea817c08f205e4b4a826cfe302d940be08985d30226300c3d58715022a002c0478ee9120240bc3e88361209a0cdc36791fb022e1a5495385a114f629e429a8a47076a41ac94652a78efe4a96767929992e60aec01080fea3f71eac38a83370fa21b3c4b98021025200940258e2306c24a9c94c89d31d6241ac53888290a7e49d2826c00b022a044c28792daa05f1b3c01985bf0faa230c43a880d15222a5c6d990d309a2376496984dd1e4637f2726d0d31091300e0478d3a81031c6c0408c02926b24d431b892e9bef1b3c29f8ecf1e660a3c148829305764b8a396ca1f21a62aea050c0330a1e16e41d4890a811f0284047840580ea37da047c0a123f61b3c39684ad011e002c20288df110a3ac48178699037612cc2d0822f1c9a260c2a1854703aa244481a9152a05f028408a808f0e5a12b48fd84051d622214367800b205e37a42d085430a8e41341d783b122a7490c30f504d880a023c39680a100ea237c7f388850fd22ff4147502f83b240d27e6c04b06b2423c295cfcd089d10168fd87150e5a12b437280a100ea1b3c047800b025a04543d589051d6210140dd804b06b23f9c82c80171fe603fc0ea82bb206a1dfc7e38695209a29ea202c9050dca01d424b81d91fce10141ca8403057603fc020835904c23f34847440585120aec1ac877f205e115a201d2e508a902868fd872d095a023c005812d022a028420186ef0d9e045c7678fd322a61c8c3cf828d01fe04043e082a3009a01440ea827b206a05ea201c6ef0a7e067c8e08fc71d9e3f4c784872308721e7c14683f9080624542028497184a3064613894f0b223082050d1fb0a7e1b3c047872d0fd212b4005812d022a1b9438a80a10a56237c44284b30d3233b44c1804b06b21e9c47d92e71e7a1ad48268a6f14f64a92826cfa7100a05a2295c72d095a47ec0508ecf011e4b9c7e381170d2a169c2d0852b0d6a1b5c974452b9d9e1fa4826854d098e14ac36386eb25d31ca4161829d05194b9e372923a81431cb425686e523f6023c005812d006604540cf8ecf09ce3d5435a86d7238202841ac92e71f8e1fa4414831f1c814b9e38a853f0d9e1eac482849725ce0a4c14e92e30e7a3ff439482bb14d6041c44490bca5cf3b4c8d792e5a05e1dfa050c00b025a470429f86e50d9e0e54147829105260aec97180a0a383067c01985b923d60a040a340a18016067c38a86e50a7e1b3c0968235006637a405082ff060a39066f48fc70c3e17040258e41028902864f78a63135a29bc05091c10e794b8e38a87ab120a1cf4872877e9eab1fa40198f55138e13448f5911c89cf1c54372853f0d9e22fc46f92750f56241453591111b66402c3be8f2309ce3fda96ec341104d47ee8fd808f1dfa152412a52718cd624ca8fdc08f11d21b6439687e9095a002c77e927123f627e2938c00b006604b4047872d0db223a42568efd1d9e045445582ab24e23d541468fd30dca1d743d382bb0fd24b7435591b306b22414184877f063e29ec4138fa712163f1a96ec00b025a3b3c08a88ab247d49c647486d90fd2271c8fdd1fb2239487e01391429eab)) (q (ReplayFast.packedGroup 6 0x12d41174dc7811e02b419f84d3020a3ac43a486cf1fe6040415d8a67125a1a642d387cd0266014402680210226002c019812b1b8e0c841ac90c1014239026e3c7d11e5e0c641c2827b0dba090a622c12b06423e32533cca521ca3802496c10509a63ac408980ad0d9e023c005849303b240d449685350b42407433d8de90416231c4828fd8925b134c0ec800b011e124c08280751d62044c05687490d9e00cc38a8ef714ce03fc00b8021125a31144ef8a6f04161cf433d9204988b04ac7d389c52152371a533c00b011e1d24056810500ea0cfc2698eb10d9e044c77b81d9206a00cc38a82bb14ce24b49718de90b4e1e9c39e8a6b14de36cc80588090f0240bc79184da94cf299c3e881d90926006c7aa83311b8e2cfc6224f55806a05f277bc1d90926040407e82bb00420134533817d0fa20cc46e38f5f188b31247d383951422113a533c1d909260e5c7e6492d85263ee405a865b0d2f062c0e644d3801604ac0828075015a1d240478eb100661b3c26982d1022603fc080802103aa079c34b8bff028a1f441d98a668d2f27044e3900b14e2357c94a411586421f8408a44d39d6201d414982d101fe0a2408080170772079c82c8fb90cb60732082c0ad0a7e023c0828c4525923bac056829b00161d247678fd31e121c8c14686cf125a04040ea903522f2231c24a83f11402281c4eb8a7109a644941df87a70f42169c3cf88fb0d2e3f3c377492d805e041c08b892d0926076411e91f9040d311604780ad020a0b648d388c70536002c601cf09236a3dac1ca832107e62fcc1e64ab388ae11541a98313872a0c72108c321072e0faa082c0ad0a7e002c0478749015a0414089804b1d9e0844095833f0e2a0a6c017831325721b3c39e8a6b14de3f6c80589c50cfe1a542738fc70c3e17040a2816502d20c7c601498f82560c8487844e780960d844c743138016023c3a480ad020a044c025821102561c54017849303b21b3c8e08c45201640bc71181630b821fa47e3835310da1acc8fc8f55041622fc33d84e684230a6c0838117092607641038ab313c10416056853f00160b44082810103ce044c056812b0e923b3c07f808f23821b3c0ea802100960a6c622900b252a0594463849924d6174c10883950fd20c7c1908c48820b02b429f800b022e041c08982d11d9e04ac0568715005e1d2404780a5062626944d487ab2016271494a8ef7028a07543e883b3063e4b94082492d85d60ae22cec12d06420e5c12344d3a19e4a1a1e6c7e109a50c4e04780ad05363ff2056c08f00160c4c0d280ac86270f342ce40ad8016023c3a48313079a1c5c3de8fd30f3e1af478487a1117623ec7608ee9072a00bc7758081015a3f3c08b892d0b4d3f3e1b0849303b23f3c71143cd811e002c1e6819b034a3ac42a491b39ece02ea867c12d072e4b3a1e6c749011e002c77e83cd1d6215242a58f670176168457e81d3039a085c7f943cd8226002c095833f005e433c08b83cd0ea21a542dc867f2106051a3a8c5a10ea2169a860d0c1011d0f36005808f0e920c4c86791b3022e00bc0898efd1d9e0cfc0408ed3051e0e5493b87e925da0efc49683cd0b4124b6348892c879b1fa4005812b0db2151449685a70e9a0f344e08fdb0cfe4472496c6950d1a19fc828892ca5db0c841ac8fad214342848a65277920a023c24a8117067e0d842e99277229a143c5088a130d2a291c52485a7109e1e9c97650cf8016023c3a48313005e044c86d8efd1d9e1b6424981d9039247e410582070cf6041c2d085a71e361d4448284bf051e30a45f88679219d47e60ec812b13b6277c80589c51c460c3c0a287e91f8e47e2189c02f02263dbc52c82d11e060e5455b81e706252ade1908bff138227148058a0513ea0fac1f9848d093222fc78d8885156d4bc67e98778a5df008c8a152778096002c09583610ba649dc4808a351f4628540b6918f08a142fe2dc90be867f1b84372833ea5db1aac71052eb859a3cba974c9c102894b960108c48a54f07540b34ef592120d842e5884891c704b4147839512124b3c1ad8f77141e46ba3a4c08f00160cac3a488e30d9a045c9728eeb1f6231dc9648b23254e3bd479552e58e92023c47181171192044c38a86cd0dca4a9c50f88091fb629bc33f8695158d4b6e366853f053634bc26f52c38b824b06439861ea54b044495248e38e92002c047832b022e46cc46280330da216fc47185490256168434a887b0ca2205a95ec9a11535238e3a4808f2366002c0d285bf0066231408b832b254a125477e88e3052604ac1fa9117a22e0532952c1e7094d4a6626e8a2913424a36095814aa4ef3ba4933c5d309dd43a647d884ea173003c04d508582f605e413d4ff783a607427c6d0b71f593d4e1c4835091c73b3c1478395034a238c1f74f0385263b424eec6570399084638a800b03420fd45038a0914e2278c3a0873b0a6a1e9c2d1859f020e19ec10848e3940a27140a44749811e002c0d0832b025600cc36885bf028a271c4e184d113ba137c29a87490926076496147498e923c0c8da4749801616fc01986d1011e0cac09581a1028a271c26884df0a6a193c54c89c5140a270c4ee8a711382402c6d988e3066a42140258749230a3d4c24a8905118a35e4817908f07de205c4ab8f23087a1e0a3a4c00b0066137c29a808f034214fc75887490b42) (ReplayFast.packedGroup 6 0xe8c25187fb0d2a1b3c38a803302560a4c0e28fdb131628642788235162a2d147d785c1104a3a0420a8955169114b682481bf0a5902b6005808f1ff60cfc29f9177008a01ac3fd86950d9e1c54019812b0ffe28640e28293015a23b463b41c594d62694047806b013e071439e4a198d2a128c6d9898b1bfa2862476c00b011e01140358ffb067e14fc1d1917709461fec3ff86e3006604ac82492a5015a066c0df8a37014628ec11a8ed48ff71b3c019812b0b72137c50f8b4113150cfe7fd808f00d6002c019804502561fec2518fa50d2a0e8c77e8c9705560a3c14592231d92007c01282c1059623b4372833f136a29ec07180dd03aa041c53e822f0b421e9c3e3874d02f605e40cd8783083a09ec47d8345066612142df908891db023c282850711da1ffa7d2cffb011e01ac005803302563e94808c50f1656441a3fdcffb011e01ac0058033008a04ac7529125055626d42e087fb2412007c01286a9067e14127fdc08f00d6002c0198555226a1ffc8c384a30d2a4a1c38a86cf0a7e0e8c80891750b42041c7fd853f00d600cc022812b254a02740cd8421083622fc18f9131250a0cda808c08f0aaa44d43ff9287074614fc3678715230e128c371806b001600cc022812b2022066c8248293259a027c08380cd019e4ae439e8a6b1b66402c3bf81651086058a966c6cf006626944d489ad13162024539823509be1d042df88bf066e107a824c4210cb214b6296854ca0234a1c29f86cf0e2a44d48c38695011e01ac005803320220a4c05189a9135a202453984df0e7a16fc3d387ab209140460478555226a1ffc94383a30a7e461c251806b001600cc022812b254a02740838a7d25724044283801f051e1c9c2a6865b0cb21082808c3a30a7e1c5435d86ed051e0a2c04282c10a9a1ca432d865925364042952c6cf006626944d489ad13162024539823509be16fc93a833708394a1e8c384a3011e155489a87ff00d6002c01983a31dfa325c155828f05163b2400f80250a0e1414476c6b30d7a17642ea92870c8e23b42a28762a50f236445e841d08f60c7c898831ca50b16fc3ea91c2a1af1b8c047810714fa46dc3d390d6a30f023c2aa800b033e042494287150a7e462c3b9918701594a16047800b0aaa44d43ff806b008a04ac15580ad160e26d47d392091c6208d476f8ed8a26b023c2aa806b001600cc022812b0b7247041d18fa50d9e14fc26f9135143e28a4251900b135e26840b28dc7029603340cd831f013e0a4c20d4fa5a382002c047804502563bf41d182ab051e007c01285070d661af437a8b3321ca3e9440e513580d6067c0849134a4ef0cac0a24487936a29ec06d877d03aa23ec243526b8b8245167e3861e946f26cc53c8715228a023a50ccb15168a126e24d8621146e28628bbc06b005e01140cf810922ee3a92892c045224a3a9292fc165238317042e5925e835b06b490c518b80d600bc022819f02122c1c8bbc7b9013945d63d387ab22ed451606e90f10f0144964da8fa71c6143c608392b8a1cb0d4c1af84f4a18f3bf4860c3a3110131de04785a10b3e041c3d38c769ffb191c0d5921893fb08d437187e113fa0f327fdc293013e3fec39e4fd9863e0cac8c54fcf8256271c4e9816906a63d3418e831f02221f427e6c12b028a3ec671f81649ecb08d40958f651eab262c4e04f159c7e38c277bc1bb1dd701e48634d678d46262a056c08f015a488c00f86bb0a0d31de06e892d1eda1aa45408780964708d44f1c0791dfa45d24e5c0690ff524b606e899313691fee1d187fa8e933bf4911433f9f6a264c85282350ba63e82088c12b2599041618f83250742106a056c2bb07460a22047c00b011e02b408281a5034201d4088833f1dd63ec463b92c9164600cc36788c7092a12d434a85a10b4e14d43d3874314de29d44048a0b09be050c1f644b5806604ac2dc8b351ace28a4225c31f13950cfe005808f020a06940d0812b022202b43a48715067e12d436792b90226012c26986950b4214d4496873d14d636cc80584e71f8e187c2e0816502d2111c225877e925b023c05684b5001604140d281a102221b3c19f80750226134c34a85a70e2a066c14983e9016a2b1c00b8a6b01fe36cc15d82c3059a38043e68f54896b023c0058105034a06849524105811e02b425a8fb1020a002c49692c91d62278c59186cf118e12541f88a05140e27145388dc70d2a16842d385350f4e44926e3c03302563c524f1c00b011e1d240568105096a3bac7d8892d1d624b2424981d90d9e40d48bc88c707e22804504900b13c640bc7118d790b823f1c33d861e98071bbc8a2492d8016023c05684b51f620b648d388c7180512d619f8105015a002c75886cf022624b425a85350b421a54269c67f1d0a2cd225ac1051d6202b449692b900ea134c089804b0e921b3c005812b0e2a12d40ea90350d2a3bdc07f8dc705261cf4535900b09ce3f1c30f8f8d8b8205926e3c0171d6201d46e34ef7811e02b426981050d9e3ac449692b9001601d408984b503aa40d434a85a10b4e012c019812b067e1c5415d82e7059a3bdc3e68f551b8e0a4c059873d250a47dc5354f55807600d48594ef7918e3804720d0e51ae9371e10980b4896b24b405681050d9e3ac4269833f011e04cc7f98101009a014415d82c314ce1a642d387cd1b8e168415280b304f6))) (q (q (ReplayFast.packedGroup 6 0x47c95c8a37006604ac50c8aca946f1b3c2438293146d2b2e0228db32016262c0b286a9159a032c3c04a198016023c113811f0b721b3c01980450256286c1498a19146f16e43678033025627045358e3d1b8d286e2dc8033008a04ac2438a19a016262c0b280cd159d121e2dc80331382287c6e384df033614d405d4227834238c471f8dc6839307143678715015a023c0058771039201a41d18f291fce0a3c35d86b50d82089c24386e50aaa286425181bb023e1a5495c80bb093a08bc3c0853508f236cc51b831c9433023c24385550dca02b40e286cf039201a47f383a3051e1aec11387250e4e1b0435a8771001604ac0eb8a1b01be041c50c89c115964a242e990a51f9238c2565c08f0aaa1b940058a370a6a168405d80b91bd21a240d9801b1b0a457251bca6b143e1b94367803309be16fc6ee8fc724ea3cf250cc6e50e2a36cc8058a1894371b9438a89b51eda3e9c5408a19a52a1eac3c04487815a071436781c900d2023c7f383a3051e1aec11380110e2a0114005812b0ffe140c24386e30b820d7c3f08f94844f002c11386938dca134a113c00b0b72023c8e08507002e089c71881bb023e426a113c03313a6273c26889c309be438c50d41c9811e02b43b881c50d9e1c5400581c90d5208d41d180791e523f9c14786bb0d82089c2438693094606ec08f8695093a08bc23c831c8d271554354804503ae038c57a89b51eda119c23f8fa715022c545a5929512921e02243c3a300f23f9c14786c10d76002c019808f0ffe141c00b8021231a312487285bf063e424c0dd920c844f002c2dc84d32382141c0108fa1231246320e4c08f015a1dc40e286cf0e2a002c01980450256262c4c98623147600544e08a1f136a274c90083a30392089c3ff86e313de1f4c3ea87e1231a0cdc18b802106a63b640b44227811e0114372855501c6075c51b41c98d9e002c019808f0b722cd487184df238214d471885a30b4202ec66e82ed0d321a4c39441c5815a002c019812b011e2a342a481c5044e07240348f691dfa1de4147847308ea11b41ca83b30642121c3a689c121fa2ffc8be474d9b66275c12386ab0d4e1f6c3c086d90f4e21f2243c08f0aaa034c20a91850ffe0d7c47f8c84882b023c022800b025647047d890fc844f3d9c59141c98a92023c546800b00660114095898b132627044ed89b52402168c2d08f1b0cf6072434a81a103ae126410541c99b8e066c8d941c5815a0adc4e580ad056e2c8c2a4808f151a002c01980450256262c4c989c113b626d490083a30b4202ec33d819b0376438c0eb85bf028a082c474831f091a1072056c00b0066023c022812b00d602b40d281c50e2a1b3c29f829b014626944d489ad131627144048a73046a371c26f8d5f0e8216fc44b88bf0fa242a441441c5811e002c05681a500d610540e481c50dca121c34a82270b42041c2ca8b2b1672132c5a0459580d600cc022812b2412262c88689a9138202742658146844f023c0358415038a121c372800b015a07240958045034a15142ca823515c60ecc0e8822704df3ebc13745958a8a14d4005808f039201ac24386951dfa069401980450256482451d89a9145a027405184f1020e29f414985d3236e1d347fb8c3f188623144a78fc71881121e0058033025640420e2c00b011e02b420a81c90256011401981a500d607143ff86e30ff60ecc34a8227230a16842cf88ff020e048c09287a70f8e121c149809b134a36cc4c586ad0ef9089e34a808f001600cc77e81a500d614d42a28595101248243518ae3168a137c7fb85bf0ea21d643ab87d1217e089c5a489551629165677e808f00d626a453d809d0146041c53e8293236e1e9c14588ff044b0aec3c141c9834a01ac022812b03923a94571920913690716047806b001600cc022812b0b72371c0e289c1138e262c26886a315c6137c1128221232d1056047800b0256011401980ad1dfa06940358555067e105434a87ff0dc61fec1d98595230a16842cf88ff020e048c09287a70f8e121c14982a7013607ec4d28db313161ab43bf82bb0522007c012850711db1af418e44878016023c01987fb07663bf4022812b1dbe0a2c14785071db20b2c01286bd1fb2439462484871e5e2a4436885bf0faa35722cac08f001604ac0228033015a01ac2aa84150ffe1fec1d9833f0d2a131477e81a50a6a165414987510eb21d5c15080a3024626944d4898b10121a8c26f85bf0fa23cf482e882d0e061be479747fb864244c22cac5450a6a023c2aa84150ffe1b8c005812b008a00cc0568c971dfa0694035828b051e0aec00f8025010614142838ed90bb2175435e864721ca48b424389a5013a03340b689d31492188c35690d6890f434c52d898a882b023c2aa800b015a06940358033008a04ac2dc8dc72382391c4e089c72016262c4d58165046a033477e83b301360a4c76f828f0a0e009435e90e50de90cfe0478555001606940358033008a04ac0e481d70212071419f91850932081c4ed89df1316271456e8adf09964a7a19fc10900d601140958535231602743b989a513162b2c2ca8ae6838b023c0058f2723823c52056c08f00d6002c019804502563fec19f87150a7e45dc1d184a30ff61a5405686e5038a14b459c91750b4231dc90481070576121a0e2c0ad0dca002c0478ffb067e14fc8bb804500d6) (ReplayFast.packedGroup 6 0x45fe81d906f189136b615d80790e4636b2684c6e70096174c1b08d09109d200e64e8c951006327a84ac6b3212945f619b87d1105145d66248f4d1f5e0d4c43b85c70dce47928aec5b9006640e426c5135896608ba312c31f079a0cf22f3c6250bcd44b625981b7045d44ae3669192a24b234c1d888bc8a67021429951078e7645fc39c50d78d9216dc40950898992178c26250858576038a824c06b202300bc2ec4ffd86b233a27fdc6e700960d842778f4510913ec632e88ee908b1f5448488449f4b17042e38b4a9f3b1b942784f959cd60522521ca4315313d8e3738f2096cf06ec5b34f53892a46c271fc7db1c7d3cfe8b1910a9e733f9c4c84f2793ae2a444094e7d872a0e5c73e4f158dde21b276ac2391ea53a0637092390de138f63f0835b0b3a38f221fd07b0fb60c9421f82469c7f33a471ecc770621377615f80de9abb17042e585c9215934de0ee804502c933de4e289b4997f0f0c3be4c77872a36aa621c4931ec524ae493892b0bc93106366914f1f3a03da61fceef179f129420e4b6186be1f8442541819d6203f20bfc17f04ee06025a5c6f10a112d26439890e96732a446724b238dca155a574c71516c12b9e37a80530a112b763728c351f321e1a56ac2350262398253ec555186a3e643c14a1b8dc61f843294751898a099c13485228cd31fa433445058e2e414a10ac08f00d6002c01785550092030c15f8235025a17644968a79042a29f220acf3321890cfe52482158f4e1e0a05fc1c5011e030c15f804503ba0cfc10a87ff12120d8420a8549230a125449a8dfb197e367c1c180be882b023c06182bf001600bc03580e3136626644d38a131e16115c22c8f1b078e47a210ac08f008a002c10a89d3139e26644e180e301be01ac7b481070a9244ac6e3433f811e030c0ee80450016071415f833f13a62664071806b15be15241ac8adc867f023c06181dd008a002c09581c5057e08543ff836102da422c2e08505003e0cfc07180df00d63da408381bb21350cfe4848999142611644558a7e842b023c022800b0256497a0e2c08f01860afc0058415042a1a7437086e30a0e140c3ff80410b8204ac0ee81c5159a2b7c15b921514350856591800b011e030c15f812b008a07740e287ff06c208548db8f0b14223e9c845816d0d2a3b642d3875100aa1f2c16d8f3a842b030c59181c50ffe242404781dd042a152408f918503ee124c1f18935194108560838b23038a1ffc04780c303ba0114005812b00660afc035833f034a2b9c06c81251db226d402a920905b62ba410a8ad4838b023c06181dd008a002c0958033057e47042dc8227159a059408f81c5139e3e9c24a89051386284422a8dc7079e052a595c9731e661b448c44b23811e105456f800b0066030c15f812b008a07745958549056e2c8c0478045001604ac01991c10b7248540b280bb139e270c8714b2b811e030c0ee8045001604ac20a8adf00660afc5668b238ffe2b9c76c801f14fd2b9e1b0816d13a63dd43118aa70d5e2aea566c08f008a002c0958033238216e40b289d3139e2b344e18dc695bf01a453f4acd89a22664035862301b21a8c04a84de882b030c56f8397011e0afc00581dd159a4bb420a924e95c722ac8eb4adf801604b404780c306b22b342a48c2f15bb273c7bb907b1dfa0952566c0c306b2023c022800b025a00cc03585d924fd278e7b389e2959704b411a8033257d28663ed8a6291db23ec3be45d9846a04b451d43e5846a4a821f0cc67019a34da197cf672259072615b83e0838b3c6c19740c3811e002c0958045015a071438a86cf0392030c372855509a6176408f869525720f947ed8db309e21e043be85c10ba60aec47d88ed046a155c3ed914491db0ecc56687f48bb3002c06181c50d9e1b94269808f0aaa072438a80ad0066075c2ec80111596286408388ec9597023c0eb800b034204ac805855715964a543e988c709323ce45ff8145159f0ecc18f882491db0684019812b1382276c0a382070b7e126447645d9811e075c00580c3038a1b3c37284d30aaa072438a80ad006601142ec810714323f6c80591fb09e24a5411a85d3118e1eac1d98c2d169223e47e34a1983421b3c37284d3006604ac4e08a6b17fe051c0a283b30b7e0c6c65288ed912e33da2ecc1d70342011406d89b513623e9c4ed92950932081a061c1c9038a1b3c38a80ad001604ac06187ff0dc623b400880691432047c34a92b90b42169c2a3854307ca36cc2ab87e1076617621f2c5a10a6a1b3c0058033138229ac563873d07d20f940a24a19811e23b400880c30ffe1b8c0e481c50d9e1c54005803314322b2e80585571c6220fc8454a19801604ac4e08bff07662b2a476c0c30ffe07240e28715015a002c019808f0ff601e41d988ed023e1a5495c85a10b4e151c2a18a191b66176656786bb0e4a141c28180210bb217547fe4acf80f21b8c1478f83054a0a7c15d82cb0efe23fc3e690849433168429a86cf001600cc50f8a6b09be2b1c39e85bf117e231c14987d11e7e42fa476c7ff001604ac04781a11432402c718908b0b823b641a98503004223b250cca1900152b3635d8f829597002c0d08a199382051418f832b1fb2008493940c38392071438a80ad011e0114005812b0b724704113811f257228dc80581651432034c0618bce9433002c38a808f044e)) (q (ReplayFast.packedGroup 6 0x125446281d903460f8c6078657039e25e6322818b12f1303e4628c271ac2303a88bc02f02560cac0d291171e554c1637385d3214a3d145b05303980e4a223a2c6e70096174c1af88cd1e8a212a0f1c1e30e894c06136827904ee09c47d783651e294bb67d788671eb2224c1b24f218dce24043ea804b0ba634241b08f2124ff14348ecc54f011d46ce1918f2aa0af415c79b46c58d8a00aa814c901259e40a407d516ba4fe4b3a8aac9690d9a3c9e2df8d709c7b0c948d94d59a19a48341de912303420f8c0e68d6c99c31c8c6704ceb8a86157c390916a982f125c0d083e317e12fa6071872323b12e2e0968e3d06b635625bbc2350dce1f844f74aab8b7e35c41ca90cc94ef1f5467548d78066235a274c5990b0e002a104c49903b607bc1f18b82822b068c4628b7717d2305c0e740c1822a2e2c0228209022a42f47a18aa5146a3e8c5168a210d2a075c3478689018237a42bf85650dce174c72e903b14720d4c1b08ee114ee21d4368896909d21fbc5554e5d82620d7c0b64bdd9e4e0f325c5c6190015030672e806b022a08240228de922aa26ec34a81d702123a94583854f0576002c30586171df216642cb85d30f422f745c580c110ea3b1a8aac1150412011451a90bc962f0c7c58b8fbca17b1384005850d119a3be272ec03100d604541048045046a04c41af8ad50c4628d44e9869509c2075c005816d132b174c77c4115822a455472e89a925da42f44ca9220a317075c0849300a17b00bc85e4995822a082400f899523162d2a4cac67b0b822652976d155022a0824149802f00d60b4c3918ce105161fec1d94e5d822a08248c58e5ca4cf0d7c188518b8cf6174c4cac9950d29397608a91550de23ed4017806b025608240228993046a472c2708ef91cb945561048361022a01148aa8fa7211e1a528aacde90cf6277c34a81dd092e042410750bd905e1a52812c36103ba04ac0229024822b04ac1048045022a07741b0902504120d840ee8de91202284466384951b5a116473e920c9fab274c0b14cc788ae114c15d83951f0904563078619022a294e37885650a05045610485d300f248846a381150d29235e3688a52919b1b9c933452b80660052104c6ef04123f1c3f4852b124e42f23d4c069244114ae3d482090fd23f1c34a81d70d1e37a424b81f70a5623341f18aef2286231c64f88f50c1e35ca466c0390d1e1a241a3903302ba20a409b88d70c3213a2295c69503ee37a424b87a904121fa47e381d70d1e1bbc33d8cc70a563f548058fa713b628446bc81a1119a115c47d90bd8c1e219a466c3370fd20d4c4664fd59c62422c2e083531e2914ae0eb83591cfa14ac8454cc7892e0aec6d683e303421c8c5f8818d03991ea610487e91f8e1a540eb86ef008a37a433d806b02121ea44338d731e2a23ec4938353092e496415d8723198e3f548454cc78d2a37a424b868f0d1219ec62d8291072a098485e8a1103464bec5324c5b804a020c042915484131a540eb868f0d121bbc0228de90cf6082447d89271242125c0fb8c5b02121ea4663880b231625e412c925905761c8c9768261072a0a440128083010a4ac432352ed892e284c5068999157e3a944b2854f0f4e08da92cd1e72062140212cc35304b1462e45f88c3118a1ef43005017a0762aca405c12b005e067c10789df13ca27145649017253e05144058962998f14d42c885790b1608dc8c5800a98b71a54104892703ee24840eb868f0d1237a44b4897918b615e42c58549001623bc2df8cc692f3125c1f1897898b725a449381f71242075c6d68c5b0f7a1e3c4778c7098b725a40fb81d724b223bc65b8cd10e6a3f9c62d5259808a1c5c15b875f0d6e4bb44be925900f601dc92152eda58a44ba92cc97d004a01ec03b9154841308249764969917e230c46287bd0a9225a2104c6950dde19ec3d492590412002c30b886f25f9082608481d7025600bc0cf820913b6277c80589c5211605141a983251f5e3d6292cc7a90d2a04240eb868f0d121bbc022867b0a9e157c75289b113b64964980c19f0411496675289b500d64bec0848de90cf63ebc3fa903b092e496487d83ac8f531a54084806b03ae1a3c34480451bd219ec2e0860b0c1a17742eb89950016153c2af8ea51f6e26d4354920902621ea41d6849724b1265608481d7033e265471852ed8c1e186c97652ff85c61302976c68f0d121bbc6b9886710de3ebc3f992fd25da13a600585790b0e13a297ec57f0b2e414a97dc23502624822418cfc710614be673e8d70a5ef0d4c61752f58db60d92979c2d30ef106b61d281aca5db1f6c19285bf006621ac1a986628ab30d642ac517381b6037c0359172a5cb16fc40a437d8a6a0df2971c6b30d6a1e72833c19f005e419a085c5c102154b360bb827aa57f0c7c1e652a582620f3418686f50bba2432950c12b21c604140a552958fa240aa944c619011d42f610690bd13b54a1e46f917ca50b17040b3527f9eee283c2294b1180ea2c4452f80f503b2323a62ac2bb18a911263be84490f0149ce01c86cd0e721cf44648293206602d292fc35920f549660ed81a3156208344cc89e0a49f01143b5522d86b2113a906c723225d47a678487231fa649628f2c7db23630c948d851b78dce3e028d9c7db1cfa46c60968246a32f00cc26f51938bba2b9a8c4c6b30d6e219a8c3cecf051d) (ReplayFast.packedGroup 6 0x1a546f481d716e930662c5857901852dd65bf810918da1eac3bc4ab78706122a307c5970b0a030a1d5c07d0d1e1a2434a80c11bd20afc0ed860f156e24cc45d863d0c82191445c88af03de2dd41f183ab18be31c44618c1916fe042463b4c198b32161c05f855518c92dd60f781db092e327c46288c30556053c2108109010e13a45c14ab780fa1a546f480c1155b07dc305463f8aaa34fa307c07d0d2a076c06082bf0d1237a40fb860b126a24cc3f488af1f8e125c79e88290db21b5c3d5860f1936318417387288c1f0f8c60f83468c17076c4828497057e328463983aba5fe0b8c13282da80fb1a240608de921760eac7e3807d0c16183c0dc460b8c1e182c03e880b075642ec7e387e91006464c34786890d2a03046f4867b0c7e24cc4359189106207d437b838106e20cf419b8033034247e46bc463f83b2241424b86410c8a07cc98987ab19a632cc64d88bb0a7e0f8c63b8c8a8c171a5403e81d91bd20304482849721760eac7e387e90c2e1a2431e863f21f624cc0f990af10d6182c65041b9955a21ba0a7cff11b5501f640590bb0c2e03048c986951bd201f403a81b90932053c01c8afd016e0a4c8848419833600e438a88c70d9e32945358a7514160fd486883f1046a0bfc591414f8d2a37a40dc80c1029e1eac20c827104e605f20a7c6950372068440580331bd2126403e8617100642ec347814f052602ec3b081cd117e09bc1908bff055a271450283ee829f1a540dc81a110160eac019812b1bd2126485d8fc710062adc18f8145138a28141fa88bf029d2ade1d586d9217644a220cc6951bd2126440588030afe0dee1c784c2837301f440583ab0c2e200c85d869523fa06e47e387e9018237a43d5837b033602ec20c82030afe1024207882888332f2c30c8bd509962f1a1bdc0c1006604ac03a8fc70fd2464c3728619011e153c1bd836702fa017c57e80b708261064414437b8c1e3f1c3f480c11bd24c6c43688fb0d662ba40fa837b14f515fe6f586191bfe132c6f0407da176464c40583ab0c2e200c3478695018237a42bf819f156e38ac3d582d10a7e2f2c61b80870c1e01f40f58e43210e32cc026816103fe05f46ce83831bd52ade017819f18fe3c0c7b790ed156d15fe1d590bb0afe2dbe1b58ec68aff0eac85d8fc70fd2185c40588030d1e1a540608de90afe12640d18b7518fe1b647688a5903ea0ee41a181cf20da2dbc0458c1898ff1eac14d853f18fe33ec138826d057131fe24c87ab053614fc6f5906d19f52dd60609193009600c411a81310afe37a456a801514ea28245ba8c798d9e25e25baca591e060e546ad49798536357a2bfc7e9068e4a5c67843ab818242ec8c986e50d2a37a41d583530afe0dac11a87db026225e45ba86d118f2298c3588a6f13f20c341918e2b0a7e1e1263cc715263d2dd6098907b033e0c9401790b692f30eac85d857f06d604c41a9861710161a546f4897923920684930497980ea1f6c8fe8039093223141918afd016e0c34149819b13ae28041fa46178b32161c047457f90161a540608de903b2125c48286170afd202e2c58579011d185e33d810709d2202c758457f9bd21a2406086950c2e07cc3228933032a01f40c58905092e0eac40192890afe03e44bc8e171bde2f046148d2b203a025454249798706130417482889007165c2c2808e8c2f0eac85d86890d2a03046f48617011e161c2c28905092e07644018c9b1942215c4998c9d115e253464f480383b20e0c1f1860b098242bc5ba82e91f5e1ed43b088c30f5633423dac40d07fa312230bcde90182241434a849703b20eac34486170b3215fc080860b10064c5c650460b87064bfa1d5d2891bd20304305869503b242ec34485790afe0eac3da81f30c8a24cc98d47b598f231ec2658c7e875715fc2c385791bd2182c34a849703b242ec347868906b23ebc3da8979075607cc6078c1f871e05f413984c0981f323c64884cb19290eae09c83aa92f3076446283e30342307c4bc81cc8f6b0d6412c8c1d1ee20e5460780750f69406645d89328c1742ec3478689264a182c30c808f0ac2491480c903b156949166f49323264a1864047854f2652030485d91930dca04c49908a7915d249148845329a176464c06086e51bd2408c098932114f22ba471553258da24c8c85d812b0b7e00cc72c83350a1a4c9272cc31f06560c9472c5325811e15e42c2854f0256030485d91930dca37a40a589c1134236cc54d8ae9264a1f6c7b75327893223141f85325a62a2052991d0bb11f64c6a305c0c12176464c37285c10c16023c2a790a5145a15842eb868f0d12406409893218fb608d48c986e50da23dfc38a9109263f4914715531d95aa29a2857c021215d4c6e307861b10d54c5e4578932887f04b421f5315917e231430050bb8c32023c2b3854f018237a434a931714264c447da8a7b262a1b8c47f8ae906c2140413082bb1d9e42ea98ac0c10dc637a447f8619011e4c542b393111f6a29ec2a78ae91edd4c6619e815ca62f186404785671e864c4298ac619011e159c0608de911fe3d12989c6d90c8e443c38c875a9e8b4c447a280faa6071b640fa40c181824c0a5aac8fb12022d52988c5d300961b9c466927f21494c3e286808ea61b00bc0958a3aa6171fa47e388289ec31c5c7b053099d9e41c2983c1e7216135860d28f36981f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a9c158887b101a3fbc4b4468f8096172437786030c0e19ec439887b22ce24542a78c09180e1e748558a35057607744dd8fa301c6003c0b246898a1a087a1bbc3770bcf15947b5437782e205bc10f84c50e2e179c3e990cb0dde1b1c36d815306ed087e2b2821e8bcf1bbc38b81530bce475230cc3590262402c6178fd28bcf054c26286ef0e2e05c40b7861901ce1b542f3461982620d6430c801f00a622ac9138c2e8c33054c26286ef0e2e2d2c42e86c72196179e36d83778f7a4582127c71702e205bc79b86d906ee1bbc3f485e70d8e4bbc6ae87e90dde1314287856f00160ac429190ff0f7a093c44385052096218c25d84951635179e79b837725de35743f486ef02de450c262850f0ade002c29187bd110e14144368925211115be01f8b310cde42221bbc1711e6e0ddc76387d10ade1bcc1bc902a8adf1d942f3850f1d8e172c36c871720ba2cc400687510f7a0de409a850486ef1b6438b861b098a1bc430c86c706ea0ddc12487ed049a2d2c2f2892b0ade1e9230dc04b0a1e27d47e488cc8c333b8436c8717098a1bc436387ed0fd6159437887e10b96002c30c86890bca19c47cb913d0c351a26378850916c6007c571461b920221e46dc8db10ce224c230cc5cb0e2e464443c913d1b6224ac8ea460f808a30d408788cd0a9e093a306c0330c4516660298d7a8b0f1774856457f825200845a5804503ba17042ee8a3b06c2273c0b641c58a9e07120a0c6e312120afc0a044c3804a0ecc14887270e4a4142250c6f708cb1bac13d444580ba019407f437b825a0dea1d5cecf17610dee45592ce8407012c98641ff8ebe1d8447986d8822b04ac295407d8c3201f2060c3a31b5501f606083ab1832183c1bd811503fe04541bd80c107560a1c60c860f00fa0adc3b080bb080e0cba03ec07d008a1adc1bd80c10756030c2a786950cf601ac75289b513624bec4ed918b1ee507fe77e82ab0ebd045606083ab050e045460c860f1bd21eac0ff8de11bd6132c6ff41ff81820eac60c837b1bd21eac34a807d088a04243078689040607fc23284a10986132c0f88cc2898703041d58c190c1e01f4344869503e232ca250c0c10756183c60c837b1bd21eac34a807d088a0424101846503fe1a240f88caa88cb06cc61b8c310996311a222c0c11bd21eac1d582871832183c5e38bcb09962f521bdc0c107560a1c08a8c190c1e1a546f4849906f61eac2bf437b8d2a01f41bd81091bd2126406083ab050e045460c844508ca4c6c54681d7055a303c23784791a21119622280c10d2a37a424c83ab050e045460c88ff1bde117e6f284cb1c09111622280c100fa1a546f4849907560a1c08a8c1903ae303a222c0c100fa1a541bd8109151a37a424c83ab050e045460c847f1a3634742658d2086f71a546f4849901820eac143811518322ed45d984cb17710a1e2cc85870185045624680c107563064307807d0d2a19ec14381d508ce0dec222845f0212068c08a820d0ec2278414989ab006220ba22fc3ab050e119c1bd8778822b0eac143846706f61de46f480c10d2a01f41d5860f18320a1c233846b06f6111422f84650d1e3bf444c828b11620ba408a44458c02104420780bb02121d2405d8b6d172202645cc437b81820eac60c860f00fa1a546f487ab06f62de4060807d1bd21eac1d5828708be119423584670c1e1a54463844511f22262222ce9117ca23fc08480791f060a2435d86c120da0e44434437b818237a43d583ab050e119423584670c1e354c47f931a850f1a546f4828705c60dec1d5828708c6128430d844508ba11a46f488c30d1e03042618dab0d761b04392886911de23fc43a8e92898703046f487ab07563064307807d16ea1a52250c445050e0b8c1d5845d08c611a40608c190c1e01f434786951bd23bf4458832f0212045425082ab0ebe1acc36a860d10d223fc43a8bea822b130c1c48391062e0c8c08a432f9dfa0cba08ac109022a2ea44a08baa91631adc3ad875f116223cc207460d9bd218344508f58888b123422286d901820eac60c860f00fa1a5433d887d1dfa042401882dd0ebe23a414981a3105e26ac4f081d70419111606083ab18320a1c234860f00fa1a546f487ab16ea111447f81d719a5111617183ab08c611a40608c190d2a37a43f48fc710d21acc35d915103ea0e242614287956e03041d58c19091a183c03e868f0d2a37a45cf839507460ee414384450db20b743bc875f117e00c40d18293237620ba222c7ab118e448c60f8d50850f0a1c77e828318fe111405d4b9f956e03041d58c190c1e01f434a8de911322e7c62f8efd0f562dd43b888c7183d317e7c182dd021214fc3d58bca973f03041d58c190c1e01f434a8de918be3e0c16e81090f562e7a62fc0c10756183c03e86951bd23bf43d581d718d9226606083ab1832183c03e868f0d2a37a444c8efd1166317c3d588f51a6614fc794489981820eac60c860f0d1e1a2434a8de91f062634148828b010a103c3d98c7f20da1b641c4889898bf3bf445987ab11ea2de63b88b758a7e04245e54ab781820eac60c860f00fa1a3c34a8de916ea2de462f8ab71dfa22cc4774c5f87460eec4794ab78516103c479906d115e2ada4c6c3b913192de662f87610ef24c5477e82ab0212068c5bc818d039d317e46187ab183f2f940658cd096eb03041d5860f00fa) (q (ReplayFast.packedGroup 6 0x45a5d4c671126221525cfcb9f17762ef44a88bbe973f2e7c4ae895517c92e7e5ef895317c12e665f1895d17cd26e615f80df13721e0a5c8c0b50b1e26425bcc6e71f4a47ac74284f08dd31ba436a8da096eb14340188ee70eca1b447614b6d867a33c2598c04d0d052b8e1df83bd24851e2e7e982cf058a2f0c81d90f9156e00f414280570055186e13e82428c33147c38844318cf240f216bc6ef0f763f0a126c03125b508b696488f082df10c428586ef1e6e18643f68131045a186c022816f049a2b8c7f4424d82de10c430c87ed0a160d644cf416f845a142c30c87e908621fb4377817102de3cdc3e087c5049a0d4c1ac8b3105ae1e443c5827b00161b74363852309892cc6241821b0915093630d8045086218643f681311e6e0934571c5650b92143c3c4c1691f923022126c7c1045a186428587e90dde05c40b78f370016148c26291a0845b142c30c87e908621fb4377817102de3cdc48a892706b209349648c0711e2002c2628b6300a6146c43188551b1a0ddc6c5895912ae361c1168d8886ef1f143c7878904a21b1c36e827a849b10c430c87ed0a16249c1ac813102de3cdc61789d309a209343e0878d0f1e002c7c285231e4909362858927086218643f68359026230bc4e987231e86273c0ee80450dde05c479b837715c60dc44318249049a1e7c6ae90ad0a1e3022571c23518ea39f4035803114750dde285892706ee10c430c87ed06b204c461787231f4e28440ee892511f608740fc82190c62190c0c9829105761e6422c85a50a9a39f230cc4310a160ddc0b78f370d9a3c2430c91db1f5e3dc40ee8a6511922cc4571891510ae21ec47c849519aa086c70c4b318f821f1455b4ae38e461bbc829879d0a9e159415d85c91fd616dc28790728c3310c478480450e46142c377837702e23cdc0988619133e0d640ee8c2f13a6273c4cc8f771c7e01ac57190530f3a153c8424ae39e6e05c4285843106ee18644cf83591e1204c461789cf14421f6c57189148c331f043e1887b115218645988f6b056a159459cc5c91fdd2cc61a987c30fb604c47848c2f139e2884571c5b719c918663e1887b1e121c8c30c8925124e1e3c1ac81dd0522353464146198f861f6c39186ef10d221ac3f98ae31ed61e9430c85b716712b8e2b285690bc52ade7d78f7106da45fa521cfaf18912786439887b0d3242aa218c9e10aca153c285843106ee3cdc287899f021e15ec2c48a2d143a3b9c01c81b519b92786218850b1ed524ee45f89828e0f1c1c8c4489988020572218cf37072a142c2188259113223c4344813106ee27842e08b63185e24ec4e949e19276274c9278112927706dc2688ee70072047c77548f182621724025816913a6273c7a18f7706221a9c33f489988623cca379c01702b910c61ca850b02e205bc79b8723086217042e48d5d16c6007c020805503ba1bcc7d783bf1e6223c426287230a161bbc1bb817102de3cdc2b2800b21961b7c8b3823d11320a32495c5b7194d23c639186ef1d8e1b7436b836521f20a3417688ef8aca1e7a379c6ef02620d641b88163139e3e9c7bb8a1119d21fa46cd8f531eb110c61ca83771e6e186c379843106b2493c8eb89d30d4e3d0c33f85648863153c0ee80450e460e542b2850f021e28b451a8a0313763e8c0b28167001e0d4c60e80e31d8e0c7c21888c907da0a4c14d85f28de7002c286861b03ba1c8c1ca850b0dde0ddc0b8816f1e6e459c46386f306b2493c8eb8fa70d5628445138de7007206d403c811f119b163405b46f38e461bbc8b38495001607741df83bd0de6131428d8f0d11321e943cf89250f8a166c0fc84bb170631840678c929133125446382c521f212ec36e88a910f623c470c46f39f5e1c8c3779167092a002c37982c50976148c3e090cb20a6132458d89250bc51bce377800b0f3e1c34291461b8e46142c377816f1e6e3f4c603800b0f3e1c3429181128a170ddc0b8816f1e6e172c30d88990de6233426286f10aca23bc79986071d8e0de412480550a161f4439191a1077e1e7c33891ac91df186c1d988988c0f21dc3ea85b70c0e290c89548cd9e6e186c44c86f30b961b9c3478f43154a233479b861b113223bc379868f146a3e8c2e58ee1007e059c0ea83b303ba045c7e9810091df1bcc3478f43154a28d47d186e70b9624ec60388ef1dc2059c0ee83b291df172c466cf5706c20eca458c50f0ac9226630d903b1e6e172c1bb87ed1132143449d856500961b9c2708a2d1e86189455291811e99226630d87ed0faa3cdc43b903b0b960ddc2db8607148228fc2688a210c4a3b9c801917519ca047c29a86990aca1f0c2d247eda0761f4419e8c488c373cdc2e5837702621f841af861b0016143444c87ed062122664fc89fb09a23dd4773816702d2047c0ea8041008a35ea3f6cf370c36002c286837706be04c42e58395259201140b489d309a23b9c73e82b48c37186c2b2462594423ddc18f8625079a1b3443b87d51f7a232440747eb8e4643e43d24751836e12cc3a4c8df083d1a562e5836125b10dde79b816f049e0ddc34a86f38a1a143c2b2893a8d2b16dc3de85cb10ee181c51e8a411fb6434c2688e810d1e159400585050a3623ec8018edb0a6a0d841af90e68d1f012c4664377849e1c5c79b83770b92012c3de850f0b6e1a3c51e8a3f1fb628842778c090d3a) (ReplayFast.packedGroup 6 0x1f2c5cd81070b26241486d82bf05423bf46238c5f0a5215242a2857500d6131463f875d181e2354474849503a6322c40c86c709f6316c147839503ba011491b41d38f962e6c2c9890521b60afc0e982e31a9e255c6a941d3892a1f2c5cd8593120a074c4ab8e169917386c1718d54981f09d413888a110ea303a63fc27504e21b643a988a110ea41da623cb89020e164c86d8c75098a1bd46234c758aea150462fc00d0b51311e86d82bf120a164c5cd8efd0542311c60f827104c6161c2ee81dd003e3cec14782e318be1adc7ac83711e660ef424a81f91941317e77e875f0eba1b1c2948659116a23cc3f98ff0988f1b643af85290aea30de2629262983f09d4138887b1152303e7478e8b1aaa25741718e1a97370a8477e90db126a2e6c1738c0f0cea24cc3208645117622bc2ba828f0eba007c36c81dd03f242b42c3885510f6307a607cb9b05ce24d45c481070b260a8477e90db181e24cc45d88af065e0a3c3ae876100d6007c01286c90a6a169c018850d09b6287c51484d11fb630d48568ef9008a357431988631f9e3dc2607cb9b05ce0b8c49a8b89020e164c77e90db04ea09c433c8c0f0aaa03342d384c50dea3be43fc887b1152307e2db8cc4981f19e486d81dd192632ec4ae8cbc973724d486d82bf05423bf479d828b117624cc33c86750ce242b42aa81dd18c92e262c9890521b60afc1508efd173224d45c48f3b051622ec49986750ce242b42aa8d391e962e6a5c4c2bf120a2e6449a82e505c60b9c5cf88af126619e433a8671181e125c24a822f080e0a3c00f90ad0aaa2e242168bae981f07745c14b99981e0b9417182e717322f02607cd4f17460bcc1778d5312ba34aa2c9c90521b60afc1508efd00fa303c60f8c370db2311c5d182f30b261d7a623c2a11dfa436c1738c310ebd30de13a8271115221ec5f582e51aa9303e03e82a11dfa436c13a82710cd624cc60788af05160b9c3ae87610db215e42c585b7115221ec05f85551cad307e083890505423bf486d8c4702121a443e58c31186e1d8460f81ff05c622d41454c47820e0a8486d8779065e0b8c1738c1f0a921d8420380ba986f01f415090db04ea09c46188d63115221ec72880971a1530c603e85790b1602fc2aa850f1c51307e482849501da307c3368c31065e152405d819503de085a618c1090126085c6144c1f920a12540768efd0c16328434880cd1bf615e43b081ff1bde22d404b832e981f22ec9384c0599b6024c6024bb18cea24ca10cc6790cee1e820e9c2a11dfa436c24a81dd1932074c0c98195051d074e24a90db0542077464c8bb10f7e2fec86d81d317620b1410c82f4976312544828bb11c21074e24a83e30346308486d8efd03b6074c64c81ef0c52073a5fdc72304c609c413982751d4d2f8e02291dc97c309d4139827105363aba5eac62912612f2e1298677201a0a425e3ca351f46059a5dac1bb22692ea618f80ee94af0cdc41246f980aa1be428349f1894606ec11749bf806616fc19287db1186470a452c01101c520ee46487150e761984149828d049645ba414cecf05a243723b7cecf052206441ca87e10262499a37fc89722f91a2e3728ee9232519ce15f8770872701f444b83928cc31b3446491068b0712cc4c1451783ba37721c9c4a5131109fe149829b0746088676782888397218c573415590123b9a07ac145063e0cac7e3930281af04ac9888a351f46139c4fa8f6e815b2efc03e8e0f015a3cdc1028c270c3a03d2056c0ad0015021e28b84e90c96427c03280870d16045a043c64b00ca13a484f80d70726061404340d781ae088461340d78b0637e40aa8d2901ae072c64f41558016163c6f6811f013233cc09284e90c96427c38780651bf2385413e827f02aa359411c838d21f209ec3b785550df2092c70e8ef90a1214fc42a88a505b9192e2c4859b0015145e005857d158507c62a7859b0f7a155405f41cb9bf234a40678219177d055618f819b1b7e0f3c20f40f59c32055c6b28e03100e03be765882880b301645df8063033604ac0eb804502fa327c1038393070a062c4ed8e191b2a07c480586730cf2059441d886a810f01f430e859b213d016603e8e0f0402327c0c5808700b237e40678d291bf207c40e586730cf211e47038e1d1b2a210c435861d1bc6138c3ff408780fa383c100812b010e1704309808f0a9e159c60386e500962fea043ce031c0e021c30e808f176a159a043ce071c0601f470c861f00ce05f41c583851aca3654403883b0fd220a202cc00d1c06378c03e8e0f099637b42bd857d1c2a427c5df80ad0b7e225c4a380591c3a08141008675184e327c0c581f1010d02b603e8e0f164a3cdc1028201184e327c0a88155031619dc0f880ef01ea00aa02ccde31e6e01f47078e15213e1bfc30a8e031c0e192c330868114aa295c4f889bf1752145c02c8bbf043215f408f8c9f1bf2077427180ad14a5145e28b8bb58b7e174c7e34ba99bc6023c08b8c07177e1ebc02c810c810f01f47078205184e062c32d80870a922ea40478c070af61eac70a4ba980fa18742c6909e886324bc42b8d9510a222ec5d48e0702c20d642188c9e976319e40fc4bab9b2a0584703492f91762ea47038931125e19d433c8df9193e2eac5df80cd16c6023c2e3861c975722ec49886791756076464f4bab917624c433c8c9f03ba))) (q (q (ReplayFast.packedGroup 6 0x26602082e505c6080424b849506f2080424a849703a6010417282e305ce02643d581bf08be406449988af0a7e17a44aa852d1b8a33fc2168217196517a624b8dd7085a10a46688db5042e3bec743895b1d19117e17382e50c6a19ac33a854d0b4908060e9804105ca0b8c17380990f5633bc5de8093012e0b0c6118deb0cb6080449986790cea326c0668df4840319042a640998f56117c5de809907a606ec1009019126636f445c8c76840319e43358c9b0402382a1e9c8c71c2a22bc32e88f48133117c6778c23213617a480c809907a636f22f4c6790cd619d464d822f03b635ea22fc497092a16441bcc0990cf219ac1174099a03224cc4578420808324140e987ab0082026417282e305c20b9c7278be71a0e385c04b859101750266020890503a61eac1bc85e908be026405d85910bf60afc6a982f11a5517ee03a8ebf0a1e43fc71c82f11bc9117e48281d30f560bb41748e170443125414e409988be074c3d589050bd217ec15f8ecf051218745ca873701320a6c110461d920a074c3d58097012a341c60082f110061604681849512aa101c68645fb99b6025c5d145e982320bcc15f8d5284432fb45d18b7b057e101c110445f808224140e987ab1a6a393c15f82f105da0bcc4018ecf1bde33f45e68e49051212544aa80931ca6101c61e4379808224140e987ab00fa0de417882ed05e6117c2f48cfd1c9234d46f78bcd01260a6c2158955187a37242038e528bd3117c29f81d28b0303b404b8bc088bf074c3d5890500820de417982ed05e202ec2c88def1a560afc2c0845e8b23125c24a81ba8b03160429f807515fa005c07f437980fa354c15f811903d316a400685a4808324140e987ab0e2a0de415d82bf1d9e046440585910a1a15dc2c680ff008218748778ba1117e196470b911105d2426c14491230821010608c8ecf0aee03fc02087ab1016163474488890202143475f86e50a6a1c5433e92390b9207a45168a351cfe0ed47d185e90f0a1ce4187816510b604c4763459183a60de415f811905763b3c75f86e5101614d448287ab0e2a023c2a7857b0efa3a2471c8a79076a1ce42c885fb1ce91ce687788bf0e71164629a8ecf1d7e1b9438a89050f56153c3be8a79076a1e1453d8fb526223f1a1bcc90503a61eac13882631282354c2c8858d0af6353c04788191a7e15544ac87ff06f20d8468749598bf635124a0c90503a61eac17282e305ce2f9c70b84971282202c2bc8e65043a03346694941920a0b8c0e987ab05ce385c24a84970a6a256417187ab05ce385c744895505c20b944a082c292b324140e987ab05ce0b8c70b8e8912aa14d438a854f0f0629e41da87398d9e1ce24a0c7ab1d221c5473285a70aaa143477c9111183e1b3c03c927523323af240ccd3105ce38e23e5cc3110151efe4a88e1c8f2b152462f45958b2a251c4a48bba8b2b2f7c4a58bbc8b2744ec2c98e13128e38322c9c9431282382a1b9cef90ffd08261048d2312ae3492104c95b12b2352a0e9c1d3058a3bf42ca841505421efc2c982091e762fec86d87950cf219d4338837312491e5677e828b117624c4377879f0a9e1594024863e8cef049425782f48c7f01ac0ee92fb136a45ca2cac59305423bf40e982c50516082445d828d0106009c79d87bf21b60f042ca863f0cea1e542be89311e1a450c3a988c503ba07e45c7463f858a0a2c45d879f0c171bbc49886790ce20dce138826306e516561508efd03a60b14145820911760a34041849517f61efc86d87610ebe07fc35986290cba19543cf800d0b520bbc09281a303b607bc5f8459385423bf40e982c50516082445d8bfb0f7e436c083810905ea12bc2c9875f03fe1acc3488c5f0f3d164e1508efd03a60b145fd90db02121efc08382f5095e09c4135854502de06947fb85930eba1b6446283510656302a2c9c1d317f6436c2a2810905420b143df810705ea12bc77e828b041222ec14680830782009c79d827104c61d4c47980e720ba24c43ca86790ce20dce76c837906c20774640420985423bf40e982c5051a020c5fd87bf21b61e743d092e30dc21bbc378875f12020dcc104860b0af2164a1b9c1d31dfa1efc162879d0dde2404150827504e2098c6538415114221d41b98d688413153c2be856915a208240b781a50b29182e1508efd03a60b143df92e30eba1d7c32c879d0dde24043d0828d01062fec86d81070196042417a8569095e05bc0d28ff703f22fe22c9c2a11dfa074c16287bf25c61d743af86590f3a1bbc480828d01062fec86d8b99181e042460288e903a205ba0e9d0db057e24142c98b89020e2e6c3e5860b0b4a169c2a48109188e12540e98c8b103219dc171863f1df1311e86d85a705423bf46538c1f095e3be440c85551be5206686d85a70a1a19dc77c855514fa397c4ae8dfa8cef3bf4138913d183e43fc61b460b8f962e6c2c9890521b60afc40c86770c1631fc6238c8b03a612bc70b89571c2131fe5cd90db103219dc3058b890f96041c2c9890505423bf42468495045e06dc63f8ca78db23a7a63fc5bf03ba3322623cb9b21b6206433b860b120a311c2578c5b83ba3282623c8190c6e18a45cd890521b60afc62388f3118a355c1718e1c988f206433b8b9b21b6241415f803f188e3f1c2b1850f1bca0b8c6984c4784e2098c1bc836103ba321240cc54f1712) (ReplayFast.packedGroup 6 0x29ec5418fb5142a46bc0b090a481f303e425741c98a92125c24a81c881f315ac2a78a85120a3ac42a4832f1ece1de41ca9019017603e42c88ca108aa0fec509833f0441060e2578a85120a01d475885490082023c28681830f4e1c342ca81d5065e3d9c3bc8efd059a0e5405d80b90b2200ec01a80390806115413d869f0d56284440489f71e22235c36c82550b3a3f72201c50d08aa100c508869d0dca20247888ef88b2b3ac42a48ff31ef908762e48cca83071524759807d011e3ac42ca910b00ce060c10e91030b3116562a48eb3095e24147588497044201f4758854923fa0adc2dc82eb01761d841f084111c0914b67f980b6895f15243de8c071d6601f43778505124219ac75885a319d6019c25785230dde301c3de8505124215247598eb10b461c5c03a870918561d6c15b865511e60f84977821d030112be03e807515ce177c2cc910102fe087222fc7e916d910f69648310886316fc88b442d811e3f4c767844486f31fa436b88871e790bd61ca839721890ba64fd8f75185d064e0fc8ea303260a42173c6031f820592172c04105930e3c25d42af807201e477e887d065e095453f86c9072a4c54793422190fa3d9c19786d90ec202ec45a865d11e5074e012828e8243478406f411d86b204c43ed92c708b1046650a8a3481cb479c0b74095892e05ba020c0950082074c3e280e5023a048408c8569055e0b245fd829d058a1c8c764822117960a2c17a837903b6067c0848b7d07fa0fec3998bf6859301045fd8041012a039408e8121023215e40b784970f8a0b24377810905ca0b8c5c942e58b2a2f02164c2af0082025408c8565023a15dc2bc855f0f8a074c13a827112020b2417283470a9a196407786150ba63a0a172c901055e047402080950242039413a8271114221d45f5810904410b2645388790a1e38ea157c041012a039408c8565009204742a785350f8a074c13182c517f61c8c5f0806b0f3a1bbc15784e1146a26ec558816e855f00bc0d28201814626947ed84e082431f14172857d0f410476020809501ca1f140e9811d05de0b9409081250f42076c3918bcb0a7e080208ec0410f8a046462f8119023a125403e8041012a03942b280490a9e1f140e982e705360abc07682e30e460a343ce801f16f21bba157c07d012a010413a827105d20b84391879d0dde240445388791c35047608e804104430a741628430840332e465989491921047603e8041023215a404a80e50f8a074c0ed869b0c62195c32a81ef023a04245c383790e622e3a08ec2af0175046602080950f8a09d4139827104d643e43d040e58f8a0b2460387a0812b01043e2811d02320aec07280950e460a34767879f003e182a08ec11905760254020871f11760a2a08cc04117f6074c020809501ca0464216843d023a10c4463829b0442336208ec11d0f8a04942d284310402231c14d8cd8823b047405d443d885a046404a804103a6098c391828b0a5a117c5f084af080e10f439b87330f8a34ca21ec43d1a5114b6391828b17f6196c3e28677118e0a6c8918cd888bf10b408c80e5012a10f466b82ef05e208a42d2443d80821254218c7c50ced10b602082c487c714d4367803309b6137c28685b900fa169a179c81f0d8d08667d78ab28233010413a827304e209ac87c8497012a01040e9826305e6335c5f087c505ea04640ed87231d92318410c81ee85e7039402082f105e62f4c391879e85e70b9c0e982f105de039402083e10b4a0f8c179854c87c718d42a643e1a50601f2175c547038e02ea072c1d3012a0bac17780410f2619d43cc878d051a039404183e307c204942be81db03de324439a8c9a87c30f8417543e385de17fc1f0c49702490bae02087930cea1e643c6809503a60bd46038bfb05160a3403588bb01060bac1f186770a7e0f821f1c1db02122e1c0f783790e6a2df2175c04117f601ac17a81d30a6a0bac1f0867707fa076c08481ef16fa1ccc5c743e1872a01045fd848d03a6231c14d83e302de00bc0d291bb01450bae0e983790cee446c175437983b604240f78b8c85d7231c14d8d0485cf01045fd4095808202541738bfa844322bc88d4095812a088417082e905da0bac02081d304ea09ac6928b011a4608244a88d271a5222bc1bc83e10b4a196447a829c87c315a4343893110a10de636f881e85cf0b9c14e42f38c821c8449886ef0f3d0b9e04a82e105da0bac02081d30e460b9c45788f911ea2f4c32c879f007e16a2173c04103a6231c04a822105c20ba417682eb04ea09c484f8b9f05ce15a4603855f086236fc21e8d9510ae2284498803f0c5e15342d442e78e461e7c6fc86ef019e24bc784409584420b8417482ed05d601040e9866b053a0a7c39188c7040234a45df80950f3e37e437780cf126222ec7844095980e15e406581091bda327c04a8217184d08064578afe813340ec7de8c4880830264110809905d20bb402081d30f560a744638e15115e23d43148932813301040e987ab0132080417386790cea0bcc15f811902010bce17982ef05e2222463642f39a4a318468f82f3020203345cb42e781320b9c0204201813201040e98497024a0804173d019126622e41454201892e123449a86370cf219ac33a8671045e040415f81bf12b625540ee8b7f18e231bc6348fb11f8e17bc1f041bf82022e7463580cd1a71)) (q (ReplayFast.packedGroup 6 0x3ac43618395194a02ec00b819b1d9a0fba254c37b0552125407c86cd11861eac48284a91c020e0457482bb057e14342a78eb100ea03fc144801721360e546528afd033629bc53a8a710a6a20245058ac509ae0fbc4038960895303e43d5890509510dee15480f90d9a1eac48282931abe29ac6d9837b09531b9421485670a9e47321bdc2a9092a03e43d5890511861b341498d5f14e22b144b0887b14d601e4537880913ae36cc09080411c020e0457482bb057e143428f85210a9e3ac407f8ffd11ae2adc0288bc305062722154cfe7095e0aa407c84a906f6380415d82bf1d6201d482c8ebf1dee0a2481992cb1e650dee2a780f911861eac482812114f236cc1da8abf0f0a14d41bd896110f60dcc2aa9254895312bc154890501f22ba45408a791eda0ed407084a8895f0aa407c87ab120a1b94214854f0ace07747f389b9020e473407c8a79076a12a603c87850a6a02e2214c6e50d4e03e438a812106e616dc6728429152e0a4c53891ec885303e446187ab120a2a5443d8ce50a6a28841bd8ac112c10aa607c802d007216fc1578535002e230c3d5890502423f9c1bd82a9143e28746d989d71582258443d858708521b9470042a9807216fc00b80f90d9a048446b850d05521b8435386e50b0e304c762812b1aba33940ee922a85533f9c07c802d007216fc157853500361b3438a812100820e0453d89c508863ebc79982a9063a092487180bb05b63ac2221c235143110a601c82bb24be0aa21c0c9051c022ba415f91d886f7125c2c89194855f1b3486c8784824303e44808121091a125c24a859106f61b8c49a871507020abc21584290d9e16fc43a87d5118641e44068a910aae3ccc586442b823e3bda214c3610e2a1b8c00d86cf12e63f9c11a87e1025a1ac44fc8e9c855f0e041bd86e30242164424a848d01f210ac21482af14f627dc5238a770886006c4b98fe70fc204b474e44438242125c08f84951ded0e060908497023e125401c8ef686f7048424b850b024212541b08901080a48343918dad0fc239f47c48f77141e494219fc80f237e3caa090c12101f20d841bd81dd067d0dee1bd812112021a545548a1503ba331a1bdc12103ba0d841c08121120203e419f8cc71422291c42485d306f50e061b0887907020dea201c07d0c3d0e060908049120203e40ee85d3067e331c5088fa71f6a05b409590bc86f7048448080f91df2077419f80450aca294c1b0800b0b82331c095920714210cfe48082bf055e2a0c50a836108ad08a677c8e7d14a617048eb42178a1a187a090c90101f201d40908395042e08a41ad92c9072e1b8c7f3828905760abc5418a1508ae07540c0854f1b0908a60908395042e01d4758890101f20cfc43a87d511861b34114880d101e0c7c2df803920761b14624422994422b041148fd30f56258219fc121072a01d475889010fda0d8419f85670b323afc04781d505763be422b8b430d290cfe1ca821700ea03e41b093110096174c0958a351f6a3e8c53d816d03aa110c0c082af180d085e480802100a61b9c9888f450ba63d0c5528dd90fa20c74624838120fd048603a8eb101f204845098a49042e0aec7e982af8dc6380210bca111f6a4c4475f412180ea3ac448080f902420aec75f86e706c24c442298fb503aa29ec10b81008243240409042299d7e28b498842178a9e2ba460341c98ba63fea090c36108a103e610b81c900ea3ac409080f9120215249788f670ef23bf4166822115fa1e9c3e3801d0072238c11488750faa231419586d1095108a63e8881b0df6044a10bc1c900ea048407c854923fa0adc9788efd11c634ea0e4c2ad01f20d840e441f18d8244ba0e4c54903e2085c38b87bd03920884897421783e2048407c8901151a114450889f70a92010449a80791ece1de477e80b905b600e4132824906f6365c25d912e83e303e408f81f1126a2ab20f8c107024203e44808a8d08a2284c4cc811f03b6037c0f8854f03921c5c07c8549065e3d9c89783bf10fa07fc5ea868483930abc1974121892e047c0e440f981f22a3410b8107023e125c0ed8229055a0cfc4828121098a1bd408e825a867f0cbc11482af8f7a152403c8f6710fa1d8436486d9117e22d4555803912fa063c4c84121920a15540904229865e0efc77e912f0ef23d9c03c822901f2085c08f81db092e046c2a481f715de0abc8b78265049605f452f42af9dfa3ebc02086ef0f7a0b3c6d086e90ec207fc36d827b0cba305c5e14255806604ac4c94229842e047c02092d0842f03e454681dd04aa1ef438b86ef0392152420182af11f6414c2b48f6701761e5432b800d00fa1a6c2878229042e323a157c1c9067e03e4201804904aa1ef42a48a13141a266455f84af0a9e038c1578dae895f1ef40e485490b4a3cb403e867b12d221ec4b1440384aa1ef438b86ef03921524262856520a6168c2d288fb1df219ec19f914310f628344b48abf12c509560e480f90a9201044828403057e00b400d801d007212bc12a8f67001e02ec19787791dfa066c1ca82db08aa1bdc1248a110ff227142df896d029912be01c8017215a011419f812b0b82484c50844038a9228aa19fc2ad08a9095615f80490aaa0ab491b418396a2038a07cceb1039212bc54280750a92060c2a7856701f23d9c05c8255055f088415742559dfa1b9448287a70f06) (ReplayFast.packedGroup 6 0x19f4006856501f2143c26084d5007212bc819899109d2094c65444d58aca1b3c81a44c1829e0c3c33e8497001a01042bc92d11bbd0c3e0a7813f180e159407c811f0d9e077481a84ae84bb006c12e414f801a01f409f8c07024203e4020814f023e162424b81db061e231c25f81f71932327c64d895711f23f1c64e430f827e301c0a7811f03b6125c083854f1b5a037c4cc8a13241a39f4916414f827e048426085e90bae15a46758723061e3f9c175814e861f04fc3918079180e048426085e909aa03e4367807d19d61254463830f0bde274c53885250526433414683bf077a1e4492185470b5114963528ee50e7614d43d385a889831354353813f180e12bc29285c1098239f42fdc35923ad130609f872301f2231c24a81dd02421bbc020816f178607dc2608aef193e3c3447c86dd0dae389c76344d589aa149425785e98a4a03e43678121027e100c7e388c30b7e4be4906452580fa048409f8c070a4a17a473e81310be71cac30f45e9827e1c8c0ee80f9118e125403e81210dde01040b78bc303ee13045778c9f1e1a23e440f861e8a4b04fc603812103ba03e446384950d9e1bbc39185ef1f5e17a44e78fa714062884508852506563f1c4188f1511f60d4c66345258e4601e437785250f323e14517828c8a4b20c443385bf0a4917be0ee8e7d06b2263c19089d71eee280450783ed089e0a4c2f945e9825604fc60380f9118e125409080411f5e165425d85a31f8e23e42df8e028b474bdc78a4595912a4c0226ac121027e301c02285650a9e1bbc07c80410b8213c40ee8a351f46493c3918faf241a1254463830f02de2f0c0fb84c115de327c36388f9104630740b3430f827e301c2e081dd008a04ac0b242e7924221a209fc12101f21c543d582e7061e0afc7008a7b150236cc7da8f6d09aa16542a780e10b4604fc2e090a50bb904fe07c830f05ce0afc70084d5024204fc38a87ab1b6616542a78a811eda038401f85910b471b3c2438a371fcd165626a82e701f20c3c15f8e0114f63ed47d38121008a04fc020859506e6142c0ee812b02c605946ae91c100aa013c7af851b1e5d16560228555186a13c428685c10a1e164603e91448a1704b402281dd06b2058a26ac2e701f20c3c15f8e0114f63e9c3d58121008213542a7855506e6002c262851b0e5210ac16d80790496297c6ae924e89ab03e4367803905ce0c3c15f8e0115023db407084d489af1b3c59a43139f8e1642187c11305ce048409f80f900820c3c4018729110e1c341c0808f14f6153c7da90a50cfe2012187c1131d620b9c09f8121061e135c33f8fc70a160c4c2c8c6eb0dae1862285c0f90d9e00e417384d594ce12ba189ceb1061e13547d38809027e044c17384d70cfe01f407c86cf00720c4c02587ab00820aec2578ca514d636cc1c0850d007e148475a888909b605dc002816304f60d6419d8c1c895f00e425744d581f21b3c01c8a6f09a9135e07c86cf007228b41da84d5994a12be8198eea861f044c02580751d620b9c09f80f90f562414090837b011e14342548a6f14f6380415d888901fe005c01084af24723f2418744af827e03e403e85a50d9e0f8c6528a1f1dee25cc8058359211d12a64048fb507c648e403e85a486f7153c01f8ae914f61b3c2698fb506f510a640290a48627044c173813f120a048407c83130a9e00fc5748a7b1f6a19fc1bdd0a500fa49aa189c05100ea3ac416680fe85cf1b940898121027e0c4c37280f90f560104214854f05ce015416d842b0e52146c8e0837a8857077415f890518da354c33c8e3703f10dee02086e505ce015416d801f002e10a42a7812103ba0afc022813f06261a7407c842b001600cc09585b902ca274c4e78fa709a229c44e18a1109be371c29a837b0336264408f82271fcd10ae3d5851b09f21ca46a442e78852153c09086e503ba011409f8313098a1b8434e8d5d0a0e143425482e702523f12173c69d02421b9409f8313008a07742148d5d0dc2153c283850d075212a402080f90a361ca415f84c50d5224140b289d31f4e26645388a1105ce12bc311806914be0d642808f0b085512be34e81210dca04fc189804503ba10a46ae86e10a9e141c28683a909520afc35380f90f561c5400184d51b761cf4652829320660964550849d13390b9e0b289d31332134426e84d705ce000c29a867b1b7616921d4c033025616e41d48164895300e4788812b23ee287a214c12103ba0afc022813f062603e43d589050f0626e453d8a8114f22a0c0838fa71eda0ed450a80e3001e0dec6ae8d3686f71a7409f890501f2005c0108ca512e63bdc1ac850086271b94154c07d1f8e06e677c85dd0c3d04fe07c87ab120a048446186cd055212542548a791b660ed455f896110e621ec03c813f0dca10a42b191930b0e177400b81b9107504fe154849501f21eac48288c3095236cc55f896110f62a047b68121027e0c4c070854f0aaa0dca189c4af01f20aa42548a79076a01e43c2853514f627141bd86cd14ce02ec00b802d003a00e40cd8ecd0b7e3d2209fc4af01f20aa42548a79076a01e424a890511861e1429a8a83142a280c53d89f706f61b340908eb11ffa299c05d8faf002e006c00e803b0072066c8228ecd027e0c4c1f744af81f20aa42548a79076a01e43c2853514060dec24a86cd11860aec15f8ed30512)))) (q (q (q (ReplayFast.packedGroup 6 0x43520f7c7190c8218f431b910f0db2084c0f78c3684271fc488e41ef86f243da030c08f0a1a1fc4320863d0c6e04f42ac81ef221e19a46d18fc70e1e16e42f185230b9201845a68b3083df3b3c02c808f0a1a3b9c50f900b0d9e1904317854d0ab20d64095804103de075410984b5250a2b9a109c07d1d6e147c7e385a502da1ca42e08d7283df023c3678041020203f402984b500fa147c7e987290b490656019808f0a1a01d425a85b915ce166426e85c103aa0edc50f418f91d6197a0a7c5b9261504fe01d836482430d4c0ee844e81f323e481d87ed067a084c0ae40b18d9a14d4456900280b3053c03c8059016203ce7f3820a816301640ca80f9008212544638253097e02c447c8087015902c60ca814f00b2002c290851f027e048402087e91f8e02a405880f30dba0d240fa40f3801600e439180790dde1fac87c89211f0a1e7c0c7864b119902c60ca805902ed02a622f8bc31d8e1b741b6827a80b3065403e813f0e46053c09086ef01f201040f78495118e016400b801b003a00ec01a82790fd23f1c6d086d701e602a405882d50b4a17bc1b28f4f10d20cc41bb40f3827e1c8c0f7805904f20484377801d0fd2368436b80350076006c07c88c7092a065402090cd01e6448c45a88230c620f047a740f38e4601e414680350dde00743f48da1233e37348668fc700fa03cc985878f0712427a13cc0f90d9e00ec00e88c7092a048409f86ef008223e42df92f91e1a1b7c13c84bb1c0503ce37787e9261603cc43442138cba448a02cc0f903de231c24a819500fa053c09f80590d9a0cac2df821303360b9c1c2829301660fd42d08a050a1a202446b438580f2433405c83950a6a0fbc019877514090b9e02c85bf03de03e447c88c7092a010408f84bf1c05084e0f780f900b223e4463849500f201041c28293042602dc08f84bf0342309a109c5bf06561b3429a8d2f232d016609082131f5e03e40f788c7032a01f409f872300f2053c67586ef00823f1c095805905260a9417383e1023e02dc2a383fb0f3e169c8298313059e148449289211e5e0d94828831887f714d4367837300961e9c2c68743011e29ac0ee900b07ef3e342d143e1842606540908fc700b20b9c0f7849500fa01e40a7804103b212fc0d08c17184230940fb89571d62023c4668c2285cf0a941498121029e06541b9804b1f5e03e40f788c7092a01f409f872319d61bbc020819b015602cc2d085a50a3e14841b282e710da21a42e0878f1f0a06341ca924307e206f42198a0080b304840ca8fc7027e084c07c81ef118e125403e872300f233ac3778041219a0a341de83bf1fa60e1402c81bd2246490c2ca883109761e3c84f4059892a010425f8e9500b10e161098079027e03e44c880b50a8e356408f421381f207bc463849500f204fc73e812d06420d6418489d714020fbc1f6819b0342483a0f7c195027e1c8c09080f9241a36ac73e81ef22aa3f1c109840707fe03ba109cfc70e4636ac1d88fe71d9201f403c8ceb13222e442a3915283df04fc3918dab076201e47f3828d1d9248340ca8ceb02421bbc07c801d006a1b3c0f787e91f8e36848cf834101de23ac92183851e2907be09f80f9118616fc97c4195827e1c8c03c814f02421bbc07c8195080a48347f38dab051a082c10981ef091a0fec1fb83fd07c23bac05d801d006a14d44df87e91b42467c44580ee87c3041c08f81db24d1082e01c90331722002a0f7c0f9032a04fc202920d1fce1b3c01985b903de047c0dd80bb0a6a137c1058a1e83df03e40a7813f032a10149068fe7042616e4019812d0d9e08d4022849703b619f40f7819b041e041c05d853509be287c4c580c71be1084e4ed820ba016142a0f7c20b16e6051a0cac13f0e4601e40a781210dde07bc75882d51fa63c2421c808f02021e7c0ca89250b1a02dc0f9821283df03e4463813f024201040f783e109aa1a442dc858b09760e241c8838305ce23d4077887b1ced162e0f7849501f2162c07c81ef07c21354346811f092a053c2dc8bb91be203340fc8c9489ab03e40f783e1023e125426a82e5045e162c2d8862903f116c607c849503de0f8426a82e50b16047c11785b9118e380c47a863703f1162e2dc88c70c8a18c447a8e0289ab03e40f783e1118e125409f872319d6048402081bd0356135425d838907220e0c173858b0c8e1fcc78a85b10bde0c622c5c7230dde249443485ef1f5d0b9e37787f105cd135607c81ef07c2047c4638495029e13546fc8bbf019a084c64f44d581f207bc1f081ab037a047c24a814f027e048489188f5219a18dc49080b30b4207e40338a9d03ba130664c8ca1128632721f0c8c7092a01040ed867d097e06841f08e0f1842326432e869687c3068402084bf07c2305c6b6866d09810f864ee86570c721a6a0f7c13f0e46053c09086ef01f2002c129867d09aa070c0d781ef07c24bf20f7c041097e076c46384951c1e326447a863703dd135607c8121027e053c39184950016010412984bf09aa076c01c8079016e13a40fb8c9889ab231c37785470b1616347079053124223d2129c13f02dd053e09f825302de04fc60381dd01f2053c09f84d4861f134426b425384a61254006814f027e15942b480f9008212fc33e88c7061e143c6ef84c18caa1a6a187ce0f0af22b0a129c13f180e0c3c0ed8fe7029e) (ReplayFast.packedGroup 6 0x1640af871f12420b3c57d80930d8e01f466782e5057609e40ee805900d6153c07182d5261a26ca172d00725c632e429f87bc85ab153c0ee805900d631cc0718791136a266466992fb1426257480b415f8d521a740ee805900d601143f886410c7a18bc31b82bf0dca0b542a780e3136a26cc4cc92fb261a284c1d6903b02bd0b5615f805900620774035804500820dcc566850d0a36147410e82d502620e1216ac0591cc228a4792421d825616e47308a2909b9018603086f5098a00a40ee863703f21fc4320862f00b2087447d89050e3e15943d281d306e6414c15d853f0a9a2b343e085970d8e32c449f8943129632dc65a8c91103e0e44454421d80c200a40ee863703f2016410e82cf8c8218bc490856504f3074c29f854d19710876392805900621bd426281dd00d601143f88041057e08742a78373159a432c28e8f25143e28a46d986331c020efc55b87f90b6e04ac57b8e60843b0afc0ee805900d601143f886410c7a18bc31b80e3136a26cc4dd899925f62a0c50987870d5a48249868129075a057e24a8ab280c300a40ee863703f2016403580450c8201040af89050aea155415f806115ea319407183b105b626d44d9826704d24bec9868ab682bf0164018802903ba18dc0fc806b008a24840af854f043a17042788fb7145a28d40848fa30c6605bc1df812b040605b457c844115d5087602c802900d618dc0fc81dd02be153c490871f0dde01143f880411ae63d641c380890f7a1e7415d82cf01c60dc44da83bf1f6a22f433f88d900fa125403084bb193207be4a38c9a81131bbc49087f11eb2016403581dd02be003438f86410c5e14fc2a68af3194632e4363850f0e0e20c446186df196e08f447c808882bf248438f86ef00b200c43f886410c5e074c82987a50a7e15343e082cf15e22bcc6568cb901e235cc7ac8caf070e172427183711dce328c50f852123f61e2a078d16500fa32c449f8943196e32d445a885b190e110463d40938c7a18dc2f1821c81131fc40ee83b112421c9445e828b059e0a3c01280f1057602242178945129632346448387115201f2044c7f10e4a0ec449088bd01120774022805901260dc41c38d730982459403e409395da01ac5328c490406105c4d98bf101260362078cc53088210bc62880ed01130e0c1b887b480c300a40ee863703f2190402c806105ce03a449085750aaa0222074c495008232841bc8c84811312540208c9306f231f2030c1dd0c6e07e403580450c5e06940e88ad317f2080c49089b30aaa404a014c0610a9e301c2b3802901d21c643d386e5120a0164767827901121e0c3be82bb1da61aac1488293072a0efc0988359062227e44fd89d71e86193c500867f2366432493240899d9e1fc4030854f180e159c01480e904f216143d380890dca012c48286410c7a18dc53d8db31f6a2afc278867f0b8203c48878fc71b4503c624a88c525822582074c6e5120a03a402c402980c2301c2b386e5120a153c02c802901d32ba453c83b503dd00a63f88061011203c460385670dca012c482854f0c8218f4317863700b201040149313006248bc03e85a9022e03a424b81d905aa12fc1bb40298e32301c2b386e5120a153c3f886370af20b9480c83771d9e0a3c14887570576057c3c3869f0d560f841db831d1ee200a426986c710a6217c30f43e182620d641cb90a10621057e02c89050dca3b3c14882bb092a00c40258a7b150627dc7da89c5142a19fc278815f07c23ff44c7926487c301641db8f71062e069485443b7892a0104716886110ae12ec363909f163e254458e415f825204c40af8ab285cb24143f888bd076212541728e170f7e3842078cc070ace1b9402589050a9e18bc02c8041116a22bc4598031076e235446c922f092a01f41f085a90eb23b4c07884bb07060e2418b8359072e363a078cd2b01e20a3a1f0c0590082045c07580e9097e073c0d18436876f1904317853f0a9a1eac7274379870612ea044c00d00c318dc02c8041011e018430b81170b36163c24b81d903e602240e9890505aa12fc46c860085ab328464c8c9b115e254464f406180b2018404482d506ef3b3c13c42d580b202241bb8fb513ee016404481d3011e1434020811305aa48e428f852106f20e161df8ab686f33ff4932437783a61c6404787f100822844767827905ce084c1ca839705220aec78581d501fa008c02690cb156d0b9e1a9835921e509e638c83b11101084e4828495229a463c22941d38dde09e2044c08f0a1a3b9c4048a6f03de1bbc1094061811e143402c806101123b9c4048a6f03a607bc109c921087107be367853f0e2a1eac4bc873d07621c9476792aa83a71b3c02c86bb0dc21bbc4bc8df68113018409580590062023c286862f03de16fc46b8a1f143a28fc10981d30dde24141738bdb16b647ec0448d3b03a2312a173c6ef0fe218dc430901904a70c5c18f833483a7023c28688d7143e3f6c50e8a3f0426012c16a84ef0b82016412985210a3e01f42df87190fe218dc0208279120a0b9c80c88af03a616341bb86c71fbe23145ac43778f4e235c50f8db30db61d2c1b28ed3062e21b43bf831f10e61aac41041d38b4a0ddc36386db0eae0d940e9831c86ef2d3c5a9895116b10b9e9768b5d0db61b1a16ac6e10dca09e63de89210a09094e43d8b388427464c573887b0b82)) (q (ReplayFast.packedGroup 6 0x153c1bb84df0a6a18043d385850f0629ec54189f7148e49ec04685671d9e143c45591b10ac2065c18043778a9e01642db85bf00fa0c1c2b383770ad615840cb83010c8e3f4455290fb1e86170485241978a8a065a183c06b008a43ac97d89b486030ddc2b583590c8e3f4453b911485ab016416786d1055600c44828fdf0eba14d42bd811909b50b3e48280590db223a47ef85350062085408c84d903da24d416a858d0e5a02fc2aa8e2883db1fa40f6421591d21b647ef857b05a9046628680bf0a1e0852046c0590d421f4c3f087db011a1b6408c88e9059e287c180803103da49bc26f4301811a3bf2167c119011a1f6c16782fd8e2e1ef416ac2ab194d0b3e6d9808d0fb6046447486d90d4e1aac4828efd070a1dfc1558ed283db3cf4167882c82331f843ed808d0cd23bf41cb849500b200c40f689050232143428782150a9e0bf416a812d0602193c86443018d4e1aac5048a8102be4a8c3c342fd8d4e1aac03582bf008a1e1c91b8a7903b6176425e411983da241424a87e100521aac020824f0232023c2b589331bca12ec07883831ad60bf46cc41198d5607b4482824f00b202343ed87e1007e04640188c4505ab0d641cb88f124c904660f68397011a1f6c3f086a700b206940d1811706b2499433f81190425093e15f855515b907b602c8031011a3bf424a87db0db21f8435386ef0f7a450c26281ed0a1a00fc282879f11f60aec7e9804507820b540d1824e85ab011401883970fb61b6435386a1046a0b54180830708a22844507880914060df426d42d580d6188c51d8993142628b416a43c180d60e5c11a812d034a17644c98a2d141e0b564d484ed08aa03360668a4a83db02343f087db2286131402c8031092a010416a850f059207b216ac08d0f7a1f6c36c87e10fa60164020807d1f8e265c16a81a518890b561a18cf0811b1a9c3558059011a12541cb829b118e14fc5138ee30a1a29ac53a8db314160e040af83c0811b023416a80590a7e00c435386ab0d4208d409883ff0f560c0c39e811314d63f6c33f43ff80b200c435386a105fe287c5148fdb0cfe49ec77f42ff8a7e00c426f8ee723d616e434442d580b214fc04686a705fe29ac5378db310123b9c286838102620b5217fc7e10fb63f1c03e86ab0d421d0439e894d12a2254c7068d0107f210246e882ff1af9085e03e821685ab1f843ed8fc70fa6451c02c8031011a1aac35082351d6e0b541ff8417063e10ac0359246885701649648c070612023c4fc850d09a23b9a20bc6ef0a7e00c40a7882709be1ad450f8809131629bc035873d1fa6301c6c943ff8a7e00c445f8ee314d6262c034806b23d10b563f08eb70fb63f1c3e9914700b214fc018808d068e03bc94088bf180e3b8c005818794de05562868154811b1f6c3f086a70d561a8402c808d068e0ffc7e380ef0262061c16a43ff811a1a9c11a813100b200c41ff83032476044a1ffc03100fe01ac022898b143e3b9c8f58688811b016429f80310fb61a9c35586a1046a04b4046818700fe0b5403580450b72482a0c3c8bf00b214fc3d59275222229ac2868db307010236096805905261f6c3f087d30d4e1a8411a81871f8e0b5475b83ff011a105c53d8e0117fa3b4a20bc53f006220244e284df2152053a10bc2171dcd0ffe02c80310d4e14ac4c58a81143e0ebe1c083798a1a3b9a181c05900d60afc02292ad1c010b563f087db1f8e00c43e9823500fe451c0358045248d061e02c853f00620a4c2dc84df1452061c03f806b0605061e02c80310a7e16e426f8a1f1b6624145748e010702153c15d82bf1da63b3c35a844505120b541d7818706f2045c25a85708053191401443fb846a0d6417d92d68783231c51383f10a1a068c00584bd0ac90efe480835b10f2211a1dbc50f0d110ec647a80591b42197432c801d01f214fc0d28ae083a7125446387e903a61bbc5928da0875b00c41c8c53f09bd0de60148933120a1fa40208379072212540e98e1d1652231c77e881b0dea0eb41d888031c22253c70d8fc710b2172470443b183f2316a1d6ce1d1c2e1d6c4a887cb1c210e463f48973066e0e147998021004a2cf418b8a7f1f8e221c42d8d5d0e5239fa1bcc029126624141bc87e9005212540e98397078237021bcc359005224cc48287e905aa0e441c383ad07621b1c37b86f50dd60dc41bc808f0aaa367a1d8c4c5166e143c88f43ad80821aec77e872904d21c2c1b8886887230e1416a8359005224cc48287e91b6e0dc4124842b0226447c2e48e7f10b63cf21c3c0410e1a163439492b2870b1e9c3d58efd1eb50de602087290af63f7a172cefd230d0b563f4888b25b90b3e7e385b9068d09e614d88c719e636fc5928b0884231c5c8a187bd098e13248b641d3808212ec078888b104d057e0d2821081e3010492b4093980e10e2044c2350bb204b44d9801501c627ec21f4061945a287426d40298c6e016401481f903ba0184370809311f6241438f815f0576401c3d2879d0aca1ef429f80f10111057e014863703f2018404989050d52077402c806b008a190431e862f0082057c2a7856501c626d44d992fb04060eb45e18495097605bc0e781a317e1057e38f88fb0d4a1b84320862f03a6414c29f854d0f4e32b40af8ca322224bf449f8cb082bf14342728acd06e5024e35486e103ba01143f886410c5e) (ReplayFast.packedGroup 6 0x114423888731126215c406880f0e52050c6278fb11d2111c621f89d3152e03940958aa5088a1b344618447003211441a984031d6e17042ee816d0dca07741c0808f14f6153c7da90a488a33ebc18b831f25c9111e75b80191f5e11040ee8c2f06a60c5c18f880f10e63e3478a4445920221d41b08849108e17042e986e314a510fe02c84d101f50fee826884886fb0d843738aaf1fc629da19fc56506e50bf6095805909a20de403e8a49005e006443988750c3e3adc2e08edd02d205940d281dd088e4b4c3458e0081f71b3401785bf072103962dd8ce4803303ec00c805901ca023629f89be8033006404640e5811a006404680fb00b2230c38a87ab0a7e44443c2850d14d6002c6d9854f011a1eac07d86cd120a1e0c15f837c811b03ec072808d046a0164018853f137e04c41ac8417009610cc286800b2502301a0afc29b067d03960af871701ca275c5008f61259203ec03f91b282bf1c5c02c803100b201ac11a813101ca011491940fb811a08d402c813106b203ec0af82fd062227ec7bb8a0f07f610fc0358031002910fe0af82fd02620d6407d808d06223ddc50783fb205210de7e98ec087f71ef438b86f10aca379c0ee811282bf03ec1ac808d087e057c1fd86f10aca3bfc022843714a6141c2e0801f249910de07d8131011a0d6402c83fb1dfe011421b43fb887e016407d835902620234025843701f601641fd8441980e023a1fdc02f026208d4035820307f6273c9278aaf0b821fa47e385a2887f04c4046835900b203ec11a8417009610fc005854f180e00c4219806b132626d475284bc887f016411a813101f602341ac8417009610de2868433846a00c47738a1f13ae262c188806b2591105e2b28eff001601ac02280310d9e14fc2868e611452136a07dc359011a016448280190e2a1eac20b80fb136a28445378a7b0866044c035804503ba0afc5838f0b08ae1dfc0db8347091a1a7429f8f92886701640468359120a006438a80fb14f608d421940fb826208d44fb8fb5148e0c3418f842b0dca03ec53187e90d9219fc678442b822601ac0229208882f023411a8059082e29ec215811308671b941c0850d085f1b3c527442b80b200bc03580450a1617644e74417811a0d644828417080e044a20bc13113ee0c3418f8a471f4e1c5411a80fb0dca242c53187e91f8e1b240fa44079f4e0d640988c2e8803134417f42fd872e0bf217fc6cf05fd0ffe03581090346292a1f0c6f111dd0bf600c82fc802b012400a43bf8fd23f1c8a343878e2a2c8a1bec08d046a153c6038567120a1c543d586e51b01006677e801882bf023402c8495053616745f9815e860316dc1804119823205ba180c6d110f6410441b41c18a1a153c005411980b2125c0ed91e72062113a075d1c51025039600c87bd011a0164098835906224b241cb82f500d6011415582bb194e41ec97d89b501c900660468119060204c41ac801913a627e41888113115601143b5801f1aba161a00cc0190d3a046418081c101d6016426889991d8a0aac0898f251da601ac0ee8089838a038a00cc359038203ac00c808920c2287a180c1c101d6023411a80590dca00640448a1f145200bc096832513ae091c155839505ca011489c41c181d60d640e042698aaa038a0e0c39719d2275c7bb8a01141e46cc951914c823303ac1ad86e310ea29dc83c8a9f03820222075c08d023203ac1cb826914220c041ad914d057e4894089430184d22844502811901d619a418089f91e860df21c2c12d21910df61cb8495120a023402c835907c20984025845305760afc769811703aa0404149854f02be12f42764301811a04640758397026248fa134c11901d61b6448289f71f6a291c13480fb0cfe0b3a16ac9331bc90b3e3f48cf1063e3eb2134c08d0cd20d6c423884f077e21cc2e0821580fa065e77c861e82331b8c372866881d723a436c890500b2006410a8a1f02323f6c6d982ab070a3b4c6538783070e071461a808e81130aac04486d911d2085465383870015022602c8019143e00c44eb90d3011a08d4044813106b229dc1888eb7115601a44c54089920a006450f82ab1da61b442688a97141a275c04685b710f6203440988bf063e023409883590a022ae4238831080330b3c4828059008200c436882ab1da6065c16a854f06020df426f80eb00d60064022808880330b3c02c86d1032e010448282ab1da60b54180837d0062137c07588d904d200621e0c1dd023909a62a780590062241402082db04d20994183883710f622a42b189331cf103ae46c88bf05561b4448280590ace15ac9848ecf05ca03ac287893311560ff42c08d71092e3cda1bec54f11b20aac76989050b6e16fc00c837d0ad60b941ac82cd12660ff479b849702ee0dc46cb437d860e016200cc2ab20e20a2c0128019080e2262180c04100b2241416786d105563b4c0cb82d5001a153c01888d709ba16dc183807d11b20aac482856b26120b9449980eb080e38d45e48c33040a3cda16ac2ab0da200c408c88d709b6137400585350b6e3be42908c2b05aa0b94180840106ef1b6c01ec03d04850b562aa8c35009228d44dd90ea832f016416786d105563b4c7648031120a010416a86b70daa1b6c0cb88d709b6137429a85b70c021e9c1bb800b1df2148453e8301a6120b34966419780b21b4401889050232))) (q (q (ReplayFast.packedGroup 6 0x2aa42688a151e16115c22c8fbd036e12341ca841f08361fb43828ec281e3024400c80590aca002c77c8b75206e1a52073c1dd008a016403583610122006415f80e3136a26645238a1307023c2c072c7d114c9024602c802f01ca04ac0af854f012215942b38905057e01ac02281dd087e038c4da8669132624d4078409181ce04ac048818ba622055651a8fa309cd0246166850f00fa039c02c815f0a9e084460389050dca03942b5850d034a1254095802f003200a47d7893301e203d404886d91f8e48a44e08fdb085102460d2802f118a0cac36885bf24ee271c4e284d1140a137c04883f481eb0694095802f05f6271c07a40f18422125402082c9164d039e166804b02be153c0958059005e01ac0ee81550a1e039c48282bf0dca062a073c019087e1f4410880e500821ef40738d7f088a03c41c18318859b012c0af854f0422039400c8059008213ac3e882cd02aa0b5422880e685ab0164166806b02be153c01789050dca093c356910c859b057c2a7804b180e1b942768a351f46016410881a5095a24142b580e5003213ac36c800d092a04ac0208fdd09ce12ec01482d482bf057c02c802f0422069416680e5092e023c28684310dca12b4095927700321f4417280d7863e1b640fa80d71f8d0b9602c802f025608440d28145059b057c047805904220694286849708621b9425685210a3e012c482849501ca006402089c1138e27147ed8a0d09a2281434784ef11ae3bf47678faf1f8e1b6425a839505ca0a4415382cd06ca3cbc18b44b587e20a4c8d78ed302c211521f8c3eb07e20c7c45f8826895b371c8419238892f057c089443182be0844072801900b201fc964849708621d9224bc49701ca057c06b449782be039421b415f8422039400c8041087e1f440af876501ce0554228c4bb01e235fc597415f887e0774022805900d604ac072802f120a0afc0af86690dca15540c5c0e3136a26ec4c98a830d5a1e1a0afc15f03ba011402c8211034a00bc1b0909682bf039421f86d900321f440ee8211092a016402085b91fba12ec073815f02aa3be405f415f834a3f1c1b98da30aaa239c60d8d771925039e072843f0db2077402c8211034a125400c876502aa00a4073815f15de062c56d41558256016401789010dce0552222c07d1f8e265a21fc04500b201ac10881a5025600bc462832b06fb1b442df814d138226844c58a9b0d5e2052108c12b01ca01640178019008208441a98efd14fe34ec20a801f00d20094013804503ba0aec12482db12e61b4421f844508a226d4583847106fa40d47d780e702f21ba497a447196961bc42e085070a1a0ea477c4451825620247d388d702da14342e084e314a511162df81dd008a04ac07189b51682264a21fc01901ca29fc01289731dfa34ec10884150492010416d86d105760774022802700d23ccc1a9812b0a9e1594071837d206a26d47d78fa70dd2423c0bc8ed687f7159c25643f78a1a235a1c0c36110ea1f544808edb108e11143738ef8842304ac07280191e6629fc69d801f004a01140ee8973063a1af47d7890110ea0d841be85090b820fea0c3c5450c8d057e0d286d901ce084456d862903a1053e3e387031c2e386c43c895700fa38420a1c6a50d56211a072c14f14de2024535900b02860394095815f030e0bfe22081dd008a0d84557816d0b82294a0c3c44103ba011400c87d100b20bfc7e383f682bf053c537880906f201620aac04b0ba60d840358aaf13a63e8c3118aa914b5053e02c853f0d9e050c017812b029e12540d2829b118e1d04356815f08824b240aa415f80d6011405192091351053e02c853f0d9e050c391801901ca1f4401783371e664b4c4b9831703ba00941a9815f05220aec0c386ad0d521abc39e8741127a22fc4a6895308ae28444048a4709be211c0a74187804a0774022806b025600bc4c5930d143e273c4d982ff1dce05b45f484e30afd050e02c8381030e050c02c438180b20e040a1c53f02850e0602c802f14d629bc6d983810d521b94089812b00d601144c9414382861eac38a86cf0e79050e0a1801901ca1f4402c804105260a6c19b8973062e00941a992a9051e0aec12486b505b6044c3728e0114f63e9c7da890b26223f1c3cb43af86f2202429f8d428287006402c83951e6612540d2829b118e0fc45038a7118f1039600c80590d9a050c1ca80e51e660cac14d8f2b1c4a25e2120c8c300b2010424a829b11f203c413c8cf304820ae2072c143072a03943578059005e006409583af1e660cac14d8f2b140228144c5880906f201ac22043af808a012c08943038a7e45720a1c0e502561abc3538059005e050c784806b008a0bf64c58a1f01f5050e02c830302263b3c0258143088e29ac5378db310120eba0a1c01900b20a6c95482bb1c0229ec53c8993076a02443c240e591861b3400c805900820394286814305fa10fa223c71523d910fe2df904111ad0bf646186cd005e21ec43a83790a42147c7d788090b7e14fc53782af23860c7c1958c49062e00941b2815f0e821c4c151828e82bf0a4c391828e82ab0fc40aa8a0481cb03940a1c3950032050c1ca80191e6621ec4618059092a069414d83f114022814503900b138a0bf20a1cf3311861b3402c832b02bd039621f8a9701ca2a944e988c30d9a0064020812b088a00a422389050f56) (ReplayFast.packedGroup 6 0x1b6489082411e864c4412084311df2159c05f42418862006427285050cd23bf400c8431112e01f446d86d91e363be4293875b017e090433a85410a8a1ecc79e4505912e01f47a180490aaa30d437284f10a03143440244e5803210c444b807d11b61b647a887bb0b660aac4c488fb122a0e5c246835b026207748b544318032236c36c84e508621d94334856500321eec38b8f5109c60aac1cb835b0de204c49678f77141e07746f344e38de215cc8bd443189ca044c21885cb06c224240ee82bf09c605ae1ca816a89c70afc28081dd008a13944cc84d100321fb4197806b01c6071428685b909c510c628087d10861140600c88db0db235bc1ac81310dc61f842e58abb154e2a7c7ba8f77249e430c18844eb80320e5c59944e78dca172402590a50aaa0ec2272cf430a1e1a3c26a44e39e36236c36c8efd10561d6c7b385350062136226ac01909690c3e18789c68983301c22082d9124e04042cd87a0897f237c34c8ced09661e9c4768982897714a42ba44b5910a1fa46d3426384ea09cc138826305862722256c6ef122a21a224bc32b10ee1f5441044958a1a143c21f44518a9e159c603850f1f75111636888371d8610fe2b3808e886f1b3c7788189261d10c600c88851b4d10b67588f1885e30064178442980ea0602178c98312fe0bc425c44258a6a137c367854887eb1b6446d8efd0c9903ae3ea80ea87d722fc07743b189e249fc27742c98dc61e043c387a711fe0b221c0cfb524210b963ae875f117e14d48e140998a1a143c04c42798d9a09e216ac7830f0223ec37086e31c3d0b3624684ab03420faa106c0a3013614d408385a883b7006433d86990926076c084882f21460832164c699057316a401f85a4856f01f47da905f09e24b0c407427986561f542df914a84c31b9c02484ee84870a9412141498b7e0522120c6390c8a24da11ec31d0d823e0a11dc10920cd037e08380df01ba076c035811e8427237c077421180661b3c26e41ef8faa28b47a18a21154a204c425831f23dd03ae075884683a71f4419b8897104d072677787bb12fd0636259842482bf3bbc15b81e482331f3438840f98f9a3aaa078c6b1154903b601886d120e503a6024922e81cf0ef418e409980fa16a204ac4c923e102463ea86e70d9e143c2db88770b8e241c89540878dce171c7ab9037106d01fe77c87d510ee1b448e88ec2805b1b940248c350aaa28b451a922f143a26ec001802d0062400c03c853523b60afc07080e3016e076c0da40598dde1c8c7b5801922cd0106391879b0f4a0064169403d8fa2225c80f40298fee2c8200cc091003203c40438095007a4b2403f8029063e0cf47958a011fb64c447d786ef048210da014c059012a021c01e807f2592125400c8091008202647d78bc30dde12ec0148437118a23e46798279047a0ae2014c0410032024404c903b1f5e021c01e8c0700521b7436b842d1e9d00a600c8091012a125401e8087180e026481d8faf063201045e184bb01ce1bbc01483b103a5039e37786d90f7a4bbc8a1845f0a0a35744318b1a8133021c01e84410a1a03c402c8901262207246848a2d10e621d43e98a1d06f24c0a01ec095010e03c4048801900b21b9401e83612622174c5168f43076a2a941c0869515761f4419e906b0d4207d44bc86d8807b241404a84950122006402c804100522f0c25d803d067a231407389330ce219e431488f3193e02645d540e7918a3874479865d185238140d185b71e6d026604a88c5008200640488bc3097600a424a862911e6387442b86791c32327c43d897a807b00647d780f10dca024481d805900822cfc62483950132002c28680e7142220247da923906f2147c2908f4f0db60a9c01e40e7920a0254043821304c2045a04cc0191f5e024481d831918922cfc0208095178612ec01480f10dca241424a80870a9e2ec42b58b29077a026479b85c9214a38247da886510b629ec70d8ae910f6096a04cc09503b207cc0744095810e03c400c8091207629944b98f211f5d021e078804b0032024481d808714ca25cc3e98faf10ea24042e986e7039207047a3408781ce025439182bb03ba024402c8041092a026425f81a303ee04245f88b83031a13a432581cf1932326c32e8951010d0266073809102dd0256073809102de016403580f100960774073809512021bbc47d80ed0f7a14142a780e31362276c020801901222f0c04c84bb092a068c0fb810903de0832076c0410032024404a89011786026425d849511f6039c0ee80590536231c07682b9047605bc07c81f7193d02660738095120200647d780f10096024412c8099072a046204ac0e700b201ac078804b0122057c07381dd01e2012c04889b51f6a291c04a8695217902564cc8a130032024481d8faf012a2aca073c1dd00b201ac078804b0032024481d8905057e155407180e713323ebc5098ab3092a2992078c019012240ec02080f100523ebc5e1811303ba084448282bf05920e5404c831d092a12ec1b682db18c24b8469542c98226084415f890503ba0114078805900d600647d780912076299424a92371566153c508800b10123c92108c01901e23ebc04880590aca0cfc0058b7514522794532816f034619f46bc415f960e05ba078c11306c203c448080590062024400c804503ba0afc07392590a9e002c77c8695154a)) (q (ReplayFast.packedGroup 6 0x41247f3420b802a03540ee8019110a0d1415f835902fa17049278fa714221bd41a08e1f11f6115c24689d31492134405f8715059e237c124826704ca082c3d3898905ab061434c420b8dea387c47d804505aa1dfc2a7869d0df2143479283a91e1e01e41054341802a05f400c8885059e237c12488630682099c13281850d32160a1a0c01500320b3c46f888506820dc2167c01501aa0b3c1a2c56500b10b3e05f801502fa1704367839706b200644428715059e01140ee924f057e49044e98fa714e2284422c844f11f6123424983dd07b21a6439d87a7130d0b3e06a811282fb005406a86f5003205f48564249802a035437a80190bba161c0bec66700aa276206ac0d5017e005400c8401049210e475b835902fa263c4fd8f75211e045c4fc84d1026201f4442861f0a1a00fc1bc86cf006601d40b18c4509b607540cd85350a5909260be8397002a10e475b83590262100400c88851e6e07642498163139e3e9c7bb8a11059e114c47d918882fb006400a88851e0a0d14133850b02fa0922294c50d09b9092600a8019110a1fa420083450dee219c48b86670492366c6c880d500a2237c21c8eb700fa1b9405f8715022e33b43d3911f0c3e1ad401f8eb901fe1dfc0348075202229e21a2c50b003200544428401087201f446f84eb068a3adc1ac813109de1fa41b8827b10da1acc7f681ed104e05e4019831f2122423a285c0150032237c4428341868203ba1a2c8850fd2237c1a244ef8f9a0c4a1a2c6dd068a209a275c4b10f9e262221cc015003210046cd813106b2172402584388803035420084eb09de4b2427380bf145a287426b44ef89de03542e0840109d60d4c096804b1216274c4e78f431eee1cbc1d844ef89d6100400c8015110a1fa4256835912163f2427344eb8802170406a84eb011e153c277898f13f23d0c85286e5088113be27780d509d6023c2a780151d6e10042e0850b226e4292285c54f06b204b406a8019002a22145168a351f6a3ddc7d18a7b0622423c60386ab0d4e12fa277c0d509d6023c2a780151d6e0d6420085c10032221405f92c9072e1c5437283b1146a3ed47d18a7b211e12fa275c0151d6e170406a8019110a1fa405f850d09d60e5496483970dca237c1d88f3d145a1ad450e8ee71b5513ae01f850d002a3adc1ac8401025a170406a8019110a1fa427588df212a03bc79e831f0d6a0c244fc8f4309de1b948b344eb8032263c4fc8f4309de1b843728b2c8803170406a8019002a22142008f05072e184c0988359011e153c8d289d3139e3d0c7bb872f214910062e0801502620d640258401007e016421ccfcb09cd100602583590262143c2e080d50f12023a06ac04501aa28d47d184010b821daa200c0150032366c37280d51f6a29ec2aa80bf0e2a0afc3c38d910dee221447d89d910d5035600a80450032221406a86e50aaa30d4278850d0b82143c2014375938e0e12130c02f00d6264a06ac723003200543f48885095a0d4c6cd85c1008a03540e086a71e0a0e5c8eb41c189de070427840d5803200543f48885095a0d4c6cd85c10dde011406a8e7d23ae1a9c278854f22cd035600a80191b361704022802f00d617644e7876a802b10042758375017e00542e384d70a1e287c7ed8260802b0dd401980bf09d610040248439025a08d400c807d112e0354035853f241200544d487c313f608ec8678cec81ab006444b807d06ea00cc2758401009210e4096872306b61f8411a8e7d1f1227e48348f771e86188c5548a0f0f8614a42e085050a1a34f406a80d30a161162294c0490dce0d6c3f0801909e2213c06a80d30a1723ec5c5848d130d100621c8375025a13ac1ad87e1080240b40198045025a08d4311806b04511006275843906b61f8405f85cb249e475c4e984011cf913ae21c8375025a4b2496789f909a213aa282c07d256913ae05f80190f86301c220850d0d9e00cc26d84dd1d6a16e403e44e58f4e3ad221cc6e3121200640cb843386b61f844278aa5154e3d0c21c437586b61f8400c837512121b8c2198f43032e213c55384399eea493c9888112832f17042e585d300fa225c0cb443386ea1b8c484813106b61f8400c89f9154a4b3c272884686eb04c41ad87e108661bc427592cf06ea41a455485050ae62d8c21c85c121d1141609892cf13f63dd43b344eb826208d405f84171cf90dd6219837506b602fc27580190b8221042e5883916c6225c6dc8d8d03ba246c7518c8289d704c496789f909a20d6c3f091d700a63ba42b9850d1fa63b9c03a8eb101fd10ce21980be89cb0e5c4398f048867012c09884330a1a143c85e8fc905fd10ce02586e702620d6c3f0874f086639f2271c54f087113562b2879a88632a94185c6cf0d6102fe00c88db017e27e421884e309ca13543f0835b0615139627186d909d5138e21880191cf5000609589d3138e242c617814b15ce00044e84431886202fc552801910e6225c77a888486172ea418544318032236c36c8f5108621d9427180bf13f204c41ac92cf06121fa4442831f104d138e1cb82aa886302fc55289f913a6006446d86d9096a1b9c2e98361086221cc44b8b6112161f4419e882c88633cf407792bf0fa109062e98a88817f006446d86d90862225c73480190862225c03e8f431dfa090405f87bb0b66138c9888914817f0064218889711b6) (ReplayFast.packedGroup 6 0x137475a87a712d61f3c077929b217e0cec79786b506ca01443338eb90b821dfc7cc83b0803b02fc37286cf09a613bc07280150096287c51488091fb628344d08a6f07621704085819b0342007414f82a506ca199c37b90b2803b3ac403a808f01762e442a18547003a078c7f9410b8b8201d4277807d006603940858293110a1fa40959229028a1acc35a83d9121a46ba085c0bf0d9e1c54085873b09ca1d02085c5c10066005409588bf028e22143f490bf25361ad436e886d04c60d92073c7150dca0a6c0d28ee7144e3bc450f88cb118200440368fdb085e0ec42d58a8e814b24540be86e51232000405f86cf09a600cc38a821501ca221400a804b11f6042c286851101ce14fc14d81a5080617048528a2d146a28744d383b51f46137c05280a30e7a1d0481785b505be043400888c1137a1f9c7bf40e7922a246400080bf042a23ec0be804b00661b9436784d30216143403e888501ce20141d840e7922a246400080bf042a23ec0be804b00661b9436784d302161434047856100fa1c5444287e9002a244448b8a351f6a26ec53d877d0786151c828861f10c6039c921410b80fa1b3c38a86e5021628b47da8a1d14f63b9c26d877d1d6203f629a87a7057100060be804b042a2454372891901fa0d64192800120f627e47a183b10b820fde2ad91e281fb03f478d812b02fa012c10a89150dca246469d8413005e06942df86d109a649dc03e89c1138e3f6c80584d10762137c46b83f70b8214d42b885a9121a423c08b44139d6200cc129c5bf0a921b9402586d109a601f428c40fd825605f40258215122a1b9448c88fb0e2a1b342c285951f5e00cc2df85970b46143400688d7143e402c20991571e6616cc010802501fa0d4c12940fd8256423c08b905501f916ce7d7812b014e3122209c91502fa012c10a88fb123216142cb85bf006604ac606817d11f6246448a8215122e24442c285a30a1a235c37287150d9a1654290851f00fa003450f8db3101229bc20985430a8e414403a8f331fce3b5c2d8c2c30511104e75880750e2a16943d3877f057603fc00b80210cc202dc05c84131ccd168e2df80330dca1c54366808f0a9e478c2e090a5145a28d47da8a1d137629ec26f80fb0efa14d41e145978b7e00cc36687150dca27044e38fdb1b6626c426883b109be235c07d85350a1a3c8c65f4595846a1f6c1ac92b68b0b1b3434945839382052a10ac91502fa246428082148a2f143c61a450189ce3f2452642158a0205f60be888f0bba08520bec6f5122a246447d817d15ce42b415f804f0a2e16047d7858306a616122c1c12b185e273c4e180330b72052a2c0c12b002a15fe1ac82e920f5145e01081dd02560c7c7af8c2f1f4e284422c839514860c9400a417d8226170448c812b1a6e273c4e189d309a20774022817d0afe14341d488d70d9e02fa0bec6f5122a246447d854f02a6160c28b85c10b1616040be458b82561bd44e0900b1a6e05f228bc5b902561bd40198ae7215a01140ee804f0a2e052c4e0900b02c60d4c1ac8faf0b0b2a744364517802e077415f812b063e3d7c84b8c2f0336274c7d389991422038c28b845700d6041c1ed8eea8b03246448a82bf0afe153c2c0858380fa1774957458183ba04ac019804511f616e46e3814b03360c7c2c090ad002e3d7c0b189d31f4e266450880e301be115c22c806b078a3baa2c0c5b903ba04ac37a84c5006601142e0885d10c605944e989cf201613444cc8f7701c6037c0358f07090e137c7f38535131e097418c457f82561bd401985030a0e1ffc42e8863004216e40a5831f12da005418c4573857e15543c3457190a6217c37a850f0a1a100a280c915123223ec15f85550ae21e9c3c18a7b1f6a14022b8c919122e24542aa82bf03ba01f437288fb0096140451a8fb5137629ec28b80e30f0e041c035871518ea3c62280c555111e01f43728c350a024292000c5bb09ce3d0c000452d82561b4428780a1206a0d4c19a81dd1cb114ae03e888f12fd142e8198039132113ae192836b1cb1113e09481311f4110e603e88bf118624648ff440180fa14343a0873b0a4a14d426784cb0f4e14621eec8930c3d0b5679b82cf23b60c8c09887db0a1a002c2a7804505aa0d043bc832f055a2a1c23a846d048e21ac4fc85c10bba3d0c7ce434180f20c8c3ed86d10072002c46491ab0e2a17741a083dd15222a5c4eb8a71254a126447c8ca50f5638546c183891d350f7646483230fb601f4960880e8683232419187db0f4e15ec2c48fb9016e19840cd8a6b14ea275c505913325490b5603c86d101ee1c8c979899f05a627e44648c410f4e0a3453884cb13a90b3e286826723b509ce75287b9105d099e035800b0a9e011497d89b522bd092636883230fb604b42df80330342205495e927684170c9409687db046a1b4401988131522275c4c591e500d20e549108387065d064e35986fc81cb005400c88df01ca1bfa085c10b09da1b946cd417d80a6304a072c019017e00540be928710e6172c367849501ca16e40198f8681cb0054072417d802a006446f888522f9005606a811300320b3c46f8249002a03544428345041605f416d827104e60b54275417d802a03540be85c1249e3e9c508835900320d1415f81dd0dea0d0470f88fb08b20e544e785e1008a0b3c62e819303f21ad40418fed0512))))) (q (q (q (ReplayFast.packedGroup 6 0x114c921890c831b000448c8915003a00f408980d51786150c48b89110a8e3f44016800b0af6202c3678535007202cc14f93190e2a232447b874114d63f6c273888f1312060e25c8f3681ab46ac06a415d87f6002c2a786e50a92202c38a878714f63ed402580ad80160ec422885c1255d00f6000802d0016007448a8911122e246447d82bf007a14d42a184bb098a15242a3857b0afa15e40ee87150d9e3f442578079213a01540568395072e1fb47d78f71119223dc42b8989091a2acc5098a710e820a4c144812585c60b6a056c00b09fa01540ee82bf007202b405a8cf5024a060c7518d131a2e057468a418398c631ac634815d8bea3cda092c1dd03ee31ac5f7820516fd02b69588e96807b00f40af80450016153c02ec0391e36017434c80a5823e16a202ec2ad057e3aec7b38079142602e44cc80de807b002c2a7803d0aba01740e18e971fa21fcc2ef90fa80bb077402282bf0072337c06f811f1332284c03c89911fce029424983972076086201ec715008a1b9412785730a1e29ec03e888f1f6a20140e0402d8a1a000400e8039122a244448b891911f6003401680bf002a1fa4442833d0e2a40ec76387ed10c621841b6803d00ba0dcc0778ab502ba093c45f8e970a8602b202ecbc30d9e1c54006850d024a060c28e811b00ba093c03c827d01fd060e00681830b92148c3848b09050609f40118eb91605060e80482bf03ba3a8c0c28cf50d32047c6348c6f0bee06fa092c50d0306147409241838072093c27385c900ea3ac482c8a2d146a02e40da8a1d1f4614d47fc84da824b2f0c01c90ad030a007c0c1403d97863b1c19e88df1fda00f436b8067030a0acc0c6402d80020074016903300723f9c03c8b90805b007448a891911f600b41cb812503f20afc1e041f98646143408981e38dca2602092c00d0a1a01f43ed82350da20dcc3728125057e01142aa8c3520ea28d478c89bb01bd049603e87db046a10b47fe8715061627e2016c00d0a1a007400089151222245c48c88fb005a1c54092839500f2078c1b985210a3e093c55b829f0b61078e7b8836d0e2a3ebc5e1850d03c64024758810c83c701e42868039049e146c28e917f030a0a7c0c1c1b51721049648a8919122e2444000801d005a2f0c006850d024a402477c851d057e061408f8699036a16dc0ee88c9030608bc75181f91b9e18c447b418391f612344bb84550b4a284429a88092005049647d8919122e244448a8001003a00b4464871517860034286824f1d62043403e888f015a151c2c688f713123cdc091c07509720a7c161828902020ef40f940ad80fa3ac48858eb3092625ac4bb80ac821b012c37286d10b6e139c2e48a2d15ca280c29a9098805b143401c803700f23d9c086802d0a923ac405c410d9ece01e481d800d0072325c5c88e970bae2ad2052c1d917a100de80484c5207600e403c8fc51ece1de402a916f0a9202e200ec001122a245c48c88fb003a029401b82bf008a01ac0ee8183021a14340a384c50dea054c36880310b6e137450f8a29101226c45068ad514de479c5f1903b1f5e2acc0e58efd020e12343638f1b0d3216943a9898910ae0c6481e8157045d043647d8919122a000400e80a5006e060c0ee806b008a0afc005854f01c626d44d989bb13323db4086880913ee0ed45418a13098a1bd47fe878320762f0c7d78ab30926123c24887a71f5e1b4401885b70396137c26e86991dfa14d428a85130d8e16a43db86d50db604940918a8b1e9e09ec18f824513460a5c118418383ba01ac02282bf0306002c2a780e3136a266497d8a1320763ebc4ba8ab2830701ac2868ef9028f15540c14037828e3adc052801d0002246401b815982620d647fe89fb1eea415a01bc147111e029400e8001122a40ec7d781590d7e1bac37b885f10c2085418c90db006e41ba0accfaf122a00040a3801d111e0294488891702b221b40f18215842e46640e541e39f5e40ec4478efd21b63c6c0f180951e1a05f42638647077a312419c81750c320d920f1d0db20761ae436a86db06ca00de01b8b3082b33ebc000903b1d9e007448a814723261b9475b80a51222170443181c106320c7451683bd076a05640e58efd21b6078c35c86d51e3e2cc4028906e83c73c340be84c72485072e36887150a7e232414d874082fb3c6c47085450eb5056681d81590631051e00e89150da200c42db849509ba287c7ed84e7022504760188836821b26d47da851681cf06dc20f40a5803a000448a8917123223ec05291a9111e01f40dc87db046a01f40988259009625ec0858efd0556039c76485550c7e07e408381092259042e02586e50e2a0c2c7ea40e79dfa0aac8618ed30239029600e8915123223ec05280e7014a08d401889190b82042c0988113008a01ac9278a3b139d042e00e8031247a2452073c5b7006248f411a80310da22b9c8568131057e011403581dd003e398408e8a29072222aa052c001235100760008919002a1fb47998001123200543f683951d8e218443180bf110a0cf460e89150e2a23ec00e92e703960afc022806b03ba11645088a131012266479280e30a9e140a00ec07d0c3e03bc28688bf144d000648c8001002a245405f8715042a039444287e902fa012c3728911122e23ec01986cf09a601f427780a50a9e15442a9808f0a1a1484073801d09b6) (q (ReplayFast.packedGroup 6 0x643568a35145a012c016801c80f7012c0008019124e1b942768fb514f628b450e8a35003a00c447d81070b521e9c3be869f0d5a136c045802d84062b548ed401d803a000400c892700ee00b42c7857d018501de2bd858d018500b60008019124e00742a487ab0a8e248c065802d00f602f403b8771118e23d473180cf17c902f60008019005a01ec02280cb06e6249c061850d003a152436787ab0a8e150c4948923004204a47e8905118220f8c01985b9075208d45148e6101a6395203bc01d0a92032c0168373017a000400c89270a8e30642a189291246035403b90ac81ab006406187ab01a902f60008019124e007429a87d30fd216dc54a407780020064493801d0a921eac2a38c190a8624a449188550bbe191c03b80bd118e23d47438e730bfa3a3206ac01f09f243ec32380bd118e23d482340bd80320e940d681b30cfa066423f8d4a805b032c0008019124e030c286801d0a921b3c3d587150a6a24a447d86e5005a01d406a80bd004204543bf8a7b14f212a41da9273194a0d1c88941158002006406580d50042249c00e85490f56151c60c85431252248c15d810103d6079c2358647022a382c33e815c822b006424c91c8805b1eac0168a7c8197000400c8927003a152429a88fb0a9e032c03d86e515d229e41da878514f63ed42bb8c19214a139c93540cb8a9e000400c8927003a152436787ab0a8e306429a8929124623ec02281151272032c00184df03721e0c53c83b50f0a35d445f88c703da1ad406041b98f5600643b880c5118e23d45f241158f5600645398a811aea1e0c463877081971b3c3d5801911f63db40dc8771118e23d45f28b6501960454668846b08ee3ab470a8dd7079231320dcc7ab00321e0c0718a7903aa075c1da8d75118e27c200ec001003200740d7c77908ea0cba0d5c1a1253d063642f885d0d8d05763f9911481ab01d40ae40bd802e3fcc23f80fe807b1c4c060401d80020064493801d00f61eac01e80d5020e047c03c818d06e6161c2c48017132202f424c83d308c211a414440bd803a00f406a807900020064493807b020e047c0c68587002e26440cd83730a9e177477c850b017a1dc4056929f19ee494a0c6c1d70f5623ec33e818d02fe142a0c6c8c7093225947eb820e81ab00f4367801d0176429c0cd8001003201ec02289291246249c00b80390b0e42b46ae812b1b8e121c2ef89c7201613447178f11037a06ac28686470aba030a01ec0010032007403d8293007901ee03a85671d623afc23f8598807b1b3c00e80010032249c3d58929124600f43b888c71abe01e414f8a6f14e22714562807b01aa060401c80b7036a3ab40eb81c30cfa231c47a869b19990606019812b21fa16e40a58faf159d035600e80010032249c03e8ef90bba16a41ee872880f7000400c892711f60a1c08f849912c22594439867d037100f6367801d0002006449387ab125223ec7f388c71abe29ac5378a711b6620244e28ac50f06153c14f80c306e6143428d8f110e5200f408f867d0932259201eccdd0b4a066c32b8dc70d3606d200ec0010032249c3d5871511f61b9401e877f14f20ed43678e6f00020064493803d0f5623ec00e8a7d0a1e01f428685550dca1c543bf8a7b1f6a011427885c1228a1b3c0008019124e0074494803d0f5623ec53e850d018615d403d85550dca1c543bf8a79076a2a047b68a7b138a110c3c2836b099e132c92980b90176006c01c819b1a323d2200ec0010032249c372871511f61eac01e877f14f20ed4367801d1abe472205ac07d1d620ae400c80c301aa147c1638728803b00740008019124e1b9438a88fb0f5600f43bf8a7b1012135c7588075138a3ed414980b90176005c05a815d81fe11fc0c040b5801a153c01990a50b82438c056c07d0b7e451201ec0010032249c49488fb057600b403a8eb1007a0a4c05c8017210e11dc144403d91f6000400c8927125200b401e82bb0dca02b405a84470002006449388fb125200b401e82bb0dca0dec06ac6cf1d6201d43728019018603fc269851f002e01f457e82b905da1ca205aceb100ea1b943d58715003229ac5378db310121df426b854f00fa030c07f8eb30a3e005c9458728815b1b3c01980010032249c75880750f561c5447d8d5f14d629bc6d98809138a1df42a780c301fe0404286802103ce11f423b88d717fe1fa418e402d85761b943d58715003200b201ec2bb0002006449386e50f561c5449488fb003a00b62aa877115d2231c03c8a7b14f23ed41da8c350a1a030c2ba852f051a0a4c39f84cd0e75007601c80010032249c03a910b1d6247f405b84991f721062000c919122e244448a8001003a00e4016800b007a01d4056910b1d6221fc57e80b70926070c7b383fb0ac244047e884c9054a0a7c3418b3101aa01445e1827b09721f3404c8b10815b00f400e8eb10002007401c803d00ea246405681d9036a02d41498f67031a12ba056c915003a00f403a8001005a002c2a78039123223ec0ae82bb150a1c5408984af10161b9402581af052602d4144819b036a0e5424980ad145a28d47da8a03142a29ec229877d183a1ccc18f83ee835f245448c801d11f6245c4888001005a00f40ae8a8502261b944058547095e0aec2a180750072012c0c68ed3016a0a2435d81b5035e0e5424980ad03e628d462b8a15092a) (ReplayFast.packedGroup 6 0x514016c5550dca00044e089a11fb647ec54d84e7186a429435182350d5e14342e0836b015a21ac43988131f8d007618f801d034a00bc18f800100123dbc76890db05a20a9c882834f04ee09941b383890cd23d0477981d51f99007609581a5005e4ba406e812b005e47ec26286f523261254036825a800300b426286f5011a1fa440d801d026a05cc0d280f5000200644938c7914de27146e34173805a02343f486f5098a05cc40d418d805e16e40c64173803a05cc0358045026a00bc07a808d0fd2000400c85b90a7e1b3c26f8a2915aa0ecc52b4173805a044a09ac02d026a01140894135805a044c00e808d005a00c40008019026a04c411a892700d605c44c98a1f14d626d40b98347035a039c752854f1e4a030a0d6c8e90a7e1b3c93a4173811a1fa401686f5098a00740008019124e19a4783897881eb023401682a8811b00b400e8001003203d411a8131011a464c75b806b02e600bc27585bf031b05c42c14173805a02348c980f5003a057677c8266811b000443d80f50fb60234016801d0032249c2db815d008a01ac0b989c1143e2a440c680310da24bec7618813101a26d40e2831f117e3a945b580e78746128c073418d803a000400c802f09d604420b9c01d02ba01ac02280f5026208d40b8c031131505762db800110f600b400e8ae707f6170428680310da240e476140f5811a000400c8f6f000200648ed800100320dac7d7802d01ea161c01084f481eb00b4000801909d60074017806b008a023443d8111138e268454d80d582563ebc37a84c51dfa1b1c30686af21ad0236016801d000200640468faf06d6476c1d9802f09d60c7401085870b76044495e8b80811b000446180d50032249c3d58715003a4444067808d0b6e0b3a06ac0010032249c3d58715005a00741fd850d2221032e311911880f706947ca91e4805b007400080191252249c018802d0a1a143c06180cb00f6011403582cf0aea04ac27585bf0a6214bc06790c1118a06941be40cf806214fc157407b81961b440008019124e00b428680c30a9e143c00e86e511f6033c06e815d01aa214403d80f51c5501ee000801d0032249c372802d0a1a143c061854f01961b4447d80cf02ba012c79b801d000200647b7807b25f628120aec01900123dbc7158a590fb63c0c19188c5072a0adc50283ed07e612646b040d581aa23ec0008019124e0074372802d0a1a030c2a780cf0a1e01f430f85c11e6e42945168a0300f504a679b8a0103460fca08ac7db26390356000801911f6249c00e86e5005a1434061854f019e0374065803109d616fc06a40dd846a3dba06ac12b23f6160a065c0010032249c016850d0186153c287801d0dca23ec0658561019e035406bc3b914b1035636c8fc700fa000400c8929223e187c2eb910e819f006438a87ab0a7e1b3c5748a79076a1cf4168827e819700b42878fc700020064493850d0186153c372801d11f601140658ae914f620247da9211042d032e016850f00020064493850d018624a42ba852f098e3f1c03e86d9031a187a016c01d0062000400c89270dca00b40658c350aaa03a45168a3513861fa400e806b0062000400c863306d6476c1d9831703020cda065c02d003a00c40008019124e139c2e492e7145a3f6c50e89c3140628f441b86d90fd2007400080191ede3bf47158ed121b6296487e8f03054e0e5404581170756008c028804d0d8e1bac0b8827a811740140d1849910e60fc2036c4eb066900b600e80010032249c372804b005a01b42768a2d146a287450189bb1dce3a9403dc01d000200647158f6f14b2068c781849902620e54993872b0fd21b641f8406d805a00740008019124e153c2aa80c300da003c168808b0e2a01ea045c00100320b44493854f018601f400e8efd1c563dbc52c898d09320e5423b84610e5604042cd808b0ee60824693408b8932068c7098c231c16253c0e7865d1c2901b60008019124e15542a7802d003a022c38986ad0e2a1da43bb8a1700da0b4452c849908ee1184692864b0201022e0008019124e153c0618555005a012c00e803105a201ec7158f6f14b2068c78192fb08ee26a47ff407b80321eac367827f075d01b60258031025618348fd819f00d900b60008019124e00b42a78555252501b64e38a1f028a235c3f480d6805b012c00e80310002006449386e511f613b45168fb5143a29ec773802d0a6a136c34f86a30d921b443c387e91f8e0aec0fa8f3d0e8e1d644748173221a01a4146402d8096000400c89270dca13b47da8a7b00fa007401888fb01161924067811703ce032c006807b0b522e143d3877d005a01b45e286650d0229443e481e0819f18b43158631003a012c0008019124e1b942768a2d143a3b9c7da8a7b146a00c4494892311f601ac319802d0efa1e9c77e91db0ada45b2045c04b0002006449386e509da3ed453d8a3500fa0074018892911f6022c00680cb00d618cc0168faf06d61e1c15d83b309860c72065c11703ce169408087a70449022e00e804b0002006449386e509da28b450e8ee7146a01f40188929018601ec05e81170b521e9c04540bd9376012c03585750c660374298871b057646e2045c0010032249c0618fb514f601f400e80310dca248c47d87830efa0aec389898d005a003c034806b20e20a442b08f6f072a490c2f9402d8002))) (q (q (ReplayFast.packedGroup 6 0x8142e0835306da03a40448121072a0ab46248031024e0c7c40a88bf07ae0f540ed897e811301145088089240d00de0898efd003200041ee82bf0dea13140408faf0d8e008c2db903b0da2056401b835306da037606e80e9024100de0898efd003200041ee82bf01023ebc02281dd2076008c3688319063e204c01b8127952e134454889b102263bf4035812682b3044c77e801900020f7415f8faf008a07741ca82ad189201ac18f881315222a5c4d884d1024f038c78b81c481d33bf400c800107ba044c78d848d09261a644c38fe110b61d4c3aa90ad03d245bc79d40dd857e01140ee86d114223e9c6178089942626645088809000a003c76180888103020408980d7858e0d6409882e8817b006444785870bba01544ec81be81030204011809580960562040c019004616dc2878095006202041ad8086812b3d9c61d88bf03c9020628780230646078c0d9406580ca22fc08380231dfa00c404081910432296408b87db06460e540d183f31402281c4eb89ab2172091a045c6d1101e205443985b708050206035803100c63c6c0118045010200342c7924b01160c8c23b80dd02e603d2045d1db21ce1b8c28f851b0aaa03a2040c0450062018c03288d111c2041c78d80231dfa002c2a7857d0102022c81d83b323b605bc87386e30daa035c09380950aba02f42e98a350381049e2a786750ac642ac074889a812b191c2ba86ed0129035e04181a92431022e022806b0062008c368832308ee18cc0008267153627842644081808a01ac09382d904ea26d497d90e680cb3c6c0118065001615f43b08f670542020403180d68103018c4398f1b0afa1d847b380311dfa1d6c36a854f0046439c19180810586492498285668103439c01886d10992020454d927b0929019678d8efd00ca163c3ad87610e123d9c15090e70116035e4bf8989095611840938a5881173c6c3b08f6700621434439808105860e4477c40818da216dc264903f09b901b660c857905a645c2011c0231e361b6477e817d11b60b742a0806d011600c405f92950102035c28781f314b2202c1ca84f706e622120f9c06b0c6628d430740d7817e4a5409886d9011600c411a8669022601ac0f94081a52a23ec000891d1b861f840cb8ee10dc6044c232884e80db236c05f8efd00fa0b7c44b8989123e369c234898d0f65008e05f9295046a1b640458efd004600c4098806d0f7a0b4c4cf83e10096370c85e88fb145a1e8451d806b180d01b605f92950262008c11a86d9011601b42a7803f059e100c79b866f09ae0ddc3f485d701ea3cf404080d7221d135e089842b136a0b62167c03110e63f1c3f08ee10dc623fc982884708ca044a036c6d90116008c01880bf252a002c64b851f0a423be437282cf00da0dde47f8dc280db05dc79b8377017e0abc0368a6c859f012c05f9295026208d436c8efd0b8218440e08a2d1eee28ec03580d708a21fa42eb85db221e3cf2011c0bf252a1b6404580230cd2044c01882ce88cb01ac3198aa886ef0a9c1a4837683c315740f043e185a60f82167c06b046a04c40f9c04514764382011c0bf252a1b64045850f004621e41c8408b8a9200e47b3807910fa192c05c40238fd2143c05f92950db23bf40d981731d9e436c10c8a591da20b441ca82a70b92139c51a8fdb141628f4045811703ce0b3c8438023009a014423287f882e706cc2878c35145a3ddc0b985550dca07cc074801489ab473c7b54115846a0452238c56508e1133e0229214899316dc673414f829e1baa261c69d0a490df6019837c8953174c7794491a57602fa247c0011fc909ce0228272824304841b544899f5e3d3a23fc00125d90cf658b833c88ef1f8491a4475a4023ac21efc6f707bd051e024814688d71b942b942418dce090222ac03324ed1146168876e820b0cac082442f8dc62112216c6e30ca5106693a88e8882b01ac5834413a4f240ca204c0451c5d0fee6dd8eb087e3438c81943ef8dc62aea1f1cabd002902b62dc80ac87bb1bc426a41d391be074a1c9c8df07250f4e1a387508793005419e43c18e4a44921d7ce3d00290eae2ac8014874b23fc5aa43918fc21d121c4c07516cd0dee1b090e486e71b9c3a7434fa58a0052176c2451f150b7e03e852685b30114752406780ce468a16bc35f228d0b56366914e859f000424442c79ffa0052161c0010a550ade38b82d685673b3c8f442af800220c214bcefd26110a1e3398dac84b3228c12c42839dfa105212dc3211fb1093e76a8408848b0e5c63b42259ed2272a10cc29b1e0508567d78824841f00043fa420980023d62103c0011c3d0816000886883f3000481341f39fea00520f6c00110cd064e000819283d700048c441e18e4e14ca040c561010106fe000886a8373000443741b39dfa000437780590f7a153c603899f0f3a02fc15d81b3136a338c0b741b3901204720b9c03100d6143c3078a2d146a2874319811d16dd04d6368921a81eb01ac02291db25f626d407a919d0cd103d6022806b00622b5451a826705aa30d477c40dd80d601148ed8f2515aa28a2036c06b008a04240eb81a30932476c97d89df040d007618f801d00da0b64760406d80d6011409581a5005e023490f806d046a472a036c06b008a04ac0d2802f02e24ba200ec12b034a00bc18f801d008a01ac0368669011b23141be406d8256) (ReplayFast.packedGroup 6 0xac202ec0371452268450f89b121a63f6c01480191e3602fc03e80630576020406e808500ba436c9888fd3111e261c05281171e6e00cc057825280bb00dc50f89b100fa018c15d8081017e00a486980dd010a28a44d080191e3603542a4807910fa07a435c80890236017452f40d58102077401b8a1f136201f403182bb017e00a486980dd010a012c51489a1015e01ac8f380e30aaa05ba042c0290096006478d815f1a76479c4c24081806e287c4eb900b1fb600a400c8f1b01023bbc16192312621020605f87db0b3a0202031c037143e275c805802900323c6c05f8efd00c60bd48f280811dde0a5c91882c280c700a405f801900c621cc44787d50109018e05f8029006e287c86980dd05061de4018807d145226bc00c8f1b01aa261c03180a481bb23ec00087d50481018e3bc82830346076424980191e363bf415090db00c60a2c0fb898917e20ef447081ce81ab02fc01b8a2913421de41418f37015f04ac0d28454814b012c8058fdb09720e0c05286e71c46174c0e040a584da099413b8001178612a481740639e36436c25b82ef00d604240d18dd303d100de01480191e3602fc77e80370002018c0528081178602bc03e888f130e035406e82a121b612dc17182ef03ba04240fb82b71da62dfa06ec063003202fc0148037014a0204057807d1e36000444789871786060a06ac77923363cda057c0bf00521b44287811d106e17242a487791ece01e4788800500060aec05c84cf1d61029678d815f1dde04741614063806e02fc368802900323c6c0198b350b7e235c26f850d0a6a026400c91850a9e01f478d8001111e261c17780bf05863bbc19588bf0b7e1b440148efd009602244e089a11fb6275c54d82c7102a3ebc35384f10b8207ac0f681bf0ebe018c1c782a7084d022609585bf006606ac22a81a5023d00de05f86d1005200643ea86e7006e0d842e9804b011200cc2df88d70256137c2868535230a153c8528f63146a24247d182fe811300a402585d306c200dc37381c1146a3e8c8d240858dce0d842e9804b10962a945538f431eea4c440e0812b155d01761258056806f00a437380bf0faa1b4400c85b70a1e21dc08e85c7120e3d9c4e681e4805302fc00c80290faa1b4401b8ef90b6e21dc02e8a1f15223b0c4068031117e3d9c0f2405d806e3be401480bf00ba172c1b0850d092e21dc089900b21a628e4217816e80bb02fc01480371df221dc00686d100323c6c081815f00ba1adc61c803114ca172c761835b1c9a287a01bc0bf0da2044c00c8f1b006e040c155815f1dde1adc018806b0ec214d402e8a650016153c2b282bf109a137c2db830680bb0aac00c8f1b1dde1d8429a815f0062040c35b80bf0da200a43ea81130b7e137c51484d1135e2a5c11d869909662624439890f102629fc799831f004a312201bc0bf00521f5408981dd008a0d8401b800b0a9e159415f890900ba01ac07189b51332291c82f8a1307de116422b85c107960f14045405d8016153c00c854900b900de01483610226011400c8f1b017e00cc2df832b0256424c34c8037010a15240524085865616fc01986d100d606941be8455117e271c3b084d122d100de019811300323c6c05f82931ece3da40d2845520ca0832014cefd0226006400083dd006e42b400f805501060e5401482bf03ba011478d80bf0da216fc042810302be3ccc0f581271691021605f8efd0226006400083dd006e42b400f805501060e5401485bf00661b4401086f5098a3c6c19580851e760b6c8b782e304d609c41a88b3f21261a647f081e9117e1d4c6b88f0c810b02fc77e8113003200041ee8037215a007c02a8083072a00a419585bf006604ac02782bf03ba011437a8f1b05260a9c7b382a11ed2049c0d2814d06fa076c24889c7117e25fc23f887301a9020e1478cf5052100de0898efd003200041ee82bf03ba011437a84c5017e17042ee80891f5e3c1c01b8029006604ac1d48d370a1a274c2c581c513320444071832b15bd00de37a8113008a17040448efd098a3c3405f85dd0b6e177c2f081dd00323c6c1ca832f015e00c40fc8083055602140ac8036810b06941958fcc81073bf41478761010602140c34089817e3bf411a87db0262493c2fd89d3115609140348da88053131437a81730d6e044c05f80dd0b8200a453287db0bf500a605f84c50dea05cc06e85dd0b6e177c2f085c10d6e3bf400c800107ba1b440898f1b010240ec0448f71005240f41de812501d2123424986991fc223843a981e10c8d049608980810bc2131437a81730d6e40f47b8903b06320c7c1028873017e17742db8efd003200041ee82bf03ba0114368805504a24274142827d024e00ac40b815b18b20fa45fa40e983ba0afc6338125192902260898efd003200041ee82bf03ba02fc1a9836d01d20224090417380323bf459980811e190376856805502263bf400c800107ba0afc05f86b703d6064c448835306e2037453241598dea3bf426280811f5e1b1c36a903b00320e54156831d02b242b400f804f05220a3c1708ab682b300040898f1b0046178442d85df015e25fc0ac84e90d321ff40848bd6815f3bf447088d10eaa0a3c04180ae82b300044bf84e90d3204245ec403782263bf400c800107ba0afc37a84c501023ebc36380230b6e01140ee903b1e361b4401b887303d6)) (q (ReplayFast.packedGroup 6 0x9c19081a5010a01ec16e8535011a16e425a82df11f63d12046c321025a05344e089c713ae134487a84de80f70c842df807a8103009c2a48f6707ea079415686d1117e3c9c78d854910fa1b5436d8f6703ca22fc1fa86d102be009c19187db00521de4197845d05820b2c0d792f300f200e405c84e90236261c13d8873113a224440785cb0dc62a448698b6080db009c014806d01020c7c04683230045023615583a3187d0206036802901020aac1d184a51dde10740ab8420810301b40118081011a01f427486990b6e04245d2815716e10236040806d00d600c478d8027005201940f485350136011404684ab0212027497d89a8813701ac0189131004d023603680230da2009c3ed806b00623c6c0008fe1130e22fc439880f0c662a6a040c06d00461b4401387db00d600c478d802903463cdc31991310b6e2a6c00089e1102501b601380810642069403640819e36009c0148efd05560e8c59984a51dde33844158761083a1b6c60c834d071a2622036c027025a01ac78d82351dfa0214046806d05ba11544e0804502e101b678d8027005214d40368989095608ec04089a8811b021409680311e3621cc046882b05ba225c14985350b72028c832814c811b04b43ed85bf0da21154043c9a11536204a042c12d117e236c3ed85bf0da2115495e8814810327141c2402d80520b4401387bd1d82301c1d28dc2804f009c01490c7004a25cc7d0808110ee172c2db82ab19c21b8c3ea8efd0322488c76f89e300d601141d986d1165607bc35e86b70fde139c5998509113e23fc21685e5005a2a94338812b16d21832040c029004e431c0128283076601f40408f1b094a3bbc5998fe10d6e11ec18e408180523bf40c889e3004e0aac6709223218e00947d089730faa1b8c43a88ff005a0ecc36880310b7e00dc25181790102211c0758a9f063e28844e6841c8103009c01490c7004a25cc2df89e300623e843ea828305960aac1d980811dfa0d4c1bd8d191e9a1adc172832d06661f1c13d4037808a067c94f8cf7082900b60228f7b1146105467c8846804f00a477e8191008a278c1d980272076476c94a80310faa00b46248f4d0d6e0d4c01b8085118a21d404389a5157e02343d387bd11fe258424c8f36811b0ffc79b40879fb6434c85e86e307a1021601b8027207600a41d9802d18921adc4f1803123b63bf40c880451e363cdc1ff89a51fb626c485e82d90aaa3be40e2403780520ecc013903b005a3d341a98c490d6e4a548ed87d513c600c43688efd032201ac2db85cb10ee021c1f38535006e3c6c1f0875b0dc622fc8e940378052009c94a91db10ee172c2db83b3207600b47a683530faa1b4477e8191118a2034548900b21a628e440e816e805b00a41d98081063e00dc01640819dfa0a84160828a806f00a4013929523b61f544f180310da23bf40c8806b0b6e172c43b83e7102614d45488a971362134408e84dd1d86002c2a788b105b247cc78d869900ca16a2016c02702ea01f418f802913c6009c01892950da2476c81d8efd03220ecc016851f0daa1f1c005854f010a0b4c046803701023b7a046c6bd0dda1c0c18e85d308c611ec8f98986810b147c005854f00620a2c040c29300bb09cc79b40378e22226c8f985c10ba61422016c33920760ecc83781fb05960c7414886bd1f3d009e01489e3034a00bc0958027028a00a44f181a507663bf418f832b04b6085436c87d1004a04e418b91c70522118c23d882d11ce236c0e888ff182a0f146144027825600a44f1802f034a3bf40c8806b008a0ecc4e089c71b66402c26889ab004e0c7c195825b042a1f440128317238e0a44147835305760a4c845809b0146041c29a802d02e21a8c35682c90aaa14a40e2402d8a6a27047ed812b0052278c77e819100d60114265868f006e05c2013c9c1025600a44f18efd032201ac022805d0b7e05c402e89c7135600a44f1802f034a3bf40c8806b07661b643e88081005a14d42a280a3047616e4149882b051e0a2c7fb8025004e0b2c16982c115b22b5c18e817920ba23fc1e3846308f6053c797402d8d5200a44f1802f1dfa0644035802d006d020625a801d042900b64e08fdb0d1e174c28690a50b72153c016807d0b3d00de36c802913c63bf40c8806b0eca19a401b85b91df100de35486ad138e26ac4e08db3005e16e40e2807d006d01764d08a9b138e26ac26889c11b6604ac01489e3005e069477e819100d60114040808500fa3be47aa86a30d5a1aa404684df0a6a017436c8765038a00de01b87a7216a3c6a042c081025600a44f181a51dfa06440358045031a268454d89c121a600a4357808d0b9602143de842d1e35021601489e31dfa06441d9808507c1023635786a30cd20dac37a8faf102621cc10240858d5e1aa435689c713562704869900b1b6604ac017806b008a172c2048fcd02d210b425581d506a6121424088fb057640043c386d9019902064e090d31fb600a44f1802f1dfa0644035804523f61aa435780810b92139c3de899f09c21352040c02f00d627048fd86a3138e26ac268812b034a011403e84df09ba14d4286805d0db200b401bc0370ebd00b64e091fb0d521ab46d987a70f7a3c6c2aa90b50059017601781a506fa023445f8f1b0ec200de149820c805300a400c8037143e3f6c02e850f00c71724273868f1812) (ReplayFast.packedGroup 6 0x18343d486e3022d04a600e814d0d9e00cc2dc80450b9604ac113811f02b2351c1d9812902d2391c4e989cf033613444e184df029614d418d8cdc825305342dc803302b2172c113801d0d9e1b8c061871509a6153c2b186e309a60d4c3e8811f006616e4095807907660dec18b802102760c7c2f2814b0a1227044e386bb1b66134414884df057604a20acc35f0fc20c843314157834a3c720a7d18d004a472a043c12b010e052a0a6c06b008a04ac2dc814d06c230bc4e984d10c1a1a8c1d6801c829b16e4035802f008a172c095801d0d9e0eb450f8a292016434c0b889a10c6638c40b481650d52371c0a583b306a607540d2831f062e128c3e8848511f640020a1c87301dd04d63678188809301243d18c34825b027c00e41078d9a16fc08341298a6a0b22093c323174e0b52049c6ef0002024a092c5c106a6082208bc6b10e2a007208ac0150032223c0df835307ed042619183e2820f00c429f89ef1272137a02fc5cb1329016e1bf8a5514ba3d7445b888304ae127a015c05b00be00aa081c22b0b922b9a075d1791212030a074d03b1526024604f86cf0e2a1b8c07488770faa16dc048912b1522402c86983e50aae402400985cb081210b406e40e9813e00e436787150dc6041c07480eb0205041e36787150dc6125408382350fc23dfc516868f0225041e367809f1d6201d401c90090fda3b1c988846f08da3f6c843804d06c6061408180dc81e308d43f080f116c1040e55f8a6b0f5623fc43c8ca5118e258424c811e81d3027c36780dd0b96075c06a409f8d9e1c54371803101d20a6c8ad80eb134a287c5358ee71abe1254417809e81d314fc01886cf0dc603a42db84df143e434c45191de81d314fc01886cf0e2a1b8c7c78347046a1f841f286b1149e269450f8a6b154a125426f81ad08260e8c2f8841f085a129204fc53f00621b3c38a86e30536456c0748107022e01ac94a809f07ca2692074c71522b60a6c29f80310d3212ac36792e701d208bc0cd811301eb1c54371806b01462694075c3e5252903a62e5871522b61b3c0ea80d481bb1a6425586cf0e2a1b8c0da811f045e07540f385cb008a12bc06a88770faa16dc8958a912016155c009816481ab1c543718ee102ce274c94a82350fc21ac2066c5cb10ee28b47a18625154a3d5c5b0835320763c4a057c031015d032605d800a815f02bc3678740815f01ac02280af02561c54064800b0a1a3b9c51489af013e04240b740c9825626c405dc54f05b205ba057cd670e821ab44c540a5811e153c85293110b92164204ec19b034a0e8420f409b8d9a0072046c0150fa10216095804504c10176018805c81032474380407b8cea42aa032ca3902dd018e11a8f54808f177437a8faf041e07b400c888e808722342d7402d89fa13e4061402980320aec15f82b6804f1b9427390a5111e17040df402386a6122a00ecefd0052009c031801d05560e8c50b82250182431c670801f244600b40118043008a4bec02389b510f6161c2aa90ea808f1f6c36880310c664bec54d89b5082a128c0db841b08420c7c45f880e80873bf4014801d0556338401686d1018200c450b822500c6009c37188ff10ea0114319811506be2aa40a1402d8db223a465380770ec5008e77e8029003a285c1558ce12446030401882250746009c11a80450c664c3454d89b3082a128c0119131063e0c94474841c804700a4013801d1dfa285c11280c105563384863801f2446008c03186690b0e1b442df887b121d008e0968031046a1b94024855504c241240b8892d136a28b44e081070212038c61a84f109460754286850f0b82174c03e80ad12e208ba00ec063004e00a477e802300660c84032801d0f7a267c1f0924900590076032802300c6009c0148043008e044c52c839500f61b641bb801d225101b64e08384808f0194011802706ea01940358023004e04b411a80450c19010e0118065034a009c1908033025a018c11a80291dfa16e40a689c1138e26843278fdb1b66434c4eb84d113562a6c09a86d900da044c334806b0fc21b8c47f8a1b0c1a091c18685c50b86010c023839507360e641ab80810a1a144c0e2808509be14d429e853913d602343c187a70f5e1d7c12f82930461023603582bb019246f4145408580d61a7c266878701920272040c4dd09b21a7c36586d30a7a14e44f5825f057a1ebc3bf406d864204b42878b35186a43d2032c02700460c84019812d005215243bc832f1ece01e488492f3055a2a3416582c1077201943e3806d017602e40cd8017006a00ec13d8081039a05ec2dc814d008a35744e08f651f9a034c3a640819ece152401492f300ca01b405d802300c6009c0de854b118a0922036c5890b36030a032c029065e0eec7b385490046018c0138efd04421d840ff811f117e0924473402380c600a477e80230a920cbc7b3807900720eec4c880b90386192c0ff402380ca01ac018802700460c8c03180290c6644c454d813501ea1ef44cf40658062008c03188c5004e0c8c3ed80290226086452c8301072a04c412389d70251018e0148efd010200c40368a17022602140118065092a111450f8fdb00c5019677e8029010201b450b8027010a008c19187db14b20e5476881131e3601f403281e90eb204c416182471e6a4c42042c029010201b452c839502263bf450b80311e36)))) (q (q (q (ReplayFast.packedGroup 6 0x1c4008801d0e2a1b8c0048ef90d9e00cc022807d0256063c1d9803500d229ec53c88091f4e298c1da84df0fbe1f742de8dcb112e100c2e0816902ca20d40ef8a4513da29444ff8e310d020e7c6e84069806a002400e86cf0e2a063c1d98ef90186158c2ae854f006601146fe889700d2075c0d084030b8217540d9414f8066137c14081aa80d300743678715031e05640d440358012027400e86cf0e2a063c3e8815b00de01c40088ef90186158c2ae804500fa14d40d7806914f629e47d383b51c62047c15c901d02e6225c25587cd0f9e00d439d88bf1306244c0c9812b029d05ce0958ca50036053e1bd816880d3002477c80c30ac6056c008806900e201bc0d78535013a00743678715031e0ecc2ae854f0dc600cc0228dfd029a05f444b89d314e205cc2ea814f03ae06840d9cfcd063e096c077813911ba39120a7c0c30a9e37f444b87150dc61b3c022811f059212ac0a7901d018a2ecc39d83cb175906be00e8009013a14ec29a86cf0e2a063c1d986e300fa17442e7815914f636cc7d38a63157e1f7441f883d106629144f6908b14a227fc08f8681073e0ae480e8dd51ba225bc463895e82b31704004801d0186153c0ac418f864227f20adc0091df2030c2b1855d003a1c54371809d0d9e00cc0ad8183231a061c0c4c7250181061e03e9051038e151c0c74183846a1f843198a6882b7002477c80c30ac6157404e801d0d9e00cc022807d0256059c3e883b302b6060c53d8a791f4e291c4e28993076a38c4357811f031212ac0b4816506a6075418b9063045d060e0c1812b00120274019801d02ce0ecc3e880c30a9e01146fe88970352075c71881a113a6273c4cc89c3030d06a600480c30a9e00746fe8897013a01e41d987d10e2a1b8c03e811f095606a42a38077130e23ec489878720a20aec18e828908fa02cc11741a98186153c00e8dfd07661c54004809d0d9e01f40be82b9203a274c3e687cf14e200d439e41838256002404e8033003a059c3e887150dc61b3c022807d0a6a060c53d8a791f4e291c4c983b51c621abc08f82b9203a062444b84ab0f9a1f3c01a873b117e260c47d8913109e0dec0c9c25d037a414201ac07907661f441498fb90512006c01a82cb031b3cbc62441898dc623fc652884f00360dea0c1c535013a04ac0048033003a01e40b383b30fa2030c2a786e3008a37f40a6889702fa274c4e7899914e218344e1818303ae06840c3c0e324520aec35a8f8283071c54367811f0956053c80e8b0b161e0f2c39d417d8186153c00e8dfd0e2a1b8c04e8045001204ac718811f09560b2480e82bb0efa23ec3b6415b8012007477c80c30a9e1b3c0ad817d118e39046fe417d8b820024282415b8a6a1704004809d02ce3be400e86cf02b629ac1d9817315023db40be8d5f0a0905f603c8293051e0a2435d82bb0a120fec00b8fb882e7030c2a7800902b1059e01987fa82b71704061854f003a00246d981599bfa14120a7c0c30a9e1c54367807d023e12ac80e84010efa22fc512414d8e2a0a4c39a84f30511028636783ac813b0074017809d00d6028429f80a3026a0bec4e989f5029d04d611a814e814701ac0178045034a0a6c10080a28143027437385d30012007429f806b008a155427891771f6a028453d80aa813b002400e853f1df2027437885650a0e007c91080a380d600bc0d2829b014626944d78a7505a602bc46391a6813b002477c801d0a7e01ac02280c30a9e45dc05083a3094602ac53d8a8114f226b41da802f25f606b419b809d253a1072055c7150dc637f444b84be81431c54004853f005e04ac0d2829b014626944d78db31ace29d46fe87410e7a225c45f8d40801302ac24a814d001204d405f83610141002609a80bf0156039414d81a5005e0d842e580090b72391a004c0ab001210da09ac159003a056c09a87d107420cdc18b8353014104d61af80a181563ac42e585b9006604d424a86cf09ba028450f859920164a9a0adc01d02b202ac2e5815b02ce1254181416790e621e4943415b86be02ac36780a10225056600e80ab0b7200cc09a84950d9e137450f8a291fb626849888dc70356014c0d2813383ce04ca09dceb10b3211cc75f4025804a0c72055c0450b9602ac28681590276077405f86cf07510566055850d029b172c43b90d51482134446b413b8156143402285cb0256007409d816913a613442dc8210827700741af87d106be0d4c055850d022f04ac2dc80330d9e13741d98a2908960c5a055c5cb0256053405583610b0230bc4e78fa314422aa400e81170faa09e4094c3ef2419045e0a680ab06c204ac61789d3003a3e9c50889cf13863d0c268858103ba006402285b900661b3c6e3814b09be066c18f8535022e3ccc46f8fe70845045e1b0801903560f6c1e7811f0d32114c2d0890909c102ae0a680450b9604ac00e81170faa21dc36685bb0252416c1d0813b06a605a44e7900b1f46288451e8aa91026339440686051eae0c7c25288111f2219ec37386e3083a02ac05985650b4104ee0a6801d022e04a4366905b074216ec43b87d50066021c18f81f1062d04a62dd86cd10ee1f541958033010d045e00e814d008a172c09585b900661b3c09481170fa20cdc1d0918d062e006c012835302d2391c4e9819b09a2137c29a8f38822f01142e5812b046a0d7c3f0816913a6) (ReplayFast.packedGroup 6 0x1574366806b0e2a1b8c01880d9030613ec2ea8a651f7a0c5404e81b10d6e0da41b1841b02ea0a8c14e80f904f50176004800b0a9e033c00e829b0012017206cc01d0e2a031c004800b0a9e025c06780d90ac61574366806b0dc600c40c1903b14ca3ef404e86bd0fde14240d886f281b3007414d80090016153c02e40cf801204b2063c06b003a1c543718009013e1b3c29f803103063e3c14d8e5b01e902ae3ea8bdc811b06d490b40358b961b8c40e88ff1f3500260958035011a062c004408d806a02ac00485d300964c4451a8fa3202a0234758800d094d02ae01a8009262228b450e801d06f20232004c08d00123be2046c035025602340c5843e811b002401a808f0a9e110421f93111f6a29ec046801d0ba6012c51a8fa3202a37f438a8a330d9e2ddc51680c7112e3ac403a843f262228b47bb82d108a220a41d980aa818f288401a8279239102ae84390af0d761ad4152829f009a08f408c81fa811b00d421f9311146a3e8c7da8a7b145a3ddc7ed8441011e153c7748009003a114438a8dfd0d6a1b0404680111f02225c05589f503a502ae01789c302560694914408d887e012c00e802f143a176407d80ce806b03ac055806b006a077400c8045001204ac04685d30dce2abc4e989cf20163d0c7bb89db09e2153c2aa80c722f21c8c1d7811f188644ba046c0ab003a01ac01a8361001204ac04687d501b208a417f920d139e288413c40d9811a1f54055801d00d61b3c008803506c21b8c15f871501b21ac453d89d31c420504845854f023e4ae2046c4c501560074004806b0d9e00d40ee8361003201140958015011a30bc4e98fa7149226645388a11020a15943e184710de22fec3918da10df2379c010804f0dae0e540c641058032225c36781dd06c201f448482bf0e2a38840a084570f4e0f0c2a7848d131214d42d384190926047a055c0ab01d7143401a81dd06c20114004812b00be3be40b68fc90d1d02ae07587d5020a007401a8361025602ac5488279020e174c55789cf1f463ddc554907b0251041e0828035003a03ac0558a9104f20a1c00c8045001204ac08382ff0aca274c09a9178820f041401a801d01d602ac5488279050e0774022800900fa1c5406c89b514f611d40718e210a9e4812075c105001200d400c80450256041c2e986e7155e274c7d18f431332183455484f10d5e0fbc120854f0f8623ec07587a1057611d2083c105006a006402280090256041c17f85650de21f0c4e99179046e04d64cc8474820f00d400c8009112e041400e81dd06c201f448482bf0e2a03645088a7b020e115c71088df091a4232083c715057e24240ee8361008a26d45088a7b01c611d422b8e210a9e124c95c4105803a00d400480ab143e03ec06940db8f8612cc4c340d9a04a00d2069c019002a033a055c01d006a0d84095900b211602ac17f40cf912e14fc4d29287018b00bc0ab40ab8e2a0afc0ee80451b6626c40a08e2101b2153c87840a380fa22fc4638897123a0b344c14069864a41f49524035825600d403480a3014f16fc00e8d47056a31041d140a380d200d400e80a319c20a4c053924b118603ec29f8a1f101229bc05740a780d2007401a804509c228b450e80fa81470074034853f014501ee017812b05f901a601a80450dc601ec2e9855509e228d47d18e31015601a405340ab80f6174c37180450aaa13c451a8fa31c6228b450e8035001201ac101801d012e0de40618069015619bc31d85ea815712ac03e8b5f09362c6203dc0091df201a403d803d0ce600d42df80c30a9e1b8c3ea804501363f9c01980a703ae02ac25292a1138226c445285568157026c00e87d5118621d46fe90811019029e00480c10d823f9c794809b007a01f408f81bb09460414117849d13fa11e4947407b80123be403480c30aba1b8c01a87d500f502763fb8725074d025e03586e30faa011443a8dfd11fe29ec5408a79148e3db41da8dd9108e1e142238161012e036a03dc01d0e2a0e8c017854f025603ec08385bf0a7e28a40679177134201ec2a686590cb62d5c0538f9080f7129403e8b3b09362c4a034c0350b7e0cac37187d5003a026c38a827915222a64327928d000e155a02dc06b034a00bc195807d003a026c38a88c90536016c4e3814880b726ac5389203041900d6022800900fa04ac04e8033006a174c02d8069026a1ea451d89cf1c62047c0dd84a31f6608ba034c05b006a027403486e70ba601146a389f313f227ec7a18f7509e2034c72e406980b602740b38d4680b700d437385d30012027400e86cf0066011403e812b0e2a15542788a2d146a3ed45198a1d076a3e8c53d8b771c6237f408f80ab095601e41d980690a1a00fc26d8535029a016c15c82c914761e9c062873b176e0f2c5d7405b912e12ac03e8b47168a2c5402d862080d3007438a80090d9e00d42e986e7008a15542788a3316ee3ed453d8a351f4638c41d98dfd112e01f4061817d00ee01ec25d4035801200cc022812b1df200d452986f10aca1704283802100d204d43d4918d14760d7c8104069806a1bc40048ef90aca141c027801f0df202746a38bfb05a61c8c1af89f307c20a344fd87c1054a3dd413d908b02f500d60048ef9003a0274061854f0aba158c01a83a31fce06240348187231901a638a86e30d9e27f46c2831f11be2f3a01ac15b00de)) (q (ReplayFast.packedGroup 6 0x3f6c268803587620de42e080a4802701ac04289a901890026017812b070a00240894011800e0aa2004c06b008a018a000c001000f0024003804b0ba61b9c0e08a351f4600d4008801300821014918920c8083004c0088009000e012c2e986e703823ed453d8f43154a007438a890907de11ac3ea80e4802700d4008913f002200d400480070096174c37381c1145a007438a80911f0208d4550401180260024003804b0ba61b9c0e0801106c228d47d1916302dd004e00480070096174c37381c100220d847da8a7b1e862a9451a8fa3003a1c5448483ef08d61a840098005234a0d8401a8009000e012c2e986e7038228d47d18a2d143a143c26d85351e7d004e00480070096174c37381550381004601a8009000e012c2e986e7038228b47bb801100821f546a3813106be004a020c01100123b8494a80350012001c02585d30dce07045168f7702621f84009ce990621004600480350072001c02585d30dce070451683b51466007438a80111d62010436688c9019a19845bb807d0f4e20a48c181e88023007438a80350012001c02585d30dce070451a8fa3137628b4519855500821b340668f8116ee26dc009801120760ecc071816d05760d4c11e4041803a1c5400480070096174c37381c114664a543678b76806b0024003804b0ba61b9c0e08a2d1eee00d4451805d00be010407287d525a604c421e404180be002401a88a303ba010202fc05d006a4a4400480070096174c37381c100ba00d44518f43154a01947b9805f0d7a1b043e9884b10ea1f0c04040658012001c02585d30dce070402e82d3006a28d47d18dc31cba0e8c47d81d503ae42c202ec0350012001c02585d30dce07045168f771466007438a806500ba02443668b7708a21b047b940918012001c02585d30dce07047a18aa51f1e0d1c1bb8b6111be050a02ec065003a00d400480070096174c37381c11f6a29ec51a89bb0aaa0e8c16c8dfd07a6033479b4035803a0024003804b0ba61b9c0e08a2d00ba019401a8a1d06f21102032c3610012001c02585d30dce070451a8fa3003a4b9c8d2405d806a01748da8009000e012c2e986e7038228b47bb813106be025a02ec01d0012001c02585d30dce070451683b500ba072c02fc0092529017600e8715006a0024003804b0ba61b9c0e08f43154a28b47bb8a33046a0f345b08b77236e114418f88730d921b040fa40418012001c02585d30dce2f1c0e04035806a001c37380090096174c0e08a2d003a28d44dd8a1d06f2032201ac009000e012c2e986e703823ed453d8a2d143a00742aa814106f20172003c035000e3bfa01ac009006a0104003856500fd00d601a8361000e007400485650016143402f8ee7143e402c0324041806a0d84003801d001215940058ef9008216dc464809102dd010600480070aca002c02f803500321f0c378823703ba0d8400a809d11f6010204bc7e1087900d600380351dfd024600e86cd0faa172c43b8871147100d601a8007003a00242b2800b0d9e143477c805f0a3a02442db8097013e0c54582816e813f181c00e409790ee1f5400e800902620d7c62080ab2066025c18f89cf1eee2884188921d1019024600380090aca002c77c805f1dc2024404bc00900c90246004800b00be14348058a3d05a6469c43c900502dd01fe03c80f2806b01fc0a9850d003a001c01a806b001214fc0188ee7143e28a4404863314de0b4c1d980af234e230c3f6407f800e002410f403585260a6c670400780121b8c04b80351212001c02990090ace3b642194007806a24241b0801d0e2a1b8c00481dd057e02442a7800b1df2017c219809d0faa01fc8ef8007086102760b587ec8123077402283610032007438a86e30282027453d8a79001e00447d38f81032e05b201ac097003a002401a805300ea402421f85671d6210a409d81331db20d7c2868ef90122027c75f84670c1240cc1a38748806b025c00e87150dc6002402280351df2017c3678091013e228c7c782350fc203c4185887913a628e472e811f0d32022e0ea8bb4806b002400e8097006a002c2a789b70d9e031c0678f3701aa40ec3ea804500721c5437184c51f8a0ecc02784ff00aa00b406c82bb05822a8404580dd01d226d4071801125aa3c02074cfa714c6004c0b640dd801240ec1a9837b1e9a1adc07c906e81171f54004801d0d9e26dc005854f008a1c5437188c901160374071800f00220c2c4e9901a81bb1f5400e87150dc626d47d38a630026406a06cc07905220a2435a86c1053e03e48bf408b801240ec3ea800b0a9e007438a86e306a6210c7a6823d063e0aec04590810f0d035606787d5003a1c543718009046a04c41af89fd06160c8c4fc9033094a3f9c74e40cf8faa1b8c00e80091bfa361447f887514f640ec523905f0766211c19e91ee818f0024005854f003a031c0cb80d4818f1b8c00e80091b0a4a5201ac0090016153c04b8035013f21dc00e86cd0b961c54371800901e203a201ac5cb012e007438a86e300123b8404886731f1e00d411a87e101ba0c2c4e98a38812f044c04b890906c20074371800903ba0afc035809d0a9e002c286805f00623b9c219807f143e1fb4506839508b1027615f81dd008a007493e8140812f027404b843e813b0074004809f1df1025e063805d07460024005854f003a025c25280cf0ac6) (ReplayFast.packedGroup 6 0x16242614065861e43f2015c0070bce004e015801300ca014e003800106d620a416883b3042a093c2414013800e014c01587e91f8e004c1b582050d76064202ec0070fd208140df90950b8222fc1d88aa30e75004e003832100a63f1c01591930dca3adc00482d100ba01dc189809f015628b41d885c1055e004c0df81b90dee14841b389c88157000400e80770a6a00cc367805300fa270c1da8bff1b9642aa04fc00705a21fa40048075072a0bb414486bb0d6a0a9410281f506ce0d2a02ec00700ba00ac168832100a63f1c8c986e5003a002475880751d6e01f438a81e90f4e027c1768291051a0a4c05580ad145a13b41d8854f0b8202d4080846f020502b6000832100660074367802b02563ddc4e183b506122ffc6af835303ce07f2055c0070d9e464c75b850d0996004c39e85c114d63f6c1d8409f800e014c7e387e9001200ac75886bb0d6a08140fa8367047d0176003800100a63f1c019801d0d9e01f4004805d0a6a01dc212814f215620245378dca80bb001c19080531f8e00cc00e86cf0056464c04f805d0a9e023c2869298813f001c01582d100a63f1c3f48033003a1b3c8c986e500123ac403a8eb70e2a0e5417682890d761ad40dc8293040a17041b383b1047e28b44138a1d076a22fc20084dc8057001c029800900f200ac032836b04de3ebc02383b3062e1b942aa856d0a1a030c17b838b06a208e414786bb0e4e1c94921820e80cb001c00e88c90b7e13ac36780530e2a002411a82490fb60b5408f8a91152e275c5918a710b0e4a9400b8ca48057001c0298eb700121fa47e380110dca1554015836b076608140df83170b820cc419d84f107be28d40bc8fa31c6100ae003832100a600442aa8fc7006600743678009005614d42a180610a1a030c04f857500ca176c1ca801280c3018461a409f800e030c05685db0ae901960008007003a01dc29a80330d9e014c75b807d0e2a0024212814f143e42ac3d58c2c8057001c1908053002215543728fc70fd200cc00e86cf00fa1c54095800900ca00ac61a8a2d1f6a3ddc4e183b514f60c245ff8353023e08140f486bb212a1e9c45f8781220e1cec1498e4a8057001c0298fc700221554032805d001201e419086e50fd200cc00e86cf1d6e04ac28684cb0186004c2e085db0bae13c42ba8a2d146a131c32189c3076a3e8c09e8bff028a372c04e802b023e05ec0cd84ef0dee39c202ec00706421b94019801d0d9e014c75b8eed0a1a01740094065800e08d402980110aaa1b94019801d0d9e3adc03e871502560024032850d186a3a840248a351f6a0c147d18a7b2116058c08f80d10ef607a2032c007046a014c00885550dca00743678eb70e2a04ac03280ad0b8213c45168a351efe3e8c2054065800e0e54004832100a600442aa8fc70066007475b871500ca0d4c849811f203a30b44e0928c80cb001c19086e50066014c75b81bf00bb17042788a2d13864a32029c05d003a002436785b9092a00cc26e8a1f14523f6c4d084e70356014c2b3813280bb001c02e836b003a027c27586cd1192001c019852d00c9027e003805d1f5e0dac00e812b00121b3c08b83b30302143c18e89c1138e1bd4010801b201629c41038d5d0812047c652405d803a017404f80a58d9e43f42dc849500660be202ec321003a00cc02e409f800e1fa40228321046a007438a812b0d9e43f42dc80331382271c4d08fdb1b66402c4eb898b09a229c456484e700e201bc26e84df0dea143428985150a6a14ec061854f013a21cc44288870f56357c14c8295013e0c24123835d06aa1a9c3f287e313ce1df448189e8813f0a4c00e88c70f56002403c8395078e0a244b382c10cf619f4394811f05710276003820503da0d4c4e84081800e04ac8f283bf0611004e0038033026202b40df8353029639ac1844009800e00248ed80070026027419187db003a267c3d380811ed62324366829b0262002429f800d0e86099c53592c925bd02760038013003a00247b580310536153c01f816f04e61102040c01d002604c411a8009076e020404bc0070002012c37791eb0062287c7ed898b021e01ac2714081803a004c0048131046a105a009c2350012004c3ed801d01360204048838714d6072a048c00702ba464a042c6e51f7e139a040c01300db007438a915a8027001c004801d05361c54009807d0a7e3f1c00886e50d9e018c4bc802480c7001c75b8a6b14de3f6c40481c10b82085a012c0010e821cf445f8a608027007497380070002007429f80310d9e1c5414d8131046a10ac08989a914de20bc4bc8741110a1a64255893a8013002400980071f5e0dac1d980252395016e2dd80630221004e0038009003a08d429f8013180e3daa004c007003a0a6c01781a50256002427586cd1192016c1b58065028a001c4e089c71fb613445388379088e030c2a7802680cb001c7d786f5008e08142dd811110e6018e95e881680b71b3438a802f046a1f6c02e805b164601b202dc1131df2016a02ec5bb02224af416a4009800e007401781a5025600241b5805f063e01740318fc7037e17040a286e5138201047ed85552149018e09584e72106051202ec0070e2a0a6c0d286f5040e1eac463805c80bf001c1d9821480bb00bc095831f028a14fc4e38a710e7d002600e823500121b9429f8013070a010602589c1138e))) (q (q (ReplayFast.packedGroup 6 0x2401986d1066a0444286858b003a17e4464805a8037001c0958009002a02fc0168eb7008e1b94367803300aa017428680650b820ec45168a1d0036136a032c007001200b402e8521005604ac0198055003213bc4428015000e06e4131808080bb001c095802d001200cc02a8015008e1b9475b805d0b820ec451a8fa3205e00040038009002a01542eb808f0ac215ac015807500fa006444280770586261c46e88cf15c6191c82882230436066202ec02d00c900ee1e187808037001c00480bf00563ac403a86cf002a011c372801909de3adc03e8715110a14d40f487a70f9e01dc01f8521010217041d88a2d076a01748838017003600ec07f92eb0911017600388bf0e6e03bc02e836d1e5d020600382af037e07ac37b83651e5e00ec1214077800e002405f87a7002a011c3728eb70e2a023c2a780650b8213c451a8fb51f4629ec3c084490efa01b6226816c80cb001c0048019110a100a02ac001000e002405f802b0d9e005402386e51d6e01f438a8019110a1fa415f855500f2010c4da8a1114f6037c3c087a7130e0ae4246853500c214342d384bb0bb645040df81b90dee04841ca80828087001c2aa80191f4e3ed497b8026805b002405f871500561b3c3498007001202fc3678019110a1fa437a820703da0d4c2e0802d1d62159c0ca402d8b7200cc00480bf0d9e04ac00c8d37044e274c805811f0d32134451b80fd09bd00ae003800900320154447802b0dca010c00e802d00c6072a02ac06d00590146025806b057e0774134402b800e00ac016801d0e2a456c0234043803a00b401ac32b0b7e0932016c0070056002400c80bf110a0a6c38a802d0d9e14fc01a807d008e00943728062806b001c0158faf005a002400c8885017e1c5497386f503da17040898007001202fc1e48c1d003222140ee83eb08b500b60038009017e1c5414d8019110a00ac7d7812b034a00bc016807d008e14fc3728043008200d401286c9245100d60038009017e3adc5358a6f1fb6202401a4043800e3adc05f806b057e07742aa80d31362038a016c02f034a002405f92e7000e006437a8113040e01140ee8353144500ae000800900320e5c163801513f2275c19187db14e22804548801d01360a6c38a88c9101e1cec1f983ed10e61e9c0d1848d0d32261a009c6ef01390026003802d0012004c01c801d23b6267c7b5807917f61c8c16981311d320a3414982a5008600ac464832301ee275c50083f303360142015c0071d6e04c437787e91f8e08140bb817506de00ac13d831f0dae44a2021c02d0012004c0038f6b0a9e267c8ed813100f200e41db80430b92043c51a8fa3180e014420481b480a315ec2c480b68087001c2f3402d800e004c8ed8007003a01440048013005a46ac77c83411e6d00b602887db003a1b3411a8715010a044c003800900f201443ed8323003a232436681310dea00b42848077009e0154439880f15222a5c4eb8a71048e0c341a982090d821c7414982a5053e111c021402d800e131402887db003a23243668131046a1c540048013007217042ef802d0bc23f1403285b705260b545488a972016155c53884091dca06d408f853519b901de00386f5008a1f6c191801d11921b340988009002600e428481bf00420d4c18689fb13ae3dd4548901b024e06d48274051826201dc00380091d6201d400987e902260b4402586e5013e3f1c0ba8081011a17040ea81c1210e28d40288fa30145027e003801d0226012c16880091d62004c36787e9007212542e484e7145a28d41da8fa3194a34b4442856b0ade027c2f1813716621a0c02880a3813a001c3f486b30d761bac0fa83431391027e0038885037e0d4c0b4407780260024098804500ee00444db86e5011b004404085c114620702040c0071f8e0abc0df81eb08060d9c894852106920f7a03bc007003a004c00486cf026200e403b88850102139c5168a35076a3e8c6529159023d02060038001003a04c403b88851116221c00980090d9e1fa401c84c50dea023429a8dcb14d6402c04f802d0bc23f1404083bb0e4a0bcc45e409f800e1bd400980090a120824027805506a6027c80d81b50f62426a046c007098a04c403b8885003a004c00486cf0072028c2e085df005a17847e280650526357c535900b08120232051c0070dea007403b8885001201e400986cf0fd200e42848209009e0d4c04f80b7194a06d4535900b2035027e0038009091e047a03bc001001201e400e80130d9e00e404f85c909ce28b451a83b51f4610240da811f016e329403b8c192155027e003800100f21fa401c84c50dea08140f6836706de177c01685e11f8a0194152829f0146002c04f857d00ee306404080b307761c9414888bd08c611e44678593045e1eac33e8e888147146c28e827a813f001c26280391f8a1fa437a81ed0bc2177c03c800b0aba027c13d86d70e221b1c2c487252201027e01c811b02a202da032c07900720194040899103c23a5a040c5470a863f42032c3bb0e4a0a3a015c0070dde0b5c04e8f790611004e009812b0012029c00980091a8e001c00986ef003a002474c83210056029475b82af010217044fd8f75202a1302015c00700560074190801300123a64032808113f2275c5008a711e861bbc15785c100fa01144cf8f6b00f21c8c169854f001a0a3414984f10146) (ReplayFast.packedGroup 6 0x17c00c88850425002600380030012003c3ed85bb064a00743668581006614b404386630dea21cc1a982050d820302007c007000600242c0800f0f521bbc00e82350256011401985b90d9e18344c5821d138e274c50f850d0a1e0fc426f8a530aca14d42e085071c62005c00f811f016d0026017801d046a04ac2dc8008801f000c00e8581046a04ac02280330b721b3c0048673001e01c40378fe70746030479486bb0d6a0b2c160801b063e1a4c003812b046a007401985b900121b3c0158873110a221c445802d1aba00d48058a3d090e181433e811e806b000c718925d0376106a016c017009e49b2015c007224d006e00180070d9e00cc38a87e90256052c4e089c71b66402c4eb84d1013a137426f88850a1a14ec3d580c30a9e1e043c186a711fa240c3318247073a0d4c4ff820913da17042d6400f800619cc019812b008a09544c589b508ea3f9c2434009808a01ac40080a0800b30bc0928d368007001c00180930002001c007807d0012006444780030f86261c00286ef0e461e74162801b178612e40b7401b81ae0022007c01b0a1e001400080070012006400187c30b92077402286ef0e4601643ce854f18120aec51a89bb1f46038c0b7800f22b1006e003800306890016003800903ba011400e8003003204ac0198005111e006c015802d065616fc02e8faf180612b42e0835302da274c4e784d11386235c21287c301120262016c001000e00ac002801b00120064447807d02560774022801d00061bbc00a8d9b040e17041a98e2d02da274c7a18a7119d61f0c02c8bfb0586261c2a7803f117e237425c84f115c6047c2618293219900ae003800500120064095801d00061bbc01a806b01a6081c80592f68037001c001833e800b000400481dd003a1b3c0018019206a1c8c1ee4003800e0014026851f005a3ebc001801b02ea464c37280090032223c75b802b0072001c000804d001a006c0168bc30076000c015801d1d62002400c8005111e01f450190990b1a151c161898711ee3cdc31b8122807328b41d885c1037e07b40f581b906da001c5e1803904c627248378ab70c361282026c001000e006c0168bc30076000c015801d1d621c5400291930dca002400c888f1d6e01f401c8f3708060bc42e083b1145a28d41da8fa30cc2469480e82e70a8e23da016c0070076000c0029193005a002201dc007000a000c00d81750056002400c801509de117c05486b504c500b600d8094800b001c001801b0056002424a801d0d9e3ac400285b700b604348044005802a0f248048c1d009617242738a2d146a28747d18005201e40242e48ec7092a136c29a8e6d2215001600a90090b92012c1e48c1d201e001c03a90090b9212542b78a5f009a2f0c26d8535030a442a001c01b0056002402282bf03ba007438a86cf00aa001403e802d0dca155403c91ab007614340068c35028e28d47da8003137629ec03080df0f0214d43d385a48077001c01685550dca00644478715057e011400580570b82176c0e084bb146a3ed44dd8a7b0075015e0038faf037e07b40ba836d0d7e015c52f402d800e02f4023400580aa0074367800903ba0afc2db80050dca172428785552086000c0a34005800e011400482bf003a01542db805b005a1b3c0348ec30a1a400c29a80730006146c37a84c5003640ec7d788c9005600e403c909d09f208240f6835310e6205c18f8c49000a11d405c82a50dbe2c22002c007000a006c01589b513663e9c501901b023e4262039c0070006006c0158a91153626c45058475213101a6003850d0dea131400d805b20763ebc464871500120afc0158039143e13445068a97213a13e410481ed10e6205c18f8c49072a048424983d9036a047c0588cdc805b001c37a801b003a01542db805b20763ebc00481dd057e0114005854f0ac600b410481ed06a621cc034800500063eac0714069800e011400481dd003a006c005854f00aa16dc02d903b1f5e23243678715057e01a440b912b063e0c9c19486a70d5e1f5c3ec8c491d4624ac28985151982171403b800f025e038c4da89bb1012266c54184df0f0214dc03940778a2a144c3678715008a17140b189d309a22924119862309be1e04038806f00e714ec3d6925a80d30114548900b1362038c007816280b700241ac810880ab001c004802b00360054763903b06da0154008845f0d7205d402b909c80ab002400d83c9183a077415f80550b92139c2878a35028e3e8c7804055800e002400d80152076006444287e9005600e426286f503da00b400584f91f8900b6262802b003600e427e8fc48037001c016805523261b9475b801b065604ac0158009003200cc36885bf00b62324034850d11ae15b450f8a2909a215442a98fdb13422a5c1d88455102a17340d3819d0d5e1f5c313807323f501a6003801b001200640158055005a464c01986d10b7e016c46487151d621b9475b812b011e153c77680650b820ec45168a1d13860ed4212845522921002032c0070032478a02ec00906b20f8a02dceb11e36094a02ac00700120afc00c802d1d6e01f400d812b005600cc36885bf003a1c5446480550dca15540218eed136a29bc53d850d01be1e0456387a707860bdc16184bb0c6e23da02ac007008e1f6c034402d80360cac016812b092a0cd2016c01b00121404003832b0256)) (q (ReplayFast.packedGroup 6 0x3b3c1598da507f2260a003c009000e0044447400b80fa00260018007001e46a4001800d00160014007800904b208b2007c003000a0034005849507564b4a006c00d00320054009800b000200440018005000e00348c986e5111e3adc03e800f0a1a0eac46b8a1f003a147c2908fdb20161c541d885c1037e0d4c84784b31306261c45f87a70b1a1f3c888813f07110036002800300260034007850d0da216dc004804b0b921b942738ae5145a14d450e811d23f900360098007000a002c007850d001a0eac46b8faf143e28747ed8a3f09ce1bd457385c121aa21cc10280670bd9003e00780170032005600280070016000c009897b04b2464c00a823502621f6c08540198006001c0088f1b1dde0b0a00bc00500020044001800b000e003c345888f23263adc03e808f0a9e005c75880190f4e261c16184b307fa1044207840d069e12745214019800e004c00880050016003c8c9801d0b461c54095868b1d6e023c2a780190b820ec451a8fb51f4629ec224806d0f01006600280070016000c008800f2326023c2a7807d1d6e223c34580171d6201d400e8715025604540dc81bf18aa0d4c3c08a7b1f4e423c0458162802f00440098007000a000c368801d0e2a03ec29f8a1f10123f6c4eb8a6f004e0ec401283530b820a4c83d81b91d9e3aa2007c005011e005c0098005092a16dc2b385c901da003a00bc0130002000c0088005000e002c24a85b711ae38cc50f817f1fb6402c25984e71bb62b9c21d84352509004e0058003000a0392008c0190017001400191c9000600149488003000e001400591930dca007438a8011204614fc36780130872110c53782d104fe1d02009c005000e000c00591930dca004400e83471f8e03bc03181ac8023000c0029291000a0b440038005003a1b3c00591930dca1c54008819f00262b2c0294013800e000c002802f003a00440cf800b23261b9422787e91f8e010494b922880230014000800307464c1a005c0050006004400591f48023001c00180050012002c8118235003a113c24a92e7012d002e00280030012002c27392908017000c0028001001217240258a351f460e8c168890b202a008a004c113000b000c00280110002000c0038009002e0064447807d000a01ac00987c303920b0c4c384b107fa002c28f852106f22adc018884c801700040018007002e002400c80130f860b0c447807d130e0ff420684b311ca234c00280450016153c2b4855f15623f444da84071485005e0018005002e0046008807e802f001c004801900d6004c3e1801b00b2153c00b81528037002400c80130f8601ac002800b0a9e159400bc5c9000e000437781dd000a011439180150f3a493c15d8fa88027001c001806b0012077400282bf002e14340a3803100261b447618a290c6646a200bc009057e01ac00281dd008a002c2a780e3136a4bec00ac007000646a2009c00700061fa400a8a648013000c004800500fe0024008c005001f000c2578fe700f215f42854009800e000c004806b000a408c02292fb1ed626d405d40098012000c003855500d600148118235089e011401892fb009226d416c84bc8013001c0018005204602440018007089e0014811823500d60114018862313a605c450f92fb14de1bd400487e9068e06b40738409024a406a004c5b70035001600180130022002400f8005063e005c28688d7143e3f6c61a920c800b000c00f8013241a00040018007001e0a1c0098faf000a00644478009025601142aa80431fce3ccc4da8c4901be04e46d583c105d61c9c92181b8802f001c0008003002216fc01980131f5e00140078019111e01f400b84ad0f860d4c4c390930965005e0018007001e007c1438017000a002403e812b008a1b942aa80430e2a26d453d80df0f0201943d383c30bb612ec2d3401f800e000c0008017002200140078019111e002403e80fb0a7e287c51489b1135e014411d80da802f001c0008003002216fc019800f0032001403e802902be3c6c01b898480270044007812b0afd00460018007000a003c00c888f002a4a1a007c0070006004400785bf0da200cc0048005008a44fc06086e50aaa1aec36087271dda143406185750bb645041078873041500460078005008a01ac00e8003000e16fc275803300f610e429f86af2385003e019800f0006001c00880051f8e0024022801d002617643d486e50aaa005c0608a7b070206e2009c007000a3f1c3f4812b008a29e44e78013002f000c0048005007a19cc37285550f021e9c3d58392801f0044007801c8023000c19b805e801f001c00186cf000a14fc0358fc70fd200cc095804520224bec31989cf14de28a410b85c102d202741df8419212900260038005008e02f40038003000a00442df80470fb60c9402280330da2002411284390256194440a4009800e011c11a8011064a04ac2df80ca800b001c007852d000e000c00f812b00123ebc37a8017000a273c4e189d3133213440ee800f0b76011401986d109be235c08883f10a6a143418f8f331892008412e84710a0e153c070401f800e04ac0048faf0dea005c002800f0b76007a002c0070009007e4e984d10037028400e4017800e000c37a800f001204ac1b583a1041e13ac2e08017139e270c0198110802f000c00080450812059425190de801f00240018007066e) (ReplayFast.packedGroup 0 0x3400280010022001c00580031e12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529932 : (runProg 6 (evenMask 217) (s529932,get4 s529932 0) p529932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [3, 51] (by decide))
  have Z1006 := (m.lowC 19 0 [18, 17, 23, 27, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [18, 17] (by decide))
  have Z1008 := (m.upC 19 1 [18, 23] (by decide))
  have Z1009 := (m.upC 19 1 [18, 27] (by decide))
  have Z1010 := (m.upC 19 1 [18, 3] (by decide))
  have Z1011 := (m.upC 19 1 [18, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 23] (by decide))
  have Z1013 := (m.upC 19 1 [17, 27] (by decide))
  have Z1015 := (m.upC 19 1 [17, 51] (by decide))
  have Z1016 := (m.upC 19 1 [23, 27] (by decide))
  have Z1017 := (m.upC 19 1 [23, 3] (by decide))
  have Z1018 := (m.upC 19 1 [23, 51] (by decide))
  have Z1019 := (m.upC 19 1 [27, 3] (by decide))
  have Z1020 := (m.upC 19 1 [27, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [18, 17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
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
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5873 := (m.poolC false [5] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [6] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [9] [] 0 0 (by decide))
  have Z5877 := (m.poolC false [15] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [20] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [24] [] 0 0 (by decide))
  have Z5880 := (m.poolC false [29] [] 0 0 (by decide))
  have Z5881 := (m.poolC false [30] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [34] [] 0 0 (by decide))
  have Z5884 := (m.poolC false [39] [] 0 0 (by decide))
  have Z5885 := (m.poolC false [43] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [53] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [54] [] 0 0 (by decide))
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h11 h21 h34 h40 h76 h106
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u12 := (R u76 Z565 76)
  have u20 := Z989
  have u84 := Z990
  have u98 := (R u34 Z1712 34)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u85 := (R Z5878 u21 21)
  have u104 := (R Z5884 u40 40)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s529932 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2950,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z786,Z3598,Z786,Z786⟩,⟨Z1533,Z5087,Z1533,Z1533⟩,⟨Z2259,(R Z5735 u106 106),Z2259,Z2259⟩⟩,⟨⟨(R u65 Z233 65),Z3077,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u85 Z1057 85),Z3824,(R u85 Z1057 85),(R u85 Z1057 85)⟩,⟨Z1600,Z5241,Z1600,Z1600⟩,⟨(R Z2457 u40 40),Z5861,(R Z2457 u40 40),(R Z2457 u40 40)⟩⟩,⟨⟨Z350,Z3218,Z350,Z350⟩,⟨Z1245,Z4328,Z1245,Z1245⟩,⟨Z1811,Z5409,Z1811,Z1811⟩,(R u20 Z2648 20)⟩,⟨⟨(R u76 (R Z614 u75 75) 76),Z3312,(R u76 (R Z614 u75 75) 76),(R u76 (R Z614 u75 75) 76)⟩,⟨(R u84 Z1422 84),Z4771,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u104 Z2062 104),Z5580,(R u104 Z2062 104),(R u104 Z2062 104)⟩,Z2810⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2985,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z814 76),Z3633,(R u76 Z814 76),(R u76 Z814 76)⟩,⟨Z1550,Z5143,Z1550,Z1550⟩,⟨(R u45 Z2297 45),Z5757,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z271,Z3100,Z271,Z271⟩,⟨(R u85 Z1106 85),Z3853,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1633,Z5267,Z1633,Z1633⟩,⟨(R u49 Z2492 49),Z5881,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u104 Z395 104),Z3248,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1294,Z4544,Z1294,Z1294⟩,⟨(R u104 Z1862 104),(R Z5457 u106 106),(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u113 Z2719 113)⟩,⟨⟨Z683,Z3328,Z683,Z683⟩,⟨Z1474,Z4810,Z1474,Z1474⟩,⟨(R u104 Z2078 104),(R Z5632 u106 106),(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z2837⟩⟩,⟨⟨⟨Z88,Z3016,Z88,Z88⟩,⟨(R u84 Z924 84),Z3729,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1566,Z5169,Z1566,Z1566⟩,⟨(R u109 Z2325 109),(R Z5799 u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z300,Z3167,Z300,Z300⟩,⟨(R u85 Z1157 85),Z3888,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1657,(R Z5292 u106 106),Z1657,Z1657⟩,(R u113 Z2515 113)⟩,⟨⟨Z469,Z3269,Z469,Z469⟩,⟨Z1327,(R Z4621 u106 106),Z1327,Z1327⟩,⟨(R u104 Z1953 104),(R Z5489 u106 106),(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z2759⟩,⟨⟨Z714,Z3412,Z714,Z714⟩,⟨Z1496,Z4858,Z1496,Z1496⟩,⟨Z2189,Z5662,Z2189,Z2189⟩,(R u104 Z2872 104)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3043,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1007 84),Z3767,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1583,Z5211,Z1583,Z1583⟩,⟨(R u45 Z2383 45),Z5832,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z325,Z3198,Z325,Z325⟩,⟨(R u84 Z1209 84),Z4156,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1765,Z5352,Z1765,Z1765⟩,Z2575⟩,⟨⟨(R u11 Z531 11),Z3286,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u11 Z1360 11),Z4693,(R u11 Z1360 11),(R u11 Z1360 11)⟩,⟨(R u104 Z2007 104),(R Z5535 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z2784⟩,⟨⟨Z748,Z3472,Z748,Z748⟩,⟨Z1516,Z4896,Z1516,Z1516⟩,⟨Z2232,Z5713,Z2232,Z2232⟩,(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2963,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z799 u12 12),Z3603,(R Z799 u12 12),(R Z799 u12 12)⟩,⟨Z1537,Z5111,Z1537,Z1537⟩,⟨(R Z2267 u12 12),Z5742,(R Z2267 u12 12),(R Z2267 u12 12)⟩⟩,⟨⟨Z249,Z3081,Z249,Z249⟩,⟨(R u85 (R Z1070 u81 81) 85),Z3830,(R u85 (R Z1070 u81 81) 85),(R u85 (R Z1070 u81 81) 85)⟩,⟨Z1604,Z5253,Z1604,Z1604⟩,⟨(R u104 Z2466 104),Z5865,(R u104 Z2466 104),(R u104 Z2466 104)⟩⟩,⟨⟨Z355,Z3229,Z355,Z355⟩,⟨Z1256,(R Z4396 u106 106),Z1256,Z1256⟩,⟨Z1815,Z5415,Z1815,Z1815⟩,(R u84 Z2670 84)⟩,⟨⟨Z618,Z3316,Z618,Z618⟩,⟨(R u84 Z1431 84),Z4776,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u104 Z2066 104),Z5593,(R u104 Z2066 104),(R u104 Z2066 104)⟩,Z2815⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z2995 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z819,Z3641,Z819,Z819⟩,⟨Z1554,Z5147,Z1554,Z1554⟩,⟨(R u109 Z2313 109),Z5767,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z285,Z3104,Z285,Z285⟩,⟨(R u85 Z1110 85),Z3857,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z1640,Z5272,Z1640,Z1640⟩,⟨(R u49 Z2498 49),Z5887,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z406,Z3256,Z406,Z406⟩,⟨Z1306,Z4552,Z1306,Z1306⟩,⟨(R u109 Z1899 109),Z5462,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2734⟩,⟨⟨Z698,Z3375,Z698,Z698⟩,⟨(R u85 Z1478 85),Z4822,(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨(R u104 Z2082 104),(R Z5636 u106 106),(R u104 Z2082 104),(R u104 Z2082 104)⟩,Z2841⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3022,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z967 84),Z3738,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1571,(R Z5175 u106 106),Z1571,Z1571⟩,⟨Z2329,Z5810,Z2329,Z2329⟩⟩,⟨⟨Z306,Z3176,Z306,Z306⟩,⟨Z1165,Z3892,Z1165,Z1165⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5297 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2522⟩,⟨⟨(R Z482 u12 12),Z3273,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1334,Z4641,Z1334,Z1334⟩,⟨(R u104 Z1966 104),Z5495,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z2769⟩,⟨⟨Z718,Z3418,Z718,Z718⟩,⟨Z1503,Z4867,Z1503,Z1503⟩,⟨(R u11 Z2198 11),Z5679,(R u11 Z2198 11),(R u11 Z2198 11)⟩,(R u104 Z2880 104)⟩⟩,⟨⟨⟨Z194,Z3047,Z194,Z194⟩,⟨(R u84 Z1011 84),Z3774,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1588,Z5216,Z1588,Z1588⟩,⟨(R u109 Z2409 109),(R Z5842 u106 106),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z335,Z3202,Z335,Z335⟩,⟨(R u84 Z1219 84),Z4193,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z1786 u33 33),(R Z5366 u106 106),(R Z1786 u33 33),(R Z1786 u33 33)⟩,(R u113 Z2602 113)⟩,⟨⟨(R (R u11 Z536 11) u12 12),Z3291,(R (R u11 Z536 11) u12 12),(R (R u11 Z536 11) u12 12)⟩,⟨Z1378,Z4725,Z1378,Z1378⟩,⟨(R u104 Z2011 104),(R Z5544 u106 106),(R u104 Z2011 104),(R u104 Z2011 104)⟩,Z2790⟩,⟨⟨Z759,Z3501,Z759,Z759⟩,⟨Z1520,Z4901,Z1520,Z1520⟩,⟨(R Z2240 u75 75),(R Z5718 u106 106),(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z2969,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z803 u12 12),Z3609,(R Z803 u12 12),(R Z803 u12 12)⟩,⟨Z1542,(R Z5131 u106 106),Z1542,Z1542⟩,⟨Z2276,Z5746,Z2276,Z2276⟩⟩,⟨⟨Z257,Z3085,Z257,Z257⟩,⟨(R u85 (R Z1075 u81 81) 85),Z3842,(R u85 (R Z1075 u81 81) 85),(R u85 (R Z1075 u81 81) 85)⟩,⟨Z1608,Z5259,Z1608,Z1608⟩,⟨(R u104 Z2476 104),Z5871,(R u104 Z2476 104),(R u104 Z2476 104)⟩⟩,⟨⟨Z381,Z3238,Z381,Z381⟩,⟨Z1261,Z4516,Z1261,Z1261⟩,⟨(R u34 Z1822 34),Z5443,(R u34 Z1822 34),(R u34 Z1822 34)⟩,Z2675⟩,⟨⟨(R u109 Z657 109),Z3320,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u84 Z1438 84),Z4784,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u104 Z2070 104),(R Z5601 u106 106),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z2823⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z2999,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3647,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1558,Z5153,Z1558,Z1558⟩,⟨(R u109 Z2317 109),(R Z5771 u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z292,(R u109 Z3137 109),Z292,Z292⟩,⟨Z1118,Z3866,Z1118,Z1118⟩,⟨Z1647,Z5280,Z1647,Z1647⟩,(R u49 (R Z2505 u33 33) 49)⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z3260,(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,⟨Z1318,Z4568,Z1318,Z1318⟩,⟨(R u109 Z1912 109),Z5472,(R u109 Z1912 109),(R u109 Z1912 109)⟩,Z2748⟩,⟨⟨Z703,Z3382,Z703,Z703⟩,⟨(R u85 Z1482 85),Z4844,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u109 Z2122 109),Z5640,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2861 u40 40)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3026,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z988 u81 81),Z3758,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1575,Z5195,Z1575,Z1575⟩,⟨(R u45 Z2333 45),Z5815,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z314,Z3186,Z314,Z314⟩,⟨(R u85 Z1169 85),Z4045,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨(R u34 Z1726 34),Z5308,(R u34 Z1726 34),(R u34 Z1726 34)⟩,(R u49 (R u34 Z2530 34) 49)⟩,⟨⟨(R u76 Z486 76),Z3278,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1340,(R Z4657 u106 106),Z1340,Z1340⟩,⟨Z1989,Z5504,Z1989,Z1989⟩,Z2776⟩,⟨⟨Z722,Z3425,Z722,Z722⟩,⟨Z1507,Z4879,Z1507,Z1507⟩,⟨(R u11 Z2208 11),Z5699,(R u11 Z2208 11),(R u11 Z2208 11)⟩,Z2888⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3051,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u84 Z1016 84),Z3814,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1592,Z5220,Z1592,Z1592⟩,⟨(R u109 Z2420 109),(R Z5847 u106 106),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z342,Z3206,Z342,Z342⟩,⟨(R u84 Z1226 84),Z4217,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z1791 u33 33),Z5370,(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u76 Z603 76),Z3296,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R Z1388 u75 75),(R Z4761 u106 106),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2021,Z5558,Z2021,Z2021⟩,Z2796⟩,⟨⟨(R Z772 u75 75),Z3515,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1524,Z5062,Z1524,Z1524⟩,⟨Z2244,(R Z5725 u106 106),Z2244,Z2244⟩,(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2973,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z808 76),Z3618,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1546,Z5139,Z1546,Z1546⟩,⟨(R u76 Z2286 76),Z5750,(R u76 Z2286 76),(R u76 Z2286 76)⟩⟩,⟨⟨Z267,Z3094,Z267,Z267⟩,⟨Z1094,Z3848,Z1094,Z1094⟩,⟨Z1622,Z5263,Z1622,Z1622⟩,⟨(R u104 Z2481 104),Z5875,(R u104 Z2481 104),(R u104 Z2481 104)⟩⟩,⟨⟨(R u104 Z389 104),Z3244,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R Z1285 u81 81),Z4529,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u104 Z1849 104),Z5451,(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u113 Z2712 113)⟩,⟨⟨Z665,Z3324,Z665,Z665⟩,⟨Z1453,Z4804,Z1453,Z1453⟩,⟨(R u104 Z2074 104),Z5616,(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z2833⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3007,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z920 84),Z3680,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1562,Z5162,Z1562,Z1562⟩,⟨(R u109 Z2321 109),Z5785,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z296,(R u109 Z3145 109),Z296,Z296⟩,⟨Z1128,Z3880,Z1128,Z1128⟩,⟨Z1653,Z5284,Z1653,Z1653⟩,(R u113 Z2509 113)⟩,⟨⟨(R u65 Z449 65),Z3264,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1322,Z4589,Z1322,Z1322⟩,⟨(R u34 Z1931 34),Z5483,(R u34 Z1931 34),(R u34 Z1931 34)⟩,Z2755⟩,⟨⟨Z710,Z3388,Z710,Z710⟩,⟨(R u85 Z1487 85),(R Z4852 u106 106),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u34 Z2151 34),Z5651,(R u34 Z2151 34),(R u34 Z2151 34)⟩,Z2867⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3033,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1003 20),Z3762,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1579,(R Z5201 u106 106),Z1579,Z1579⟩,⟨(R u109 Z2363 109),(R Z5822 u106 106),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z321,Z3193,Z321,Z321⟩,⟨Z1175,Z4141,Z1175,Z1175⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5325,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,(R u113 Z2553 113)⟩,⟨⟨(R u76 Z499 76),Z3282,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u11 Z1353 11),(R Z4668 u106 106),(R u11 Z1353 11),(R u11 Z1353 11)⟩,⟨(R Z1999 u40 40),(R Z5514 u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,Z2780⟩,⟨⟨(R u11 Z730 11),Z3460,(R u11 Z730 11),(R u11 Z730 11)⟩,⟨Z1511,(R Z4887 u106 106),Z1511,Z1511⟩,⟨Z2220,Z5709,Z2220,Z2220⟩,(R u49 Z2901 49)⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3058,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u84 Z1020 84),Z3820,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1596,Z5237,Z1596,Z1596⟩,⟨(R u109 Z2424 109),(R Z5851 u106 106),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z346,Z3210,Z346,Z346⟩,⟨Z1236,Z4249,Z1236,Z1236⟩,⟨Z1800,Z5380,Z1800,Z1800⟩,(R u113 Z2617 113)⟩,⟨⟨(R u76 Z609 76),Z3301,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R Z1392 u75 75),Z4766,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u104 Z2058 104),(R Z5571 u106 106),(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z2804⟩,⟨⟨(R Z776 u75 75),Z3559,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1528,Z5072,Z1528,Z1528⟩,⟨Z2250,Z5730,Z2250,Z2250⟩,(R u113 Z2939 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2958,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z791,Z3599,Z791,Z791⟩,⟨Z1534,Z5091,Z1534,Z1534⟩,⟨(R Z2264 u12 12),(R Z5736 u106 106),(R Z2264 u12 12),(R Z2264 u12 12)⟩⟩,⟨⟨(R u85 (R u65 Z237 65) 85),Z3078,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u85 Z1058 85),Z3825,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1601,Z5244,Z1601,Z1601⟩,⟨(R Z2459 u40 40),Z5862,(R Z2459 u40 40),(R Z2459 u40 40)⟩⟩,⟨⟨Z351,Z3219,Z351,Z351⟩,⟨Z1247,Z4348,Z1247,Z1247⟩,⟨Z1812,Z5411,Z1812,Z1812⟩,(R u84 Z2663 84)⟩,⟨⟨(R u76 (R Z615 u75 75) 76),Z3313,(R u76 (R Z615 u75 75) 76),(R u76 (R Z615 u75 75) 76)⟩,⟨(R u84 Z1425 84),Z4773,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u104 Z2063 104),Z5582,(R u104 Z2063 104),(R u104 Z2063 104)⟩,Z2811⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2990,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z815 76),Z3635,(R u76 Z815 76),(R u76 Z815 76)⟩,⟨Z1551,Z5144,Z1551,Z1551⟩,⟨(R u45 Z2309 45),Z5758,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z272,Z3101,Z272,Z272⟩,⟨(R u85 Z1107 85),Z3854,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1635,Z5268,Z1635,Z1635⟩,⟨(R u49 Z2494 49),Z5883,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u104 Z397 104),Z3250,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1295,Z4545,Z1295,Z1295⟩,⟨(R Z1868 u98 98),Z5459,(R Z1868 u98 98),(R Z1868 u98 98)⟩,(R u113 (R u85 Z2720 85) 113)⟩,⟨⟨Z685,Z3370,Z685,Z685⟩,⟨(R u85 Z1475 85),Z4812,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u104 Z2079 104),(R Z5633 u106 106),(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z2838⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3018,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z934 u81 81),Z3730,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1567,Z5170,Z1567,Z1567⟩,⟨(R u109 Z2326 109),Z5803,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z302,Z3169,Z302,Z302⟩,⟨(R u85 Z1158 85),Z3889,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨Z1658,(R Z5294 u106 106),Z1658,Z1658⟩,(R u113 Z2516 113)⟩,⟨⟨Z478,Z3270,Z478,Z478⟩,⟨Z1330,Z4625,Z1330,Z1330⟩,⟨(R u104 Z1954 104),(R Z5492 u106 106),(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z2760⟩,⟨⟨Z715,Z3413,Z715,Z715⟩,⟨Z1500,(R Z4861 u106 106),Z1500,Z1500⟩,⟨(R u11 Z2193 11),Z5664,(R u11 Z2193 11),(R u11 Z2193 11)⟩,(R u104 Z2874 104)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3044,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1008 84),Z3769,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1584,Z5212,Z1584,Z1584⟩,⟨(R u45 Z2384 45),Z5833,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z326,Z3199,Z326,Z326⟩,⟨(R u84 Z1213 84),Z4157,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1770,Z5363,Z1770,Z1770⟩,(R u49 Z2586 49)⟩,⟨⟨(R (R u11 Z533 11) u12 12),Z3287,(R (R u11 Z533 11) u12 12),(R (R u11 Z533 11) u12 12)⟩,⟨Z1368,Z4697,Z1368,Z1368⟩,⟨(R u104 Z2008 104),Z5538,(R u104 Z2008 104),(R u104 Z2008 104)⟩,Z2785⟩,⟨⟨Z752,Z3473,Z752,Z752⟩,⟨Z1517,Z4897,Z1517,Z1517⟩,⟨(R Z2237 u75 75),Z5715,(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R u49 Z2911 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2965,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z800 u12 12),Z3604,(R Z800 u12 12),(R Z800 u12 12)⟩,⟨Z1538,Z5113,Z1538,Z1538⟩,⟨Z2273,Z5743,Z2273,Z2273⟩⟩,⟨⟨Z251,Z3082,Z251,Z251⟩,⟨(R u85 (R Z1071 u81 81) 85),Z3832,(R u85 (R Z1071 u81 81) 85),(R u85 (R Z1071 u81 81) 85)⟩,⟨Z1605,Z5254,Z1605,Z1605⟩,⟨(R u104 Z2469 104),Z5867,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R Z377 u40 40),Z3231,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1257,Z4473,Z1257,Z1257⟩,⟨Z1817,Z5416,Z1817,Z1817⟩,(R u84 Z2672 84)⟩,⟨⟨(R u109 Z648 109),Z3317,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z4778,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u104 Z2067 104),Z5594,(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z2817⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z2996 u106 106),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u76 Z821 76),Z3642,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1555,Z5148,Z1555,Z1555⟩,⟨(R u109 Z2314 109),(R Z5768 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z287,(R u45 Z3121 45),Z287,Z287⟩,⟨(R u85 Z1111 85),Z3858,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1642,Z5273,Z1642,Z1642⟩,⟨(R u49 Z2499 49),Z5888,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z3257,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,⟨Z1307,Z4557,Z1307,Z1307⟩,⟨(R u109 Z1905 109),Z5463,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2737⟩,⟨⟨Z699,Z3376,Z699,Z699⟩,⟨Z1479,Z4825,Z1479,Z1479⟩,⟨(R u45 Z2095 45),(R Z5637 u106 106),(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z2842⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3023,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,⟨(R u84 Z968 84),Z3739,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1572,(R Z5177 u106 106),Z1572,Z1572⟩,⟨(R u45 Z2330 45),Z5811,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z308,Z3178,Z308,Z308⟩,⟨(R u85 Z1166 85),Z3977,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u34 Z1723 34),Z5302,(R u34 Z1723 34),(R u34 Z1723 34)⟩,(R u49 (R u34 Z2525 34) 49)⟩,⟨⟨(R Z483 u12 12),Z3274,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1335,Z4645,Z1335,Z1335⟩,⟨Z1970,Z5499,Z1970,Z1970⟩,Z2773⟩,⟨⟨Z719,Z3420,Z719,Z719⟩,⟨Z1504,Z4872,Z1504,Z1504⟩,⟨(R u11 Z2199 11),(R Z5689 u106 106),(R u11 Z2199 11),(R u11 Z2199 11)⟩,(R u104 Z2882 104)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3048,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1012 84),Z3810,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1589,Z5217,Z1589,Z1589⟩,⟨(R u109 Z2411 109),(R Z5843 u106 106),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z336,Z3203,Z336,Z336⟩,⟨(R u84 Z1220 84),Z4205,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z1787 u33 33),Z5367,(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u113 Z2603 113)⟩,⟨⟨(R (R u11 Z537 11) u12 12),Z3292,(R (R u11 Z537 11) u12 12),(R (R u11 Z537 11) u12 12)⟩,⟨Z1380,Z4752,Z1380,Z1380⟩,⟨(R u104 Z2012 104),Z5550,(R u104 Z2012 104),(R u104 Z2012 104)⟩,Z2792⟩,⟨⟨Z764,Z3503,Z764,Z764⟩,⟨Z1521,Z4902,Z1521,Z1521⟩,⟨(R Z2241 u75 75),Z5721,(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2970,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z804 76),Z3610,(R u76 Z804 76),(R u76 Z804 76)⟩,⟨Z1543,Z5134,Z1543,Z1543⟩,⟨(R u76 Z2277 76),Z5747,(R u76 Z2277 76),(R u76 Z2277 76)⟩⟩,⟨⟨Z261,Z3086,Z261,Z261⟩,⟨Z1076,Z3843,Z1076,Z1076⟩,⟨Z1609,Z5260,Z1609,Z1609⟩,⟨(R u104 Z2478 104),Z5872,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨(R u104 Z383 104),Z3241,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1262,Z4517,Z1262,Z1262⟩,⟨(R u34 Z1832 34),Z5444,(R u34 Z1832 34),(R u34 Z1832 34)⟩,Z2681⟩,⟨⟨(R u109 Z659 109),Z3321,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z4788,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u104 Z2071 104),Z5602,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z2827⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3002,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3649,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1559,Z5156,Z1559,Z1559⟩,⟨(R u109 Z2318 109),(R Z5773 u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z293,(R u109 Z3139 109),Z293,Z293⟩,⟨Z1119,Z3868,Z1119,Z1119⟩,⟨Z1648,Z5281,Z1648,Z1648⟩,(R u113 Z2506 113)⟩,⟨⟨(R u65 Z437 65),Z3261,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1319,Z4576,Z1319,Z1319⟩,⟨Z1920,Z5477,Z1920,Z1920⟩,Z2749⟩,⟨⟨Z705,Z3384,Z705,Z705⟩,⟨(R u85 Z1484 85),Z4849,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R Z2133 u106 106),Z5643,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R Z2864 u40 40)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3030,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1000 20),Z3759,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1576,Z5196,Z1576,Z1576⟩,⟨(R u109 Z2357 109),Z5816,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z315,Z3188,Z315,Z315⟩,⟨(R u85 Z1170 85),Z4121,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u34 Z1729 34),Z5309,(R u34 Z1729 34),(R u34 Z1729 34)⟩,(R u49 (R u34 Z2532 34) 49)⟩,⟨⟨(R u76 Z488 76),Z3279,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1341,(R Z4660 u106 106),Z1341,Z1341⟩,⟨Z1994,Z5505,Z1994,Z1994⟩,Z2777⟩,⟨⟨Z723,Z3427,Z723,Z723⟩,⟨Z1508,Z4880,Z1508,Z1508⟩,⟨(R u11 Z2209 11),Z5700,(R u11 Z2209 11),(R u11 Z2209 11)⟩,Z2893⟩⟩,⟨⟨⟨(R Z218 u21 21),Z3052,(R Z218 u21 21),(R Z218 u21 21)⟩,⟨(R u84 Z1017 84),Z3816,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1593,Z5221,Z1593,Z1593⟩,⟨(R u109 Z2421 109),(R Z5848 u106 106),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z343,Z3207,Z343,Z343⟩,⟨(R u84 Z1227 84),Z4220,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1796,Z5371,Z1796,Z1796⟩,(R u113 Z2614 113)⟩,⟨⟨(R u76 Z604 76),Z3297,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1389,Z4763,Z1389,Z1389⟩,⟨Z2022,(R Z5567 u106 106),Z2022,Z2022⟩,Z2797⟩,⟨⟨(R Z773 u75 75),Z3553,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1525,Z5065,Z1525,Z1525⟩,⟨Z2245,Z5727,Z2245,Z2245⟩,(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2976,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z809 76),Z3619,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1547,Z5140,Z1547,Z1547⟩,⟨(R u76 Z2287 76),Z5751,(R u76 Z2287 76),(R u76 Z2287 76)⟩⟩,⟨⟨Z268,Z3095,Z268,Z268⟩,⟨Z1096,Z3849,Z1096,Z1096⟩,⟨Z1629,Z5264,Z1629,Z1629⟩,⟨Z2484,Z5877,Z2484,Z2484⟩⟩,⟨⟨(R u104 Z392 104),Z3245,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1286 u81 81),Z4532,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u104 Z1850 104),Z5454,(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R u113 Z2713 113)⟩,⟨⟨Z671,Z3325,Z671,Z671⟩,⟨Z1454,Z4805,Z1454,Z1454⟩,⟨(R u104 Z2075 104),(R Z5618 u106 106),(R u104 Z2075 104),(R u104 Z2075 104)⟩,Z2834⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3009,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z921 84),Z3697,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1563,Z5163,Z1563,Z1563⟩,⟨(R u109 Z2322 109),Z5787,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z297,(R u109 Z3147 109),Z297,Z297⟩,⟨Z1129,Z3881,Z1129,Z1129⟩,⟨Z1654,Z5287,Z1654,Z1654⟩,(R u113 Z2511 113)⟩,⟨⟨(R u65 Z452 65),Z3265,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1323,Z4601,Z1323,Z1323⟩,⟨(R u34 Z1941 34),Z5484,(R u34 Z1941 34),(R u34 Z1941 34)⟩,Z2756⟩,⟨⟨Z711,Z3390,Z711,Z711⟩,⟨(R u85 Z1488 85),Z4854,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2152,Z5653,Z2152,Z2152⟩,Z2868⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z3035,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u20 Z1004 20),Z3763,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1580,Z5206,Z1580,Z1580⟩,⟨(R u109 Z2364 109),Z5828,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z322,Z3195,Z322,Z322⟩,⟨Z1180,Z4148,Z1180,Z1180⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5326,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,(R u113 Z2555 113)⟩,⟨⟨Z502,Z3283,Z502,Z502⟩,⟨Z1354,(R Z4669 u106 106),Z1354,Z1354⟩,⟨(R Z2001 u40 40),Z5522,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2781⟩,⟨⟨Z732,Z3469,Z732,Z732⟩,⟨Z1512,(R Z4888 u106 106),Z1512,Z1512⟩,⟨Z2221,(R Z5710 u106 106),Z2221,Z2221⟩,(R u49 Z2902 49)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3064,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1022 84),Z3821,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1597,Z5238,Z1597,Z1597⟩,⟨Z2435,Z5856,Z2435,Z2435⟩⟩,⟨⟨Z347,Z3211,Z347,Z347⟩,⟨Z1238,Z4252,Z1238,Z1238⟩,⟨Z1808,Z5386,Z1808,Z1808⟩,Z2626⟩,⟨⟨(R u76 Z610 76),Z3302,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R Z1393 u75 75),Z4767,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u104 Z2059 104),Z5577,(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z2807⟩,⟨⟨Z777,Z3560,Z777,Z777⟩,⟨Z1529,Z5077,Z1529,Z1529⟩,⟨Z2253,Z5731,Z2253,Z2253⟩,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2959,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z792,Z3601,Z792,Z792⟩,⟨Z1535,Z5101,Z1535,Z1535⟩,⟨(R Z2265 u12 12),(R Z5737 u106 106),(R Z2265 u12 12),(R Z2265 u12 12)⟩⟩,⟨⟨(R u85 (R u65 Z239 65) 85),Z3079,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u85 Z1063 85),Z3826,(R u85 Z1063 85),(R u85 Z1063 85)⟩,⟨Z1602,Z5246,Z1602,Z1602⟩,⟨(R Z2460 u40 40),Z5863,(R Z2460 u40 40),(R Z2460 u40 40)⟩⟩,⟨⟨Z352,Z3220,Z352,Z352⟩,⟨Z1248,Z4388,Z1248,Z1248⟩,⟨Z1813,Z5413,Z1813,Z1813⟩,(R u84 Z2664 84)⟩,⟨⟨(R u76 (R Z616 u75 75) 76),Z3314,(R u76 (R Z616 u75 75) 76),(R u76 (R Z616 u75 75) 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z4774,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u104 Z2064 104),Z5585,(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z2812⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z2993 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z816 76),Z3637,(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1552,Z5145,Z1552,Z1552⟩,⟨(R u45 Z2311 45),(R Z5761 u106 106),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z273,Z3102,Z273,Z273⟩,⟨(R u85 Z1108 85),Z3855,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1636,Z5269,Z1636,Z1636⟩,⟨(R u49 Z2495 49),Z5885,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u104 Z399 104),Z3254,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨Z1298,Z4548,Z1298,Z1298⟩,⟨Z1871,Z5460,Z1871,Z1871⟩,(R u113 (R u85 Z2725 85) 113)⟩,⟨⟨Z688,Z3372,Z688,Z688⟩,⟨Z1476,(R Z4819 u106 106),Z1476,Z1476⟩,⟨(R u104 Z2080 104),(R Z5634 u106 106),(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z2839⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z3020,(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,⟨Z936,Z3733,Z936,Z936⟩,⟨Z1569,(R Z5173 u106 106),Z1569,Z1569⟩,⟨(R u109 Z2327 109),Z5807,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z303,Z3171,Z303,Z303⟩,⟨(R u85 Z1159 85),Z3890,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5295 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2518 113)⟩,⟨⟨(R Z480 u12 12),Z3271,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1332,Z4629,Z1332,Z1332⟩,⟨(R u104 Z1964 104),(R Z5493 u106 106),(R u104 Z1964 104),(R u104 Z1964 104)⟩,Z2762⟩,⟨⟨Z716,Z3415,Z716,Z716⟩,⟨Z1501,Z4863,Z1501,Z1501⟩,⟨(R u11 Z2196 11),Z5676,(R u11 Z2196 11),(R u11 Z2196 11)⟩,(R u104 Z2876 104)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3045,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1009 84),Z3771,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1585,Z5214,Z1585,Z1585⟩,⟨(R u45 Z2386 45),Z5834,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z330,Z3200,Z330,Z330⟩,⟨(R u84 Z1214 84),(R Z4164 u106 106),(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1771,Z5364,Z1771,Z1771⟩,(R u49 Z2587 49)⟩,⟨⟨(R (R u11 Z534 11) u12 12),Z3288,(R (R u11 Z534 11) u12 12),(R (R u11 Z534 11) u12 12)⟩,⟨Z1371,Z4713,Z1371,Z1371⟩,⟨(R u104 Z2009 104),Z5540,(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z2786⟩,⟨⟨Z753,Z3475,Z753,Z753⟩,⟨Z1518,Z4899,Z1518,Z1518⟩,⟨(R Z2238 u75 75),Z5716,(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R u49 Z2913 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2967,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z801,Z3606,Z801,Z801⟩,⟨Z1539,(R Z5120 u106 106),Z1539,Z1539⟩,⟨Z2274,Z5744,Z2274,Z2274⟩⟩,⟨⟨Z255,Z3083,Z255,Z255⟩,⟨(R u85 (R Z1072 u81 81) 85),Z3833,(R u85 (R Z1072 u81 81) 85),(R u85 (R Z1072 u81 81) 85)⟩,⟨Z1606,Z5255,Z1606,Z1606⟩,⟨(R u104 Z2470 104),Z5869,(R u104 Z2470 104),(R u104 Z2470 104)⟩⟩,⟨⟨(R Z378 u40 40),Z3234,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1259,Z4509,Z1259,Z1259⟩,⟨Z1818,Z5417,Z1818,Z1818⟩,(R u84 Z2673 84)⟩,⟨⟨(R u109 Z653 109),Z3318,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨(R u84 Z1435 84),Z4780,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u104 Z2068 104),Z5595,(R u104 Z2068 104),(R u104 Z2068 104)⟩,Z2821⟩⟩,⟨⟨⟨Z35,(R Z2997 u106 106),Z35,Z35⟩,⟨(R u76 Z822 76),Z3644,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1556,Z5149,Z1556,Z1556⟩,⟨(R u109 Z2315 109),(R Z5769 u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z288,Z3132,Z288,Z288⟩,⟨(R u85 Z1112 85),Z3860,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1645,Z5277,Z1645,Z1645⟩,⟨(R u49 Z2501 49),Z5889,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3258,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1315,(R Z4561 u106 106),Z1315,Z1315⟩,⟨(R u109 Z1906 109),Z5465,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2742⟩,⟨⟨Z700,Z3378,Z700,Z700⟩,⟨Z1480,Z4839,Z1480,Z1480⟩,⟨(R Z2107 u33 33),Z5638,(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z2844⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3024,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z970 84),Z3741,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1573,Z5188,Z1573,Z1573⟩,⟨(R u45 Z2331 45),Z5812,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z309,Z3179,Z309,Z309⟩,⟨(R u85 Z1167 85),Z4017,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u34 Z1724 34),Z5305,(R u34 Z1724 34),(R u34 Z1724 34)⟩,(R u49 Z2527 49)⟩,⟨⟨Z484,Z3275,Z484,Z484⟩,⟨Z1338,(R Z4652 u106 106),Z1338,Z1338⟩,⟨(R Z1975 u98 98),Z5500,(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z2774⟩,⟨⟨Z720,Z3422,Z720,Z720⟩,⟨Z1505,Z4875,Z1505,Z1505⟩,⟨(R u11 Z2204 11),(R Z5690 u106 106),(R u11 Z2204 11),(R u11 Z2204 11)⟩,(R u104 Z2883 104)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3049,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u84 Z1013 84),Z3811,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1590,Z5218,Z1590,Z1590⟩,⟨(R u109 Z2412 109),(R Z5844 u106 106),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z340,Z3204,Z340,Z340⟩,⟨(R u84 Z1221 84),Z4209,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z1788 u33 33),Z5368,(R Z1788 u33 33),(R Z1788 u33 33)⟩,(R u113 Z2604 113)⟩,⟨⟨(R u11 Z538 11),Z3293,(R u11 Z538 11),(R u11 Z538 11)⟩,⟨Z1382,Z4753,Z1382,Z1382⟩,⟨(R u104 Z2013 104),(R Z5552 u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,Z2793⟩,⟨⟨Z770,Z3510,Z770,Z770⟩,⟨Z1522,Z4903,Z1522,Z1522⟩,⟨Z2242,Z5723,Z2242,Z2242⟩,(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z2971,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z805,Z3612,Z805,Z805⟩,⟨Z1544,Z5137,Z1544,Z1544⟩,⟨(R u76 Z2278 76),Z5748,(R u76 Z2278 76),(R u76 Z2278 76)⟩⟩,⟨⟨Z262,Z3088,Z262,Z262⟩,⟨Z1091,Z3845,Z1091,Z1091⟩,⟨Z1610,(R Z5261 u106 106),Z1610,Z1610⟩,⟨(R u104 Z2479 104),Z5873,(R u104 Z2479 104),(R u104 Z2479 104)⟩⟩,⟨⟨(R u104 Z386 104),Z3242,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1282 u81 81),Z4521,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u34 Z1833 34),Z5448,(R u34 Z1833 34),(R u34 Z1833 34)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u109 Z660 109),Z3322,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1447,Z4798,Z1447,Z1447⟩,⟨(R u104 Z2072 104),Z5606,(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z2830⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3003,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z3651,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1560,(R Z5158 u106 106),Z1560,Z1560⟩,⟨(R u109 Z2319 109),Z5782,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z294,(R u109 Z3141 109),Z294,Z294⟩,⟨Z1121,Z3874,Z1121,Z1121⟩,⟨Z1651,Z5282,Z1651,Z1651⟩,(R u113 Z2507 113)⟩,⟨⟨(R u65 Z440 65),Z3262,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1320,Z4580,Z1320,Z1320⟩,⟨Z1924,Z5480,Z1924,Z1924⟩,Z2750⟩,⟨⟨Z708,Z3385,Z708,Z708⟩,⟨Z1485,Z4850,Z1485,Z1485⟩,⟨(R u34 Z2145 34),Z5648,(R u34 Z2145 34),(R u34 Z2145 34)⟩,(R Z2865 u40 40)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3031,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z1001 20),Z3760,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1577,Z5197,Z1577,Z1577⟩,⟨(R u109 Z2358 109),(R Z5819 u106 106),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z316,Z3189,Z316,Z316⟩,⟨(R u85 Z1171 85),Z4129,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u34 Z1730 34),Z5310,(R u34 Z1730 34),(R u34 Z1730 34)⟩,(R u113 Z2549 113)⟩,⟨⟨(R u76 Z496 76),Z3280,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u11 Z1344 11),(R Z4661 u106 106),(R u11 Z1344 11),(R u11 Z1344 11)⟩,⟨Z1996,Z5507,Z1996,Z1996⟩,Z2778⟩,⟨⟨Z724,Z3428,Z724,Z724⟩,⟨Z1509,(R Z4885 u106 106),Z1509,Z1509⟩,⟨Z2217,Z5701,Z2217,Z2217⟩,(R u49 Z2895 49)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3053,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1018 84),Z3817,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1594,Z5235,Z1594,Z1594⟩,⟨(R u109 Z2422 109),(R Z5849 u106 106),(R u109 Z2422 109),(R u109 Z2422 109)⟩⟩,⟨⟨Z344,Z3208,Z344,Z344⟩,⟨Z1232,Z4221,Z1232,Z1232⟩,⟨Z1797,Z5372,Z1797,Z1797⟩,(R u113 Z2615 113)⟩,⟨⟨(R u76 Z606 76),Z3298,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R Z1390 u75 75),Z4764,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2029,(R Z5568 u106 106),Z2029,Z2029⟩,Z2801⟩,⟨⟨Z774,Z3555,Z774,Z774⟩,⟨Z1526,(R Z5066 u106 106),Z1526,Z1526⟩,⟨Z2247,Z5728,Z2247,Z2247⟩,(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2979,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z810 76),Z3620,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1548,(R Z5141 u106 106),Z1548,Z1548⟩,⟨(R u76 Z2288 76),Z5752,(R u76 Z2288 76),(R u76 Z2288 76)⟩⟩,⟨⟨Z269,Z3097,Z269,Z269⟩,⟨(R u85 Z1104 85),Z3850,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1630,Z5265,Z1630,Z1630⟩,⟨(R u49 Z2490 49),Z5879,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z393,Z3246,Z393,Z393⟩,⟨(R Z1287 u81 81),Z4536,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u104 Z1851 104),Z5455,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u113 (R u85 Z2714 85) 113)⟩,⟨⟨Z677,Z3326,Z677,Z677⟩,⟨(R Z1471 u21 21),Z4808,(R Z1471 u21 21),(R Z1471 u21 21)⟩,⟨(R u104 Z2076 104),Z5621,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z2835⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3011,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z922 84),Z3725,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1564,Z5164,Z1564,Z1564⟩,⟨(R u109 Z2323 109),(R Z5797 u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z298,Z3153,Z298,Z298⟩,⟨Z1139,Z3885,Z1139,Z1139⟩,⟨Z1655,Z5288,Z1655,Z1655⟩,(R u113 Z2512 113)⟩,⟨⟨(R Z455 u75 75),Z3266,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1324,Z4604,Z1324,Z1324⟩,⟨(R u34 Z1942 34),Z5485,(R u34 Z1942 34),(R u34 Z1942 34)⟩,Z2757⟩,⟨⟨Z712,Z3392,Z712,Z712⟩,⟨(R u85 Z1490 85),Z4855,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u34 Z2154 34),Z5659,(R u34 Z2154 34),(R u34 Z2154 34)⟩,(R u104 Z2869 104)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3037,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u20 Z1005 20),Z3764,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1581,Z5209,Z1581,Z1581⟩,⟨(R u109 Z2365 109),Z5829,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z323,Z3196,Z323,Z323⟩,⟨(R u20 Z1188 20),Z4149,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5329,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,(R u113 Z2557 113)⟩,⟨⟨(R Z510 u106 106),Z3284,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u11 Z1355 11),(R Z4672 u106 106),(R u11 Z1355 11),(R u11 Z1355 11)⟩,⟨(R u104 Z2004 104),(R Z5525 u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z2782⟩,⟨⟨(R u11 Z741 11),Z3470,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨Z1513,Z4891,Z1513,Z1513⟩,⟨Z2223,Z5711,Z2223,Z2223⟩,(R u49 Z2904 49)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3073,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u85 Z1051 85),Z3822,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1598,Z5239,Z1598,Z1598⟩,⟨Z2454,Z5858,Z2454,Z2454⟩⟩,⟨⟨Z348,Z3213,Z348,Z348⟩,⟨Z1239,Z4269,Z1239,Z1239⟩,⟨Z1809,Z5389,Z1809,Z1809⟩,(R u20 Z2646 20)⟩,⟨⟨(R u76 (R Z612 u75 75) 76),Z3307,(R u76 (R Z612 u75 75) 76),(R u76 (R Z612 u75 75) 76)⟩,⟨(R u20 Z1403 20),Z4768,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u104 Z2060 104),Z5578,(R u104 Z2060 104),(R u104 Z2060 104)⟩,Z2808⟩,⟨⟨Z781,Z3561,Z781,Z781⟩,⟨Z1530,Z5078,Z1530,Z1530⟩,⟨Z2254,(R Z5733 u106 106),Z2254,Z2254⟩,Z2947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2962,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z798 u12 12),Z3602,(R Z798 u12 12),(R Z798 u12 12)⟩,⟨Z1536,(R Z5108 u106 106),Z1536,Z1536⟩,⟨(R Z2266 u12 12),Z5741,(R Z2266 u12 12),(R Z2266 u12 12)⟩⟩,⟨⟨Z247,Z3080,Z247,Z247⟩,⟨(R u85 Z1069 85),Z3829,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1603,Z5249,Z1603,Z1603⟩,⟨(R Z2461 u40 40),Z5864,(R Z2461 u40 40),(R Z2461 u40 40)⟩⟩,⟨⟨Z353,Z3226,Z353,Z353⟩,⟨Z1251,Z4389,Z1251,Z1251⟩,⟨Z1814,Z5414,Z1814,Z1814⟩,(R u84 Z2669 84)⟩,⟨⟨(R u76 Z617 76),Z3315,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u84 Z1429 84),Z4775,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u104 Z2065 104),Z5587,(R u104 Z2065 104),(R u104 Z2065 104)⟩,Z2813⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2994,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z817,Z3639,Z817,Z817⟩,⟨Z1553,Z5146,Z1553,Z1553⟩,⟨(R u45 Z2312 45),Z5762,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z282,Z3103,Z282,Z282⟩,⟨(R u85 Z1109 85),Z3856,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1638,(R Z5270 u106 106),Z1638,Z1638⟩,⟨(R u49 Z2496 49),Z5886,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z400,Z3255,Z400,Z400⟩,⟨Z1301,Z4549,Z1301,Z1301⟩,⟨(R u45 Z1873 45),Z5461,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u113 (R u85 Z2726 85) 113)⟩,⟨⟨Z690,Z3373,Z690,Z690⟩,⟨Z1477,Z4821,Z1477,Z1477⟩,⟨(R u104 Z2081 104),(R Z5635 u106 106),(R u104 Z2081 104),(R u104 Z2081 104)⟩,Z2840⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3021,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z962,Z3737,Z962,Z962⟩,⟨Z1570,(R Z5174 u106 106),Z1570,Z1570⟩,⟨(R u109 Z2328 109),Z5808,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z304,Z3173,Z304,Z304⟩,⟨Z1163,Z3891,Z1163,Z1163⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5296 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 (R Z2521 u81 81) 113)⟩,⟨⟨(R Z481 u12 12),Z3272,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1333,Z4637,Z1333,Z1333⟩,⟨(R u104 Z1965 104),Z5494,(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z2768⟩,⟨⟨Z717,Z3417,Z717,Z717⟩,⟨Z1502,Z4864,Z1502,Z1502⟩,⟨Z2197,Z5677,Z2197,Z2197⟩,(R u104 Z2878 104)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3046,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z1010 84),Z3773,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1587,(R Z5215 u106 106),Z1587,Z1587⟩,⟨(R u45 Z2396 45),(R Z5840 u106 106),(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z334,Z3201,Z334,Z334⟩,⟨(R u84 Z1215 84),Z4173,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1772,Z5365,Z1772,Z1772⟩,(R u49 Z2589 49)⟩,⟨⟨(R (R u11 Z535 11) u12 12),Z3290,(R (R u11 Z535 11) u12 12),(R (R u11 Z535 11) u12 12)⟩,⟨Z1374,Z4717,Z1374,Z1374⟩,⟨(R u104 Z2010 104),Z5542,(R u104 Z2010 104),(R u104 Z2010 104)⟩,Z2787⟩,⟨⟨Z758,Z3495,Z758,Z758⟩,⟨Z1519,Z4900,Z1519,Z1519⟩,⟨(R Z2239 u75 75),Z5717,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z2916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2968,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z802 u12 12),Z3608,(R Z802 u12 12),(R Z802 u12 12)⟩,⟨Z1541,Z5127,Z1541,Z1541⟩,⟨(R u76 Z2275 76),Z5745,(R u76 Z2275 76),(R u76 Z2275 76)⟩⟩,⟨⟨Z256,Z3084,Z256,Z256⟩,⟨(R u85 (R Z1074 u81 81) 85),Z3837,(R u85 (R Z1074 u81 81) 85),(R u85 (R Z1074 u81 81) 85)⟩,⟨Z1607,Z5258,Z1607,Z1607⟩,⟨(R u104 Z2472 104),Z5870,(R u104 Z2472 104),(R u104 Z2472 104)⟩⟩,⟨⟨(R Z379 u40 40),Z3236,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1260,Z4513,Z1260,Z1260⟩,⟨(R u34 Z1820 34),Z5442,(R u34 Z1820 34),(R u34 Z1820 34)⟩,(R u84 Z2674 84)⟩,⟨⟨(R u109 Z654 109),Z3319,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z4782,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u104 Z2069 104),Z5597,(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z2822⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z2998 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z827,Z3645,Z827,Z827⟩,⟨Z1557,(R Z5150 u106 106),Z1557,Z1557⟩,⟨(R u109 Z2316 109),(R Z5770 u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z289,(R u109 Z3134 109),Z289,Z289⟩,⟨Z1116,Z3861,Z1116,Z1116⟩,⟨Z1646,Z5279,Z1646,Z1646⟩,⟨(R u49 Z2503 49),Z5890,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u11 (R u1 Z417 1) 11),Z3259,(R u11 (R u1 Z417 1) 11),(R u11 (R u1 Z417 1) 11)⟩,⟨Z1317,(R Z4564 u106 106),Z1317,Z1317⟩,⟨(R u109 Z1911 109),(R Z5466 u106 106),(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z2746⟩,⟨⟨Z702,Z3380,Z702,Z702⟩,⟨(R u85 Z1481 85),Z4841,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u109 Z2121 109),Z5639,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2849⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3025,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z971 84),Z3756,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1574,Z5189,Z1574,Z1574⟩,⟨(R u45 Z2332 45),Z5813,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z310,Z3185,Z310,Z310⟩,⟨(R u85 Z1168 85),(R Z4021 u106 106),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u34 Z1725 34),Z5306,(R u34 Z1725 34),(R u34 Z1725 34)⟩,(R u49 (R u34 Z2528 34) 49)⟩,⟨⟨(R Z485 u12 12),Z3276,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1339,(R Z4656 u106 106),Z1339,Z1339⟩,⟨Z1977,Z5502,Z1977,Z1977⟩,Z2775⟩,⟨⟨Z721,Z3424,Z721,Z721⟩,⟨Z1506,(R Z4876 u106 106),Z1506,Z1506⟩,⟨(R u11 Z2205 11),(R Z5691 u106 106),(R u11 Z2205 11),(R u11 Z2205 11)⟩,(R u104 Z2886 104)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3050,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u84 Z1015 84),Z3813,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1591,Z5219,Z1591,Z1591⟩,⟨(R u109 Z2419 109),(R Z5846 u106 106),(R u109 Z2419 109),(R u109 Z2419 109)⟩⟩,⟨⟨Z341,Z3205,Z341,Z341⟩,⟨(R u84 Z1225 84),Z4212,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z1789 u33 33),Z5369,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2612 113)⟩,⟨⟨(R u76 Z602 76),Z3295,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1385,Z4757,Z1385,Z1385⟩,⟨Z2020,Z5555,Z2020,Z2020⟩,Z2795⟩,⟨⟨(R Z771 u75 75),Z3512,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1523,Z5058,Z1523,Z1523⟩,⟨Z2243,Z5724,Z2243,Z2243⟩,(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2972,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z807,Z3613,Z807,Z807⟩,⟨Z1545,Z5138,Z1545,Z1545⟩,⟨Z2285,Z5749,Z2285,Z2285⟩⟩,⟨⟨Z263,Z3090,Z263,Z263⟩,⟨Z1093,Z3847,Z1093,Z1093⟩,⟨Z1616,Z5262,Z1616,Z1616⟩,⟨Z2480,Z5874,Z2480,Z2480⟩⟩,⟨⟨(R u104 Z388 104),Z3243,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R Z1283 u81 81),(R Z4528 u106 106),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R Z1843 u40 40),Z5449,(R Z1843 u40 40),(R Z1843 u40 40)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u109 Z664 109),Z3323,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1448,Z4802,Z1448,Z1448⟩,⟨(R u104 Z2073 104),Z5607,(R u104 Z2073 104),(R u104 Z2073 104)⟩,Z2832⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3006,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z908,Z3654,Z908,Z908⟩,⟨Z1561,Z5161,Z1561,Z1561⟩,⟨(R u109 Z2320 109),Z5784,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z295,(R u109 Z3143 109),Z295,Z295⟩,⟨Z1122,Z3875,Z1122,Z1122⟩,⟨Z1652,Z5283,Z1652,Z1652⟩,(R u113 Z2508 113)⟩,⟨⟨(R u65 Z441 65),Z3263,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1321,Z4588,Z1321,Z1321⟩,⟨(R u34 Z1930 34),(R Z5481 u106 106),(R u34 Z1930 34),(R u34 Z1930 34)⟩,Z2754⟩,⟨⟨Z709,Z3386,Z709,Z709⟩,⟨Z1486,Z4851,Z1486,Z1486⟩,⟨(R u34 Z2150 34),Z5649,(R u34 Z2150 34),(R u34 Z2150 34)⟩,(R Z2866 u40 40)⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3032,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u20 Z1002 20),Z3761,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1578,Z5198,Z1578,Z1578⟩,⟨(R u109 Z2359 109),(R Z5820 u106 106),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z320,Z3191,Z320,Z320⟩,⟨Z1173,Z4133,Z1173,Z1173⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5316,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,(R u113 Z2550 113)⟩,⟨⟨(R u76 Z497 76),Z3281,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u11 Z1351 11),(R Z4665 u106 106),(R u11 Z1351 11),(R u11 Z1351 11)⟩,⟨(R Z1998 u40 40),Z5508,(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z2779⟩,⟨⟨(R u11 Z729 11),Z3430,(R u11 Z729 11),(R u11 Z729 11)⟩,⟨Z1510,(R Z4886 u106 106),Z1510,Z1510⟩,⟨Z2218,Z5703,Z2218,Z2218⟩,(R u49 Z2898 49)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3055,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1019 84),Z3818,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1595,Z5236,Z1595,Z1595⟩,⟨(R u109 Z2423 109),(R Z5850 u106 106),(R u109 Z2423 109),(R u109 Z2423 109)⟩⟩,⟨⟨Z345,Z3209,Z345,Z345⟩,⟨Z1235,(R Z4225 u106 106),Z1235,Z1235⟩,⟨Z1798,Z5374,Z1798,Z1798⟩,(R u113 Z2616 113)⟩,⟨⟨(R u76 Z607 76),Z3299,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R Z1391 u75 75),Z4765,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u104 Z2057 104),(R Z5569 u106 106),(R u104 Z2057 104),(R u104 Z2057 104)⟩,Z2803⟩,⟨⟨(R Z775 u75 75),Z3557,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1527,Z5071,Z1527,Z1527⟩,⟨Z2248,Z5729,Z2248,Z2248⟩,(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2983,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z813,Z3632,Z813,Z813⟩,⟨Z1549,Z5142,Z1549,Z1549⟩,⟨(R Z2289 u106 106),Z5756,(R Z2289 u106 106),(R Z2289 u106 106)⟩⟩,⟨⟨Z270,Z3099,Z270,Z270⟩,⟨(R u85 Z1105 85),Z3852,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1631,Z5266,Z1631,Z1631⟩,⟨(R u49 Z2491 49),Z5880,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u104 Z394 104),Z3247,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1288,Z4540,Z1288,Z1288⟩,⟨(R u104 Z1861 104),Z5456,(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R u113 Z2718 113)⟩,⟨⟨Z682,Z3327,Z682,Z682⟩,⟨(R Z1473 u21 21),Z4809,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u104 Z2077 104),Z5631,(R u104 Z2077 104),(R u104 Z2077 104)⟩,Z2836⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3015,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u84 Z923 84),Z3726,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1565,Z5167,Z1565,Z1565⟩,⟨(R u109 Z2324 109),(R Z5798 u106 106),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z299,Z3158,Z299,Z299⟩,⟨Z1149,Z3887,Z1149,Z1149⟩,⟨Z1656,Z5291,Z1656,Z1656⟩,(R u113 Z2513 113)⟩,⟨⟨Z459,Z3267,Z459,Z459⟩,⟨Z1326,Z4608,Z1326,Z1326⟩,⟨(R u34 Z1943 34),Z5487,(R u34 Z1943 34),(R u34 Z1943 34)⟩,Z2758⟩,⟨⟨Z713,Z3395,Z713,Z713⟩,⟨(R u85 Z1491 85),Z4857,(R u85 Z1491 85),(R u85 Z1491 85)⟩,⟨(R u34 Z2156 34),Z5661,(R u34 Z2156 34),(R u34 Z2156 34)⟩,Z2870⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3042,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u20 Z1006 20),Z3765,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1582,Z5210,Z1582,Z1582⟩,⟨(R Z2381 u106 106),Z5831,(R Z2381 u106 106),(R Z2381 u106 106)⟩⟩,⟨⟨Z324,Z3197,Z324,Z324⟩,⟨(R u20 Z1201 20),Z4153,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5341,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,(R Z2574 u98 98)⟩,⟨⟨(R u11 Z525 11),Z3285,(R u11 Z525 11),(R u11 Z525 11)⟩,⟨(R u11 Z1357 11),Z4673,(R u11 Z1357 11),(R u11 Z1357 11)⟩,⟨(R u104 Z2006 104),Z5528,(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z2783⟩,⟨⟨(R u11 Z742 11),Z3471,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨Z1514,Z4894,Z1514,Z1514⟩,⟨Z2229,Z5712,Z2229,Z2229⟩,(R u49 Z2907 49)⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3076,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u85 Z1053 85),Z3823,(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z1599,(R Z5240 u106 106),Z1599,Z1599⟩,⟨(R Z2456 u40 40),Z5859,(R Z2456 u40 40),(R Z2456 u40 40)⟩⟩,⟨⟨Z349,Z3216,Z349,Z349⟩,⟨Z1242,Z4272,Z1242,Z1242⟩,⟨Z1810,Z5408,Z1810,Z1810⟩,(R u20 Z2647 20)⟩,⟨⟨(R u76 (R Z613 u75 75) 76),Z3311,(R u76 (R Z613 u75 75) 76),(R u76 (R Z613 u75 75) 76)⟩,⟨(R u20 Z1412 20),Z4769,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u104 Z2061 104),Z5579,(R u104 Z2061 104),(R u104 Z2061 104)⟩,Z2809⟩,⟨⟨Z785,Z3595,Z785,Z785⟩,⟨Z1532,Z5079,Z1532,Z1532⟩,⟨Z2256,(R Z5734 u106 106),Z2256,Z2256⟩,Z2949⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529932 ok529932)
