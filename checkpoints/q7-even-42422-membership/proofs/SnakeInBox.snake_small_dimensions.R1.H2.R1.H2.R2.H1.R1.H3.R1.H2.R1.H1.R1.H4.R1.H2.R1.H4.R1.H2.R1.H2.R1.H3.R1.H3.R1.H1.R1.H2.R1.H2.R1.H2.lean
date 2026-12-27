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
private def s529932 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 66528305946681) (lf 57349) (lf 57349)) (node (lf 10625756967207516225552) (lf 3342703) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 35738356244527) (lf 8265060166213724373022) (lf 35738356244527) (lf 35738356244527)) (node (lf 17114603743) (lf 9150666037728258162766) (lf 17114603743) (lf 17114603743))) (node (node (lf 15944059559941) (lf 69826975227967) (lf 15944059559941) (lf 15944059559941)) (node (lf 11068532859376786243596) (lf 109964249694280) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 141300197695649) (lf 900815588623450158) (lf 141300197695649) (lf 141300197695649)) (lf 7449927751)) (node (node (lf 3288473615) (lf 141304224686305) (lf 3288473615) (lf 3288473615)) (node (lf 133603213631667) (lf 7600923328666862616592) (lf 133603213631667) (lf 133603213631667)) (node (lf 129756131049612) (lf 8855364996966898057270) (lf 129756131049612) (lf 129756131049612)) (lf 62129856929839)) (node (node (lf 10537361555) (lf 3227955) (lf 10537361555) (lf 10537361555)) (node (lf 12685107379) (lf 9371810766343270563868) (lf 12685107379) (lf 12685107379)) (node (lf 135804116164807) (lf 9372062987713613070400) (lf 135804116164807) (lf 135804116164807)) (lf 16577880243))) (node (node (node (lf 1597575) (lf 141303956054201) (lf 1597575) (lf 1597575)) (node (lf 123708011454621) (lf 3449251) (lf 123708011454621) (lf 123708011454621)) (node (lf 69823216672799) (lf 8855446048566051340318) (lf 69823216672799) (lf 69823216672799)) (node (lf 70925010280481) (lf 9298167937122211463254) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 112710479126669) (lf 140204310388927) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488437388) (lf 131948912214051) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1459221260487196676) (lf 9150666020136072118318) (lf 1459221260487196676) (lf 1459221260487196676)) (lf 16712016101)) (node (node (lf 172051) (lf 3252619) (lf 172051) (lf 172051)) (node (lf 103915996995733) (lf 8855355968876922372112) (lf 103915996995733) (lf 103915996995733)) (node (lf 999912930287337614) (lf 9298167919530025418806) (lf 999912930287337614) (lf 999912930287337614)) (lf 140203907735783)) (node (node (lf 88521223397517) (lf 3547567) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738222026781) (lf 9297933719155262193694) (lf 35738222026781) (lf 35738222026781)) (node (lf 66526963769429) (lf 9371873840927309676616) (lf 66526963769429) (lf 66526963769429)) (lf 139104933028069))) (node (node (node (lf 738671712145571973) (lf 9372081034555501134010) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 15503581351) (lf 927820693310300176) (lf 15503581351) (lf 15503581351)) (node (lf 140200551866543) (lf 7084369473998944649260) (lf 140200551866543) (lf 140200551866543)) (node (lf 942181) (lf 1212436) (lf 942181) (lf 942181))) (node (node (lf 81604190059559036492267526) (lf 70927023808577) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131404458745999) (lf 7526983229984559317008) (lf 131404458745999) (lf 131404458745999)) (node (lf 8486430125394151096454) (lf 7600959377255090946100) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1941613)) (node (node (lf 10182981059645553156100) (lf 3244303) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 65425170161715) (lf 9371954874934276915216) (lf 65425170161715) (lf 65425170161715)) (node (lf 7583932489) (lf 9150548933142830039098) (lf 7583932489) (lf 7583932489)) (lf 9372026984762097385646)) (node (node (lf 8117414155484147122316) (lf 3260753) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570745373) (lf 7084369466302363254814) (lf 68723570745373) (lf 68723570745373)) (node (lf 16711950553) (lf 9298239987019668127816) (lf 16711950553) (lf 16711950553)) (lf 113039213253971786519593046))) (node (node (node (lf 13490069641) (lf 141304224653533) (lf 13490069641) (lf 13490069641)) (node (lf 1450121) (lf 1080971125167358006) (lf 1450121) (lf 1450121)) (node (lf 96718788228421268288241696) (lf 7600977387255553949740) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1990891)) (node (node (lf 113810124955787) (lf 116061638510497148659564608) (lf 113810124955787) (lf 113810124955787)) (node (lf 1466419) (lf 8855220860888101011472) (lf 1466419) (lf 1466419)) (node (lf 127557845983368) (lf 9371810780636921724982) (lf 127557845983368) (lf 127557845983368)) (lf 139104396091621)) (node (node (lf 1252047979033018374) (lf 3326231) (lf 1252047979033018374) (lf 1252047979033018374)) (node (lf 12416639157) (lf 7600878299267658596380) (lf 12416639157) (lf 12416639157)) (node (lf 1089988771729391762) (lf 8265069192104676802624) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1085498367919587504)) (node (node (lf 999903581619609754) (lf 3228003) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 139100906021021) (lf 864777995511398430) (lf 139100906021021) (lf 139100906021021)) (node (lf 1663131) (lf 9371954907919625748556) (lf 1663131) (lf 1663131)) (lf 140204310323415)))) (node (node (node (node (lf 90119) (lf 136905775554745) (lf 90119) (lf 90119)) (node (lf 123705863954589) (lf 3195253) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738356211743) (lf 9371864810638310735902) (lf 35738356211743) (lf 35738356211743)) (node (lf 14967038111) (lf 9372062995410194464846) (lf 14967038111) (lf 14967038111))) (node (node (lf 24740957888517) (lf 141304358985975) (lf 24740957888517) (lf 24740957888517)) (node (lf 15906250925) (lf 1117002671837872200) (lf 15906250925) (lf 15906250925)) (node (lf 9445602264933595545760) (lf 9371846805035894243374) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 15638257863)) (node (node (lf 88520417992845) (lf 141303419248833) (lf 88520417992845) (lf 88520417992845)) (node (lf 1089971177462849682) (lf 9371810759746200797200) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 7449731143) (lf 1008906378532257846) (lf 7449731143) (lf 7449731143)) (lf 69826438324271)) (node (node (lf 10671579275) (lf 3178813) (lf 10671579275) (lf 10671579275)) (node (lf 16845873339) (lf 7896107269240841109532) (lf 16845873339) (lf 16845873339)) (node (lf 1108007568621101266) (lf 7896125307828606435400) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 2007157))) (node (node (node (lf 873778601320824964) (lf 9187586568371679461560) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 123708011454609) (lf 3416479) (lf 123708011454609) (lf 123708011454609)) (node (lf 96114251527134608856891422) (lf 9150666011339979096094) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 123710025179297) (lf 9298276023513268551766) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 6346382602072256233604) (lf 9445881521099734106302) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702671) (lf 5829873768000938803216) (lf 11879702671) (lf 11879702671)) (node (lf 12027664488512367419398) (lf 9372062977818008420398) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 16712016073)) (node (node (lf 12013707411) (lf 3318163) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573461) (lf 7896134284241535614992) (lf 134702322573461) (lf 134702322573461)) (node (lf 8781650092016033906830) (lf 9372026953419035902006) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140203907735727)) (node (node (lf 103914654638229) (lf 3260741) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570860085) (lf 7895990176750040891422) (lf 68723570860085) (lf 68723570860085)) (node (lf 12691900407449987498068) (lf 1135017065582329928) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 9298276040563618513076))) (node (node (node (lf 581639) (lf 70926889492541) (lf 581639) (lf 581639)) (node (lf 466993) (lf 878307490923020316) (lf 466993) (lf 466993)) (node (lf 140200551833759) (lf 7527136367765052981292) (lf 140200551833759) (lf 140200551833759)) (node (lf 843811) (lf 1556542) (lf 843811) (lf 843811))) (node (node (lf 81605370723245044590043142) (lf 70926889590897) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 7583834161) (lf 8855148803294062952464) (lf 7583834161) (lf 7583834161)) (node (lf 598087) (lf 1144013269855010868) (lf 598087) (lf 598087)) (lf 68727060930637)) (node (node (lf 10537312389) (lf 3408145) (lf 10537312389) (lf 10537312389)) (node (lf 135802102669491) (lf 9298275985030361579536) (lf 135802102669491) (lf 135802102669491)) (node (lf 7583932433) (lf 7600959383852160712768) (lf 7583932433) (lf 7583932433)) (lf 7584211053)) (node (node (lf 4228128799) (lf 3178841) (lf 4228128799) (lf 4228128799)) (node (lf 95509714830349899919622172) (lf 7896026205547059920926) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1810643) (lf 8855365009061525962828) (lf 1810643) (lf 1810643)) (lf 113039213253971785714155574))) (node (node (node (lf 1812062219) (lf 139104664395965) (lf 1812062219) (lf 1812062219)) (node (lf 1908873) (lf 927848738507571264) (lf 1908873) (lf 1908873)) (node (lf 106115691421857) (lf 9298122878036193493036) (lf 106115691421857) (lf 106115691421857)) (lf 1876069)) (node (node (lf 113811198697607) (lf 141304359002361) (lf 113811198697607) (lf 113811198697607)) (node (lf 32439284424723) (lf 7527091316375616405520) (lf 32439284424723) (lf 32439284424723)) (node (lf 15772278987) (lf 8265042165009354391606) (lf 15772278987) (lf 15772278987)) (lf 139104396091565)) (node (node (lf 12416458901) (lf 3178785) (lf 12416458901) (lf 12416458901)) (node (lf 12953526453) (lf 9150404801462079504412) (lf 12953526453) (lf 12953526453)) (node (lf 7852433429) (lf 9371873836529263165504) (lf 7852433429) (lf 7852433429)) (lf 1990771)) (node (node (lf 1318945) (lf 3178861) (lf 1318945) (lf 1318945)) (node (lf 139101174472877) (lf 9298023791147809767454) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510321693) (lf 9298276018015710412876) (lf 6510321693) (lf 6510321693)) (lf 9372063017957968363734)))) (node (node (node (node (lf 286731) (lf 136905775456473) (lf 286731) (lf 286731)) (node (lf 106113677910161) (lf 3342709) (lf 106113677910161) (lf 106113677910161)) (node (lf 69823350956063) (lf 8855364983772758523934) (lf 69823350956063) (lf 69823350956063)) (node (lf 9371954918370892693662) (lf 1117015860944044116) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 81000834017453136398098442) (lf 141304358953183) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15906349229) (lf 1008918473160097827) (lf 15906349229) (lf 15906349229)) (node (lf 1630403) (lf 9371864819434403758126) (lf 1630403) (lf 1630403)) (lf 16577781959)) (node (node (lf 88520417976457) (lf 9482770506746634698944) (lf 88520417976457) (lf 88520417976457)) (node (lf 33538661834789) (lf 7896107262643771342864) (lf 33538661834789) (lf 33538661834789)) (node (lf 131405532717255) (lf 1144014369366638646) (lf 131405532717255) (lf 131405532717255)) (lf 110621361578709332567834670)) (node (node (lf 1286173) (lf 3326269) (lf 1286173) (lf 1286173)) (node (lf 12819325083) (lf 1116978477548601372) (lf 12819325083) (lf 12819325083)) (node (lf 1777753) (lf 9298077857433082495048) (lf 1777753) (lf 1777753)) (lf 68727329169461))) (node (node (node (lf 106501) (lf 17114833147) (lf 106501) (lf 106501)) (node (lf 11611185285) (lf 3178881) (lf 11611185285) (lf 11611185285)) (node (lf 106115691405495) (lf 9372080983420424912926) (lf 106115691405495) (lf 106115691405495)) (node (lf 141302345441441) (lf 9372026976508780085344) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 7527046286980775231620) (lf 9408965512754617893054) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226791) (lf 7600761199080276983824) (lf 12819226791) (lf 12819226791)) (node (lf 118211393167559) (lf 7896026217641687826484) (lf 118211393167559) (lf 118211393167559)) (lf 16040960235)) (node (node (lf 945853788618653843) (lf 3178765) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 134702859460757) (lf 9371873810140984098832) (lf 134702859460757) (lf 134702859460757)) (node (lf 5302231057) (lf 7379562422871689527354) (lf 5302231057) (lf 5302231057)) (lf 131407411798191)) (node (node (lf 121508719763613) (lf 3211591) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738221977645) (lf 9297942726354516951070) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709622509769) (lf 9150548940839411433544) (lf 123709622509769) (lf 123709622509769)) (lf 1135043461982748852))) (node (node (node (lf 13355835527) (lf 141304224768245) (lf 13355835527) (lf 13355835527)) (node (lf 1450151) (lf 927848736225869854) (lf 1450151) (lf 1450151)) (node (lf 9371810785588751483038) (lf 8265006130714777223212) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13060808272824844976162) (lf 1949806) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 113809185431691) (lf 70926889525313) (lf 113809185431691) (lf 113809185431691)) (node (lf 16174686383) (lf 6862963493724590800912) (lf 16174686383) (lf 16174686383)) (node (lf 598025) (lf 9372062981116543303732) (lf 598025) (lf 598025)) (lf 110016382146554406048989228)) (node (node (lf 810733704834072708) (lf 3277077) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968418983) (lf 7526983236581629083676) (lf 135801968418983) (lf 135801968418983)) (node (lf 7584096273) (lf 9298059838636526469184) (lf 7584096273) (lf 7584096273)) (lf 132507192107241)) (node (node (lf 88521357615247) (lf 3293529) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557187757) (lf 9297978755151535980574) (lf 106115557187757) (lf 106115557187757)) (node (lf 1827027) (lf 1117004865827668044) (lf 1827027) (lf 1827027)) (lf 140204444672215))) (node (node (node (lf 13624254603) (lf 9445872513900345000124) (lf 13624254603) (lf 13624254603)) (node (lf 15772115119) (lf 1080971125838446656) (lf 15772115119) (lf 15772115119)) (node (lf 106115691323553) (lf 7379535394676855488558) (lf 106115691323553) (lf 106115691323553)) (lf 15906709733)) (node (node (lf 7600842263877932630150) (lf 141304358969585) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 92487031301390908245950482) (lf 8264961079325340647440) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 893005) (lf 7896125297933001785398) (lf 893005) (lf 893005)) (lf 139104127393965)) (node (node (lf 14563942537) (lf 3293473) (lf 14563942537) (lf 14563942537)) (node (lf 16711688377) (lf 837755298235498524) (lf 16711688377) (lf 16711688377)) (node (lf 5973401671) (lf 9298122889031309770816) (lf 5973401671) (lf 5973401671)) (lf 8255332403)) (node (node (lf 35736342732817) (lf 3309933) (lf 35736342732817) (lf 35736342732817)) (node (lf 7084401006900703232156) (lf 900806792530427934) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101304989) (lf 1080977167783460942) (lf 15101304989) (lf 15101304989)) (lf 9372063017957162926262)))) (node (node (node (node (lf 1204357) (lf 141303956283577) (lf 1204357) (lf 1204357)) (node (lf 12953329821) (lf 3252619) (lf 12953329821) (lf 12953329821)) (node (lf 69823216705583) (lf 1116979577060229150) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510321753) (lf 1144046255204073556) (lf 6510321753) (lf 6510321753))) (node (node (lf 112711552835723) (lf 140204578889967) (lf 112711552835723) (lf 112711552835723)) (node (lf 130304007577741) (lf 113255335444515) (lf 130304007577741) (lf 130304007577741)) (node (lf 1459221260487196744) (lf 9371873826633658515502) (lf 1459221260487196744) (lf 1459221260487196744)) (lf 16175145191)) (node (node (lf 792721505079378060) (lf 3187075) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 64325524299797) (lf 9371846788543219826704) (lf 64325524299797) (lf 64325524299797)) (node (lf 122609439662223) (lf 9298122883533751631926) (lf 122609439662223) (lf 122609439662223)) (lf 110621361574202983892762670)) (node (node (lf 33537319477261) (lf 3277119) (lf 33537319477261) (lf 33537319477261)) (node (lf 9224227824150620029082) (lf 9372026939125384740892) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332287348809) (lf 8265069196502723313736) (lf 53332287348809) (lf 53332287348809)) (lf 112434676543674628493180980))) (node (node (node (lf 10000343173) (lf 17114816755) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682631049348) (lf 3309953) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 105015911309487) (lf 8855220876281263800364) (lf 105015911309487) (lf 105015911309487)) (node (lf 1153045214564909216) (lf 9372063014101892137072) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 25840603766799) (lf 70927023841377) (lf 25840603766799) (lf 25840603766799)) (node (lf 16040583343) (lf 6715326490739862650896) (lf 16040583343) (lf 16040583343)) (node (lf 127008023109831) (lf 7379535397975390371892) (lf 127008023109831) (lf 127008023109831)) (lf 16040943819)) (node (node (lf 10182981046450943836164) (lf 3293453) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9002839869819446395028) (lf 9298122862643030704144) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7584096335) (lf 8265060181606887161914) (lf 7584096335) (lf 7584096335)) (lf 9372026984762366017742)) (node (node (lf 6936696433977169445004) (lf 3342663) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723839311901) (lf 7379508364282998194206) (lf 68723839311901) (lf 68723839311901)) (node (lf 14564384969) (lf 9150593976835685220424) (lf 14564384969) (lf 14564384969)) (lf 66528440279127))) (node (node (node (lf 1122439) (lf 139105067180221) (lf 1122439) (lf 1122439)) (node (lf 1450149) (lf 878307491996762156) (lf 1450149) (lf 1450149)) (node (lf 35738356260897) (lf 9371810775139363586092) (lf 35738356260897) (lf 35738356260897)) (lf 1876163)) (node (node (lf 96217938927759) (lf 70926620958785) (lf 96217938927759) (lf 96217938927759)) (node (lf 12953460881) (lf 7084333429808762830864) (lf 12953460881) (lf 12953460881)) (node (lf 118760746303624) (lf 7600923349557583544374) (lf 118760746303624) (lf 118760746303624)) (lf 132507057873101)) (node (node (lf 5838921759) (lf 3211543) (lf 5838921759) (lf 5838921759)) (node (lf 1107989974287311026) (lf 7084324429206577840156) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 12396716473472877428752) (lf 8855355995265201438784) (lf 12396716473472877428752) (lf 12396716473472877428752)) (lf 141303419363505)) (node (node (lf 122608365609119) (lf 3408225) (lf 122608365609119) (lf 122608365609119)) (node (lf 103916399665309) (lf 8855274911780210950174) (lf 103916399665309) (lf 103916399665309)) (node (lf 1728715) (lf 9150548943038434689100) (lf 1728715) (lf 1728715)) (lf 136905775308983))) (node (node (node (lf 1269899) (lf 2089087) (lf 1269899) (lf 1269899)) (node (lf 128655344107658) (lf 918844280247222307) (lf 128655344107658) (lf 128655344107658)) (node (lf 141300197728441) (lf 9298023799943902789678) (lf 141300197728441) (lf 141300197728441)) (lf 16443547813)) (node (node (lf 1187857) (lf 141304358904001) (lf 1187857) (lf 1187857)) (node (lf 100617462112403) (lf 9371765723749927010320) (lf 100617462112403) (lf 100617462112403)) (node (lf 130305886871693) (lf 9298077847537477845046) (lf 130305886871693) (lf 130305886871693)) (lf 9298240007368015970476)) (node (node (lf 118759605043336) (lf 3391789) (lf 118759605043336) (lf 118759605043336)) (node (lf 105016045559987) (lf 864776895999770652) (lf 105016045559987) (lf 105016045559987)) (node (lf 135804250415315) (lf 9371954901322555981888) (lf 135804250415315) (lf 135804250415315)) (lf 16443662547)) (node (node (lf 10625612834976808796176) (lf 3244399) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 9298010295745849426076) (lf 9150485867354883948574) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1135030266232406172) (lf 8855446074954330406990) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 66528440393817))))) (node (node (node (node (node (lf 90117) (lf 141303956300021) (lf 90117) (lf 90117)) (node (lf 10625756967207516209168) (lf 3375473) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 35738356244511) (lf 8855355976573503766558) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101321375) (lf 9298239990318203011150) (lf 15101321375) (lf 15101321375))) (node (node (lf 24740152582149) (lf 115457138711704186634747966) (lf 24740152582149) (lf 24740152582149)) (node (lf 11068532865974057410572) (lf 963880284506996808) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 141300197630113) (lf 8265042160611307880494) (lf 141300197630113) (lf 141300197630113)) (lf 7986798663)) (node (node (lf 2214731789) (lf 141304224555201) (lf 2214731789) (lf 2214731789)) (node (lf 133602945163411) (lf 8265006115321614434320) (lf 133602945163411) (lf 133602945163411)) (node (lf 1062970472097464460) (lf 9150512902146787754038) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 69826572574799)) (node (node (lf 10537361547) (lf 3277107) (lf 10537361547) (lf 10537361547)) (node (lf 103916399648923) (lf 7527172387765978988572) (lf 103916399648923) (lf 103916399648923)) (node (lf 135804653068487) (lf 9372081002112122585152) (lf 135804653068487) (lf 135804653068487)) (lf 16846315699))) (node (node (node (lf 1204363) (lf 9445854497302812360920) (lf 1204363) (lf 1204363)) (node (lf 12953329809) (lf 3187075) (lf 12953329809) (lf 12953329809)) (node (lf 69823216607263) (lf 9150593953745941037086) (lf 69823216607263) (lf 69823216607263)) (node (lf 8657838113) (lf 9371954913417183887446) (lf 8657838113) (lf 8657838113))) (node (node (lf 112711552868493) (lf 140204310257855) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 136347495596067) (lf 1433647) (lf 1433647)) (node (lf 1630279) (lf 9298239972726016966702) (lf 1630279) (lf 1630279)) (lf 15638241481)) (node (node (lf 3422724115) (lf 3260675) (lf 3422724115) (lf 3422724115)) (node (lf 134702859460787) (lf 9150503874056812068880) (lf 134702859460787) (lf 134702859460787)) (node (lf 1071970524325265550) (lf 9371954895824997842998) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 132507192058063)) (node (node (lf 86322065875085) (lf 3178821) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311931) (lf 7379481342685233922078) (lf 68723839311931) (lf 68723839311931)) (node (lf 66526426865737) (lf 1008916274136907848) (lf 66526426865737) (lf 66526426865737)) (lf 139104933028021))) (node (node (node (lf 1105927) (lf 2072701) (lf 1105927) (lf 1105927)) (node (lf 12282290311) (lf 927848735286345744) (lf 12282290311) (lf 12282290311)) (node (lf 140200551866527) (lf 7600878308063751618604) (lf 140200551866527) (lf 140200551866527)) (node (lf 827427) (lf 1310752) (lf 827427) (lf 827427))) (node (node (lf 81605370651179753903570950) (lf 70927023743073) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8781505959783715618958) (lf 7600770206279531741200) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8486466154191170060422) (lf 8265069185507607035956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 68727060930667)) (node (node (lf 10537312403) (lf 3260687) (lf 10537312403) (lf 10537312403)) (node (lf 7986405427) (lf 9150666003643397701648) (lf 7986405427) (lf 7986405427)) (node (lf 5167980561) (lf 8855446063959214129210) (lf 5167980561) (lf 5167980561)) (lf 9372022478413690945710)) (node (node (lf 8117414157133615890572) (lf 3293521) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 95507501207548606221221916) (lf 7527091324072197799966) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16711885001) (lf 9372026963314640552008) (lf 16711885001) (lf 16711885001)) (lf 113039213253971786519593014))) (node (node (node (lf 1646729) (lf 141304224653501) (lf 1646729) (lf 1646729)) (node (lf 1908913) (lf 878307492936286266) (lf 1908913) (lf 1908913)) (node (lf 96718788228421268288176160) (lf 8265060173910305767468) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 1925315)) (node (node (lf 113811198697611) (lf 116061638510497148122693696) (lf 113811198697611) (lf 113811198697611)) (node (lf 32439284441139) (lf 9371729694952907980816) (lf 32439284441139) (lf 32439284441139)) (node (lf 13893214411) (lf 7600959378354602573878) (lf 13893214411) (lf 13893214411)) (lf 132507057823949)) (node (node (lf 1252047979033116678) (lf 3490077) (lf 1252047979033116678) (lf 1252047979033116678)) (node (lf 12953526455) (lf 819740899725983772) (lf 12953526455) (lf 12953526455)) (node (lf 7852466261) (lf 8855365002464456196160) (lf 7852466261) (lf 7852466261)) (lf 1153054011731837104)) (node (node (lf 8191210140627843104910) (lf 3260771) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557138605) (lf 8265006123018195828766) (lf 106115557138605) (lf 106115557138605)) (node (lf 2056347) (lf 9150666036628746534988) (lf 2056347) (lf 2056347)) (lf 140204310323383)))) (node (node (node (node (lf 155655) (lf 141303956300009) (lf 155655) (lf 155655)) (node (lf 10805829777) (lf 3228021) (lf 10805829777) (lf 10805829777)) (node (lf 69823350956087) (lf 927828390294700062) (lf 69823350956087) (lf 69823350956087)) (node (lf 17114587343) (lf 9372081009808703979598) (lf 17114587343) (lf 17114587343))) (node (node (lf 80999653353768227677749252) (lf 141304358985967) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611185293) (lf 1135017070347386952) (lf 11611185293) (lf 11611185293)) (node (lf 9445602264933595480224) (lf 7600977388355065577518) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 16577847527)) (node (node (lf 97316511015053) (lf 9482770506747171700960) (lf 97316511015053) (lf 97316511015053)) (node (lf 1089973376486105234) (lf 7527172381168909221904) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 5302181903) (lf 1080963973643927606) (lf 5302181903) (lf 5302181903)) (lf 69826438291535)) (node (node (lf 12550660251) (lf 3195197) (lf 12550660251) (lf 12550660251)) (node (lf 12819325107) (lf 8855355975473992138780) (lf 12819325107) (lf 12819325107)) (node (lf 1108004270019068102) (lf 8265060189303468556360) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 68727597867093))) (node (node (node (lf 1089541) (lf 9445854497302006923448) (lf 1089541) (lf 1089541)) (node (lf 8265006124671624773776) (lf 3359103) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 96114251527134608856825886) (lf 9298239963929923944478) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 141302345474265) (lf 9372062999808240975958) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 7526974222789667537028) (lf 9445881521099733975230) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040468655) (lf 6346382602065745772560) (lf 16040468655) (lf 16040468655)) (node (lf 12027736546106405347334) (lf 9372080992216517935150) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 9150666052579048063176)) (node (node (lf 14161191059) (lf 3326211) (lf 14161191059) (lf 14161191059)) (node (lf 134702859493557) (lf 8265069165716397735952) (lf 134702859493557) (lf 134702859493557)) (node (lf 5302231113) (lf 9298276005921082507318) (lf 5302231113) (lf 5302231113)) (lf 132507191861423)) (node (node (lf 121506840682645) (lf 3293509) (lf 121506840682645) (lf 121506840682645)) (node (lf 33539064438813) (lf 8264925058224903012382) (lf 33539064438813) (lf 33539064438813)) (node (lf 12691900403601495457864) (lf 1144024264971288648) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 1135043461982863540))) (node (node (node (lf 9597689991) (lf 68727329366077) (lf 9597689991) (lf 9597689991)) (node (lf 860217) (lf 927827290380066844) (lf 860217) (lf 860217)) (node (lf 7084410014100092207262) (lf 7600923344060025405484) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 942187) (lf 1622086) (lf 942187) (lf 942187))) (node (node (lf 81605370723245044522893318) (lf 70926889590881) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11879702701) (lf 9150296708473952649232) (lf 11879702701) (lf 11879702701)) (node (lf 5973286983) (lf 8855446060660679245876) (lf 5973286983) (lf 5973286983)) (lf 68727060930605)) (node (node (lf 12147990677) (lf 3178773) (lf 12147990677) (lf 12147990677)) (node (lf 135802505339063) (lf 9372062961325334003728) (lf 135802505339063) (lf 135802505339063)) (node (lf 7584096329) (lf 900825484228100160) (lf 7584096329) (lf 7584096329)) (lf 8657969263)) (node (node (lf 34636831121423) (lf 3211609) (lf 34636831121423) (lf 34636831121423)) (node (lf 95509714816837451367415836) (lf 8264961087021922041886) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1810635) (lf 9150512914241415659596) (lf 1810635) (lf 1810635)) (lf 113039213249465437307715638))) (node (node (node (lf 9597722763) (lf 139104127525053) (lf 9597722763) (lf 9597722763)) (node (lf 8560118009300832780424) (lf 107215269298240) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 141300197744829) (lf 9372026947921477763116) (lf 141300197744829) (lf 141300197744829)) (lf 7852630117)) (node (node (lf 113811198828687) (lf 141304359002353) (lf 113811198828687) (lf 113811198828687)) (node (lf 63225878470707) (lf 7600878292670588829712) (lf 63225878470707) (lf 63225878470707)) (node (lf 13893197963) (lf 9371846809433940754486) (lf 13893197963) (lf 13893197963)) (lf 132507057627309)) (node (node (lf 14563942549) (lf 3211553) (lf 14563942549) (lf 14563942549)) (node (lf 1515701) (lf 9371765730346996776988) (lf 1515701) (lf 1515701)) (node (lf 102762974726248130400632852) (lf 1008911876090396736) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986913395)) (node (node (lf 35736342749213) (lf 3195245) (lf 35736342749213) (lf 35736342749213)) (node (lf 139101174472861) (lf 9371810767442782191646) (lf 139101174472861) (lf 139101174472861)) (node (lf 8389369885) (lf 9372062994310682837068) (lf 8389369885) (lf 8389369885)) (lf 9372063017957968363702)))) (node (node (node (node (lf 9518673074317735018500) (lf 136905775325369) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 123705863954577) (lf 3162487) (lf 123705863954577) (lf 123705863954577)) (node (lf 34638576148511) (lf 9150512888952648220702) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843297) (lf 1144037459110920276) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017453136196747268) (lf 141304358953151) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 15906218125) (lf 1008918479804039244) (lf 15906218125) (lf 15906218125)) (node (lf 1663171) (lf 8265069182209072152622) (lf 1663171) (lf 1663171)) (lf 16577781927)) (node (node (lf 97317584773261) (lf 9482770504547611443392) (lf 97317584773261) (lf 97317584773261)) (node (lf 33538661834773) (lf 8265042144118633463824) (lf 33538661834773) (lf 33538661834773)) (node (lf 113813078204559) (lf 8265105215404137693238) (lf 113813078204559) (lf 113813078204559)) (lf 110620845065368920025317422)) (node (node (lf 15944730714125) (lf 3162431) (lf 15944730714125) (lf 15944730714125)) (node (lf 16845889723) (lf 9298122869240100470812) (lf 16845889723) (lf 16845889723)) (node (lf 53332287348821) (lf 9371864833728054919240) (lf 53332287348821) (lf 53332287348821)) (lf 112434676557187077582389332))) (node (node (node (lf 172037) (lf 16980599027) (lf 172037) (lf 172037)) (node (lf 15369347237) (lf 3211649) (lf 15369347237) (lf 15369347237)) (node (lf 106115691405487) (lf 6715398563727063498796) (lf 106115691405487) (lf 106115691405487)) (node (lf 1153045214564942040) (lf 9298276029010826690656) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 7527046286980976582788) (lf 2105473) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11745419407) (lf 702640712344371216) (lf 11745419407) (lf 11745419407)) (node (lf 127007486189767) (lf 8264961099116549947444) (lf 127007486189767) (lf 127007486189767)) (lf 16846266603)) (node (node (lf 1220629) (lf 3195149) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 1080943082922999824) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510207049) (lf 8265006138411358617658) (lf 6510207049) (lf 6510207049)) (lf 140203773452495)) (node (node (lf 103914386137229) (lf 3227975) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738221977629) (lf 9371729702649489375262) (lf 35738221977629) (lf 35738221977629)) (node (lf 136904298930391) (lf 9298122893429356281928) (lf 136904298930391) (lf 136904298930391)) (lf 2023543))) (node (node (node (lf 13356032135) (lf 141304224768237) (lf 13356032135) (lf 13356032135)) (node (lf 1515687) (lf 1008913529518686238) (lf 1515687) (lf 1515687)) (node (lf 9371810785588483047582) (lf 8855301941074556616748) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892581) (lf 1998964) (lf 1892581) (lf 1892581))) (node (node (lf 87420906365063) (lf 70926889394241) (lf 87420906365063) (lf 87420906365063)) (node (lf 12953460909) (lf 7084324422609508073488) (lf 12953460909) (lf 12953460909)) (node (lf 128107668906183) (lf 8855274924974350483510) (lf 128107668906183) (lf 128107668906183)) (lf 110016824881924623630434348)) (node (node (lf 5838725139) (lf 3293461) (lf 5838725139) (lf 5838725139)) (node (lf 135802505322663) (lf 8264852999531353325596) (lf 135802505322663) (lf 135802505322663)) (node (lf 12396716473472877428808) (lf 9371846814931498893376) (lf 12396716473472877428808) (lf 12396716473472877428808)) (lf 141303419363565)) (node (node (lf 105014166282395) (lf 3342681) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557187741) (lf 9371765731446508404766) (lf 106115557187741) (lf 106115557187741)) (node (lf 1827019) (lf 1135019264605585484) (lf 1827019) (lf 1827019)) (lf 140204444672183))) (node (node (node (lf 10403045515) (lf 9445872513899808129212) (lf 10403045515) (lf 10403045515)) (node (lf 102266259734666) (lf 1116999922857476160) (lf 102266259734666) (lf 102266259734666)) (node (lf 141300197744817) (lf 7379562416274619760686) (lf 141300197744817) (lf 141300197744817)) (lf 16443580645)) (node (node (lf 7600842271574581174410) (lf 141304358969569) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 92487031319405306755432466) (lf 8855256889685120040976) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 630797) (lf 8265060179407863906358) (lf 630797) (lf 630797)) (lf 9298240007368016167116)) (node (node (lf 14564139169) (lf 3326241) (lf 14564139169) (lf 14564139169)) (node (lf 2039993) (lf 7379562406379015110684) (lf 2039993) (lf 2039993)) (node (lf 7986683991) (lf 8855446067257749012544) (lf 7986683991) (lf 7986683991)) (lf 7718199347)) (node (node (lf 53328528777233) (lf 3342701) (lf 53328528777233) (lf 53328528777233)) (node (lf 9298023808194401697964) (lf 7896107270340352737310) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16980353229) (lf 1117005965339295822) (lf 16980353229) (lf 16980353229)) (lf 9372058511608756486326)))) (node (node (node (node (lf 1597573) (lf 136905641238745) (lf 1597573) (lf 1597573)) (node (lf 15100813469) (lf 3277175) (lf 15100813469) (lf 15100813469)) (node (lf 69823216705567) (lf 1144001175227105310) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321697) (lf 1144050653250650196) (lf 6510321697) (lf 6510321697))) (node (node (lf 86321394720901) (lf 140204578889919) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915460010125) (lf 1008919579315667022) (lf 103915460010125) (lf 103915460010125)) (node (lf 1459212463857270788) (lf 8855446057362144362542) (lf 1459212463857270788) (lf 1459212463857270788)) (lf 16712016103)) (node (node (lf 792721505079378056) (lf 3195139) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 101716973740181) (lf 7600977371862391160848) (lf 101716973740181) (lf 101716973740181)) (node (lf 131405532684431) (lf 9371909859828724056118) (lf 131405532684431) (lf 131405532684431)) (lf 140203907735787)) (node (node (lf 33537050976269) (lf 3326271) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548349) (lf 6715389548831227346974) (lf 1548349) (lf 1548349)) (node (lf 66526963769431) (lf 8855365006862502707272) (lf 66526963769431) (lf 66526963769431)) (lf 112434676557187076642734132))) (node (node (node (lf 10000375941) (lf 17114816747) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 878288798419763216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 105015911309471) (lf 6715425585324827770924) (lf 105015911309471) (lf 105015911309471)) (node (lf 1153045214430691488) (lf 9372081028500401651824) (lf 1153045214430691488) (lf 1153045214430691488))) (node (node (lf 43432789811215) (lf 70927023841345) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040452239) (lf 6862900443329807499280) (lf 16040452239) (lf 16040452239)) (node (lf 118211393151111) (lf 837768492375031860) (lf 118211393151111) (lf 118211393151111)) (lf 1958123)) (node (node (lf 10182981059645553156114) (lf 3326221) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 9002857885867424645268) (lf 8855446040869469945872) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510206993) (lf 8855355991966666555450) (lf 6510206993) (lf 6510206993)) (lf 9372026984762366017710)) (node (node (lf 8117288054694580748428) (lf 3178833) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 33538661785629) (lf 7527082316872943042590) (lf 33538661785629) (lf 33538661785629)) (node (lf 16711885015) (lf 9298167929425630068808) (lf 16711885015) (lf 16711885015)) (lf 66528440148023))) (node (node (node (lf 13490004103) (lf 141304224719085) (lf 13490004103) (lf 13490004103)) (node (lf 1351817) (lf 900827139535339566) (lf 1351817) (lf 1351817)) (node (lf 70922862583869) (lf 7527172396562072010796) (lf 70922862583869) (lf 70922862583869)) (lf 1925351)) (node (node (lf 113810124972175) (lf 70926084087873) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174817457) (lf 7527055287578597376016) (lf 16174817457) (lf 16174817457)) (node (lf 127556839325832) (lf 7896071254737473241142) (lf 127556839325832) (lf 127556839325832)) (lf 132507057873069)) (node (node (lf 1252030385236361222) (lf 3227927) (lf 1252030385236361222) (lf 1252030385236361222)) (node (lf 1107986675685277862) (lf 7084333436405832597532) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12396716473472877395984) (lf 9150503900445091135552) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 141303419347177)) (node (node (lf 105014032031887) (lf 3539297) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021045) (lf 7379562407478526738462) (lf 139100906021045) (lf 139100906021045)) (node (lf 2056403) (lf 9298122895628379537484) (lf 2056403) (lf 2056403)) (lf 140204310421719))) (node (node (node (lf 1663115) (lf 70927023792239) (lf 1663115) (lf 1663115)) (node (lf 128655344124042) (lf 918844288233209928) (lf 128655344124042) (lf 128655344124042)) (node (lf 106115557105825) (lf 9371810776238875213870) (lf 106115557105825) (lf 106115557105825)) (lf 1099008067021611172)) (node (node (lf 18143082831885) (lf 141304358772929) (lf 18143082831885) (lf 18143082831885)) (node (lf 133602945179827) (lf 7600896307069098344464) (lf 133602945179827) (lf 133602945179827)) (node (lf 130306960629901) (lf 9371864823832450269238) (lf 130306960629901) (lf 130306960629901)) (lf 9298226494919463764140)) (node (node (lf 118759605141640) (lf 3506477) (lf 118759605141640) (lf 118759605141640)) (node (lf 12819341499) (lf 8265006121918684200988) (lf 12819341499) (lf 12819341499)) (node (lf 122610110881991) (lf 9298239982621621616704) (lf 122610110881991) (lf 122610110881991)) (lf 16443662515)) (node (node (lf 10625756950164884652048) (lf 3260783) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 9298023808193998979228) (lf 9298059819944828796958) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510338135) (lf 9150593980134220103758) (lf 6510338135) (lf 6510338135)) (lf 70926621139033))))) (node (node (node (node (node (lf 155653) (lf 136905775554793) (lf 155653) (lf 155653)) (node (lf 10805829789) (lf 3441009) (lf 10805829789) (lf 10805829789)) (node (lf 69823350956091) (lf 9150503881753393463326) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967038159) (lf 9372026966613175435342) (lf 14967038159) (lf 14967038159))) (node (node (lf 24740957921293) (lf 115457138711704186634616894) (lf 24740957921293) (lf 24740957921293)) (node (lf 12685025453) (lf 1008916280780783688) (lf 12685025453) (lf 12685025453)) (node (lf 7121298999747529801888) (lf 9150485876150976970798) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16040927463)) (node (node (lf 82208726765350394861289480) (lf 141303956250849) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 837769598330101906) (lf 8855301925681393827856) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 129757137707148) (lf 9371873831031705026614) (lf 129757137707148) (lf 129757137707148)) (lf 69826572574767)) (node (node (lf 12550643867) (lf 3309875) (lf 12550643867) (lf 12550643867)) (node (lf 138001394393267) (lf 7600959364060951412764) (lf 138001394393267) (lf 138001394393267)) (node (lf 9076798002144061571270) (lf 7600977402648716738632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16309182643))) (node (node (node (lf 1597579) (lf 9445854497302812360888) (lf 1597579) (lf 1597579)) (node (lf 15100813457) (lf 3219847) (lf 15100813457) (lf 15100813457)) (node (lf 96111964126363120197550110) (lf 9298167906335885885470) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 106390194929471084095537184) (lf 9298239994716249522262) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 95118293049477) (lf 140203773386943) (lf 95118293049477) (lf 95118293049477)) (node (lf 61027123585039) (lf 138546787287075) (lf 61027123585039) (lf 61027123585039)) (node (lf 47834058006599) (lf 9372026949020989390894) (lf 47834058006599) (lf 47834058006599)) (lf 16712081641)) (node (node (lf 417811) (lf 3285391) (lf 417811) (lf 417811)) (node (lf 99517816152213) (lf 9298077826646756917264) (lf 99517816152213) (lf 99517816152213)) (node (lf 1071978770998050958) (lf 9150666024534118629430) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 132507192058031)) (node (node (lf 103914386186381) (lf 3195205) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064504365) (lf 7527055295275178770462) (lf 33539064504365) (lf 33539064504365)) (node (lf 103972048137830297584173128) (lf 1080973869248577608) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 139104664461493))) (node (node (node (lf 122887) (lf 70926889558125) (lf 122887) (lf 122887)) (node (lf 15503646887) (lf 1080943082922598416) (lf 15503646887) (lf 15503646887)) (node (lf 105015642808479) (lf 7896026213243641315372) (lf 105015642808479) (lf 105015642808479)) (node (lf 876647) (lf 1458226) (lf 876647) (lf 876647))) (node (node (lf 81605370723237347941498886) (lf 70927023743041) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4362477613) (lf 711647911599128592) (lf 4362477613) (lf 4362477613)) (node (lf 8486466157489704943750) (lf 8855364995867386429492) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 68726792478797)) (node (node (lf 12147925139) (lf 3293455) (lf 12147925139) (lf 12147925139)) (node (lf 7986470967) (lf 9298239956233342550032) (lf 7986470967) (lf 7986470967)) (node (lf 7584096333) (lf 9150593969139103825978) (lf 7584096333) (lf 7584096333)) (lf 1974385)) (node (node (lf 1302559) (lf 3342673) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899919687724) (lf 7600878300367170224158) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1117015867454570696) (lf 9372062992111659581512) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 113039213253971786519461942))) (node (node (node (lf 1138699) (lf 139104664527069) (lf 1138699) (lf 1138699)) (node (lf 1515657) (lf 900827140743299136) (lf 1515657) (lf 1515657)) (node (lf 96718788228421268019740704) (lf 8855355984270085161004) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 1990851)) (node (node (lf 96217938911367) (lf 116061638510494949099438144) (lf 96217938911367) (lf 96217938911367)) (node (lf 30240126951443) (lf 9297969740255699828752) (lf 30240126951443) (lf 30240126951443)) (node (lf 15772262603) (lf 900819986669961270) (lf 15772262603) (lf 15772262603)) (lf 132507057823917)) (node (node (lf 10256777044239291924486) (lf 3359007) (lf 10256777044239291924486) (lf 10256777044239291924486)) (node (lf 1515703) (lf 7896026204447548293148) (lf 1515703) (lf 1515703)) (node (lf 5973385237) (lf 9150512907644345892928) (lf 5973385237) (lf 5973385237)) (lf 1153054011731804336)) (node (node (lf 999903581619609742) (lf 3309923) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 106115557138589) (lf 8855301933377975222302) (lf 106115557138589) (lf 106115557138589)) (node (lf 9224371956932425629850) (lf 9298239989218691383372) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 140204310192311)))) (node (node (node (node (lf 286727) (lf 141303956299993) (lf 286727) (lf 286727)) (node (lf 12953329823) (lf 3277173) (lf 12953329823) (lf 12953329823)) (node (lf 35738356146207) (lf 7896134291938117009438) (lf 35738356146207) (lf 35738356146207)) (node (lf 14966972575) (lf 1117010363385823316) (lf 14966972575) (lf 14966972575))) (node (node (lf 81000833945388945089052676) (lf 141304358985919) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15906218149) (lf 1144024269602144328) (lf 15906218149) (lf 15906218149)) (node (lf 9445602264933327044768) (lf 8855355985369596788782) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16040911047)) (node (node (lf 88520417992841) (lf 9482770506747171700928) (lf 88520417992841) (lf 88520417992841)) (node (lf 1089973376620322962) (lf 7600959357463881646096) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 7449731087) (lf 1116992771199762486) (lf 7449731087) (lf 7449731087)) (lf 69826438094895)) (node (node (lf 12550627475) (lf 3244349) (lf 12550627475) (lf 12550627475)) (node (lf 105015911276699) (lf 9371864809538799108124) (lf 105015911276699) (lf 105015911276699)) (node (lf 1108007568621101254) (lf 8855355999663247949896) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 68727597867061))) (node (node (node (lf 73733) (lf 9445854496202495295672) (lf 73733) (lf 73733)) (node (lf 417827) (lf 3383707) (lf 417827) (lf 417827)) (node (lf 96114251527134608588390430) (lf 9372026940224896368670) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123709890961569) (lf 9150666047623862812768) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 7527046280383705464964) (lf 9445881521099197104318) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131404458762415) (lf 6420169578360718196752) (lf 131404458762415) (lf 131404458762415)) (node (lf 12027736550504451858438) (lf 7527091336166825705524) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 1925227)) (node (node (lf 12013756563) (lf 3350935) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025301) (lf 8855364976076177129488) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510207053) (lf 9372062982216054931510) (lf 6510207053) (lf 6510207053)) (lf 140203773485263)) (node (node (lf 103914654638221) (lf 3342661) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860077) (lf 8855220868584682405918) (lf 68723570860077) (lf 68723570860077)) (node (lf 12691900407449987498056) (lf 8265105225299742343240) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 1117027414004498612))) (node (node (node (lf 13355786375) (lf 114852675792889672121417788) (lf 13355786375) (lf 13355786375)) (node (lf 89464347826477860477239304) (lf 878307491057238046) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 9371810785588751548590) (lf 864785692092792876) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 876579) (lf 1769560) (lf 876579) (lf 876579))) (node (node (lf 87420906365067) (lf 70926889590849) (lf 87420906365067) (lf 87420906365067)) (node (lf 12953460911) (lf 9297870661063897497616) (lf 12953460911) (lf 12953460911)) (node (lf 5973286983) (lf 9298167918430513791028) (lf 5973286983) (lf 5973286983)) (lf 110016824881924623630630988)) (node (node (lf 12147925125) (lf 3195157) (lf 12147925125) (lf 12147925125)) (node (lf 105015642841255) (lf 6420178592157042720796) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510157841) (lf 7896107289032050409536) (lf 6510157841) (lf 6510157841)) (lf 8657969261)) (node (node (lf 4228112399) (lf 3227993) (lf 4228112399) (lf 4228112399)) (node (lf 95509714830349899516968988) (lf 8855256897381701435422) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 2056413) (lf 9298086866831360507980) (lf 2056413) (lf 2056413)) (lf 140204444672243))) (node (node (node (lf 10403029131) (lf 9445872513900345131228) (lf 10403029131) (lf 10403029131)) (node (lf 12550791341) (lf 963877535526600768) (lf 12550791341) (lf 12550791341)) (node (lf 106115691389089) (lf 7896026214343152943150) (lf 106115691389089) (lf 106115691389089)) (lf 893029)) (node (node (lf 6420178585566483398790) (lf 141304359002337) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 92484965266054652776169490) (lf 819734302656217104) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8634004080183119200394) (lf 7600977392753112088630) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 139104127590605)) (node (node (lf 14563844233) (lf 3244321) (lf 14563844233) (lf 14563844233)) (node (lf 16711622837) (lf 7084387479601361141788) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 1116998268757901376) (lf 1761367) (lf 1761367)) (lf 7852679219)) (node (node (lf 53328528793629) (lf 3244397) (lf 53328528793629) (lf 53328528793629)) (node (lf 103915996946589) (lf 7527172388865490616350) (lf 103915996946589) (lf 103915996946589)) (node (lf 15101305037) (lf 9372081008709192351820) (lf 15101305037) (lf 15101305037)) (lf 9372063017957968232630)))) (node (node (node (node (lf 1106053) (lf 141303956283625) (lf 1106053) (lf 1106053)) (node (lf 123708011454623) (lf 3211639) (lf 123708011454623) (lf 123708011454623)) (node (lf 69823216705591) (lf 9298086841542593069086) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510338137) (lf 1117024657037197396) (lf 6510338137) (lf 6510338137))) (node (node (lf 81000834017453136398098436) (lf 141304358887647) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 103915728511117) (lf 1080976068271767587) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728707) (lf 8855364992568851546158) (lf 1728707) (lf 1728707)) (lf 15503777959)) (node (node (lf 720655664502898824) (lf 9482761497348356702400) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64325524299827) (lf 8855337954478412857360) (lf 64325524299827) (lf 64325524299827)) (node (lf 131405532717199) (lf 8855401025763917086774) (lf 131405532717199) (lf 131405532717199)) (lf 110621361578709332567638062)) (node (node (lf 18143888187405) (lf 3211583) (lf 18143888187405) (lf 18143888187405)) (node (lf 12550824091) (lf 8855446047466539712540) (lf 12550824091) (lf 12550824091)) (node (lf 48934106603593) (lf 927851480038883400) (lf 48934106603593) (lf 48934106603593)) (lf 112434676557187077582389300))) (node (node (node (lf 303109) (lf 16980599019) (lf 303109) (lf 303109)) (node (lf 12148056197) (lf 3244417) (lf 12148056197) (lf 12148056197)) (node (lf 140200686117051) (lf 7084333445201925619756) (lf 140200686117051) (lf 140200686117051)) (node (lf 1013431976714764448) (lf 9372063005305799114848) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1171471) (lf 70927023841401) (lf 1171471) (lf 1171471)) (node (lf 16040452263) (lf 6420178585559972954128) (lf 16040452263) (lf 16040452263)) (node (lf 113812943986823) (lf 9150404814656219037748) (lf 113812943986823) (lf 113812943986823)) (lf 1941739)) (node (node (lf 46732801187861) (lf 3244301) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 1116971880478834704) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7583948873) (lf 7600959380553625829434) (lf 7583948873) (lf 7583948873)) (lf 131407143362735)) (node (node (lf 121506572181645) (lf 3260743) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738221912093) (lf 6715425577628246376478) (lf 35738221912093) (lf 35738221912093)) (node (lf 15101272279) (lf 9371909869724328706120) (lf 15101272279) (lf 15101272279)) (lf 66528440377431))) (node (node (node (lf 891803995215036551) (lf 141304224768189) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 1368201) (lf 1144021518340046878) (lf 1368201) (lf 1368201)) (node (lf 9371806279240076607646) (lf 9150449846254446313516) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1925349) (lf 2015350) (lf 1925349) (lf 1925349))) (node (node (lf 96216999387271) (lf 70926621089889) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879686289) (lf 7527046280379342618640) (lf 11879686289) (lf 11879686289)) (node (lf 119310502125705) (lf 9150422830154240180278) (lf 119310502125705) (lf 119310502125705)) (lf 110016824868412175078228012)) (node (node (lf 3691241479) (lf 3326229) (lf 3691241479) (lf 3691241479)) (node (lf 855785096552530086) (lf 9150296715071022415900) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 12396644405983100600336) (lf 7600977398250670227520) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 132507192107185)) (node (node (lf 105014166282383) (lf 3318163) (lf 105014166282383) (lf 105014166282383)) (node (lf 139101174472891) (lf 7379535385880762466334) (lf 139101174472891) (lf 139101174472891)) (node (lf 2056415) (lf 1144026463994544204) (lf 2056415) (lf 2056415)) (lf 136905775440087))) (node (node (node (lf 1171595) (lf 9335178535360133824700) (lf 1171595) (lf 1171595)) (node (lf 128655344124076) (lf 1135014321366990912) (lf 128655344124076) (lf 128655344124076)) (node (lf 141300197744801) (lf 7600923345159537033262) (lf 141300197744801) (lf 141300197744801)) (lf 16443613413)) (node (node (lf 7600842271574581174406) (lf 141304358969537) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 92487031319406406267060242) (lf 9150404794865009737744) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 7315496973) (lf 8855355989767643299894) (lf 7315496973) (lf 7315496973)) (lf 9298240007368016167084)) (node (node (lf 101165808386184) (lf 3162407) (lf 101165808386184) (lf 101165808386184)) (node (lf 1531963) (lf 7527136358968959959068) (lf 1531963) (lf 1531963)) (node (lf 7986667591) (lf 9150593972437638709312) (lf 7986667591) (lf 7986667591)) (lf 16577896691)) (node (node (lf 53330676293661) (lf 3162479) (lf 53330676293661) (lf 53330676293661)) (node (lf 9298023808194401697948) (lf 8265042151815214858270) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 14832738461) (lf 8855401038958056620110) (lf 14832738461) (lf 14832738461)) (lf 2039929)))) (node (node (node (node (lf 1138823) (lf 136905641107641) (lf 1138823) (lf 1138823)) (node (lf 106113677893777) (lf 3309943) (lf 106113677893777) (lf 106113677893777)) (node (lf 34638307647519) (lf 8265105202209998159902) (lf 34638307647519) (lf 34638307647519)) (node (lf 8657838169) (lf 8855446079352376918102) (lf 8657838169) (lf 8657838169))) (node (node (lf 95117487743109) (lf 140204578824383) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739076749) (lf 1117005970372755534) (lf 130303739076749) (lf 130303739076749)) (node (lf 1459221259950292996) (lf 9298167915131978907694) (lf 1459221259950292996) (lf 1459221259950292996)) (lf 15638257865)) (node (node (lf 792721505079361672) (lf 3219847) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 134702591025331) (lf 918813494458548240) (lf 134702591025331) (lf 134702591025331)) (node (lf 131406606491791) (lf 8855446061760190873654) (lf 131406606491791) (lf 131406606491791)) (lf 132507192090831)) (node (node (lf 85837127663781805736280076) (lf 3350935) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222026805) (lf 7084324430306089467934) (lf 35738222026805) (lf 35738222026805)) (node (lf 66526426882121) (lf 9150512912042392404040) (lf 66526426882121) (lf 66526426882121)) (lf 139104933028083))) (node (node (node (lf 11074117765) (lf 17114816699) (lf 11074117765) (lf 11074117765)) (node (lf 12282355879) (lf 878307490117713936) (lf 12282355879) (lf 12282355879)) (node (lf 140200551866551) (lf 7084360466799689891884) (lf 140200551866551) (lf 140200551866551)) (node (lf 843877) (lf 1146892) (lf 843877) (lf 843877))) (node (node (lf 43432789794827) (lf 70927023808625) (lf 43432789794827) (lf 43432789794827)) (node (lf 131404458746023) (lf 7084261372214724771856) (lf 131404458746023) (lf 131404458746023)) (node (lf 8486466157489772093634) (lf 864790090139303988) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 2056427)) (node (node (lf 10182981059645083369476) (lf 3162383) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1499191) (lf 9150593946049359642640) (lf 1499191) (lf 1499191)) (node (lf 7583948817) (lf 8265069188806141919290) (lf 7583948817) (lf 7583948817)) (lf 8855513644349823500462)) (node (node (lf 8117414157133615939732) (lf 3211601) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570810925) (lf 8264952079822667284510) (lf 68723570810925) (lf 68723570810925)) (node (lf 136904298930377) (lf 9371954905720602493000) (lf 136904298930377) (lf 136904298930377)) (lf 69826975162455))) (node (node (node (lf 13490004101) (lf 141304224719069) (lf 13490004101) (lf 13490004101)) (node (lf 1908901) (lf 927848737299611694) (lf 1908901) (lf 1908901)) (node (lf 70922862583841) (lf 7600959372857044434988) (lf 70922862583841) (lf 70922862583841)) (lf 1990887)) (node (node (lf 113811198713999) (lf 116061638510497148659695712) (lf 113811198713999) (lf 113811198713999)) (node (lf 16174686353) (lf 7600842263873569800208) (lf 16174686353) (lf 16174686353)) (node (lf 1044953874296258696) (lf 8855301946572114755638) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 139104127639757)) (node (node (lf 1252047977422405638) (lf 3277079) (lf 1252047977422405638) (lf 1252047977422405638)) (node (lf 1107989974287311014) (lf 9371729701549977747484) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12396716473472743178256) (lf 9298077853035035983936) (lf 12396716473472743178256) (lf 12396716473472743178256)) (lf 141303419347121)) (node (node (lf 855771900802187406) (lf 3162467) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 103916399599773) (lf 7527136360068471586846) (lf 103916399599773) (lf 103916399599773)) (node (lf 1728667) (lf 8855446073854818779212) (lf 1728667) (lf 1728667)) (lf 140204310421687))) (node (node (node (lf 1155085) (lf 70927023792191) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 927851479636181027) (lf 1417261) (lf 1417261)) (node (lf 141300197728433) (lf 7527172397661583638574) (lf 141300197728433) (lf 141300197728433)) (lf 1892455)) (node (node (lf 1140973581) (lf 141304224751857) (lf 1140973581) (lf 1140973581)) (node (lf 102816485367955) (lf 7379562399781945344016) (lf 102816485367955) (lf 102816485367955)) (node (lf 129757137707210) (lf 7896134305132256542774) (lf 129757137707210) (lf 129757137707210)) (lf 9298240007367613317292)) (node (node (lf 2080612379) (lf 3162419) (lf 2080612379) (lf 2080612379)) (node (lf 105016045559963) (lf 8855301932278463594524) (lf 105016045559963) (lf 105016045559963)) (node (lf 135804653084887) (lf 9372026958916594040896) (lf 135804653084887) (lf 135804653084887)) (lf 16846348531)) (node (node (lf 10625756967207516225564) (lf 3285391) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1564735) (lf 9371846796239801221150) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 9298167932724164952142) (lf 15101321431) (lf 15101321431)) (lf 70926621122649))))) (node (node (node (node (node (lf 286725) (lf 136905775554777) (lf 286725) (lf 286725)) (node (lf 88521357631633) (lf 3178869) (lf 88521357631633) (lf 88521357631633)) (node (lf 35738356211759) (lf 9298077834343338311710) (lf 35738356211759) (lf 35738356211759)) (node (lf 17114587351) (lf 9298276019115222040654) (lf 17114587351) (lf 17114587351))) (node (node (lf 42333143965709) (lf 115457138711701987074490430) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879686285) (lf 1080973874818842696) (lf 11879686285) (lf 11879686285)) (node (lf 9445602264933595545776) (lf 9298059828740921819182) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16577798375)) (node (node (lf 79724190736521) (lf 141303956119745) (lf 79724190736521) (lf 79724190736521)) (node (lf 1089973376620331187) (lf 9298023783451228373008) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1695823) (lf 963870381587464246) (lf 1695823) (lf 1695823)) (lf 69826438324303)) (node (node (lf 10671579283) (lf 3326259) (lf 10671579283) (lf 10671579283)) (node (lf 12685107355) (lf 900805693018800156) (lf 12685107355) (lf 12685107355)) (node (lf 999917878962176198) (lf 918844280784126024) (lf 999917878962176198) (lf 999917878962176198)) (lf 9224480056519836713138))) (node (node (node (lf 1597587) (lf 9445854497302812229816) (lf 1597587) (lf 1597587)) (node (lf 15101075617) (lf 3391869) (lf 15101075617) (lf 15101075617)) (node (lf 96114251527134608856891438) (lf 9371954882630858309662) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 141302345490649) (lf 9372026971011221946454) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 112711552835717) (lf 9445881521099734106334) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819243183) (lf 1080987063388209187) (lf 12819243183) (lf 12819243183)) (node (lf 12027736550504854519879) (lf 9298276001523035996206) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 16175145161)) (node (node (lf 10403094675) (lf 3293443) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573477) (lf 9371864802941729341456) (lf 134702322573477) (lf 134702322573477)) (node (lf 1071978770998018190) (lf 9298239977124063477814) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 140203907735759)) (node (node (lf 88521223348365) (lf 3227973) (lf 88521223348365) (lf 88521223348365)) (node (lf 33539064504349) (lf 7600842271570151194654) (lf 33539064504349) (lf 33539064504349)) (node (lf 12691792317210438565960) (lf 1117002666804412488) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 1135043461982863588))) (node (node (node (lf 4764852231) (lf 70926889558077) (lf 4764852231) (lf 4764852231)) (node (lf 1035927981531652230) (lf 1116999919636250640) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 140200551833775) (lf 7379562415175108132908) (lf 140200551833775) (lf 140200551833775)) (node (lf 942183) (lf 1540156) (lf 942183) (lf 942183))) (node (node (lf 81605370723245044590043146) (lf 70927023611969) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 3288702993) (lf 8264852992934283558928) (lf 3288702993) (lf 3288702993)) (node (lf 1646665) (lf 1008905279020630068) (lf 1646665) (lf 1646665)) (lf 68727060930661)) (node (node (lf 99516339626131) (lf 3326223) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091763) (lf 9372026932528314974224) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510190609) (lf 7527172407557188288576) (lf 6510190609) (lf 6510190609)) (lf 70926084202605)) (node (node (lf 2214846479) (lf 3375445) (lf 2214846479) (lf 2214846479)) (node (lf 95509714830349899919687708) (lf 819741999237611550) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1827037) (lf 8265069198701746569292) (lf 1827037) (lf 1827037)) (lf 113038991888536552793096246))) (node (node (node (lf 1006739467) (lf 139104664527037) (lf 1006739467) (lf 1006739467)) (node (lf 1908921) (lf 918841539252813888) (lf 1908921) (lf 1908921)) (node (lf 106115691421873) (lf 9150548925446248644652) (lf 106115691421873) (lf 106115691421873)) (lf 1089999768121016514)) (node (node (lf 113810124955783) (lf 116061638501487749844697152) (lf 113810124955783) (lf 113810124955783)) (node (lf 63225610018867) (lf 6863008529720864587792) (lf 63225610018867) (lf 63225610018867)) (node (lf 13758980235) (lf 7896107283534492270646) (lf 13758980235) (lf 13758980235)) (lf 139104396091597)) (node (node (lf 10805747849) (lf 3522847) (lf 10805747849) (lf 10805747849)) (node (lf 16711622839) (lf 8855256896282189807644) (lf 16711622839) (lf 16711622839)) (node (lf 64327403610133) (lf 9298086860234290741312) (lf 64327403610133) (lf 64327403610133)) (lf 1153054011597586608)) (node (node (lf 999903581552459918) (lf 3342691) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 139101174472885) (lf 9150449838557864919070) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510321749) (lf 9372026965513663807564) (lf 6510321749) (lf 6510321749)) (lf 135805189939383)))) (node (node (node (node (lf 155659) (lf 141303956299961) (lf 155659) (lf 155659)) (node (lf 15100813471) (lf 3309941) (lf 15100813471) (lf 15100813471)) (node (lf 69823350956079) (lf 8265069173412979130398) (lf 69823350956079) (lf 69823350956079)) (node (lf 17114587295) (lf 1080987063388209236) (lf 17114587295) (lf 17114587295))) (node (node (lf 81000834017446539126980612) (lf 141304358953199) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12684992653) (lf 927853678659469347) (lf 12684992653) (lf 12684992653)) (node (lf 9445602263833815416992) (lf 9150503890549486485550) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16040911015)) (node (node (lf 97317584773263) (lf 9482770506747171569856) (lf 97317584773263) (lf 97317584773263)) (node (lf 1482805) (lf 900799095949033488) (lf 1482805) (lf 1482805)) (node (lf 61028197523471) (lf 1135007169977679926) (lf 61028197523471) (lf 61028197523471)) (lf 110621361578709332567834702)) (node (node (lf 6862900449933387776138) (lf 3277117) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 138001528610995) (lf 8855364982673246896156) (lf 138001528610995) (lf 138001528610995)) (node (lf 1108007568553951430) (lf 9150503904843137646664) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 66528305913909))) (node (node (node (lf 1409392645) (lf 8523849851) (lf 1409392645) (lf 1409392645)) (node (lf 12148121765) (lf 3408255) (lf 12148121765) (lf 12148121765)) (node (lf 96114251522628260181950494) (lf 9372062969021915398174) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 141302345474209) (lf 9298240000213807661152) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 7527046286980976582794) (lf 9445881518900173848766) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 131403519221903) (lf 7526974222785304559632) (lf 131403519221903) (lf 131403519221903)) (node (lf 12027736550504854511622) (lf 819754093865517108) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 7449976939)) (node (node (lf 14161436819) (lf 3514795) (lf 14161436819) (lf 14161436819)) (node (lf 103915996881045) (lf 9150512881256066826256) (lf 103915996881045) (lf 103915996881045)) (node (lf 7583948877) (lf 9372080996614564446262) (lf 7583948877) (lf 7583948877)) (lf 140203773485231)) (node (node (lf 121506840682637) (lf 3162439) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570860061) (lf 9150368773764572102686) (lf 68723570860061) (lf 68723570860061)) (node (lf 12691900407449987481672) (lf 8855401035659521736776) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 1135041812513980596))) (node (node (node (lf 11208351879) (lf 114852675792886373586534460) (lf 11208351879) (lf 11208351879)) (node (lf 1368229) (lf 900827138461597726) (lf 1368229) (lf 1368229)) (node (lf 9371810785588751548574) (lf 7896071249239915102252) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 942115) (lf 1933420) (lf 942115) (lf 942115))) (node (node (lf 96216999387275) (lf 70926889525345) (lf 96216999387275) (lf 96216999387275)) (node (lf 11879702673) (lf 9371657637358869921808) (lf 11879702673) (lf 11879702673)) (node (lf 729161) (lf 9371954894725486215220) (lf 729161) (lf 729161)) (lf 110016824881924623630630956)) (node (node (lf 99516339626117) (lf 3227925) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802505322675) (lf 7084261378811794538524) (lf 135802505322675) (lf 135802505322675)) (node (lf 7583899665) (lf 8265042170506912530496) (lf 7583899665) (lf 7583899665)) (lf 111225898279995991999184944)) (node (node (lf 86441664369572614550798350) (lf 3277145) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 106115557187765) (lf 9150404802561591132190) (lf 106115557187765) (lf 106115557187765)) (node (lf 1810587) (lf 1080976068271833164) (lf 1810587) (lf 1810587)) (lf 136905775538359))) (node (node (node (lf 1155211) (lf 9445872513900345131196) (lf 1155211) (lf 1155211)) (node (lf 15772115117) (lf 1008913531800387648) (lf 15772115117) (lf 15772115117)) (node (lf 141300197744825) (lf 9371765740242601426990) (lf 141300197744825) (lf 141300197744825)) (lf 958565)) (node (node (lf 7600770206283894702214) (lf 141304359002305) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 92487031319406406334308386) (lf 7896026197850478526480) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1679437) (lf 918834385179476022) (lf 1679437) (lf 1679437)) (lf 130307497500845)) (node (node (lf 14564139157) (lf 3277089) (lf 14564139157) (lf 14564139157)) (node (lf 1581241) (lf 7527109337371195686940) (lf 1581241) (lf 1581241)) (node (lf 65426915254343) (lf 1144019866924777536) (lf 65426915254343) (lf 65426915254343)) (lf 7986896947)) (node (node (lf 53328528793617) (lf 3260781) (lf 53328528793617) (lf 53328528793617)) (node (lf 139100905906333) (lf 7600959365160463040542) (lf 139100905906333) (lf 139100905906333)) (node (lf 16980386013) (lf 1008919572671791182) (lf 16980386013) (lf 16980386013)) (lf 9150697582724241866934)))) (node (node (node (node (lf 1138821) (lf 141303956283609) (lf 1138821) (lf 1138821)) (node (lf 10805813393) (lf 3228023) (lf 10805813393) (lf 10805813393)) (node (lf 34638576082975) (lf 1080950779504394270) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510338081) (lf 1135039055815114836) (lf 6510338081) (lf 6510338081))) (node (node (lf 112709673787531) (lf 141304358887615) (lf 112709673787531) (lf 112709673787531)) (node (lf 130304812916909) (lf 1080976073842098252) (lf 130304812916909) (lf 130304812916909)) (node (lf 5704884297) (lf 9298086850338686091310) (lf 5704884297) (lf 5704884297)) (lf 9076870068535266164902)) (node (node (lf 792713258540826760) (lf 3162371) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64324987412501) (lf 9150485859658302554128) (lf 64324987412501) (lf 64324987412501)) (node (lf 131406606491847) (lf 9150548930943806783542) (lf 131406606491847) (lf 131406606491847)) (lf 110621361578709332299202606)) (node (node (lf 33537319477269) (lf 3244351) (lf 33537319477269) (lf 33537319477269)) (node (lf 16845856947) (lf 9150666010240467468316) (lf 16845856947) (lf 16845856947)) (node (lf 66526426882133) (lf 7896134315027861192776) (lf 66526426882133) (lf 66526426882133)) (lf 112434528969722038816768052))) (node (node (node (lf 9463472261) (lf 16980598971) (lf 9463472261) (lf 9463472261)) (node (lf 15369412773) (lf 3277185) (lf 15369412773) (lf 15369412773)) (node (lf 106115691372719) (lf 7527055302971760164908) (lf 106115691372719) (lf 106115691372719)) (node (lf 1153045214564941984) (lf 9372081019704308629600) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 17043571204107) (lf 70927023841393) (lf 17043571204107) (lf 17043571204107)) (node (lf 12819226767) (lf 6641539514444890226704) (lf 12819226767) (lf 12819226767)) (node (lf 118210990497927) (lf 9371765743541136310324) (lf 118210990497927) (lf 118210990497927)) (lf 16846282987)) (node (node (lf 10182836931262867980292) (lf 3260685) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9002857885867424759956) (lf 9150548910053085855760) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5302198289) (lf 8265042167208377647162) (lf 5302198289) (lf 5302198289)) (lf 140203773255855)) (node (node (lf 121508719730829) (lf 3293511) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311917) (lf 6862999530218191224862) (lf 68723839311917) (lf 68723839311917)) (node (lf 136903762043081) (lf 8855446071655795523656) (lf 136903762043081) (lf 136903762043081)) (lf 69827109511255))) (node (node (node (lf 9731907719) (lf 139105067245805) (lf 9731907719) (lf 9731907719)) (node (lf 1908903) (lf 864785690750451747) (lf 1908903) (lf 1908903)) (node (lf 1581121) (lf 9298023798844391161900) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 2097280) (lf 1990885) (lf 1990885))) (node (node (lf 113809185431687) (lf 70926621089857) (lf 113809185431687) (lf 113809185431687)) (node (lf 16174686381) (lf 8855211853688846254096) (lf 16174686381) (lf 16174686381)) (node (lf 127557845983430) (lf 9371783759039157452854) (lf 127557845983430) (lf 127557845983430)) (lf 110016824881924623227781164)) (node (node (lf 5838725127) (lf 3162391) (lf 5838725127) (lf 5838725127)) (node (lf 9076653869361651925158) (lf 9371657643955939688476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12396716463577138528272) (lf 8265060184905422045248) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 141303419363561)) (node (node (lf 122606352326799) (lf 3375457) (lf 122606352326799) (lf 122606352326799)) (node (lf 103916399665325) (lf 7527109338470707314718) (lf 103916399665325) (lf 103916399665325)) (node (lf 1826971) (lf 8855401037858544992332) (lf 1826971) (lf 1826971)) (lf 136905775440055))) (node (node (node (lf 13624270987) (lf 9445872510601273245884) (lf 13624270987) (lf 13624270987)) (node (lf 128654538801290) (lf 1144021520621748288) (lf 128654538801290) (lf 128654538801290)) (node (lf 106115557171361) (lf 8265006131814288850990) (lf 106115557171361) (lf 106115557171361)) (lf 15906676901)) (node (node (lf 7600842271574514024582) (lf 141304358904033) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 102816619602099) (lf 9297978747454954586128) (lf 102816619602099) (lf 102816619602099)) (node (lf 7315496973) (lf 9150503894947532996662) (lf 7315496973) (lf 7315496973)) (lf 8855504637150434525356)) (node (node (lf 118757994430600) (lf 3424553) (lf 118757994430600) (lf 118757994430600)) (node (lf 34638710399027) (lf 7600923335263932383260) (lf 34638710399027) (lf 34638710399027)) (node (lf 119311441748167) (lf 9298167925027583557696) (lf 119311441748167) (lf 119311441748167)) (lf 16846332147)) (node (node (lf 53330676293649) (lf 3211631) (lf 53330676293649) (lf 53330676293649)) (node (lf 9298023808194401632412) (lf 8855337962174994251806) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16980353181) (lf 9371909873022863589454) (lf 16980353181) (lf 16980353181)) (lf 70926621139061)))) (node (node (node (node (lf 1204359) (lf 141303956185305) (lf 1204359) (lf 1204359)) (node (lf 123705863938193) (lf 3342711) (lf 123705863938193) (lf 123705863938193)) (node (lf 69823216672815) (lf 9371909846634584522782) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510288929) (lf 9150593984532266614870) (lf 6510288929) (lf 6510288929))) (node (node (lf 112709673787525) (lf 140204310388959) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304812884109) (lf 1144027568137027662) (lf 130304812884109) (lf 130304812884109)) (node (lf 1459221260487163908) (lf 9371954891426951331886) (lf 1459221260487163908) (lf 1459221260487163908)) (lf 16175145189)) (node (node (lf 1204243) (lf 3227907) (lf 1204243) (lf 1204243)) (node (lf 103915996995749) (lf 8265060158517142978576) (lf 103915996995749) (lf 103915996995749)) (node (lf 1071978770998051014) (lf 9150593966940080570422) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 132507192090799)) (node (node (lf 88521223397525) (lf 3375425) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738222026797) (lf 8264916051025648255006) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332287332425) (lf 9298086864632337252424) (lf 53332287332425) (lf 53332287332425)) (lf 139104664576181))) (node (node (node (lf 11074183301) (lf 16846315707) (lf 11074183301) (lf 11074183301)) (node (lf 11745419399) (lf 918841536031588368) (lf 11745419399) (lf 11745419399)) (node (lf 105015911243935) (lf 8264952087519248678956) (lf 105015911243935) (lf 105015911243935)) (node (lf 876645) (lf 1163278) (lf 876645) (lf 876645))) (node (node (lf 43433863667727) (lf 70927023808609) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403384938639) (lf 7379409277394614468624) (lf 131403384938639) (lf 131403384938639)) (node (lf 7896134315035445444742) (lf 7527172400960118521908) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1925323)) (node (node (lf 83418980840616371454885892) (lf 3211535) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228309043) (lf 9298167898639304491024) (lf 4228309043) (lf 4228309043)) (node (lf 6510190665) (lf 8855364999165921312826) (lf 6510190665) (lf 6510190665)) (lf 9372026984762365821102)) (node (node (lf 8117414157133615939724) (lf 3244369) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570810909) (lf 8855247890182446678046) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101272265) (lf 9150666034429723279432) (lf 15101272265) (lf 15101272265)) (lf 69826975031351))) (node (node (node (lf 1187977) (lf 141304224719037) (lf 1187977) (lf 1187977)) (node (lf 1515697) (lf 963870381587218467) (lf 1515697) (lf 1515697)) (node (lf 70922862567457) (lf 9298059827641410191404) (lf 70922862567457) (lf 70922862567457)) (lf 1892547)) (node (node (lf 96217938911371) (lf 116061638510497148659695680) (lf 96217938911371) (lf 96217938911371)) (node (lf 8855301943827497320592) (lf 8264925050528321617936) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1044953874296258696) (lf 9150449851752004452406) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 130307900154029)) (node (node (lf 1252047979033116690) (lf 3293463) (lf 1252047979033116690) (lf 1252047979033116690)) (node (lf 1107989974220161190) (lf 810733700471226396) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16309215443) (lf 9371864829330008408128) (lf 16309215443) (lf 16309215443)) (lf 1153054011731837160)) (node (node (lf 999887088878043278) (lf 3195235) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 139100906021037) (lf 7600923336363444011038) (lf 139100906021037) (lf 139100906021037)) (node (lf 2056395) (lf 9150593979034708475980) (lf 2056395) (lf 2056395)) (lf 135805995245751))) (node (node (node (lf 15944059559947) (lf 70927023726655) (lf 15944059559947) (lf 15944059559947)) (node (lf 59927477723149) (lf 927851487487967304) (lf 59927477723149) (lf 59927477723149)) (node (lf 141300197728417) (lf 7600959373956556062766) (lf 141300197728417) (lf 141300197728417)) (lf 7986864231)) (node (node (lf 2214731791) (lf 141304224751841) (lf 2214731791) (lf 2214731791)) (node (lf 102816619585683) (lf 7527136352371890192400) (lf 102816619585683) (lf 102816619585683)) (node (lf 120960038027404) (lf 8265069186607118663734) (lf 120960038027404) (lf 120960038027404)) (lf 1957999)) (node (node (lf 10671595675) (lf 3195187) (lf 10671595675) (lf 10671595675)) (node (lf 138001528627387) (lf 9298023790048298139676) (lf 138001528627387) (lf 138001528627387)) (node (lf 135804250415303) (lf 9298276011418640646208) (lf 135804250415303) (lf 135804250415303)) (lf 16577880275)) (node (node (lf 87046201075363972919820304) (lf 3309935) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356244535) (lf 7600977379558972555294) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321423) (lf 9371954909019137376334) (lf 15101321423) (lf 15101321423)) (lf 66528306077785))))))
set_option maxRecDepth 524288 in
private def p529932 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fe43e04ff98cd6281c182c795061e0e2c1824ff78cd6001c32886af057639427fac66b0ed6001c00280011df6285450e891d1252277c4af865102ca1abc0e68ff39ca23fc615c8e489fdf1ab475b4ee99dd2255a7f6c7a70f5e1fd419487c70ede391277dc76b1df53fae0028fe9800205827f3c6810a121d2c7734fe5832206a4048827f1c8d3f2e13e80751f953f8e3a486af0e1d397e07c802b04fa020c71e806b1cbd3f8635a886305221bd2762c007000a3b127efc6eb0db209da7eec70f0e2600140008423083e059207ac68b0e8103ce079801d01e93f6e0488fd993e23f5e4ea89389fab00140008fd3839205727e8c4e509c61d0a7e7c005000205727e6c2bb04fa09fc71e806b1f971aec13b4fc9800a000430f815d12ae24644dd85550aba141c3a287409f8f133430e85549f8b0a8c35d873c9f870d3c1c584549f830014001800102ba3efe7af80ca9f7b3d7c0614fbb8d761ce27dcc61d1f6f1d342a94fb58d021abc3a487129f670a3c7234fb18e922f327d7cfaf1c9d274649489d09f5f1acc3334f299e5205827d6c1610f963eae4af89d514393ea64888e569f4f244c72b4f4f9e9e26ca787cf0f1c913e960358109034e02aa7d1ca23135d3e861008957144625a27cfc9fd13813e7615d8e3e9f373b842aa4f998256049c2f24f97857603c27cac56d067a3e4e2548f9182c23e3e76a895c900f201c7264f8d86ea0aec79b4f8b944624f27c4c06f00513e1e15180c09f0b16ac4d78f83944627227c0c8971c913dfe4db8651125227927bece471ef70c847224f7980da068c0c744df8d4e137a7bbc9411eeb28644d94945928a27544ff4f73889e3dc60e2815c9edf09e41ba837b08da391a7b6c7811c893dae3358f698da21b3413e884307f53c6e0948f1a9ecf0dd42368eb51c8d3d9679a8e3c9ec70d3c3f94f6182b63d7e4a08f5d9432256a7adca1f02c23d6649689609dff1fcc72a446d800e001477f4453869611b42294f5782260b5c05445118a22392a7aacf371c793d4e50d87ca9ea3288c5034f4f943227e275ac06f051e3ad27a6c9851e3e058277fc76d1dfd3d2e4258e469e930c3c1784f47908621141fa846b1cad3d163358e649e8739147a0c12906420de41854f3f82520ca40a84f158d163c5279ec76b0e861cf443c88970e8a395c3fb88470f82237c31e83b30f293cee1c58f369d2704a43c08e929e7316042c185e49e6f01bc35d827a9e6b01bc13d4f338ed619ac798c91d13be1942797c67d0d2212ac7254f2d88d20c841bc83f09e57001c002876f05e93ca617a8f2792b23c96512897e9e473c7c0ad4f2182520c841bc83049e3f24a44af4f1d8d6a3ada78dc78106193c6600e86b5071609e278bc92912893c5645087429e27019c788c2931c793c3e31f863d10f2224c387874b1cad3c36092831302793c2e1518ebe9ce704847394f0986ee0bba783c1210ae2058277cc6430c820ddc77c4f05803e0cf41a28f0386121e0472a4f01868a059277fc31505e53bf6512893e9df71fe43e34ef9824a3b1277bc4cd0a1612aa766c01d1d993bd619f81609de719843d34ef186fe21641fb41418d6a0a4c13b413b8282001409d4eef86ea09ea406c4751c85149e4068e548a47148c2e985269ddb1ac43a986f49dd71ac475e492b925a24aa774ca23126105ae0cd81991c8205ac7214ee78956154c770cee1135d3b9616e81169dc7245c770ca23137535967708d651bf6235c6b04d6591aa236c6b24ee19c0237e446c8d629dbf0c147224edd85ba0b6464a88db18e93b467688e509db7048409f4ed98f963b5e50d8ed593fa26d2769c4531c913b4635887530e7d3b3e3d38e529d9b1ad413b46318c62390a06ac2cf01a93b2e765854f0aa2366206ac05701aa045a765cb2b0a962c32240c8210c6212044894ec9922216f44864ec782d63902762c33f05e93b0e51289b09d8339141c08e469d7f03f40624ebd80421a2c7564c3b863a0c9c1354c33986630ec5cd840d079e3102040c45b108e0f1203fc07f0102004a75dc4c70a0e15b42528e4b0922014425f4eb9935a024c49dc92d12753ade03a82b7071609ea75ac37b04e53ace0948029061200fc18d826a9d6304a40144eaf84fe024a756c7810ccd3aae3ba86750ccd3aa62b281389d4f00ac01d849f0aca3902751c28b051a3a8a752c28f05223a8e71e8e851c9d3a86334866d1d3f199c74ec6b51c9d3a6e2b2849e9d33002400781649d2f0664092802f1d2b0c4c09b4e9387160c32748c36506b9058e21789971242256c0afc15f0016058a3e2c7c50c8e1f22747ce4f10c6391a746c6830a163a2e02384aa9d130144248851b0d1a1302743c67d0cfe1a0c7288e4b0a36124402884c09d0b00c427b8e838cda1272740c63d0c8a1b5273fc6410c961b5273ec33d068639143bd8e7b865204a41844e7982721e3c09b4e778ed61fe42b987c49ceb19bc2b184f3093139c63c0830d06a239c2739c57102b939c63c0830d06160d2418f826a9cdf1abc3a48e589cdb0a8c1528e6b84ee39a603a8e3e9ccf0c5418c8e451c8204a401d80288fc70c3c18a83191c8a39043c081290cce1f8c1844e65845a1db43284e63870e01e413c4e61893212742b2802b1c82397e0d380a89cbb09fc0cd80918122000c04a4e5b8396031e06380090191396633684f10d99) (q (ReplayFast.packedGroup 6 0x6240ef4ff990963fe27face4f09de3fd482a506f8dae41b649289ee9feb15cc01590231c7e41a47298efb0cd6212c7fa8a131ca224643a486af20d727a4366506982520ca43bd906787160c2a7fac5731fea3cea832ce4f20aa13bc82b8e47068615cc002800120c239443a486af20360d0c2b98005000227a47a690638ede001c00282f11e560ea41d286d2a0c30d0c2b982b91e6e0dd4795897f123a25647f5505f9df640fc82ecf251429415e82a8573000a000482b8e451e423d0419e877b1ca6416e0b08fab1df5415e0d9846b0ae60d0c82b8e530662217c82cc37b07e9415e77d900f144a2852016c02d20ab00c471e50478006000407e850d208e030c23a81c71c8541463a986b120a13cfe79f8e44a0a71b5436b86ad0d5e1d14728905185721cea827c77d0d662102826d0451c7d412e15c844ca0931ad403a866700521df47cc50478006000428680c501860a8c0e28450a08b014434884910b06146426250419242256c0ad503d800e001417a82f106ea0c3c12683f5020640760d48e429ccb1abc3a48491005619ac7328e4704fe1b444f48919127a25f481f8e451e7e39247eed0411e73000c0008f389ccb19ac0038e65123227747a286511c8a1da47ee4e658cd625a44f486d10d9a09f40418843203a39247b7903d000e00143b68e6513c624944c182f105ea0c3c1ba83f29edf11fc7b781c91c8540763358007000a11ac79f837b07e63914187876d1cca4074178504393fa260a820ce3f00a201d4758503f800e00143b6831505e140f68108e44a0773914816c34f1e4140863c08fdd82520c847e4c38106153e5e13e86d6849b09341fa4f6f88ae11fc721861f04013d9e4af82f1125226127a5c76d000e001400082f10f2e25fc2ce8bd49e7f0d3c7494bd5923a28164ac8160849b0fcc0c8827d012100b6348802b0006000472684ef099e00b419e90331ca6158c3378ffd134626944d48919123a249449e897d13ba26f44e58a0d049a393c27c84fb140a39445ea8e49067e39148118e3f1e7314348104bd592ee391473286ad00de0a4c7b74a05800600043a986b10e761ce415185070a3638fc81680cb1c8605640e685ab0b4e39243fa861308ea244a126c33d049a39147b38f450d5e3942126c1290f020c243f5830f06421fd47a5402d9c9a13bc0168e51049a393c27c84fb140a394c510c775100619d442d87a690030dd403786b510012816267802b000600043378ffd1346246449e897d13ba25d472290231c7e14344bb90211c9125de3c08691069e3c6c3f9838d071e3ce24bac007000a1db473282f50d5a0dd40378801852609e2126c691000a000427787490d5e03d47298775100640cc3f4856d049a39243ff891912ae27d40b28fd51fba07140e68e430a0e38fc035810900a203ba3ffc6af0e9219b44f48e6f0da2210c13e87a70f561954196832906aa08f41c2c06f04ed0936002800109de406c35787490cda27a473786d1108609f43d3865500de09e421c827681eb19b426785631ffa268c4d48919124a28341c2402d8d22124472684ef005a394c3ba80351c9e19d43588666806b1a443ba88030fd215b4002800120361a443ba88030fd2160c2b68e4d099e00ac27789691376040472380351c9203d472181a7049a3cfc722424d834e1ffc71f806b021209323ffc1011c8e39241bb82e11c9a133c0158007000a000405a81cd02ca256448e897f05da0c3c3d681510f5619cc0b3812710a213840f3839917a903d630f8459039203d41008e3f01f201ac126c0510a363e5a01ac6c1099e1a4427780351c8611d411d84fd0bda17cc487423b85723f42080c33110be1eaa01ac6910c3e03d471f806b00a2146c16080f101ee03e40e28fc8805b1bfc26780350d2222cc0168007000600042b1866f1ffa268c4d289a912322474492893d12ae25d44de89cb141a0e1472787530d621cec39c82a30a0e146c11d8e3f204e03140658e4301f204040e281cd034e392423a822b0c2616bc2a988010ffe1d3c1268a05144225da1c2c9570d2200ac8068e4502521e048118e3f20760734724834f1e420c243f58e47061e1fd41c2503b800a00040ad4f67867e3d9c72450399c8a40de094878106420c2281ac30f06ea0bca819c77510061faa818c1d306fa3de27b3c2b91ece3cda817c491003e3e6428b84c4a05b187c07f855d0aaa1d142838738a05712440028001204e058471f856d00a2130a814c1cd1c91409e0028001204b071c0ad438590961e6a1c1c12906420c2c1c183850bc9408e248806b00a23ac2810c1cd054a032a80fc66b000e001436686d11086212c13e8e4708fe0fec1fb830f06420dd472282ed1e8a40764c189fd13c5406e48c901992ae058280bc06b0212014428d80eea02b1aec7c484bb0e71404e0e6815aa01b27744be900c9e973d2c3cd50118cd6001400086130b36164c3c9815b0f2e210c42581c5061e391c23f822b01460fea807c9df12fe403600380051e8a1db435682f105ea0c541ba806f1f6609e2803c0050002071c07f815b200e1572805c691000a00047c38e3f038e03d4804c15b200f26ec802ca2312ad3e1e24880510a36131207ac005000600040e380ff02b615542ae895b0a0e1d1449080f512823e1a801c1091c7d40062f686329fff18842d64ffd8ac619bc24c4ffb8ed6) (ReplayFast.packedGroup 6 0x42821d8ce571c9e394c4228e4d0ffa1d3430e8417076238cc14a8e2ea143133c2b18ffd0f2642664d489fd14190a56352876704be20b207ac02d1cae393414a8e4901ea39542b987fb10fa42243e450978252391207ac295005a00ac07a87a18f424152848d07d13d11e863488e4f1c9a395c30e84910f42391c42490990b06400484885f3210219cc84b509189fa177c4399090a1331dd434884910fe61fa4404880521020ab427e835500e2138c75884bd009a13823d0c7750d22124419881b32132160c80090950be613f427284e30f421fac84f825704ce19cc7568354a13f12440a8801f08f213023d0c7750f42199a84ace4d099e1dd472b8e4f0e9a187484a87af0f5619cc3ec876719d2098427050919cae393c3a690950ec613947e8909105a219cc3b350998eea1a443f987e91012201415683551feb04a40a842ad8922095412184e1098503d60168e4f1c9a13bc72980f51cae393c72988450e9a393430e8417055a0ec62f686330ba6140a156ce4d1cae394c3fe8e331c5e34841b382ac852b00b472b8e4d052a39547fa83b11c8d3fd63fd85731c9e1d3430e8007000a21247fa8e450ede1f1c5098a1512322474518897f11ce0bc41ce8f2a876313bc7268e570c3a393c3a68e550ae60ec472984cf1e82391484c85f309fa174c2ec90010b1242767268e571caa1fec6d68d131c3a387c353836710553d063bd8f40a1331fec2b9876f0f8e284c82b891908d227247ff8e429f073e0c4ab43b18ff61dac77d866b108a284c48c89e9140e28c436b86cd0f2a239c13e86ad0d5e0ec47288e4706f60ae413a4295852a415220bc5f30a06177c43642ad8d4a20b214ace4f1c9a105c7298775052a0d3c73d4295805a0ab47238691052a160c80090990be621cc84dc5df09f942667278e4d099e395c424874d0c3a42546dd87630d4e08ec84084fca12f1dd469087d90f4d105e27780f4855b1a440168e571c9e1d34726861d092213bc0d9902d1c8a0a5420b85831ca6400419884cf055a39443b18d1d1b6e38c43ec84b11c5a37e4460870d1ae610dc64d47638ec6098c3af50959a3a38bc71887d9116a38b2848c7750ccd0ab63ba90910be613f427284e31fa21ce4156876721271a7c33350919c9a133c3ba8e570c3a1ebc3d586730fb211e4674508f8eea13942718fd10e720ab43b3869f100a1ea283ec91912f93d8e3c08f62852b1a440168e571c9e1d34726861d1c8a0a54723884920fa394c3ba87e9100a420427e85d30bbe08ec80088730ebe38ba840ce4d099e395c727874d0c3a17b42f98dbb1c5e13841308766a0fb2124335903f062a1ff43b69051930e1e544968a10852b1a440168e571c9e1d34726861d09de06cc20b8e530eea1fa43f98809100a0d4c40c8e4308d20dec14a48199c9a133c3488e570c3a124427790071c7e0144261847980c6138214ac33103660fc414a829b02ce09aa20bc66b06f640343fe88450eda24644f48a0714621b5c3ca88e704fa0c3c22b83f0805b3934016841720a2415472a8e49068a39342b9802b000a000427784cf2102394c33a885b08f2408c194877b1c7e39ec3d481cd103205941ae895b047a248484189411e72394223cce551c920d147268573000a0004722876f08f2391c1bb8f2b12fe24744ac8a151faa05943e58e43038a07344408e3f202e394223cce4509de393472a85731c920d1426790811ca6216c33a829f20fa3bb423f84791ca20d644408ceb00c605ea828ce4d005a105c72a857320a239f4729908d8ff242320e9c1d31c85423627784cf0ac63ff4845c9a5210f24744e585aaa0a315cc82890871c89422600280011eb5421e27784cf2102394c33a885b210b0ca43bd87aea1071a343a986b10e75420677d8ffd20ff284c82fca23134541462b9907f1c8e0014000905f1ca619d442d90831c7a414472886b5210a0dd484050858ede001c00290870f8e1fd43d8830f05e225fc48e893f2109421e50b8921128242168238e3f056e01d413d498194322602828c68d20a1420e2b9800500022004840cf4d1e5541fe277846b10c641f4722832106f23d041fa877b035206cc7298e431c7a3bec0818a1f1276093283ec86309de1dbc82b8efb0f8e394c3fa867506621ec282dc1b31c79415e3b78007000a284c50a8919123a24c44bf903d05e23cac71e830f06ea06cc1fa44179caa15cc72790571c920d1420b8e4720ea391482d8e911ca541ee1528f3920f30734217894320ef27f44cc4e91a0aa04a43bd8e7b092200ac7c480531d21416e2b980050002416a83ac345000a00043b783771e5625fc48e8959142a05943e581c5039a220471f8e5120e7014428d8075057603da20bce551c920d142b984171c8a04a41908feb12be24a450e8efb1ca61dec7e45071a04638fa20bce551c920d1401582e1082e394c198885f006238f40d9828f1e8a0fec728847f08f21d244408e4306b234a430f89091a45419623f8e429e8b1aec0d9828f00de0fec13b80a908fe11f415d805f0235105e1a28573000a000477d8a15143a2474494897f13be257c7958f451faa05943578e43039a105c20d84031ca211fc71f82bb18f5415e727800720ae391c8328e4502523fd419e8e7d1ca61dac3fc866b1ff224644ee86510d5a1abc1c58e510d1a0ae47f78743089a115413d851708ea))) (q (q (ReplayFast.packedGroup 6 0xcfc73d8e448fff393c016888f1ca21abc3a488931c92222435a87750d2221e4248802b1c9a13bc67287ff0fca39ec7228e231c8e0eac1bb8e4320f638fc02886670ce600c471e81a7021201ac0548029024e0e646698e2585ae1d823ffc02d112639244478e510d6a200c3ba86911c9e21e424884ef0fde00c471e87ff123224f44fa8f391fc638fc28380510989388e40187750201339640187750caa139427e8c678be61e9a1d5c0050002187c22c81c902b6255c4ad8919124225a44f4899703fa10a41d783ab0da5258e40187750662217c3d446b59c9a394c35a892f9caa15cc84647a3925e258a35ac4ef1c9a00b4729802b111e224c7288e490d6a1e7619f8e450062133c71e8ffd2046268c71f8919127a3ce235ac02d112639244478e51111222442778e4d1ca61e8c7278ce518ce23dc47686b50f3a1bd4149905492eb0144824479d805619a401884cf1c7a3ff44d18919127a25f44ee8f3912ea1e726a0d0231c8933967298491005639343f28031099e158c71e84f909f63e647c484b719c9319e01684ef1c9a1e8c7278893112222244478e5118ce3924348887909221ad47118e431c4a391c71487811c8a0ddc81f907b12fa38fc48c805113463502714c691092200ac3f786670cee19c437686e3055a24540188363090638f41aa826b09f2408c026852509893896348849110c606a423f89150e8a1bac37183f71d5a0dd4722907b0eda3b1471f897f00a239b448e84c513ee141c38b4e238922001400084ef0392056c4ab895b123224844d189411e7238fc0288d418986131c7fe4c679c921a4443c849100561f3435a86670dde00c471e84f909f601bc7cc802904f20144474c37520f638fa3d1c879000e0014000866b0f4639542b9876b0ff21f0450a8a1d123a24a44ef895f0ca21abc72888971c920d140b281c5039a38fc0288ff70a3601d407b47a38cd61244015888f1126394472487490d5e1e8c19e833f1c8a04a481b8e4710961b344f48919127a3ce471f805100ea00a23d1c6af0e9219ac01580050002399471e8c67123227a4366884b1c8e06cc80f8e430392056c4ac895b123a248480789410f4503d6727888f1ca21d244498e491ca639343e988e911e203d419f8e45206e391c4258e2f1c4a164c70b4c67805624f480687a39e721e768388e4481eb393468e8d150b26342a016ce4d005a395c07a904f1c66391c8548e550ae61fec73e87a30f3a17fc2fe8e23214a345c715887b10fa3944724868d0e721d0c37586e70872319c71483ad1a81429624890a5097a1aa485650a59caa395c344868d105639441b3887b1a353fb624886669c471ac436c8e510e9621ec713479d9c9a395c72a87fb0cea18742778e230c0a3fb4857865d21661b9c3ce8e2d0e724292857ce4d1cae39543fd8491216238d443d90aea16312448588666a167001c00287690ef61f1c7228a13142a246448e8931146225fc79582f110020e741d483a5074e38f44738dfd0a7a0242858ce551cae1a24346882b1ca20d9c43d8d229fdb1ac436c8e510e9621ec71847a39c9a395c72a87fb0cea1874248802b2002388c2c485c90bb204ac3bc8fed0dba1b9c3d18e2d0e9642be33390ab8d1a39423d1c7a302a20dcc415826902f6069c27f4fed8ef2001c00290ab1fda0c3c1948a151c8a24743b7897f05e1388e7268e571caa1fec33a84911c3e344c71183670dba1e7441586890ccd068e0d18e3ca1531a4424890a78d6a3aaa719c6751c9a395c30e88670662429c72a85730ff639f485490af1c3e38d471987a91a3e42ac43d887d1176197433085891ca239246ba8605086e1d0a857ce4d214e39542b98e571cfa42a419888670cea187471190ab0b12171c2e984ff099e06cc14f83f907f60dc441582570d5233a4218835ca15b0dcc41550ab8ef21eba854c33110ce17b4319863b0ba606a427f829f044e0fea711ce571c46344c71088b706ce3874352882aa14f0cc443386750eea1eba790c33d068a0d0c413ce491e423912411c82304ce209a852c74b1ca1413e016908e86ff0dfc42c904ea14738f471f80fd09222cf47168ee5009a0184261508f9c9a395c72990538ffa18742778295899e158c7fe89a5123a272c2d740f5805a03d419e82951cfa395434887751e6a39ec722833f1c923fe672b8e4f1c8e212434887750fe6160c80087eb100a1d34726861d210213f42ef823b10e61d8c7174f359cfa395419e87750fd61fcc2b6905506621fd47278e571c9a13bc0d98479899e1d3430e802b000a00040a8801f004616b44e489cd123224844ab89bf02ba3ee42ae81c50a0e03e405d80ef81de38fa20bce4d099e201472b8e4f0e9a18748478763076311e46db429581ea0cf40168e571c9e1d34726861d00560ec420b8e49068a0cfc72a8e450d221e048118f1b0fe61fac71f8583052a07348008c210316079a20bc02d0762393472b8e530ffa393c33580f5067a001c20b8e5506861dac72281291e42391c7fc891913ba194435686af07163cd415c8e50882f395c7278e53108a39343fe833d0e9a18742778691082e391c8298e450f023d8c78d87eb0b060e3c14a900110de38ba829c8450cd61db418a8795140e28245058919123a24844be8a3313da11b4473839f20a5105e72b8e4f1ca6211472687fd0cd613bc8168e450eda) (ReplayFast.packedGroup 6 0x390c33e86450c7a34841b2817b00c6017c8158dbb167e255c2a7891920d50c867268e4b005a0e14727867d09de1ad42f68ec5201617b4727867d064241c63a29070a11b0e241c385e49ed70a3c1fb432188fe06a43238007000a13bc1c0830f06423914178908d12f90e06323864507f60fd47b589e913e20a3c1c08919125238f4722897d127240f2805c8431202402c838c7491ca2411627e901989ca138c39c500b9c9e401e322863d09de3dbe36689ed1242269c8074f498c8e191431e8007000a255c4ac8919123a27a44bf8f491ed13b162488e430c6a160c82285ff1c7e12f4263900720161d2472846b59c9e00b40158e4d09de1ad472490851d8a406423f83e91c8642044ab891912d23dbc07c810301fe38f471f806b015140662778e4f1c92421476288430c8e18f484790811c8641c407c90a50e8a244c3fa90189feb3fd472250a58cfa191431e8491000a000436689eb123a26f42ae8559098e141c25e909f8ada0582847c957211b24644d1900ea10b06440d481b31c8638f40e490810206256c0fd892112d93b160158ec508fe390c8408957123225a47b780f9020603fc71e8e3f00d60a3c0544ec58c8e18f40038005000224444878ec50e8a1fd418783211c8a0bc44be897f123224744dd8a0712b21e5c8408e4320e203e42ae859502c14206002800120c707240ad46b59c9e00b433e86470c8a18f400380051c9a13bc235902d1c8a1ad442185f320ae418c3fa89130e8a1b344f4891912ae25f417882f5061e0dd41f882d720ea1d8413486a72056390c83880a31dca140c03a82b709ca09ea83ace4f0c8a13bc31e86cd13d224644ab90671c8641c40518ccb0a0541c60028001045607140ad5067800e191c00286450c7a1b344f4891912fa0bd44ab9049204e040c71f8f8d1c79418e323863d2031415e2f988431c9e19f427781a90366390c71e85030206139427190490e8a1d24827c7391ca1412633e86450c7a1b344f489eb123224744ab89bd2056131c2ae501989de4282806c6470c7a001c002905105e13d467a8897c8d6b11ac727802d1222243c405880f0d6a06a42fa81b30a06332c3b0826102f5332e33e823a8d6b11ac4888745205a391432386450c7a001c00284ef20b20c3c178897d123227a4368827d06f60fda1c2ce4f0c8e191431e800500020e147248ccb1c8e212c80689e90d6a24642cd9018a01b212c30f8e430006000427786cd0daa1d242a8853904fe394471e8fcd034e38fc0e680c3127a250448c8921140e256c8088fea9997187c72186131c9e191c31e84ef035211fc6658975201a3b1632386450c7a24441fa874506ea3da41c089e91c8a24644be8ec492eb0c3c19089751c890e1630f8e431c9e191431e84ef08ea332c8248e4710961ad436686d50e9209f413f8e511c7a1aec1c2504989de393c30f8e4308ea332c323863d035240b47228975061e4164806c84321411ad6323863d000a00044f489ed123224844ab8a0b0d69332e30986450c7a001400087f50b36244c48781610e8a210c4b086cd125a27ca35ac6b50f2525d6323863d000e001400082f112fa25fc48c891d140e25643cb86b58b260582016c0050002393401688790d6a395c4ba900d12ea42a466550398cea219c19887a8999725d401686b51c9a395c43c80050002332c806ce550ae61fec73e8f5b9eb61f12665c975005a1ad47328e4d0eea0ec66658e4919ca395c727874d1cca393430e887909de0ec4723884908b6238c5188a33123224744be89eb203e403432a86690ce61b3436b90810a0a13f4357827d0bbe01c4728887304ee1ca4717501f800e001418783291c8a0ddc17643b19cae393c3a68e651c9a18740158331201a19cc01884cf1c7a0ec40d983310d221d8c393909ea01b1dd43488491201a1fd43d6500d9cae393c3a686671f921c6c3b14fc99f923472665ce571c9e1d3430e88a111361d8c80f8d1d1996391c4248e2f0be621ca665d00d1c8a0cc466582e306f6350a80fc61d1c9e1d343f287d31c3a38b42cb8e0ea01f133c7fe4ff7867a0cfc81c4fc98fa638b27d6ce4d1cae394c3fe861d10f213bc727874d0cd6211446e8a33123a27ac366864b21413996300900092eb1ad484747ff8f9a1f7468f438585720e1235ac02d10f2393435a87ff0cea216c7328e4912ea39542b98e7d1f5a391c7e490851c893f263b783770f9641747624fad9cfa15cc42d867506623eb4722877b1fd61ea44af87f5125228743e44fad866239f42b9885b0ede00c43e58e3d142a0a7c0d9891d07f225fc1ba8f2a92eb216c33a8879092200ac3488775111e224440189631ca21ea46338e47065200c47228e3d067e0ddc27c907b12ea38fa732c879000a00047268893201a395472285731cfa1dbc7d647ff8d6a00b443c8e4d09de393c3ff8e550ae639f47328e491f921dec72290751fee391a7e4c4ef1c9e39542b98e7d1cca392443c8fc91c8e41d47488e449f930cc47fb8e4502523f227fbc85f1cfa15cc015876f00621f2c71e8a1320ae06cc037828f123202a44b480f91edd399643c88971ca21d243578e651c8e3fdc722900d8ef60ca40948e7b087a0c2a7fbc76f0f96284c50a8919123a27a44bf90629ccb11ac7a0885f1c8a1dbc82b87ca9c5304a419490668fff1ad40168775112639243ff8ce5867a)) (q (ReplayFast.packedGroup 6 0x1fa2041c46b1c9101d67278e4b005a191431e8e4d09de394c11d8fad00ea391c42580890106395433f834501eb3e0472840839126020c724833f1c89022642588790c8a18f40028001200e39140418e550ae619fc73b8e511222287444b86d5125239247e6895f1a4238fa041c4910056223c4498e511c921d2436689e9123224f47ee407590f2394c72680751caa15cc3fc8f2121121f1203acfad112639247fb8e4f1f5a223c728874911263924729802d0c8e191431e8e4d09de408472280830bda17cc0448e3d00ea03d436689e913e22464494895712fa24e48409065207903d60038005199901d64478e51112639248108e4519961d2433e802b01ea3f2447c88f107023d247f584910ada428c0288075028a00a207ac61f12ea390c23f83808113332c01584ef00de0a3c05480f9099e3ff44d189a51352246448e892512ae26f450690811fd615748088e42810739347d688931c92393c4478e510e92394c016867d0c8a18f424884ef060a140c27180830d9a27a448c893d12ae3ce471f80511d8a1312041ce3d1c9a3eb44498e491996393c4478e510e92394c01686470c8a18f4003800509de210c07a861311ee23cc47d8381061e0bc44be8919137627a450386d1010602242ae8b970b463d2a07ace3d1c9a3eb44498e491996393c4478e510e92394c01686470c8a18f4003800509de03d4666c78b0f1a0bc44be897f123224744dd89e9140e25643688f4b1fd6020c2cd855c860b191c1824ccb8352421430f8e4281eb393c7d6888f1ca21d2401684ef01ea15b43f287d11fd6349447c8f4881eb393c7d6888f1ca21d24729802d0cfa12440158e4d098a03d400f805102a225d48514305800e0014277806f051e13f4272827906ea133c7fe82f5052b41f44d1423b9ca6393c725802d0c8e18f472684ef047639542b9867f0ff2394414a8e471096332c19e8345068639247228913025227b44908a0b0609332e31e884b0cfa191448889130d9a1b54724874504fa09fc7e68e3d1c7e01bc35d8277039a402c39c4911800a000480d89e8852b39547908294906b00ac003800505e20c3c7a247819faa3f3c72181c5039a405c71f429589de0a5223ace550cfe332c7284321861e3d3417842959caa39342b98e53211e3faa11dce531c9e392c01686470c7a3934277823b1cae1ff442290a08477394c7278e4b005a19f4248802b1c9a0c8419e82951c8e212c11d85ed106a174c2ef85e109c6139c31a887508ea392419f8e450f023ac43f587f300a212dc4828e3f03ce07345fd8c150a6a30aa23ac84b09de244c23a89111e7d20d62f68e4f10960cf4016867d0c8e18f4248802b09de140c41a8e49067e391409487810612408c3f587f3061e38fc3fa89050f2a281c48c893d1e7240547284835909619f472689771c8a244c48884751069244e33e86450c7a1b343a287491ca20ae435d873a92230c54323863d000a00044f489ed123224844ab897d141611b43cc879506ea165c7b948358922244a11dce531c9e391c425833d005a19f4248802b106a172c2e985df0bc2138c27388750476392419f8e450f023ac43f98051096e38fc0f381cd17f630942998c148477394c723884b0cfa191c322863d09de08ec4888e5102521e0418487490fd60c3c7b548359ca60cf4016867d1c9a13bc41a86b59c920cfc72281290f020c243f5830f0fea1ad241ace4f005a13bc41a85f31d26244241ace531c9e391c425802d0cfa191c322863d09de140c4bb8e45062a244443a877d106a20dc3f587f50f2a282c49089ed0daa09f403782789223394c7238e45062a212c32386450c7a333423a8911121e1d147b5c7f50d9a1e544f68def9432282a666ce531c8e391418a8e4d1c86187c666836b02f6096c19a42958642394c7278e4b005a19f4322863d1c9a13bc14a85ed1bde210c48084fd203239443a48f6e9bdf17b4726802d067a40dc722833f1c9211ac7278647000e00142778def0ba618d40d48fbf1c7a133c7fe89a3123225f482c90351ed53efe23586450c7a13bc6658e510e920dec1fb844f04fa07543688e3f13e6411c709c92d128d37be2f684fc922718d42c185ff0fe21314407804d02f50a567268e4b005a394c190833d206e391419f8e491f7e11ac277900d204e138c7298e4d099e158c14a8da31bde384c3fa80630e16244c27087578eae3942813c5f309f94036726802d067a40dc722833f1c923efc23584ef121e1fd414a4fbf88d6393c33e86131f7e1d143a489111ca217cc8224fbf9c9e191431e84ef1f7e210c7b74fbf8c3e390c0d4861308d62444487880b06f60fdc16b904b0ec11ad6323863d099e158c7fe8385a1321e5a190ce531c9e392c016867d1c9a0e141908e470d6a17b48388fbea017141c1518fc0a00f191c31e800500020c5481f900d12fa25fc48c891d140e25643cc859702c134860e681648d6b394c723802d1c9a1ad469085f3213621d2690ce4f109619f46908fbf0e8a1d2448589111ca21f6423a8f871c9238fc0e6820d18493efe727884b200d3b162b68fea8d6b394c7278e47109600b433e8003000213bc72186b50be621d42ef88350a063b143a287491ca21ce439d85070a360a8c71f9027038e3efa4a1c92512853b1642586450c7a00ac82486cd01fe27a471f8919204625f481f8e448d6b) (ReplayFast.packedGroup 6 0xac01980b103663902497c6a30d4e1bda494c4910c16181c25e49258772021c14fce47053e38f237ec69d0d4e1cea15dc2bb1f95046608c82610229070e03c818504f106e60e185cf03711be637e86550df1118600c802301510926230824908c5039617b835481bf039406f802892430cf419f9097122524662b889191c950b2e32d869505860b2c13c47f18cb619843f447ed8fda19743f8491d8962147c2ec8584923312442b68573098a1a463488e5492270cfc1a28f031c892446271860b0bc923d62e685c7115a1a2c45548e986e223d424348978ef61ea2431c863112e2d742068b56912f103c2088b4c90c72e045ad8423169d20d61378666873b0e745b883b319750e761d0839d16bd060e0c1818504f520661a783068fe70d940bc47a78d4e1d8438e87230ccd1e863d08de311b237723d0c8d711b6377a3cec79d1c72231c716479d91b223047184781838a03cc71f878115c202fc5964781817602e464a473986ea09e2385c0b11c791ad61e285a592fa288c4c44479808a409223ac04300a2056c0e38e3e88d709f41e142b7856e38fa20bc8b9116e36da1d8c3410f850e06169848e85273aec71f41a985b2123a094c85b102e042677986f2806b04b409785e4805b392c01a802d20a902263d387af06da20aa016c491005a19f404486750252395433f8e510d620eac7228e4d0352391c0848e570ff639f42b9829307010eae3bd86668703200479542939c9a1874267838112f904a68548088821319d4726867d000a000442d8a211caa15cc33f8e7d1ca23bb408488971c920a4c71e81290fea1ec47a6901e8213042478841a99c9a0224267802d0cfa12440d48e571c66187443c90a71caa15cc73e87fb0f8a284c1c0c919051f27242d641a98cea258c72a867f1ca21d4c7f040899c9a394c044892e8253393472a8573000a000408488791eb504263a986b1000a000c00090830e720a8c283851b1c7e03f406289411242256c0b281cd1fe102267268e530112414c72b4089805a191c0158e4d09de042444788931ca239240448e470f3a06a2044cff701110426016867d1c9a13bc084833d0252391c35a84ef20aa13e427d8977099e3ff472289a3100224644be846c8253042419e802d0c8e393443190371c8a0cfc724846b20aa001c00284ef053e06cc1fd83f7099e3ff41878375135a01d417941099c9a042472381291c9206a682a802b000a000427784cf1ffa268c48c895712fa40fc7229023202638fa094d05509de13e427d8977099e3ff472289ad00ea40fa084c02d0c8e39340848e4901134154665886309de0a7c2678ffd134624644ab90811c8611fc0448f7b07f50426431802d0c8e3934235902d1c8a4154044c007000a13bc14f81b307f6133c7fe830f135a0bc403ac92d130d00d67258e4d1c9e01d42678035011239542b98e7d0212395c732861d0e9a427430385890b92176427e4109805a022472a867f1ca239f47268573006a001400088971c9204247238e911c8a0ddc795897f123a25640b281c5039a41cc71f4109805a022472a867f1ca200d444b8e491cfa3934323802b0662217c1474089806a39343ba80891cca0ec2044c775006a21e4727802d1c9a13bc44788931ca239247118e4719ca1d2432283ab1c86415401581a7011239140948329204623a418540898e92191c322863d0056001c002837705ea41ec4be8e3f1232042403589e9015209f436840359c9a393c01686450c7a001400084ef0112391c01a8e570e9a212436689e91232255c0d48e550ae639f40b041a99c9e00d472b874d1c9a133c277861d005a191431e80891c8e212436689eb123a272c33e877503520cf43f987eb047715b43fa85ac835300ac3d090551c9a13bc72784cf1cae1d34322863d1c8e212436689eb123a26f47dc8a3313d224644be861d0c8e001c0028ff9069e391417882f506ea0e74471870b1ca20ae479b40358112391c016867d000a000472680351caa15cc33f8e7d1ca206a47248e911c8a0ddc795897f0d7624744ac8165039a38fc28d82bb0e8506a601680351caa19fc7288e4d20aa41848348e44806b02247238e4f20aa06a47248775005a19f440187e90ada40cc19e864700560014000823b1c8a408c71f81cd02ca256c49089411e7200d4728423b8ada001c002800106ee3ca20d4c001000a00b433e9033067a1dd440187e90ada13bc1a78e4502c2191c003800512ae256448c891d13d225fc48982f107520bd2044c02d0cfa022419e8e7d1caa40cc79a4089866239342678e4f09de022472a85730476395c30e874d0ff611e40d485f5036618ec281909d0ba617642c443058b4a269451289ca847700b40448e550cfe394472683310c8e00ac42f823b1c920a3e66590551fea392472a85730f023c9c41a423b90be0cc4235847520b217d40d98502811300ac71187a11c9e388c72b874d0eea0cc404485ed0bea17cc3d790590ce611a484a88191c8502268168e451c9e388c72b874d1c9a187419884cf005a191431e84ef0112210c82b86cd13d624744de8fb9047618cc2e984fc8477393c72b874d0c3a08ec72887630e1638c2044c0890366141211dc0070c8e0014727874d0c8a13bc31e86cd13d224644be82f506ea18748338e4308d241d41f840898eea0cc433e905908d218ec27e8417212a)))) (q (q (ReplayFast.packedGroup 6 0x1bfc29240e781ce38fa28fc4a30dfe147a06dc0db1c7d035e06b8e3e81c3038471f40dd81ba38fa074c0e91c7d12ee25d8e4a896312c472544b5896a392a28dce4b1ca2146c71f45199c96146471f40f181e238fa186c30d1c890c1e1838e4488a311447244ed19cae3b44727473b8e76394239fc73f1ca11d0e3a18e508e831d0472840f381e638fa766cecd1c9d1fb63f68e548987130c72547e58fca39523f3c7e71ca91f7e3ef8e548f9f1f3c72a47d38fa639523eec7dd1ca91f5e3eb8e5486b31ecc17083fd06b111262248e489a43348472a43578f660ff4170835686b71ecc170835a86bf0ff43d982e106bd0bde17b8e44886310c4724443d887a3922180c3011c890d2e72a834b1c9110ee21d8e48869b39241a68e4486a339541a88e4486a739541a98e48888b1114724443988723922223c4471c9110de21b8e48921b243472b4e899c9639447448e3e820f38fc0838e3c83ab392472181d51c7d144e72585131c7d0b067248e51058238fa027c04f1c7d012e0258e3e80a338fc0288e4a897f12fc725435d87fa1ecc1ae417b8b2207a40bd435587fa0b841aa433982661e24170833882eb07a4099817482f304cc2c88178866f0b841cd878902660cda020c13300fa0102241ce570906390a239ce5708e639223aece570eba393a238ce4308e2392223dce4708f6390a157ce51055e38fa087ce43021e38fa233ce4708ce3922153c2a71c91044e72181131c79042e71e810b1c7d11f672b847d1c8d0aa61548e3e921f243c72b47a98f52394a3d7c7af1ca51ec63d88e528f571eac7294eed9cae39447768e4e87ef0fdc72343f587ea391a1f9c3f31c8d1bd637a8e4e8df71bec72746db8db6393a374c6e91c9d1bc63788e4e8dd71bac727428d851a393a144c2891c9d0a161428e46852f393c14b8e46850f0a1c71e42999c9e0a6471e429b9c8e0a6c71e428b851638f214ece3d053a393a14fc29f1c9d3a967528e468f3f1e7c729431f9c8a0c7c72343259c8a0c9472043299c8a39041948e528647391c72983231c8930ee7298c3b1c890bee17d8e448637390418d8e44866b0b843c4839b06690f6e1ed8e4687cb0f94723433b873604cc3c4833a87b30f6472343319ca6391c1988e4087db0fb4723432f9c8e0cbc72043e387c6391a1ebc3d71c8d052e0a58e4085f30be47224145828a390217ec2fd1c89051e0a38e4082d339040b48e42840b0814721421b8436390a10cc2191c85076672481d91c85074e0e98e4888ef390c23b8e4682e739340b98e42834f390c72081a71c793f3e72190031c79081e1038e42842f085c72141ad9c8e38f40d68e429f97391c80e8e409d8f390c7638e4c905316443c487b3105139c672a8e471ce2391226dc4a309b519ee3c486c10cf513762c884a309b9135e2c884a309ad13862c884e09d6739047598e44897b12f472545c58b8a3932343c6871ca91a2e728868b1ca91a4e3498e548d231a4472546898d12392a7e4d0ab1c951a3e3478e508eeb394c3ba8e549edb3db472a48a19caa39244508e509d7b394472a8ebd1c89201e72988071ca9255672589551c990d3e72a8e49069e39121bcce471c8a0de47244f7d9efa39027d9d0971c810bfe17f8e448e7b1cf472844819c86395c2408e4c8de71bcc72746f98df2393a37bc6f71c9d398671e8e611c851b6636c8e4e8dbf1b7c72746dd8dba393a04cc0991c791b8e3718e4e89f738f427d8e4e8ddf1bbc72746ed8dda393a281c07d0d82140a282c07d0d821412053c0a71c79027e04f8e3c89f3393c27c8e3c89fb1b0427e42a18d8201f41cd82a0915f22cc37f87b307fa22ba34bc4a30dfe1ecc34b4523816a1bfc251852280ab02d4251805489b3164425184d89cc7398c72342919c9e0a44723438b9c8a0e2c7244eb79c92391475b8e3e86f7391c1bd8e48856f0adc7244f119f6638f23f4cf111c9d1aee35d8e5082d705ac726457f8cb613a42f2883b0d6e1fa42bf851e9f7f012479a4141802e05027dbc66d0036005c00a8e6710961dac3cc4fb58092132c7398fad893e3e0682f89569e93005c35d8f489ef7006c00a868909853aee090815b1d7604e27b9c24504d61a1c1ae468d8242418a262c01b002a1a342624f6f824211e27b5c67f11021c421a3c34d068e09aa076c0ed1c7d0d261a4835104d53d6e779813e9e973d443cc4f49855609da7a2c22d02461db418b82f092ab15fc72a492d925a255279fc30f062e0c2279bc49f1e52129a485c90b1cad257e116895e9e6b127c795c4ab1e533e8c4d14e939d2604f2781c92d13713bce83e894a871f39141c78e489d8b005c15182769d7740144a54e93877e1b3a748c313196d0c261848e449d1701140908e33838e057215cc2a3057240a40634e238cfe3f8a690c3491c8933962788fb6999b1b8c3b34ccb824201242ba8fd2997714247da4b97a06639521fdc3fb1c8d244e19e891297031abc3a386cc96e31db409183170f323d441794b5f9446245a3f5c7eb1ca910d621a8e4887730ee43cc4b5d9d96366a5adc5390a5a36325abc1c501dd2d363f48e5494431abc3a388490d9d1fbe3f78e5492ef1a0c255430b861639124adc68112b525d62628e4a92bf1dbc328443f887e39224adc50f1d1510ce2198e4887f30fe4723489b9caa226c7244939824206ce02280128163) (q (ReplayFast.packedGroup 6 0x16122c4c7b30b2216222c3c5910946161a2bbce4b0aee39322c6c59109461ecc2c645819c96160472a444d889a39223c4c5910f1222cc416482591661ecc3c48824905722cc3d98591105523ce4798e5691ff23fc72b4905920a395a3eac7d51ca91f663ec8e54904716443c487b31166208a2ddc5bb1c991f363e68e548b7b16f472645b78b6e3932480ce451c8239ec72947778eee394a3bcc7791ca5208672b88211c99204e72688131ca9203e72a880f1cad0cb6720832d1ca50cae723832b1ca50c76729831d1c89202672a88091ca52076729881d1c990cce72983331c810c9e72283271ca500fe01f8e40807b00f471e476591661bfc3b242c38dfe02d41fe82c2835739040d58e428343390c0d08e3c833f390c0cf8e408347068c72041b59c8206d471e43dd87ba391a0d8ce470362390a0d7ce43035e38f20dbce47036e38f20d2ce47034a38f20a7c14f1c8105260a48e4091d7240472b487191d6395a42ace4710aa395a429ce5710a6393a435c8b30f120e6c43848519cae214472948579ca6215c72748659c9e219472943e187c2391a42fce471cae217c72948699ca621a472348679c8e21ac72743ef87de391a42cce471c9e219c72947ad9c8e216472743df87be391a059c0b31c7902be0578e3c815302a471e40ad815a38f2097c12f1c8904b60968e44824f049c720412b825639021f8c3f11c8d078e3d68e5282a3054472041dd83d202d41fe81e2837707a405a83fd03b901f6099807d03d206ea0dcc13300fa0e6c0f481b88b7f16fc72645c18b8239322e1c5c31c9916e62dc8e4c82df39040b78e4c829b05347204143828639020bbc13303d216440bb42b5856a3942159c2b31c7d0afe72882bf1c7d0af672482bd1ca1204672688111ca9205672b88151ca5206e726881b1ca5201672988051ca9059e72081671c8505c672181711c9900de01b8e3c82db39040b68e4c807300e472044d39c96134c7264eab9c9e394c7558e548eff1dfc72a477d8efa39523c1c7831c891e163c28e448ef7394c3bd8e4486070c0c72247218e4239423a8ce510ea2393a373c6e71c9d1d8e45986c10dfe1d8a3b3c8b30d821d9a3d2c7a51ca51b863708e4e8ce719cc72946798cf2394a33ace530cea393a372c6e51c9d19c63388e4e8cef19dc72747e38fc63952055c0ab1c793e76720905b1c8d02860508e3c9ccf399c71e409b813638f2052c0a51c793a9e7538e3c8077390401d8e3c813b027471e406f80de38f2035ce3f00d638f2342c6851ca11c963928e508eb339443ac8e568eab39443aa8e4e85570aac7284f059f3a394207ac0f51cad1c7e38f8e508e3b1c74728471b8e36394225bc4b71c951a5634a8e4a89ab393426a8e4a80a7014c725404d809a392a260c4c11c9512462488e4a9d0f3a1c71f42b18562392273ecf051c890b867208e7d1ca504c6170813302611d7e45986c10dfe1d7a3b0c6c10dfe1d82436c8b30d821e24436486f91660e6c3c486c110dd1cc63988e508e5f1cbc728472d8e5a394235cc6b91ca11ace3598e4e8d6f1adc72846b19ca21ac4727448f91660e6c0f4848e87d30fa472343d187a2391a246c8b303d20ff42464907920e395a1f3c3e71c8d0f3e1e78e46890f22cc1fe839b090d08361068e42842b0854721446f9c9211bc72b48fb91f6395a1eac3d51c8d12160f483fd07361212244c8b303d20ff41cd8488891722cc1fe839b03d2122a1f5c3eb1c8d089e1138e428443088472144699c8e390c2348e48845308a472143d387a6391a47cc8f91cad23be4778e569213242472b49039206395a115c22b1c85245648a8e56911f395c728888f1ca9218672788611cad1d5e3ab8e5691e323c472b46319cae18c472648fd91fa395a23fce571c8611fc723475b9cae1d6c72748039cae39544018e5290b7395c727885b1ca5205e72b8e4d102e394a42ece5710ba394a405ce571016395240fce57103e3932449ce491cae224c72a45279cae149c72647539cae39443a98e4e901b395c4068e488107395c0418e469d1f3a3c72b444b88963922619cc331c8d03de07b8e3e8afb39542be8e4c8b07392c2c18e549123395c4488e54912b395c44a8e50913f394444f8e54914b39444528e48914739244518e548c5339343148e4283af390c0eb8e3e8af7392c2bd8e4c8c4f395c3138e4c8a0301f436085008b171ecc2c884a30b1521de459878907361b0443b487391661b041cd887290eb1b041cd878910e913fe03e84fe843b0874721421f843e390a06cc0d91c7d034e0698e3e84230844721420b8416390a111c2231c8508961128e42823707a405a811a823b01f40f4811c823307a403e80b50231045605a807d03d2045208bc0b500fa045a772c0b500fa3b9206ac07d01a9044672181111c790436721810d1c7d028e0518e3c819b033471f4097812e38f2068c0d11c7d3b2672b8ec91c99113e2278e4888ab115472441bf80fa0e6c0f481be838304cc03e839b038106f61cd813303d206f23c3c7b305c21e243c3439987fa0e6c17083988e671ccc72844b98972392a393c7271ca11c8e3918e508a2b394428a8e3e8a3b394428e8e3e8a23144472847378e6e3942259c4b31c9503ae0758e3e8e571cac72847358e6a394228bce510a2e392a290c0b509461482294c4a30dfe02d42944525816a) (ReplayFast.packedGroup 6 0x314429f854b1892314c16e811b023a036c0508b9d03da2d622cfc605204e311c2cf90291866089410582171d8e16ec6288b9d16b23154626853f026a312461e84e30a3e1484393872b1f9e316461a819b084622fc22883db121d30ce619822518a130ce815859f12aa409c62386050a7e3124271852501ba3f3c06880db042e05cc7638b590336313409a82731d820dec1a18359186540ae81482dd204e311c744871d0e560894628853f1892017c8035029844a40922cfd027188e08942cf8c50a04f018425882250b72128c812cc5118a61514624855115a6138c2a58c4700c2409427084d90d5212c462a859b189d40966298c510a8a31242a58c470b863b1c62a8c4d0ad2235448a85f309fa216a811c9ab0dae40864ea89f0a03f216c37a501d812e139c27f48978d3e225a80cc5691d8d405e3bb85e4a02b2864808c9a70939403638d8666a017013c1ae5007822e025c13b50038dce1d4c45c8c56a003314c6248e550a5e15042f78c4b188e17fc31a85be9ff31d9c37388cb18ad3ede48d80128e83004c761891a8e7f1d0432d873e9cab314c6248c570d921be22d1ce5518aa168c6278f7b8b2e31322d1c4b7188e168c6264e559caa0144026801d002a0dcc0bd822504362b4c07e80a89cab314472a8f73989e3d262c98c4c9caf0efc1fd4e5598a212dc623859f8b3e3132382c7050d22143c2918c4a8e0b1c14629865b04ee01bc02f8ee48e0b30d4152865b04ea0e2c3828c59087a0d0c6204e538a1a3f22728cc49188e125c6264e4f8a163f22726c0db1739392e47b890518b21edc62a4e4980a2130a723c2dd023539166278c4714b21c9c3908c4b094a12f2720c9e5093a38fe4ea89aa9c7b31546278c590f6e1a2c712c7751699333602484aa925f31546268c570f1619d437a89298cc23b3a490cc55189e313447588f718ae31643c587b70eea2d343298ece91eb0a8c2928e9d09d609da2bfce550afe39320a0ce4f028238f2459cfb71c7920667a48e508fe33dec72543fd87fa3dca1a4ce5506923912262ce4b098a39421a3ce49068e391215cc2b91ca10e6e4908e4081cb0ff407241e99caa392440c8e44835322cc1cd81e903511bf637e8e508dff1fc472a42cb91660ff447a40b58dfe0ff472580b50595042672981091c9d24964948e4a923b24bc727447588ea392a1c0c8b303d20e6c1c040b19c8e02c471e489791663332094ce571ca6393c0948e4c8fe7249472746c18d821bfc71240df81be38fa3d3ce53112e3912230c4611c790aee72882bb1c7d164636087a68267164409987f28f67164437f87b3123923a61cd83fd11d109361268e46875739141d58e529d5b39147568e549fef3904725902f1ca13e667cc8e409fdb3fb47254b979ca62e5c72b4f219c8e3c8472043839c82391c1c18e449feb391c7208e49207639527f8ce411c8a395481b8e469e8339047238e451ca63d047244fe19ca2392c72790831cad3f7e7ef8e4e9cbf395c7238fe11c9d38a67228e411c9238a47294e439c8638fc72f8e409fdf392471f8fef1c89350671f8e411c7a35047254f879ca2392c7c38e3e9fd739548268e4a81131ecc4598e530b2202221bfce491c9e391c1bf8e549ccb22cc2c88e64806b00d47224fe58b2222cc8004c6798ce394a7eece431c8e392471e90311c811ffe3ff8e549ec739547248f631c8904067208e471cae04047294fd19c82391c72990391c9d0ab62c882ad1c95200671e88011c9d3f368468e4692c7391c7298e551c82258c72b4fc59c823f94721402d9c8216440164f8d9fa239427bcce3d1ca23e3471f4f2f9c823de471e4f139e26393a229ce551c92114c72144df9e5e3952251c4a30b22137a78dce411c8a3c6c72a4f0f9e1e3952758ce411d6239127abce431eae38f27ddcfbb1ca13e967218e411c7a3e9471f4f899f1238f27e1ce3f1f9a394279ece511e7a392278ace491caa3c547284f699f8a39427aace491caa3f0c7224f3b9c9239147288f3b1c793d1e7aa8e509d6b391c71e8eb51c913d0e7b48e469e5b39247a38e469e3b390c7208e491c8a3cb47234f199c8e39047a18e48904f391c4138e409de339247278e3f1e3a3912775ce451c923c647274e7b9c8a394472a8eeb1c9d18ee2c881e9116618ea107c20f1c8508261048e428427084c7214637916607a431b46338b2222cc319463983d216444598638915722cc3d983fd115507860f483fd03c118d62c881e90c69079e1fe80b503cd077e0f480b503bd07960f483fd016a0792317ce570c5e390a316ce4d0c5a390a315ce4d0c56395a47bc8f71cad23b64768e56915322cc37f83fd0f6622a2458c6ff07fa1ecc45848ad91661bfc1fe88ac914f22cc37f87b3114d110e2218e4883b739240ed8e3e83a3390c0e88e3e911b395c4468e48911339544448e569117395c4458e509133394444c8e54913b394444e8e48905b393c7248ef11c8d01b60368e3c80ef01dc71f407380e638fa038c0711c790e5e1cb8e44872b0e547224387870e391a1c6ce49071a39121c9c3931c910e461c88e4886fb39241be8e4687130e2472347298e523942220c4411c91038e0718e3e819f033c71f47e18fc239522bcce4d0af239523edc7db1ca91f463e88e548b1f128c3d9858e8b6716cc72645b58b6a39322d8c5b11c9916162c884a30f66))) (q (q (ReplayFast.packedGroup 6 0x1fc52c85fb022a40c42e18b59188e40dc2a5853304163b1c81d8c5318962e740ac8c3d05ba138c62082f912d6073c0ab85210a4a1c8c2614157973a05f42f48fcf01ba066c0ab41cf8d4a23c43b28e4482af30d45ce8c590846073c228896707b6268462b89db1172189208ac1930dc601fc02f8c5502ae188c08a818116b207b45ce80db189614cc29c8c4718a61a9c16e8c4d0e0a051461e8e550f1e1b9c43887611c791c160ba813506d630f20c0c5f50142060403e8142822b064c03f805f022a046c05082dd16b2314c0f68539173a312c0c3860d03bd055e62a8613125e064c08f801f0dc6313c03f80f909de295c10582171d8e2e745ac81591882259428384e3204a1d140ab81cd13ae1c142638557189a00cc4dd89bf026a288c50c8c3d12fa269c17c82f113b3190424e4705989e296426187050d22111c3db8c5893af15d4290896b069d1c1652c84c30e0a3f220abc61318aa2594812807f0326008c00f86e314b23f3c06e815713ae130c32d827693af146c03f80dd0c26409416e819300461a9c3b08fde92cb24bc3718c4f00fe082c5ce81591882085c5ac817d0bd23b1c0b985fb0326008c00f8c4b0a6614e46238c5305ba1a9c6268ff9026a189461e89d705f228b44b289d901ee073c11e835493b3312c0c9801f0dc629642858e5312e925ae2e885d7026124be4978f7318a124be0c9801f0dc6313c03f85ed044a18d42ff891883271b8c627902718aa3dec0c945e7944a25aa0c9c19318a216fc62385ed0dc6313c03f884f0526179c6258e4b013d213e03f8c51044a017c08a811b038e025c1678b9d0c06077c0c582728bcf296414990391895064e03f805f14b224bc625853918a60b740c980a1012e027c5ac80290bce3b1c0f6811b01a62e722f3c07f0326027c52c8097005202845ac892f189614e46299027189a04d461e836b109e142c28685e6909f017c0ba8fce8bcf01fc16e8c4d0dc6017c02885691c7a1c6c3949006832701fc4978c4b0a72314c16e902718aa40f43538ff9189a179c3718c4f0bf6017c52c8ee5023a05cc10582171d8e18945ce8b5902b204d40c989d713b2310461e8a2d1452259451381cf046a213c273802901aa402c0288509111e1a2c7c6484f80fe017c16e811d042e2d64763819b109e313281fc5f30a05213e27f85010ad217cc4278c56846b08d4020492f8c26409c03f84e3207e411406e80d109fe14042f98fdf125d411602f81151dca409281fc4e3207a409c62a86e3189e01fc02f8a59012e027c0149039096a14843058c590f6e1fb41218054a07b184c81386e30b8940e606b80d10051409e03f90270be640e46288f730b86311c2a58c5305ba1a9447e87670dcd3dce3718f72a0773b1c09a8c4ca07308942e0863b11fd409e81890271ca940de30f85c3188e152c2998c5318960b74726503180fe017c07c84ef0322085c0508091023a24cc16e8a2518a625ac101861f0a96170c623502780fe017c81385c10b863144623854b18a60b748188217023a0282818d0270b8231442e18c470a96314c352807f05ba14cc6258c4d06e61b8c627805f14b22d647268ec704162e740ac8c4120623b9404b809f0052090c2b4880706b630ea818cfcf01ae03440cd802907ee08d417b826b0672091440385750985393602f81ed02363932813c6e3189e409c62385951899409e03f805f20071aa427046e380fe017c26c8c4b0dc631442998539188e314c3538f4989c216e272acc571caa2d62371c5b50bda17f431a822480ff2b4c03f84d9189614ec29b853d0b4731446238c53204e16d203fcad3189e01fc628854d0a7615446238c4b18a6018c35384e31e92170c62684db0dc6168c08180fd09fe14042fa86d90456038407582768dc7146c39380ff203238f22d1cad300fe314429d8c4b0a9a311c031855118a61a9c26d84b3096a313c7a48c4d0b8631542718a590b4613ec37186e70db2315c33388cb0f161de43bb8775121e1eec305891118821494458807303b6111c07645a389c613bc27e866d0d5e171c2fa86d10a4a27b40358a190152269c015849c82af31542718c5102ae147c3938c59200622fc28185f3121d055e62a84e318a2171c305850318b21b9c45f890e80ff2b4c2f6807f02ae040c07e820f0b46392e27184fe8b47313c5698a59189603cc29b853d188e314c03186a705a213742d189750d223f243b28e4a82af01fc5698157189614dc29e8c47204e314a619c6a709c1055e03f85ed15a629642ff8635043611840ab8c530a9e311c26b84b51866405e01d8f88986701fc2b28c4c92431de480b41578bfe30ca03fc5ed189e2b4c52b8a590b7e17046238c4d0a6e153c6258c530bfe138c4908637041e086c7638b9d16b2055c0a98159026a310461e807f206240ce00a801d015140c627184c909fa15a426186e30dce40be32e8ece80ff066c281807f0dce248c1fb89fd06ea0bdc4c182eca05b182c292502b8a8a16fc62850299892409c62985450a92314456990010449409e3538e5780c6138272ace57187930ce31989051241167e03184a289b3167c2678c470962135e26b826909b1167e2cf85b518a1167e2cf8ad30a9a16e4623459f8c0a167c02f8c330c3e314431a85ef0bda17c472a8c4d05ba046c08e80d10e16159401d4c338b3e017c2dc85b5188e) (ReplayFast.packedGroup 6 0xc543b68507089e11340e2820503aa0a8c022839d028a053401480650196250450c8a0b14bf19bc3cb439d873a32f252cc4b101921fb419f889294af062c1cc4a2f896212cc2b1822e945b3fcc39d461982f62032064c4b309621864064822e945706240144a279cd200a24cfc4eb0a4a39a2441c4f10e9233d2364c4e31c963e6401d8028845f1dd440187ee8193186425984b1098e03241178527052a3db43f7422f8d92220c1174967930a254e09e892f93aa254a438c7e90df5032611786c90962186406488711d8e220e2cd859300c6400c68648718b9e171c30f89650a4e07243f68a2b03c2223c5e7878b17a221c47d8886081931b2403184b109661864497822f096a141c4b38f6d0efe267c51389650a4e3b1c3f68883024a0724305888f145a11e402282a501fe25744a180c8945b12442898f99005200ec27984ff02062f0c06d8ae8945707245e381e503c205fc06d8b6303e62bb2513c59309c2166c3548d0c940727f402289d79246004a4cfc4c705291b2636484c712ce0a547b6496780c612cc25887ef0d5213842e1492f91121df477f48ff85ea410c49148d786ea113a441c4eb0fde1fb43be860b111e17943ffc52500e51b260318619096612d425884910d9217fc2df84e10ac61aa435386a31a1a1fbc3f68d0b0cc21df444788ed0e92343c379878d09c617b46578f990a4a392c0a6806b00511b26684856312ca149c76381c90fda347c5e5860b0f1e07940f08cb301c2049c0a680288c3312d42588491098e186436488830ed21dd47b6822d052a170c76387ed0c4604943ff8d090f1e32cc1788145029a25fc0148a2512b211e4035903902062bc2443c2dd0ec90a56337856900663d1414a849e91071b2425984b108c5213e018849c8d9312cc25886c908e21fba364c61d0c321dd43fe8d1f0d52073a30cc4b3096218643f68eff0d5216f40e787748c3318643ba87cd0d9216fa426c9fd135120be0d680ae8e9f1d3c39387630e661bea3a7c6f309e21d344228de48e671c9c16b87648e0b0a7c37d46c98ffa158c6864619896612c43f784710b79185616e82d101d911c63548e5688cb0a4437c42c98eda08b43378797140e283451189fd12fa26a41788005093d092e33a86f284933a74755422f849212c42598491045e092c30e8d130bfe3f943198cf10b9a341c2b187751dfe22b439684f11d55092e25984b10496201c3ba87ee849708bc12484b109660b2412584638b861fba164c5c30fd9092e3bf877d0cc2182c3e688ad1a2e14443938d1511ae23544648cdb1a2634642f7886b0bca0fa47314249896612c412487ef0fda345c3ba8893111e11942318d150c16092c66d88ef0591119643882c888c7344c47682c99a321e2c683424b8a8a15446788aef09c6149406e80db18da10345e442499006149c25885631a0d08be25984b10c32145c45087ed1ec63bfc68d86a90ed21dd42388705101e092c68986150c3e221c4068a2b19b628b44cf8249062a32c419a8337045e31141da814b16c9092e3ba88a11a361fb448388ff120a336c68c8d15105e0b244418a2b145a267c50186c90bda18d423184651096092c3a746c99a2a346432b86610d9233c2382c61d0f12344c1b8863319b617bc45d8d1888e31aa43fa8a5f12ca16f43378d130c46231c46188b919b6345468c847108d21d9c373831519e21e542798a071002288c4be82ee8c3324bc25887050c3225943a5884f1a2a0b7416b876305a22bbc63688f5017218345e44619896224bc4b3870509661ccc4eb8d130c32185430e8893101a336c52c85250c1a3b4c227884d1a2a154452b484d9126346c47e82d11a321d844178885145e28a4513884d076e09b46224a598e0a138c678854714af2bbc4f3c06109c1276e5168a2a93af1ccc2ff85250b9613a4271863319e2224c47f89051dfe346468a86570d931b24379496792ce268630f8d130bfe18d42e58524925f12cc258892f12ce1364399496792ca188c2df8d12925f12c428d8705096a24ba4b2c52711261fb2497c2b71cd224ba26cc06309b124be0ea80ed021e213c44988f1901a3b4a427c74b0eca3452399c7ef0fda345c3ba87fd11251c1635486a70fda34543a588928dc715c4312c049095117ee77f8b4d0bd30d9c354878882ef1ac435988ac829317442c6414382ee05240a180de8b47288c4ee865089b30dcc0bd43db80e603ba0e7c3730f11064e43686b08303194c32a904e82b3062c0f341578e661cb433340af815e005c059411593ce194204dc049095d01fe03f8c490136055c6239029205616fc76385c318a6314462686a70a8e2b4c16e856909e219d408a876510b6056208ac09b0302312c03f8157188e40a47638c4d0ad2312408a902b18a6170c3938e3c82af026c03f8c490a7e150c0ab4181813601fc624852d0a62055e628822515a5026e04d815718a1026e03f8c4914b2187c29685470a8a14fc3118c4b15a6314c623805f05ba170c08e811b1c9a31345ac809b2072050c2b484f110b605f633a81599d9e198437d415780fe394403f900100c630cc2df411580fe312426c8c4b0a5a14bc29585a280ff01fc0c9811518a208940c08b59125e31342df8c470b8231542f686e3189e017c382884f028a0a4c61e8e5518961e3c2ff84e31f3218dc4284115925e064c00f86e3189e)) (q (ReplayFast.packedGroup 6 0x34663d6855694173fcc7a346c18062213c50581b2886f12c406481250eda131c19e8295045a119c33784d309aa141c63686c1008a10dc7ce81a7062a03fc0e382f112fe260c51289fd137a24fc4d48d1b0186031c449800300ca0a8c37f849d04ee13c4789443786960d4c21b852509c613ac055870b05aa297a21bc5ff0c1a182c37f84371d8e046c0e382dd05b23e9c3a58623184110de3d68ec7038e2b1c55481f5157a10dc2188f648f5b03fc76346c18a0e032419e8c6d096212cc68c812506960d4c263829508ce134c26a84b50922144c28c806b0f5a03e471e86c11a1602a4726c299053a09aa685c1a3036a3e642f2877f0ac11b0625884b31a32119c26984b50922141c26384f10e92154c36081b51a151b0630980ab015213f436085f31d8e188c449890a9c7b1db411689bb137a288c512897d13d60bd41788375061e0c547ce80a9053e3cb473747ad80d61db414a822d0f5a13bc2788fa51c7a346c4dd8a2312fa200417a4e459f3a0a7c3854e3d9a3200a47cc81b510c218ac2fc4d1b8e96188c2ad4d198efa226c5a647ad8eda0a5411687ad062a0bc44bf8a25137a155c2aa87450e961d243098893169a242c3be88611a173e6401447ad8eda0a54116866f1f3a342c4dd89bf137a288c50c8a2512fa269c4f582f505e212641ba830f0f220544737829f0e160fe427d87ad1f31342e2ab85550e8a1d2c309889301063e9a636c1250eda131c14a822d0cde13cc42789a3134a269c5118a25143225f44de893505ea0bc41ba830f062a38f42ab8d1b0e96020a233c66f09a61354064833d096612c428384c7005631b401d803f09e6213c4d189a5134e288c5128a19122e25f44de89351a1608b43b68d1906a60d2c092826b05ea0bc41ba830f062a119c0d9851b1a3638f60818ec69a37155c126874b0e923a3a0d9c0670365346601d80170a0e346466d8f869a330cf428381251a2b08b442789a7143227b44d28a25137a268c511897d09e60bd4178837506ee0c3c62a86af0e9239bc3688557108609f40818fcb07f1315674e8c549a1700ec42789a31446264c00c833d1eda0d3c5a68d0b029a0c2a685c8791a1634360e48ec69a170dd42148ec11a1311647634cdb808a07344f74c6d8032032419e84c7052a3db4636830f063232f6760830a98db131c6364cb3832204e2658c3171eda3cfa636c121188d31663b683170f2d315e293896518b21fba064c0c9098e31b40908c57188d31b606484b3096212442838775045e1fbc3fa88070aca131c30e85af139e27f44e08ce5145d316619f8f6c98af0c3c18b83191eda3b041834c5586ea0ddc629c29104f1254e4a98a0e870b15a4019866f070a127a628ca19134d313e18b8c478ad200cc337813d173b127c1cec84d12a1038e000813c819303241ce8ff1067e038a070c60d01c206240ee47ff8aaa118e62589a481c712cc25880e30fde1aa472b84b10966118c071c4b109662e741ce84b50922141c26386610cae1dd43bf80e30f9a224c450874b188e134c763866f0c4631343ff884509e22e04672880f989627aa3ffc80f09f61ffa626c84f09e630f661e89a4989728944de4c47912622842b187fd0e96311c3538e14988f158c3fe874b09c20984620c7651c29203e7ce829f0dee221c05747ff8c16138c48887ff0d91038e25887ed0b8612c43f684b3101e038a61eca25137a154a071c39d010612c43f686a9188a1dd40718c3d188218340e284b5092200a409380830a0e10fc075804503be3f2c62388fd028a0fd2624c061022d311e32b8661098e397c13c866b13de3c4261ec39d1879311602e84e081c70e7404180e31fe631061bd844c987b020c61e40e381c613ac292860d187b0dec22740e381c2038c7694b9d8efa226c77f4b659f3a02aa5afc8590f5d282e5af89a28e9f0cfc7f8439d896212cc1ce8f6d1dfe1fbc35489011f660c241b68a0b0f12223c30584b50922138402e8eb10e9e289a505c39d096212cc7b6846293df213c03380fd134a3bf406147e3892200ec6a08eb10e9f13ac292439d819212cc2588491098e08b41ce8125067e282c2698b6511422e745e487ef0cc2195c3b487750fc60bcc423866f130627f44d489ef109e39bc3a7806f088230d63f48276979308b43fa88070eda0c54423866f20a20bca5cec8a106ea0b8c175874f0fde3a843fa8807108e1e5450689fd135227bc4278e6f10011d3e44d88a10c16198432b8775133e0adc29285cb09c621ac3a74b65845a1fb477f87f5100e19843b48315108e19bc3ca8a07141a288c4fe897d135227bc1798375109e20047b28b639cde3fca427c4f3109d2d665048a2514652bc616d8764933f19844cf827a9417032419f839d096612c4248850715e21fbc3f686610cae1da43ba87e3108e1ff445088790c3a1d2c46e8a31146a288c50c89f514163c3c3ca4af1873a12cc258880f0d521fd4064833f073a12cc2488507098e21e445087cd0c3a073c51787471092237451b89fd1382339252cc5610bc928be33a8e9e901f0dcc3f68eff0d521e243ba439d819212c41ce833f12c90e7625884b3045e03245178a590fea203c19f889307392bbe06380cb01f203fc07e80651e262bb60d380a894bf0a2c135439d824a0c543b6822d096a1244031817b101a0e741ba82f3130e26745088a5e873b) (ReplayFast.packedGroup 6 0xf4c27e8c670d46395a1e9cde31bae165c2cd8c3d093107de353876104c213820f7c09d2062146c82a806b0a32144c30e876310fe1d24278883b1bce3f94718409da062146c82a87490d5e01ac28c8513025e1dd425984b50962124428384c7100e13c43368b4d10f220ec44481ef09fa17d46338655013a1c544fc89ff13ea28644ea8a23134e270c4f4849d0aae1b4401580f904fa02a204ec06b054609dc04e8f6483df12c425a80c9025e40c428d85130a3201ac82a84d3100e1dd42598b4d10762224830887909e21d242488507098e419c0fb866d0d5e141c15180eb01ba1c546018b2113f227d40f78a191446269c4f4849d0da200cc72141f780d607dc1398d3b06ee3c420fbc09d03ee3f3c06d81c9180507de03580ed164202bc52b81ad07a607dc6ac409d80d63c4452b839901da063404e9038a0cf21e4263905b1bba0a8c31888ed11f63b3c6ac865508b241967888276a0c33ebc3b0483b89e21d243b188ad0b9a20ec41e883109fa3794424905f9e2209e282dc71520a2154a82cc85b1d9d40f61688764a06304bc25984b10a0e131c818903d20ae415482c861d0d5e1d2c278866d19ca26fc4de8a19144a269c4f584991cde1b442b28843109209f41988f9d06f60fe282cc4b1096604bc3ba80c9100e2d343058447087a14942748f64a0af1dd440188931699415624884b3025e092281ed031025e1dd425984b111422d343548e57100d40c609784b3096212442639031207a398412450538bfe3f92730c7490d5e0a943ba850709e219b48298803169a21e430587150a4a27e44ff89f509d628644ea8a23134e270c4f485530aae1b4430f80f904fa3982829c61d0e2e3394828c9ff209b27544e1504b8d76199a81ed031207a395a824c7751006411e4478b4ca08b1dd439387672087200c5a6503d825e1dd425984b109221aa43518157169940ee3588eaaa06f19d43335031825e1dd425984b10922141c2638807169a21e43059031054a149427184eb049213c433686af0e921c544fc89ff13ea28644ea8a23134e270c4f4849d0aae1b4401580f904fa02b2818c775100e2d3430584910a22223c393872d0e6e40c4124874d09fa173c2f685f303ce07346108c2b119630a2818c24920570734278874d1806079c0c58f64a053216437c50078076401a813cfb1034d40964d18a23122e06ce116812503653c263b6822d062a3c22809c0452025401e7d98f88a0030adc0764ff98d761cea7d7c25104be0d5244dcf990efa3eba2f3c5e712990dfe44d837e9f630d940bd4f7b9ebe031a7b9c5070aaa154c07f87490a353d2e03580ac9dfb1c2c05484ef01f21552620c0f901fa06b42304b638cd61db4116837710963d2c17745fb8bda18d212dc61f09e23ff44d28a25137a154c2aa874901fe3e1a097cc410d4e1aa4133825704d2096c09780c9067a131c0bd85fb045a1db40928355112620344868fa71086086c10782251dfa0bc417a831506ea3a3c22884f11ffa269c50c89ed16c53bf63b685630cde260c4c389fd133a26a45088ffd1cea1e6427784f11d4e02cc18a829e8bf7310409786a30d52098c12d80c9096612d42588491098e3db47568b4d0d76182c39989a5134e289450c89bd13da17ec74e4c419cae04ba2fdcf6d0a0e131c27887490b2239bc2a988431096184c30f847f122a1f4c7d445af9f16268a12dc66f025e032425984b10922141c26385e90b5e3db41a785fb1382195435184e104c2096c33d8c411f0e1cdc66d806f186931063fe85630e9631024e0c60b1eda3ab40ab883b115916be097861d0ffa158c33780c9067a141c263876d05920c5403185af09c2273c4e586a713fa28944e089a9141233947fe8e750f2613bc14f88430df104be2e1812e9d3f03f4625c9a51896155a72ac76d045a0c5442388010f2a3d441774e45807639125e4c52710022f22728ce9d0fd239b271ece9d1cd92efe4228b808e6719bc3994717854a1d2c43f87158e2a191438b493980763ac2399c84f0fc6119e019832f8ad2127a097c4d309aa032425984b50962131c233832f025d15fe019893885f3047c7d98033002504be7b68b4d1a420d441a7866f0a0e04bc7c386bb0e6e336c52f412f8c1634841a8834f1eda19bc2488bbf006615a424f89a7143227b43998f8900de0be417f812d025e15fc13d8279182e0a1c161457f8cde1ab474e857f09e21d2473786d11086212c13e81b707f11cce019866f0ad2127c4d38a1913da269451289bd0c1634841a8834f0a0e13cc66d8e69144e0be417f8733115a305c3568e9d0e9239bc2ab86d11086212c081827d08fe0fca60bce691d5a09ec13c8233055209aa399c4f30ad2173441d88891c9609e43a587331b9d2efe24885071d621f8c66d8e68865f032424884b10966134c263833d052a0cbc25a84671c7a146428d85070cde1db45138023024a345472a87dd024e0d94763814506aa07240f08251047a394432a8e9d0b221d2460b8bbf0f1e30a272ac1270dfe395271ec33d052a19bc2838cdb09223e240938e3d1cab394411e8e5386ca0d52728c06f1eca09dc14587e91e2219ec1cc877d0ccd38f627486ff205a1aea21bcefd12fd0cbe26380c9045a19bc26984d5096612c41a9834b024a10dc7c388a10dfe1b047f98a5e85370cbc14d823894bf01bc13b828714bd))))) (q (q (q (ReplayFast.packedGroup 6 0x1de43bb81df035d4286358867507560d0c0e68a2f0fd201bc13c82770eee1de484e8fcd0e6e1cac52b8bd30dea21f442d509d8cea219427d86faa1371fa4812509790b21ea284ac6750d621ddc2f2886509f6421c37d872b048e39320d7c5e510ca13ec0d7862d0bf1423e4908666825f124404c86b1096619d41d584b11f0e0274283812f09e600c4846c0fd124541d642c86f49247019c3b7822d024a01141a181b31236245c4918a25144627f449f89311306031404782f5054609f41ba8274825f124404c86b1096619d41d5851709623e1c04e850720ea04bc156d08909c20ab4132835aa113095c133835a825f1ac433a83ab0ede0d0c2b9812f08e2345c3fd80f50ea6216c485890d210e18d4406508790ca13ec1255085861e0fc283ac507096202742598f870d6202642488675075641d43b783431d8e3e1c24886b10cea0eac092822d08f22564512897f05ea420e1ba8a0aa103068c0da85e4a0eb1dbc1a0812e8c2b3f2c0a844498682049402281cd0ae6030c7af8164813302743b584b109663e1c263866f0892185404c80330ad2127c4d389a9143227f449a8a0d1e7613cc07e8067011e023413e8191032a066c234837907ee0fc4421830f0f313cee7f98f3a81331854224866f0d62144428b84b109663e1c04e84b50922141c2638099008a41d4279803101fa019c42789a3134a269c5118a25143224f44de8935018a155c04782a30e8a09f439d843d04e941ee1928238a0eb11242f4507381ea114204ccfb30cde1ac4263882720d20264279803101fa019c42789a7143224d4047827d071641c67f9827481333ecc337876b0d62131c49c90710ff2158c2b990730f2e1e4c1878843108e0c243a986570dea026437950738ac6421c5045071927201b47d9906b0bca13ec0da8ec70b8616fc0e381df0bf221843fb8623184541ae3c28560a0d30e3c3c1830ca0cf158c33784f3006203f4033884f134a269c4d48a25143227f44de8935141a1554046808f0f2e1e4c30e861f032209f418783bf1086418623f83faa04b0a8c751c06f04ed39860d683fa8c2b19bc25884b31f0e141c2638cdb0c292ede0ca808c8c2b1124337809d0ed61ac425884b31f0e12d424884c70bd200cc2b4849f1346288c4ab8993008a07341a2812100de05943f4827904ee0dd476082a3085e399c3db838482830a8c0a045e9896a12062489006889319bc25884b31f0e131c2408031204a213a222c449088a1cea240c615096212cc04e84c71cc20cf414a84810ff2158c164830f062a0a7c7ce85730bd2020c74783fa8bd317a470644819f0e418407a87531fc23a8c11e844508720c54400835b06c212040e38bb6a0c31354263833d052a3e1c3fb83651d8e170c2df835b01fe188c59e8251023539861a18e60a0ab065c09f4e61a062398407a90439fe63f82818c7f90ae6345c808c6a9105209942704ea381063a3c7644e61898e0a543fb8ec70b8616fc3118d1e8c2b19bc04e876b0d6212c42598f870a0e131c1a082950c29305e151827d04e927061b388248c2b336c097c03b045a049402281cd00de315417a87e904ee25fc1518a25127e2bba064c85f08fe245204ec0c9013a0d3c09784b30962141c263861510764154357874909e219b44e08cdb1d0a268c4d38a23143227d44f687150da20a8c734827d04fe3b0413949c1a0aa19b427886150e921abc25884b3025e032404e834f10761dd425a8507098e27044018b4d0c161f8c019849d1346269c5118a1913ea27b438a8e6f0da20a8c152884304fa39a41398e6d05ee19543d449c1a0aa19b42788615019202741a7812f096612d42588507098e27047308fb90a3226fc3f18a19006640424e0c615096212cc09780c9013a0d3c69083510eea124426a84d3100e2d3430589c1115a19542ef883d0a4a305a30ac0c9013a0d3c09784b30962124428384c71f0e40ec3368cdb092212cc097809d207619b427880c90962412469083510eea12d428384c7200e00cc24e89a5144a26f47dc86bb09aa134c4038a5f0e6e2d32124c6150ec90276124851b096212cc0978ea320ae1d2c289809d0a0e131c27990551d0a14043368763134e313450c861d13da201c73788cb1bc53b8e18787ae9d47092428d809d025e1dd4064833d096612c42488507098e20ec721c22d09e63a845178e69109e1abc3a489a3134e288c50c89f512fa27b438a8fe30da20a8c323827d04e60dd409282f490771dd443c887f2085092604e822d025e12cc2588507098e019c07e824920ae0114092883b0e9603f427980310aae270e77181b29077415c3ba84c711422d34403861d09e600c40098ee30aa9092604e80fd025e1dd425984b10922141c26384f30492200c403861d0aaa26fc50c89a71d0a28ba124c7750a0e2d3443c834b054a09243a48e850e2a111e4d183d3944627d21a5c4f301fa141c82482491d0a1d34625409d825e032425984b50962141c818851b20aa027482b87490d5e01ac26384f10cda0d2c7dc89bf137a286451289a713d6126424e8e6f0da21594424827d005a02c21a5c4f106960d4c3a4806b0eea131c26a84d3100e2d342248447087a03b407c810b0aae09ac4df8a19134e3a8c13941ef80d63f3c0d080aa813b07bc258812f0eea200c04e90310a3641543a485130a0e131c278866d03ee) (q (ReplayFast.packedGroup 6 0x48c11685070aca13c43368033093e268c4d289a71446289450c897d137a24d417a82f11ee63ee41ba830f0626217c23f83f5032206b407e906180ce02327ffc9bd1fef28944994fa984b602cc04c84b109663e1c04e84c70ed619ac3fc85671f5201142b981210b5627244e58a23144a255c504816102ba3a2c3cb8793067a0d140e28319108a0de423480f5089d3ea62b387f918b2281c511897d06863d125eac44b0e6e113a12dc0b3013212c42598f87096a131c12d8bd51f5212027e2c1a702a13ea607e80671f510c86092822d064205427d4c4f50a0e3a1401889a5134e289450c89bd126a3ee47b9808f1f8a09f413f833110be41825eacbd5013a02cc25884b305593dce30f8f7297ab096c0598099096212cc04e84c71f0e01142b982e1024a2f527b3c61f0c6a344a5eac4f10cda33c4016849d17aa269212dc0b3013212c42598f87013a141c263876b0ff2096a478c0f511e1096e33584f104b6158c7fe9067034e26944d48a2513fa26f45068fb90f261e5c421884b061e11fc097cf1107f502ce04c84b109663e1c04e84b50a0e131c26a84d309e219b4059812f006612744d289a7144a28644de89351ece03f4033808d1cba155c2aa81950e8a1d34309881701913d9e04c84f1098e19b425884b50966027426a84d3016604bc019849d1346288c4be89571f0e048435d8cad1e76396e1a2901299f3079c096818b061932b63b7834317692f1e0c581dc976b01bc091822d05e20bd4189837520bd251e0cb81f8825f13c47c38507025e3a1407e8067006226944d38a25143226f449a8557011e1d3413f881711ff0cc442f81010863195c3d8412f8a22145c7c38491025e401c01d85110a2e12441ac86bb00de3e247f98a0b024e04ac13b843d08620e4c143873b0bca1d9c40b885d0c56243a459c77b120104be170812f1fe6091c0b7889d8d76297a181c125045a05441878f6702b504be01d84f1039a1aec0378f89024e079c5e184fd0be61eb45e88ab901462e6c13b86cb0e562f32059c0990cda13c426984b109663e1c04e84b50922141c263876b01660cf409780330ad20a5424e89a5134e26a45128a1913fa26f449a8a0d060603f4033808f011a39742ab827d03220654760874d0d9611fc8428798860713c43368033093a26a44fe8a0d067a0a542b486bb00de0c0c7c488b31e2220ce7608278860701bc17f830304f2199c145867a8b230aac52f435f81fe396a097c0990cda13c425884b31f0e141c263812f1d0a03f44d189a51446289449e89bd0aae1d143a686bb19b60ae41af412f8d7600ec0598099096212cc7c384b50922131c2c88eb100ca3b1c022866d09e2141c07f81c71066030c0028947025e12722c8c491096a12cc04e809909a602cc01d835900de3e247f98a0b04ee04ac21e8393050e0a2c39d87870cf61642419c045067a141c07f81c71ec2030a413c2d70ecd06be000849c816702743b580990cda13c425884b31f0e141c26380b31d0a03f40338031134a269c4d48a25143227f44de8935141a155c047808d0e9a09f413f86cb03221aec0d78569032a1e6423f830f062e3b041f841af806203f466d8923104d02ce35d80b2825f26744d640b3813a131c09780b31e760d0c14a40b3825e02cc0d78f3a88933b1c126c0ff0467071c06141af813213c428884b109663e1c04e83431d8e170c0e38bcf17862f1c3c584fd0be62f42059c03b096212d42598f870a2e124405984491d6102ce25884b31f0e027428b809909e2134c26a8511068606bc33d8259046e08cc059824d09f902ce01d8cad062a3e7405985e982363b1a0d7c4b109663e1c28b81af049b173c12641af896212d404e84b31f0e02641a1812f09e2144424884fd0cce1eb401d8f870a2e124457481af00521126036824d83be3b1a0d7c5110a2e3e1c0938ff703be2274419883f0426084467d844d19f233cc45c872b1f5104be258809d09663e1c28b80990a2207341a2812f0ad206bc0f38bc6835f15a427885cf09fa33ba097c4b1096a02742598f870a2e02641a281cd09e2134c28884910bd200ec7c481270256079c5e184fd178e17342f9878717a2199c3c8867b046e2ed204cc4b109663e1c04e84910a0e131c35880990cea0eac3b7812f035e23fc07e8067068611240178123045a1594279849b134626944d38a23144a28644be89bd126a0bc417a8555061e0c4c1ba861f10b211a412649d384ae099c1ab4961934e09f450c8935011d23fe0d7849101321ac42598675075604bc091809d0ede08b42588f87098e01141a1857302c225844ac899d144a274c4bf82f105ea0c3c189837510b20a7c1fc8eed035a1fec7ff457f8fd242720d7c49101321ac42598675075604bc04e84b11f0e141c01981af09e642321afc0f50e7506be24880990d6212cc33a83ab025e0274288851709623e1c0d786670d621dbc1a1835f213a1ddc3bc85e500da0d941ad823d04ed0d7e091822d1e2615fc40088fe86b30d64129835e835f124404c86b1096619d41d5809d0686134c26a812f0a22145c2588f87096a42840d790a3035e1ac433a9094a14703fc0e381751572097c08d50958cce4254851818d1415428e03681a10722063a84ac7790eee19d435885e5212a2194843881d0f621c9c39583691da506be33a86b10cce06bc0c58a0a835f) (ReplayFast.packedGroup 6 0x27404c867f096612d42488507098e259c3b58733134626944d48a23144a27f44fa8a13132626f44a88ef11d3a39a444087c30fea1fdc0cf85cd10c218ac458890b121e1d1422b87150aae0a8c07c827b01da0dd40e28428833f259c3fb87f51cd23a74778803109e6392c0cf856907061e141cb827b19de0acc0b9835c8f0b3bc44408dd4870704840ca8e78833f3b1c0cf8fb3110239a428381030392155c2aa87450c261e14458883d1062176c185827b122a0e0c18d82a909091e1659380db1811067e7d988811cd21e0c3c288b10bca0e5413d80eb1812063c0e4819e9343025404c84b3096a131c4d089dc94b3099c0bc49dd8922259a4d0c5190fc604840358e9d12fb1fa413c8ec112d70c6462349678ef628ba499c8650f5d24a683b89fa92471dec01a8a58812b027404c84c7024a0d0c0a08094910f3c4405441418e921abc3b7822d0cfe13c43368e4112be00c401989dd13c6288c4fe89e9130639bc36882f105ea210c13e83bd061e0dd47ce83f8812b0274283814109b2025236fc29104e9136607e84f300623a7449142ad9cd2315214bc61f0b5908d6116896705e104c63b7822d1d9e1ebc3fa830f0f8e41741784095828202741a184b3096213cc04a8573055a33c472585ed1a0e344c2d080632006345a04ac14109e6146404e8343013212cc25a84910a0e131c26a8297012a3b1c26c888106b2390c3bb8779116233ec72585f50b9e34445b58131026a289c11a8cb689b31244259809d013205042838297012a3b1c26a84b509b11b2640b8ece89b33a745178e69036e0adc3bc828d04f601041c88131144d0a5e1a181250ede131c14a866f18da39a468a40958282040c26984d50062146404e8343024a1dbc04c84b30922141c2638095126642c40328e9d0522398c0db827703c20d640e480dd157102560818343098e025414b81b711020d640e48e431d3a39a43bb82791162295c5e942978cea216419887b10f5e205c2de8777114e221a0dbc2b71d3a39aa04ac103006213cc1a181250ede09f414b8199036e025444081c908b20ddc498842906fb288c4c942978cea040c42c8331052e1ec408e88170b7a1d2c3118765167506de734822d033202544988a2312fa0bd415b8e9d1ddd050604e8343096612d4258849112d6144c28c81410ae60ab481881b706fa018c0bc826709c10df67e7867500d600ec0d38fa5005202a427d86df024e423a0dbc67509b23d9c432806302f60dac3d8414192d601ac04e8099217212d40a08fcf02fb0754800414189a613544b585190a26027404c90b9068604943b784b3096a124428384c7134219d436480332162216414f817d0032050440b818d036e427484741b78cea24a20c6c06b03b606941be818e82830a7c3a5862310f60634277814120b50636814876504be05d20bec09d0ede04941a184c7092212d42598099217225ac289851909a61b2401990b1053e141c4d088590cea06dc40b808302fa13ec767892120ce06340d283f682fb0a7c42c817c836f19d4269806b0a32144c04c809d096612d424881b7215a16f485741b7853e01ac0ed80db015206dc4908a2ea16308b4189819705e2429677981368d931fa43644e578cfe1d2c68dc87b0e1d1b2628389a10cea01ac3b790b11a3613ec72b881710b63b3c3bb86c89caf18dc8564d1b9cae03e401d8675045a1c2c0d181b51002248417a897f144a26f468d90a49caf00ec33a822d015202b40d18e56a16300ec33a806b045a141c0ed80db015202b472bc1b509de200449082f512fe28944de8e57214b205c82c4e578e96188c2a949a180d61dbc116867f052a19bc3f489a10ca21ab415b8276934300ec11689df13c628944fe89bd13060bc417a830f062a0dd47ce83f11dfa188c041496b813a026485c8343096612c43f4896b0ae60ab48188e57096202644d08675013a1aa43538d1721621fec2ff885b0a4a13a437a496b813202743f490b9096a124426a84d3217642f44b58017007a3a7413b82b1054e05cc135496b8fd201bc85285251f1225ac76350bda1760d0c26382951d8d39563fb8e54a1770d0c0e380ff1d3a1fa4037827904ee10fc21c82a702362ae285cc343024a1dbc116867f0a0e22047288e9d0fd201bc62a827905ea25fc51289f7142a265438a87cb0f8610bc21387450e9615cc3fa81cd0392115c31885191f4e42de41e88b0a16b11a422850b38116066c14850b1a162203442d8914a1631d2c3fd861d1c59390633f86af09e219b4720895ea15f19d403586370492219427d8108a15b1d2c311887b049238c445386b31072199a855c37b07ed42a64068fa6926719d42798033032a02344998935144a28644de894f1a36205c42d87b1214f0c3c09b50a58cea13a427180ad0dee1bec089876510b5221e3a5862310f638c44438b409bab22c46ea457f9d3a15fa851c67f0d5e19b4711895f214327e44f0ca1913c13ea64c089969ee717b47254bd590b6092a4abc119163d096e30685250bc20772059c29104ed026604e84b30962131c7c380990166096c7b981210ae60114283856509e219b4019849f134626945118a2512ae26f40b0815d1d163ee419e8345038a20341c58bd49ee7096c059809d096212cc7c38fa90132131c3b783431ee5425642f87b0a11b1384351904aa0cf248403680289ee7))) (q (q (ReplayFast.packedGroup 6 0xc41168683024a012486184ab06ea26bc4d88a23144a268c48d8e8500261ac403290d39e0a09ea868c6bb219f3c1483250cd8d7609da865c68f048d3c1e0248f06a1930d0c0248575218f3e4425550c592ba05827bcd0590082141c2638f7921871dbc1168683024a0d0c024898705e93c060e68f009a371abc3a38d1aa183073471450bf8ef6240419e8ec70aea42f60e3815e8f931fec43d87c8a177148c02050b984fa01bc05650b18cea41aa856c0651e2602b274ac1231d2941ae74e87e90ded4166020852303653d9e3b7857506861f2a74fc77b1d9d390e24a906a9bab200c76749f59f9e02aa0d9c4b5036526ce19e830f06111efe42f87aa83671efc40b81b300821a0428384c71ece27d42b685b1094e26bc4d98a23143227a44fc80410d02141c7f188791426390a4fac1b30f7e3a7c7b38041142627d46ea4f67902e389a781c34f12c93a7e0208f0313ea3a7a0f7c06b03de074400a80ec9d3f3c0c3df88170082284c278866d0e921abc02086810a0e378c54a8e9f0b72375a74fc7b50f6e3a7c3284f038f7e205c0d98e278ef6345633a90588f7f06cc3bd80410d02141c26387bf06462d7c35787471e061c3c43d887f06f207a25afc67516bd1d7e3af88530ec924ae4958012996f28944f5493d890e35f23dfc7bf03661dec020893d09c6147c302860b1a2a201c65b4d158e9621ec713493d8f7e06cc02086810a0e131c8568843127a1abc3a3866d135601ac68a88071ece15b425389af1366288c50c89e913f22884387871304fa21fc15183829ecf1d1c35786811e061c3c43c887f069e1fb2781c6811e053456340887b1ecd1efe02086a70f7d33be4fc89e193c2194249ec1b3127a201c3bd80411a2a147c3028cee9a2b1dec020849309d23452856d0ad21621a9c3af50b1a15a21243a390af89e23792856c1b30ef619d42e18ecea14700ec0a850a18ef60ca433a909d8b86078a810c95102793b0e761897e935719b474284f704fe26ac81086d496cb01ac01d8b64a0ef19b474284f7135640843664fa580763e92833c7e9036d416e01d908101553c362b280331e19158624a8560a0633a747348eef856e3bba814c56f0f823b5c2535011832e04da801c22d06ee0cfc1764d0ba10212546854e95832e3a52094c675025140061a98a5e9ecf1c3c781c9f9143226cc6664987930e3c0c2554f0b90f61abc336874712be3a7e850870e9c4f15d4713459f824642c20d9c0410b3e284c02084d7036539e65b584dc9c1b17fc28f8d138b9618ca0d9c59f036601043408507098e201c706856d0c0a16c4253851f135e26cc2718a23143227a44fc8fe310f2344c721c90b108639ba706c59f008227d40d9859f1bab01044038c6d0e921dd42788a971a2b2dac3f14d138e921a042788de31a0e232c45f8e6f1fc634461e989e89a0f19b42788ce51dce26fc000901496d71a8c34386668b3f01045b5859f1a0d1efe3df87649a0f06cc4038b6b0eea1a9c33a80410f7e1d9482c47bf8d4e1efa5b5c04109ae16e40d988070eea01045b584e30a3e33be3058cb7969a1a1c3f14b6b808206cc4038c6d16d62f52636c4e90dfe182c28f4c178a3e177c4564b6b8e9606cc02086810a0e131c0928049095626c4512897f16d6018c27984db152e3a743438eaa96d7201c33a8775045a078c18780631002136c1768687067a1fba25ac4d7008106ce25a80410366284e35387610f7f098426d41b3896a1abc02086810a0e131c3df856d094e26c451289df03651efe25a80410f7e27d6271851f0b8e13f23dfc4b50a0e131c3df49dda0a2388a3dfc74909e2428c7208dd70f7e00140a047b38c0a1eca4d4c313033600bc09b499390f2243a4b3c85b102e242a4b0c85b121524f674e867504961bdc42b885b0fd21d2c43d84f31bce182c453488d8d4e1f8e03184da896b19d43b7822d00821a042838575024a0d0c04d89b1136a28944fe897f14360bc43e387cb061e1fd443d885b0f6112c61b9817889030e2c18641b38cda257a0cfc03103650276248901681330714227409589c613f42e385248083067c04c80410e921abc04a809d0cfe12d428384c709e219b42598481006612744d189a7144628644fa89ed1fc61c4c368888100de12c2259c4f11d3e3a120cfc519013201043a486af012a027433f84b50a0e131c278866d033e268c4d38a23143227d44f68fe30e261b44734888109630a8c13e8383871609ca0cfc66d09e23a1424e80330fc50106020809d0ae60e0c04e87f90962158c8088e0c8083067c04a809d013212cc25a84910a0e131c26a89670cde01044408345039a0a9466d8481006615a424f89a31446264c037842f1d3a1fa439c40418cde01142488507111a25841c58e9d127a005c13c80410fd12586283888d0cde0114248838b1d3a24f40158017007609e427980fd00ce258442749a1935a24ec047493d80523e2403284f3006203f442789a3134e288c50c893d126a031460b808e911b19bc02280231f6600cc2b4849f1346288c49e838b1d3a09e413d87e91e263c2a020c28d0081214e7348e9d055221061448276871f1acc3c1838f10a6223442047858ace16aa0cfc095013a067c1a28ef0833f027404c867f098e26840cf8573070639d483f8efa8e67288c5094383812a12cc4ee419f934213cc28c8513012a) (ReplayFast.packedGroup 6 0x1cdc8154901936a067c3bd8041000e0ca4480909d06a219640318055200d449e0908164a24b3b0482fc06f20bd42fe15a82ab04d520763bd831d103a078a4dac041000e067c2638507008e1a0c25589b513fa257485f89af1446268c88d912389e219b4019849ca23712d433a90590d62067c3bd80070082446c34588071d5a448681d911f8926148288dc041000e067c3bd8b5f0cea416487d908f2236138c29085ff0c16447c3a98966a23f1ac479d87e900de21f4243845b04ee29dc39a8666a23b188c22f8202a23719d4020888d20d544668808040a22f242c487874508fe03fc2ab510189c614842e38502a1471d144855035824a0d0c678c57502c12f561a1901292ff1d4c4bf470590b21c124afc6231d8d067e020905912be067c345904909ae16e24b0c75312c1067e02084d7033d25fe3588bd4833f25fc0cf4a7182460c4c538497f8082001c87a90fb09e244544bf8779068615d41ad90350c0a33c281ac3430aea0d6c2c78cf094e31dbc1168a7105e125fe0208007222a131c28380470d0612ac4d78a23134619b4278849d006600ac00289b1144a3a144af8817136a27f44ae897f0ede08b482c91012146194c39a81e3206a3d1a88ac4e309fa171c29051018ede08b432c81e3061e0d0c17850a380de011c82586a309b6018405581a7068615d4841c1c702c9257e02084d712bd35fe7ce90a292bf41644af8775100e1a2c81d8d7f2106001c0208507098e1d3429084b3092613a427184eb1e222dac26d805d00c202b2841d101008135fe02084d7210535de6bd8d7711aa35fa886c45b084d420e82c895f0d161dd400388072076443484151138d16228451651118d160cf419f910f91421faa886c8490082423c278874d0a42177c2e584e310e63794885c6a70ecd442635886750d16438e3ba8666a10719d482c86b112be1dd434588072076010400385210926199a81dc6050c162d32536cff31d69277e354882a92bf067c26380410a0e001c0238683095626c451289df135e288c4d1866d1d0a257c356806f14da3c4413c8375218529b626389a31d0a01bc283884914d92bb61bb908294e30bcc1a0908294db268c742866d13d226ec278874d19ca12742ab86d70c4600ac01980f904fa2bb248dc0fb0115067e26380410a0e001c0238683095626c4512891b033e2004861486980de09e2003d05914da1a2c02084d7000e16e4824400790d24164538866d09e21d3426385070082001c4d3832309ae40ec35187e2a07729b44f5c8070eea078a4d3cfc305f3212436b40078e9a13c433689e913d627b45118a251432245c4de89a70aa63a1424e86230002000c003802b00660be4539c3291f8929c6434905914da1a2c3ba804109ae2d7c538888f20921d4c2d8896694e3010482c8a6d0d1621a481d908f09ae201c28a851d21c643ec33a86b10eea116c2438a7314e229bc2d8910903c529c645f88d514ee1c9c5385109804a1a2c3f78b4d05ee1cdc13d508f84c2423a883c83710e544163ba8ecea2071a2c82550fd8c3a16b287bc8071d9d43b645082c10e7521a682c8a6d0d16010428384c7009221a427990ed220219b415d8e851346269c5118a19135e27b425584a90c8a15b4368874d209143b682c886909e601040248a6d0d16141c26390f71f863a144d189a7144628644d789ed095612a4322856d21da412287bc04120b243d453684d7100e1a2c3ba851d0a2a141c263867521fa438e33a86b109ae201c345877511420b045a686fd0af2136c767885710ca01cc2f281db21c521a6092804120b243ec87a8a6d09ae201c34587750a2a43dc88084f11f2a0cfc1aa87eb0fde1c9c44785b10e9a33d468e8d2509fa232c4348d26a203135c403877521f319d442c8ecea1ef0494020905921f643d453684d7100e1a2c3ba8507098e43dc2788f95067e43e41aa87eb0e4e2264447874d0f5633d487fc5f310e53e5602080490d16141c26388a10fd63e545a650f78082416487a8a6d09ae201c34587750a0e131c33a90f721fb43e40f150fb84ca099c26d50f980920494187900312fe28944d884a90ada1fbc1b08354a1ef19d435884d7100e1a2c3ba88a105821cec37e84db1d9e017403086e70dd23d2a87ac25504ae136a879c68b004e40ea878c4f1218f19b486350ef90fa1f0a876c8490e9a1b4a875c9a321cb288c4d78ccc94db29b4278866d0082141c26390c78d0601242ba84ab135e26d451189fd1346257424e800500663de6170816094db3de43bd8a6d16bf0c8c5af50a190ae21942f24741809204843a084aa94db131c283804120b2428453684d71ef23bc434180490aea0d1425589af136a288c4fe89a312ba286c427868d0c824392536d0a10082141c2638a6d0d0601240908575068a431a874c7f5102e439e43e87c4a1cb1f2c3e3887910fa1fd43a9863112c129b682c82c100d6428433a86b11ef20104341851d0a0e131c0248575095626d44fe895d21c2438c26d82670d0a1bf41d580f500421254076858f1f9e06a422f8a6ca1c7016c03080eca1c304847b850a19ef2010426b90a0a1bf002404750dd86ea26c4512891b00260194869c6bb21a5436e14886faa1b339a478280b2a11f098c26d4073804a01cc84750d7930624de4fe8936a1ab040c04850c98d0604948644f79a0b2010426385071ef2)) (q (ReplayFast.packedGroup 6 0x226c020908f09e244542f48e218076010405580711d8e148407f81c70c1a2b02480c89b089200ec4804d0b8d021abc7bf4901824a001c42583150eda010426385070a4613c488a8aed1a160bcc13e90ad13061aec037827701f2250c15c444988920a7c7ce889b21761ac40208047071a131c283908f133a13bc27c85210c1618342ff85e91f3a1eb414f803b01523b1c03281c7049a2b1c7c586231376149c74791168893001c18a88010eda04941798983109a250c003866f113642ec3588041008e131c283890109de1274001844892031fa4710891d120138864c18943008e00ec84e824d0fd2069c057489b8a0e131c0208007071a388444d84f11e0243ec87a8515024a3cbc27e85f321ce041c06d80a31f9e3e5426d81c906aa0cfc3538b9b179a1b2c5e850e79c42226c28384c70082001c2788f011f3a01ac01d88869eff3dfc2554f2f824a13c402090fb21ea2d947d280db1f2a0d5419f8f2e9f2b010408384db0d5203744508f950cc21bf2780c76d062a212c7e18aed1a1704944be82f321223a0244dc0411c42423c87d838d0d16147428a806b00761ac46858f9d053e391405484fb020e03747e780d709b61a8c37e889b1142223c3118637091a117453780289a17001c18a88010082388487d851d0a2a1db401d838d098e141c092804917920bcc4c18ed5095215b478084fb21823e64685815102da0cd412e84daa1831a2c3be889916993c060208e210d6200ec8604e21800e1db4116866f0082131c28386811c421abc7988f009c4301ac01d8e211f3a0a7c054906981ba30d2780c9b1199938860208681000e1db4263850710020c544be49878ca2260a4bec1250092261c179438d800e19bc02084c70a0e1a0c3b58a17071a00cc2b4849f1e6a38fc005800d008e249c03586ad12fa25ac6edcf0516733b0413d497d800e19bc3b580410d06131c0198569093e38fc2838f35001a249c356804700d6002c357897c94ef220453b438d942e390c1c68007008219bc26384f11672148c74689b1137226947ac849d000a2e4c79d4c698396030a5c9c0470aea3c0259cca171c860e34278804121f643d4003884b0d0619bc2838a250a2a14747e18ddb09fa17242f985f50bda163c763857518d22e4c71080a303e62ce26edce4310963e942ba90690bc6173c2ee88750b1e376a834c6830aea026c4d88cb70daa3fbc1ae834503c23cbe0e48bc2944b39bc51289b713e1390e7d98f7d1afd288e1518c34871b001c33784c70a0e288c4d889b9134a384c87384ef093a00040018449071924461a28160871b244428e84c7142e010451189b1134a001c33790e709de1274000800513723d6427d84f91f6615d42dc816102ba390c19e8345038a41a42f2838d1e5d439e020908f144626e470990e7223617a603085e8a253210c3cc511b8082011c01d8507213a1122873c9110d6200ec02090c18fd2416648e8f4b020e136a7dbc87914ef0d143e54a2380821a0c5114a298d063332488c03b142e3ecc020852321f6423c0358c351d3a1fa477880e901ba09e47a58881005202a41ca839709f612540d3891108b2121453b4a258082288e26385071999285e02084c70a0e43224cec91d015e240603084da86970d04784419f9f4612ac3248121122d001e82c8a170d1624040208007008e067c3bd84c70a0e135c4ce8807095240ec2b6852109260d2a50cc77b116638a419e90e693ab022c4ea808c942f141c2638041000e011c341899d095527f61e483cd06ea0c3c185499d9372384c003890100ce0104023819f0a0e03f44ce80c293ab09f427786f6933b03f44d889a51fee019c3bd84c71d0a00c42798b5f011a066c8604901896a24024cdc99d133526464ce899092e726744b9401393aa004a4b8c9d512e126de4ea89b68ca327f432849d793fa275a4fdc9fd13f5247e50c891e939b28644e6494f9432253a504ca19142d27965128fb693c7289450449a5944a26924c5ca2513152536512894c922f288c48b4979945225e2328c9e30ca1249e4f286508027249c009491f923e004a48bc917002530d60378e9d1869444e42487490ec621cc701510f8d2243a6261804112e93cf679e8f148287050c102489b804e226a039c07700e508d609182349f6b00cc7da40b5816a3f226bbcd77122942e687488068f9319fc3e44c57867a315a15cc2b91e093c3e78788a0821319d40844b71845a2dc2796c84b1e5940d602490348e0b19d43824b5f8ef62d7a68dc67f1a3542b613f90b8a13b019c8564f678d063d9a0f7cfcf03dd3f760929002853700fc14d47178a1a1c5a5dfc66b177d20ee440883a988303fc6204f1d9f963c72058c03101610d860938fdc81cb0d840724b5b8a662d6a739c0491ce53da61528f6885e708b41794e75899e39d277bc0471ded0bb611682ec85e308b417842ef845a0bba17ac22d05e926be7b689aea0931aec88950458d164122797c1271e5d350601d8d408947128c0204e7d867e39f2261c491098525d624889749c93124472444bf892212fa276c49309d9130624884c0897b124425e4f879f923e1a815c9b91eb205924dac3230ef6078a4d7c68b069e443a480c901136a4164345819f0ef6201c81d911b0082001c0238507098e448c2909115211e268c24984e914462dac4d784a90ada2d3482490451142) (ReplayFast.packedGroup 6 0x15d425689b113723b544d289e31eb2286c545865d0cbe1a1434791411272012c72689111366210c4238eec922319bc35887f70ea61bdc277849d000a244483dc2c11f6f03d47684a8b8aea1dac35886831c862a2c42387531f6e413a545c76b0cde2a2c2b187f90f252a2e341876b0aea431c33784c91f6605bc83d8665092a29fc5418a8b1366163c53d87f70c4e14b454250c78d621d4482786ab10f21fd43e0507b80d624e4027804b0d6200ec89e8e4d20f52a2e2ba86b1092a2a0c545858f0dce181c8274f798992390c27890c71ef144e60e582009ef313c40c084c90d06390c7e18575095a26c476a8cb714363de445983290ef60cf40f187af0fea210c73f87c69ef326947218fc300d619b44258f791ffa1aec782865f0d0a1a3c0b789390096297a7bcc6bb227106062648e431f66194c32a86570cb245047bc86710cee44f42858e8d1b2a26c476a89e3143619d43b586830aea4524423878b0ea61f0443c8180a29319d43b586570cd2367c4d986e10fee06047dbcfb701e944f603589390096013c135875522793de62648e4309e23de4863c50b218e451e2788d851096367c8a2c5f309fa177c43a4f798cd21a0c7218575095a26c44dc89a51eb212740028f791f8619543298669109644e28a1c2cf058545067d9831b06ca0c2289fc2ab04ed342e266850914fa342a89ec2af0e7926ce3b587c713661e5289cccb70dae3c143a2873ca26f3c143a151338eda0c54876caed05e5285e40082f2896b1a2c87641a3800e01042638507034612d450b8049033d2ede0818bb69bb739a4514cec10522240674e8278833f19bc0188569093e268c7d184ab095219f432386810d0615b47b68901033e1aec0338a28833f19bc2b4849f033e268a514c0651bb512d625a8a171f66068c0038041098e141c51484f71d0a268c6288fa313da44cc89c8047095644dc341827f1eda44ee7be8cbca273141c2638041000e068c50b8a2922663a1462889ed13463e8c27b82bb009244de25584a90cfa1a0c740856d1eda21146bb51339d0a268c7d18681199928a628384c70346285c514913722663cbc003866f19b544de0d18a290082011c26385070d0612ac4dc8e13226d31a603380fb18d144de02391359d8e08ce03380fb046544ce85d8a28a2633a74144828d225f3ecc1c5912d868e3b7c186831b0cba09ac158827b21d700741234a29942e3ecc0d180070cde0104263850721d61ac442789a3135a3e8c4c88a291e5e3db43458049095215b47828e6904f609dc6bb8ec104fa211c22d89fd225706647634a29898e001c33781a3109e268c7d180410a0e28a27a9c681009215d42558ef11daa0d144408f52942f010426b8a16a24303ec0ee81cb158126ae42589aaa237007413d511580ce0314764c0fb1d8d285e0d18a17045a001c33784c7024a1b0250bca1721d6068c01880070cde0104263850709e6213c4d189ad18a23e8c4f69115057608b42638049024a12ac49586451d02019436888431096211435d8f0504ee09ec3a2888f07a23b2288ac4c7000e19bc0d190eb109e268c83e89ad006244540205117911e1cea88ac6b10eda08b4024812512560194782827704f60a441ba831505e517a63b683150bd143ae2638041000e19bc0d1850720d1439e13e8276a13b3a747349046a0d31a04875884ea0b33a143578e3f124d411e15b827aa00f04941a182f08347010426b81a29f2b011c2b88e329f0b158c341856f0ff23e14255446d95da3c047a8846c9e031db418a884b0f313bf650391290df12896400846c871b1abc38c41a3944a131c003866f034600cc2b4849f18a227b44d18fa3071a010428380491e6a12a426f86450d0215b42248f6d1aee3966422874d1cb135de44785271699289626380070cde068c0198569093e268c7d1838d0082141c512804712b63cd425484df0c8e19246bb4e2182460c5c179892b06ea019478982789aef15b4358866f006615a424f89ad024211244958f6d00ca3c4c4808832944b131c003866f034600cc2b4849f135a24b44d18fa3071a010428380491e6a12a426f86470d0215b435884491eda240414f899d144a006c02e8cb396d6136a512c06b098e001c33781a3006615a424f89a5137a0e34020850701523bf408380dd1f9e188c26d888f0df926760908cb2920319bc0198569093e21345068319070a1e643fa8847208d11260908c4e834724041c684491c86267485d8f2f0d1601047b690f521f6423c27891150346388403084db00aa1aa48909006933b240402084491c860e347b690fb211e148c34586b11e5e068c3f4899d09f214842e1903a834707340d181a701fe06ec2428459157a018408d49018892390c1c68007008243ec8478901109613c451285151e5e3c0427e85f30bda05b476385c309b6121422c86a71aed3c060358fa5090a11640e48bdd14ce039c49c4a2580821a045124901920241a4035803b0fd202a2526c18b03c1240678084f90082423c87d84491c86069c52681a70346010484790fb00d61124721838d1eda147435889011e5f1a2c45089af0b6e3d8a526c06b0082147c61a8ef10c1a03a424284590392293449c4f0188923ecc01d87e9008241647a5866320712406242845903920784526893916d6012c26d489b869e3c6a2f4c8470f2911264808f9d0892)))) (q (q (q (ReplayFast.packedGroup 6 0x39ae7828e6aa34311640e4810303f1467e30481e0a33b0734060519b869e0e2c78d51998d623ab275cc03109e63ae4427519785463c528cac68b11421ac41608742a31f0b4c2424a19a2e2016434180490aea463c26584ad13623b544d28a1b1d0a19d43bd832903c61ebc3fa8a1910b5464e19e816902be0d740e281cd047a013c8c8ce6901ed463e8b88059231e3b1c3bd88b31c52116413f816f06ba09441278485054201fa8c7d1710aea0ca43bd867503c61fd440b8ec71f660ca43bd830b06ea22cc19e845f1c5228640e4887d143e266c214518d895a3b5c77d518b927626b28c4c66f006212844d6884d127628343cb8793077a0efc04951878992213a768c7f710f23b428c2c38b23071aec7f9827aa303278c50a50998cde128484c8798a2ff21ec3e0517d808e142c26489eea2f739b413c8375084d45ce1a281c922e63bea845d08b093d45c602c84c922e145e635d8eb6a2ef12bc7bb80c2a2eb21e42145173943a3c7c0af51718aea012434184ad136226948b7c66f109d45b61228053098145ae34884c0a2d31aec825874322cf19e433990bea2cb13c46c84e3f9c7e27c20f2c84b0f2506ee0f285d703750c6e18d832504d5457e35d905ea2bb19c43a886aaa29f1bac37786aaa1e3071c1a2845903ca43c455c836315793cae340850909923cac24c5147932227ca8a0c9ed0da139fe2438d509cf721345068c5113da212c73f8798961f3db47d9831b1a420c22479cf2909590606423879281bf0d140e4816480b300ec7d98e4303023db48a080df11660ca419e834f06a205440c881a708b20724479817b00b224640af900512d2187c0fe48f3900e05b40f186530caa196433c867304d6405c52f82a900aa23ca06fc0df0ac62c3c6a08e7b228b14342678d949cf706047b6914101be2c3c34884c11c86158c26791450e0639ec3fe86710f12369a8a2c84b09e236a48a28d86a04f13bc7fe4b0f81be158c2658d950a162c3a7bcc8370bde21aa587c0df0ac6132c5408d9503023db48a0806b127215c4025817b1f9e3e9458784ef1ffa26944e5853b0b4d037e0c080df15431a4447940df81be390c7bc804901be3b1c01d8aa1038e288c7c2c50f09922bbc62fcf7712b52a8603580df03023b1c7b691411c8614242648a7f1b2a24e4025804f1542117c551c74b1a92457c6cd4aa18a4e36743c78cc1064a214c13586870ce21d6c35540df83021a2c06f88f392aa12f206fc1811f663b1c01d8f6d2282390c47980df11fb1324285914681bf390c7d9803b03023db48a08ec711e6212c7e180df10ee132422f8c5f0702354206fc68b111e149c4d781c908b2132427888fd0eb212145328d5117b6351c06f85f31f1a13f247ec459209e1cfc33182af01be12145ed48f38e06211c47e88f2953321ac5f448fd88be132428580ff1a9206a458648f389921c0c22f86b10d1623cc3aa848f14ca35443708eac91e71c0c22f86b10d1612d439e84890392299406f8bda8e071ac43458753111e413a0c0c03b1f6606048a7870311660ca41b28151034e12440bd804d1f11238633a81e30f5e1fd4421885b10f6117c31087c91f0a2382381d14f0ae623cc33f8e430cde1dac2b187f9204e1abc4258793140e1ccc2d18ffb15322a94551887b0e0623f45505027a29e06042b988f31a8212447218fb3204e1fe42b1876b0cde00ec0d38151061e1e5c50789d1099e16aa8a7c8f303023504763915d06521dec170914f038e1d242869165102e17043b186231bf145960f187ab0ca6210c25e8e6f0ada458e4f4900502bd45861c58278a2bb06047218d4111e619fc337876b229e3b1c425915ca2bf0b6c247515d8d5e01142868e6f13d23e2c2d180110499453e47981811a823b1c2488e43204f071c0228a2300763ecc2868aef128601bc3f48e9d202e09e4775899906ea22041a28459085123ce0c0803b1f663f24260804d229e23cc4598329204e0542479d14f1c8619bc3b585630ff223cc425879322b728348acc84d22af13c480748f3a29e06047e488f2939b27344a048f38d621fe42b184cf1b4e36544118753209e369447985391b45455632a8742a29f453c0c0c0490301454e2849151899229fa8a7cfc90982014c25e8d410af63b1c0b78e4301fe43c479d514d8d621d4c07a904ea1e3071c22c834503ca0d745e08ab905b212127a9c06b01dd239e26587490a1213c430f8ee68303239c7a990f10301452e4ae91499daa12ba856c4ef215943c628484c921e1239e01d8fb31ea60ca40a881a703221dec721867503c61ebc421885b08be239a89eced70959239e3fa88b3067a239a7a9c1811ea63de472150c791be3e165048a349ef3142426491469ea71dac0c086830a1213247c284ab186a01bc3f48e9d04f23b1c4dc82a30716384c1af8f5295170b0407949d98d7621a24d9c34502bd21de43b85cd10dd197e782873c830313240c08f790d62197c2858e8d14fe36544dc8e131366158c45983290ef60eac1b281e30f5e1a14415885a93673b1c358803b038e093457789119e26409232fcf790302390c01d8fb30cbe22cc194877b067a078c3d781510fea210c42d8191034e117c473c62309921a0c2ba84ad136226e47d18ed5134a3d644b98a311436058410188e70f8e00142a489d88cbf19bc0358f79030213243418e431f66) (ReplayFast.packedGroup 6 0x1f1c3e5878b036e0adc3838709192e1bc464551d58ff2401c1a18f25142a1f1a88ace9d00b20a448ea91e923b6143c0238067045a049401891cf122e25044d183a7222947a61488e69036e016462a91d50eda049419f82f5130621343379186874f19bc1d351e7899a1b8a8f2c3410d0204942ba91d794ee417417a51d585223a7402c876d23ae475434884bd098215b400e8043024a09e41ba837b23c7073419f91e182ca477e79382f4a3bb210c37d51d5a3ae475402c51db85460a948ecc37b04e9475e14880590eda014473481b7098212fc62a867d0d2215b41a088810f962854792812505e9421617a82f106ea421279ecf3d0795475628684d8831f074c0c751d38cde133c36051d18eda15b401d83430641473e018891ea2ab194c8aa51cd81ea1cfa8e5c37505e547260b6826aa38b020c8e246118afa18428e3c1c701814716293890ea38715b40b24f239e4626128e0c0f901e546d633783150eda1e645038a0d20fa2134512849ea2c713bc07c80aea1df268c0d74f2d93063bae76a84ac9dd31fdc87743a78ac6132c24f41818d62465478a80470546461c28580fd13463e2c0624059874e1dec7148059030222cc8b691b880b33ecc1d3877b06520c2c775805911660cf40c08491161e1a441a784bd098215b43f287d9009a01440e68ec122d21abc77488430f553ba613f84f70cda458c36a43a79dd601641d386af1dd246d479651bf892246f60288a269e5b3ba48de87f90ae60e9c33f876b1dd619ac7d98f7d1d823b7c19e8efb142a3cb44f185630f2546f67748eeb074e1abc02c8f6d225e46d613f884b0cd600c427b85630daa44ee71f84a09dd301647758ee904fe212c1d38181154219fc3b586af0cd600c427b86d513d227c42d18fd7002244ac0494ee983022a847758059225e197425e84c1002a3ba402843a79dd6060402c8fc90d763a242608067003a014c8c281cd227646d41d38fb31efa3b0476f91b986ca0d728dac0591dd619ac0c08e891f9212f42608015003a44ec774827f109646140e6804309ee00c403380fd011e24c449a8fd71f1631444f880c3093a14d436b4ee980ce13dc774513b83023a247e484c1003a46140e6805900ce1aec7758f6d154244bc1d3c27f109619ac01884f70ac612844d189ad18a239ec1be893b13da0c3c04986d71cfa0e9c3a28a86a25f3ecc89d4ee9806215b47d98f7d1e423b267648ee89dd706042488fb31dd622cc194877b0cea0c2c89791731c5228bc1cb8689236a133c8dc8367105646028dcc8810cea1e9c42d87fb11523712499c675126546d6775877b1c5244bc0c088b322da19d440e835ca303216c3d751738cea12447e486b1075544be775877b030243c62488691145d3bae8b9818100b246e43b58eeb0ac615cc3fc84f31cea46244d180670e663a247438ef111023fea775ce9d23721dac02c803122e643c427991b507163bc4033804501fa1434897801d1dd609ec13e82a3011e0314898cf8b126144be8b9866f23721dac87891b507163a740c084911f66130425f86530cba1a242b685770af60c2c1878325230246f4898875d02da44ba8dec38b1d3a005c8de5131871e3a74758807900f6179443086f502da44c28dac05909e606040188881068a46d4021805100ce03f428681cd054a031449f89431fee2664046842d074210ba8dac181068a19fc25f856d236946f613c80392261460633f876b0fee211c43d879523021f02878c1811d3a46e48b980591f923a2425e84c10ada15ec00e8053230a0d1487891bb8e8a1d4c3fb884710fa116c86387c4a1e303f439e80d521e23b1a8dcc66f0302124402c8b0f15421a442608043009a014c028919b1d3a073475686710cee09ac1448ecd0556133c8c9c50d13dd45ce7d981811efa3b041488e9d061609e432e801d098145c64ca842e9dd305440c88fcb011a071c774815e997b071c07d80c083033ecc0c08f7d22e21dec65e47d78fb21f5c3e98571150636d441d91089e5b3ecc7be8ec11dbe0cf477d8a1d1e3e0c2c33091731d6e3cb485e8fcaa2e73ecc7be8ec11dbe0cf477d8a1d1e3e45cc8c951b789963a128d8c5731df545c68b891b0a36b29dc8d9ca1d1e3e46328d8c181235f3df47d98f6d197946367638d4d8392057a543d04f0e7a21e4151842e94331a0c79080492319263e7098a1e8fcf072422e84288303016450c818100921f9c13f84f7131e15c42658e85134631447d189ed0dc612b474088492349263e02c84f70cda3ecc7b6832911660d3c40387ab1086263a3f3ca19030222cc1a78329161e3db433a918f0ae2132c8d5845b1d3a1f9c6cb8a831a9a4424243850f10a51f9e22d87e50fce1f647558a8914ca2a3445e848705b62a1a8d6c4cb0ae20124279861d1fce442424a8a83150a17f42c351ab8cea200c8d4c85b0f4d463e40381e2974311640ee81cb17d2463c5d051a7899a142c6cf51998cd609fc0188563099613dc73d849e93fb1a2c8cc41819432016402489fd0ae206028d2c50b0a121a2c8d0c6bb111e44da0c0c0310cde158c265849f134621347d18a0d095a1914323868113561c0c3fe8180931f3b1c0cc898e93fb13248d0498f84fe3db422c89fd131e24dc83680910daa1b5c07d86ad0d5e1d148d1c68b0cbd468602c912b0cde28648cd8059109e26b44b991a11d8d)) (q (ReplayFast.packedGroup 6 0x1f2c50d8a151daa3c940054a039d3a06042488a03242f1a447554a03830200c442c833100b215cc90f80670ede08b409283431406485a913c84d0936489627790daa44729fc884400b85ea002c256522189e6126a90fc18110b219d4198846d0cba1eba90ec12502c1486e0358f9d00761dd419f911111420b0440288030e7e1d9c08582d7015143164eb90c4a3c30114092822d0062473c49589bf1372478290cc4912211485e022812512ba260c6878e3305ea3f2c1ba83f4a42b224c5cb48e789961a04336874909e214244738f431f7211fa764c6910979343e022812523f238cc23448fd8eea1eba383c69108db0144260418180b206043838d0f08da23f409283150d761db47348f0504f60dd417989851e3e485481a868a88db11b402c81810e0e343c35d876d024a28648ff833f1d92073490b803b00de3c447ce902504f202a41ba80f905ea260c4a1850b018d485e19f8049024a08b403380312417275c8ccc95d202541be19f8125045a48348fc806500de482c4ae4ec98d161aec335876d1cd23c1413b827b0e861cf413e8f1106ea223c3a284f705ea21148378982943301242ba8343241e48340328023002e01bc27b803123c60c3c764446d9a1e1c1c0c0866b00b2158c50c831523323c042368a0d109a0e9a50ccd0f0e0e060450c8058a413455c79492109433132c35d876d024a01242b88a1923fe0cfc9048e691e0a09dc13d8ea506ea268c83e82f4a42b0c54092921523fe0ddc19f8fdd130a41f478f8989202647fc35d8f051f861d0c040888ea42b1aec3b686830aea401c4c18f251daa285404d8f6710f21d0c2858f04a427204c1aa5211808e133428584a8a27f1aec142913ea41f049435d8e691e0a480c13d833f1e9b0dd479ecf4d05e9343e38386bb030201643b68fc91d1212f4260856d003a010c6878aa10686483418a884b240a401c7f9918320fa3c9413b83751312281c5188a1504fa3cf2906c1250d7608b490191f912ba256479282f506ea09e47888067241700c44eb4d0f9f921304021801d097a15b474486bb0ac648247f9918323fe480c3a183930686212c07a843d10de343a904d1f9240f45644ae52059fba3c9c8fc520386f6460a8ffc6bb1fe63c528fcc12523f11c1e0c0805923fe1c1a900c56d095d47fe357876d045a19ac02491d4a3fb0a8c75a51d58d0214242648f7ea3a315b42e250e78d5e1d2465d86d10546439a768c1c502c9322e0928ef48e7301bc01d87390e161afc35e90808e0f1c1c34884c100a22a842b191448e0f0164383812500de0604357866b0eda08b433f83430ca2260c50d900705ea0c541ba8f111f3a09cc13c91fb0cb6011425e84c1003e4742383c1810d5e19ac02c876d045a13dc0188707134627a42508563154219fc3288983200e1e447374707845a168c33e84c1008601440928067122d0d2e03386af01fa14343a484f50da20d2c4f8802d1fae023a1a5c0fd16363b946e4418180b21c1c6458ed123aa0c540c08c3505563fcc1a5870308b613242858d4919820da4243434b8696260c76a91e989923a328e9c1251725060602c8c8b0e0e3b44033866f23d2474c0c051e980b21db43838c8b23aa0c540188ed100ce011c8f1c22d024a47a28f0c4cb09e603f42858e8d1f8e1c0a8eace9d0e0e0a448388c8b00b23b44023876d024a0cfc0e691d3007601bc8128c5505ea142c21b8aeea3a701643838c8b1da20734337917ca0e30dec8384ed19d3a39a4782827704f609f41488375062a1db409282f320fa3c944c48a1523a61a0c2ba83431ece3b443e351d38e06020478a4c8b8e0e01643b68fc91d1212f4260856d19161fa402c876d0e0e3a247e484c1097a15b46458291062a0494021822d00ce474c5509007006247528e9c0590e0e474c7444c8b824a010c00e8e9d1d9a09e47f9837523c51c260e691e08e0f016464583150e0e3a7438487e900de09e41ba876d0d0214248fac4c912f9322e3838e9d0e121fa40378279186a0a8c01d8f9d06f602a428484c91916011c0e68f8499173f3c06c81c917dd1c1e74e87090fd201bc13c83750cde30d415180590eda08b409291f5062a0bcc4c18f25142a26546458aa10cfe0d0c32891fb0e0e22040e6842e8e0f10fc21c84411d8e071c5e98707178947ee33f8051056e12fc8fbc56d14ed322e02c83151d3a1fa40378279186a47dc64551f580b21c240928e9d0fd201bc13c8375186a0a8c3b6837b23ea0cfc55082f50cfe22047928a15132a29dc217856d039a014425f51f7862a158c1ba866f0eda049402282f31306261483e884d1e3e281c3cc879710861fd43fc8691097a15b48fb91f9839a0cfc0b251f7887211043f586570df6409e26790269917016402884c10cfa322c34851f589223a743f4806f04f20dd461a803b0eda3e74722837b015213bc16784cf1ffa268c83e91f3237e405c02982c2a3e7047c8f8c33f05e91c2638491ef8cde41a2886c87f221915e62bc857d0bc941a628484c920d147b634084cb074e47ae4d18fa3222b01242b884ac8e13016488a83150eda08b438480670062474c5508125008a47a680391d5802626128e9c22d024a474a64bc9171261322e3b6857323a91c2602c9115062a014426084bf0cfa1a442b680310cde1db41169007068613cc4c18f25109a194450a84a114ee) (ReplayFast.packedGroup 6 0x4c214dc18100b208b4018829b1406019c1d28aa10eea201c023812513ae27944ae893f22fe444480991fea2ff011c2879134a1af1fd40f14eef895e3b5c3e04ed99db212ba1d2c0590ede280c033829b0062002c1168125068601148f189d7122e260c498912b05ea0e942798092940701640c0800b140628647448e871ddd3cb63b78125009215d479682f49ddf39a435d8f0504f60dd43b78125068601242ba82f513063b5426484ac94070a6c005805914062a8477790c580921a0401884c909e6142425589b11e4a269477c849ca08f07540794eef8536280c5508181100e01243408775099213cc2848d85095626c44d28e850cea06dc3788ece9407002c02c876f1dde280c74e904706ee4792823c76f1cd20adc092834304f60dd477ac2f5130a3c7c81a4eef9d0e01643b7800b08da014409283430cb612fc279856d1dde0ddc8eb4eef9cd20adc07b827b04ee03c40ea837504fa03e40cc82f51d43435c0484ccd8cda461a48dc2f511fb41743e546158992142466642e588b210aa14dc03100b20a6c26582e500ce23f402c861505ca019c8f0829a8c2b0a6c26582e50c2a256a172c2e50302002c02c891b14331a2c3ba8e6923fe1aec782827b04ee1cf43a182d71132295c07b8021145e412c33c82a092370a6c34084cb00b204942b88049222a26c44dc89a51eb246dc77a8853030219d414d80490ae201640928e6905ca1dd415b81b7051a3dc407b80210096013c5178687235a09ac401885b11cf0cb43d442e5853615cc34184cb05ca011c256861580b200c4033880913710b9614d8059099600c400582e50d061dbc11681250686012488a89b11e4a279417a834b80ca0dd41bb918285cb0a6c2b980590d061dbc2658125068644544d88ed51cd218547928a1b1d3a0bd453b8eee85370604005849105361dd43488707098201341728a2f1d4209fc1a542e580b21c1c0228691097a15b40338125006208b44eb895d23f247fa14dc03100b20b94187829b00ce0ba63b7804523c50a6e236865d0ca63a2474382e5061e15cc02c876f030204941a1900702623c9414d8a150202216a172c2e505d116ee033819912350ba60c0846d0ca619743d781e3053611b4344818110b60dcc41541018ff645fa005c18100b20cc400582e900763e746bf816f003e008c0b688e70cda16ec50c8775100e463c3d581010caa19e433990471e2242fc13b50479e221c2c13c84ef208e0dea7e8c4c90c463f9a50cc66d045a1dbc81a868312ba19443578a188b77130425f86530cba16ec0f148e7801606041988ec70cea216447387af0f621dd440b85bb0b82132431185751b590ba60c0800b00b200c417490c515421dd440380471fa213dc8f591ff2222019c1168125241547ae1988775231e19a440387ab1fa2019c578880913e54316174803100160164033822d024a0d0c02289e512b241be23c8ec691cf0604005833110b219d43d7865d0f6216ec25e42e98302002c19882e90cda13dc73488e715421dd4403918f0f56040432a8cb9208e3c1413d905987be09da823c6af0d022bc43a389e907a621fc38882a31cda0f7c13d4cb99cd20dec82348e785d213dc00580590ede239c50c8a039d0e01644b1c76f0cda08b43578f3112b240d2473ce8700b21dbc0c0866d066208b4744846d0d5e194c32e85a30f5e27a457842e98302002c19880590cea21643d887af0fea201c40b865d0ed23a1c23682e9001e019414881b718aa0d0443e82f520ba1f0a174c18100160cc433a88590f5e1da43d888070fea00c402c822d024a01241a185751256287c3e3400b83020cc402c800b05d2258c65c8a03008e132c2b888e723fe41bc8fc86471dd73bac4ae48e7808e3e7426586af12b626c47d18cb71376239a501ccb912c6060417484cb001601640378f111f3a00ec0548fcf0c3e1c2c27780f9024a01242b88a0313723e8c7ac89bb02c215743a4921a99730ba40058059006246dc4d68cb900ce2022687c06703223f2c07d808c99730ba400591b713463e8c2658a0300b12bc64218b8110bd280e88a80490ae2191c340920e92c70ba4265800b0cda0164116876f0ae61a0c30a806f12c6011c25689b11e621abc837920292c7016400582e90ae6132c3b7812500920d0c0a0920e8c2b1a0c26591eb236d0ba60c0833100b208b417486910e0e049426084bd002a007c2b68d7f008a00c403389e512b238cc30a42e9801619b402c822d0ede15cc174806f1e223e74092834312c6011490686af0cfe19444ae89831a1e42124b1ce89099e050247ece85135a20261168125008a24aa174c00b05360b9603380310ae60164116812506860114862429b80b21dbc336822d1d0e3a2426790588017060419880591d3a19d442c82910dea1bec3a284ef05ca00ec61a806f1f3a0a6c168827907f602a4267837b01f20ba4005877512c63f44402880915e2123408890be801715cc341800b1dee142c7d189bb0aad0ba674e81810922485c02c8e9d05220b94037827906f60cfc092818110b20dd41988f9d07f61dbc2b9921f05ea3c9c68742e5830219d442c833111fa060450184cb006219d442c829106620164116876f0ae61a0c005804700ce12b44d88ed513ca286c3d887f50f8e0d0417282e906f632e2005c6830ede3a7473481b704ee31541a08f051102))) (q (q (ReplayFast.packedGroup 6 0x24449890051dc740d48bc4d318e9a15d443d86af0a121c3c633cf4f01352f0600a801701dd2e067b6830c95470de47b6830695170a440db4a878fee1dac3e04a2186461dec3d749dba0a2395a4e3cf671f5640d24b1c6751d9d221677181368c4313241c2461b88da163632d8cb887531fec50e873313a228c42d488dd0ace210c044429b80d63f3c07741b58e8a1bd202cc181075206d434582e70db622140238ec700b2223c8228b970ada0cf490889b91eb2163202cc00b0c36212444282e70db6188402c829b036a2bb428584f1234e34d46c2883721fd23a632382f4910b0ea4173800b00b20a6c0da8fcf110a1dca473cc6709f922163458f051a163d1c079889914ad1dce0ea8a8a8db70a6c17381a7001601640da8aed07521a2c0c087750076124474484c1097a011400e804d00a615b435d91ff20960cfc0e691f90cf219cc7ae8997150e05a47ab826a8c370b9c0da83a90302486430d862189963b1a30dc61b030206d41d492190a16488a30dc1b50d620ea43818181243219d414d82e7034e1a2c3ba803b001601ac7d28fcf232a02a422d84c905321bc4375856b209e121c47488e685cf0ea40da868b0016060402c861b05ce223c5cb8621154247fc26486da8c4306d40c083a905ce1a2c4478b970c36002c02c8621099647fc36dc1cb08b206ec7d7877117b518860da818107520b9c345888f172e1dd40058491098201348ff916908b20d8c44242e783021b6c336861b0016016414d81b515da0ea4345877508be21241738aa1100e44440238125038e056c4ae89591eba41b4792899705ea1aec8ff864b150e12240dd874517b62f8424b86cc85cf002c36d884908be016414d81b515da18843b98489110a132c17348858c36072c1d481b50d160164260833f037601347d88bc08ee706d41d491fe8db706d40c083a92432132400583a9036a1c0c22f81810ad612248ff461b836a0ea434591a1001606d430d83a90e0e016414d8aed23fe1224424845f0992188c173cd511a620b9c6a7461b87521c1c0da818100161c0c8ca845f091213242b544898912097c245456b94ca44220dac1b51d8e06d41d4861b038e2a8428784c90db615ac0dd8bee8c3706d4763861b0016116402c81b507520cfc4b18aa1099214243a48d491b36338c16d877186c6121230dc1b51d8e15ac4b14617856e03c22b5c6af030219b41d481b5154201243408059045a132428484f10e9247546ca8fd11dce1dc43b988930c2e186c6d0856b110a276c4e34963875206040da880715421dd414d86751d9e216c26485090e961b6c6cd86e71f491b6e0c083a90eea06d440386751d9e216c005845f231e0cb455084c90a122a8a175c459034d0b9e2f79106836b01640da833f05ce132c3408571009244544dc8f5924390b9e02c81b5067e06041d4877509221c1c34882eb145d06d602c81250536002c17381b50996143c4ad89b1137232dc7ac8f95034e2e1436d87398d5e19b427887491cde0f0436846db8536002c4008a231a6a31fc3f4843318ba0ed46a4458d8ae2487402c41b585ce06041d484910d22130425e801d0b06163419e921507520a6c01d8181099e14343a5861d1b3636643b186331fca3aac0da86db0e1516362c682e70536133c28682eb19c634d4511843918fd16361d48691097a16042c182e703020a6c00588010cda1ce419e92150b1a27c482684cf0a1a13c47dc47398536200417582e68b1b20044248a21170209f4277873885d719b41d48691097a15b40228059024a08b4267850d09e21d246c2802d093a268c4d29005122e26f40b280b70aad0b9e02c812507520a6c38384cb0d0215c40249115136226e47ac8f7105d648742c682e705360ea43838181099601ac01d91530a1234d4660832d02960514014804b02f63f3c079826d0151163602c829b07521c1c2b880490d02132c88a89b11e4a26e47ac82eb024a0bcc187858c8ba30adc079458d8d02060426591151f462724024857107521dd42c686750f5e078c42d87f521f90bae092822d100219b43578f3105d605821d4c3a90016016414d8aed0ede04941a182f5130a3c7c81a800b00b20a6c576876f024a0d0c17a89851e3e174402281011f9212f42b690831d8d0ea62e8810100b21dbc092834307520bd44c28f1f20dd0ea602c8343024a19fc3b7829b001608b4400866d0d5e19442d1898313d20bc41d48e6e8ba31744005805912c60ddc77ac88106823a1c3b7812523ca0bd40288f25097e28542b687ca92c7258c2e8ce89099217424b1ce8703020a6c02c896308da0144796856d097d258e1a181250ede258c4008ef49e5b0d0c092876f045a194c32d865d02623cb417a89831e4a28543e5887b10b63cf633686af0ca13cb61ba82b71ec91c2609280450e11342e35d913691c31ac43a9904e8203133c08088e10ba1280e7e484c091c3002c02c829b15da15cc3b781250686011479e45d18016016414d8aed1d0e3a241d2c3431e5904060c083a50ba204ac3bc81008b1b19b468541018302133c2b981010a1a365c02c876f053600ec0058125068601142c6814119c60c848b6835b034e0cb447043a58202143426785731b2e01641a1858b19c645b41b2835a820319fc0c084cf0ae601643b7829b024a0d0c0a0867510020bd47968f2508da285432e810110b6) (ReplayFast.packedGroup 6 0x3dd44d289f920de38f48d54929806619bc2b48fbe8f930cac90e844b07521f244948881099214243a48d350d8a23e46cd4929865648741d48ce30f9122be8c584a08bb7176c45548a98ed60d1477447c98656376a362c4c90a123682223c8af0baa22a21d4c32b08963a24383846d00a212fc7438653234e111c8d387c900a212fc23686530e0e3a1c744832b0896469c1d484478ada13c4223885f1441111e02c85690d890ea6225832b1d121c1c743846d0cb6469c223806b00a212fc2b690c706461d1c35786890cba194c02c83a9068a46e491543a991020d141d444478cda13dc7348ec104f209ec13e82a3088d1b1602c80330cde1dac25089a30e6629da1e7c033099615947d68f0686570f3c195862f80d6434223ec06b0d5a433a195c32b1e7a1c1c362844b1a221a0402c84c920de14243a48d351346366c23e88f91f461d846d084a70d0e15b441d43d9925210aa1e7c32b1e7a1c1c36280590246112c27b83cf07b20f7442f8803111e11fc48786310c5e13242b285051b0d0f7615d868b09ee19b43ba906f0e9a31444f686d71cd23c1489f90d30d76210c39e82770ece0f5c33988050f510f6634584f7032a39a4782913f21a61aec685873d04ee0f441ee888f07be11741ec889716e90f3e1958f3d0e0e112c1e78d1108fe34d6357868100b2132483790ff0a121d244d18d4907a6103c3874d119e7a1c1c1958ce38e8e132428487631b350f3e79e870706560f3c02c4c4b9cda45ec494c9290e2104e60198565236e0e7409c44478d5e1d1c43f86d11a221c421ecc775006648cc4a8884d236e43da1e7c4f7099241bc28481030e92312a195cf3d0e0e1b14225867510b2111c035829f079e1ac438186f50eaa132419581ad1f9e02a400d91088657216433a877508ba15ac246837106561ea21e7c447053e01ac36288590cea3cf43ba870708960f3c0d68fcf01520cfc00a80f118aa13242848d3519c608f41aa80e506ce1ea21e7c44b088e394414f806b0d8a216433a8f3d0eea1c1c74e885318aa1bd48a983cf145e1ea4343876510050f3e26485091a6a31fc1ec83cf170a35240f881eb161a03645f744478d8a216433a8f3d0eea1c1c02c8e9d088e489c4c144478d8a3cf433a88590e0e3a74734829104ee3c1437a8745054647c432586410d0214248c384470e2547c602c81231cd2112c62a91f0a44f489c87b523d804a442291ac30f05d948ce3ba81951109433678290cc9e7b3cf4225876f1d0e0164091822d246648d4906923ba42e48e64c19237909a41ba91ac66d0d5e194450d857514ed48ce2258e691d3a0a4462a82771dea3c125dbc033176d489e01984cb0aca489a79ec44b06821dbc7438059024608b47448051097e22042b687cb1436285479292171cd23cf462a46c580b2112c3628707067e132414a52318992127a362c059062e1db42b4866f045a00cc2258e8706823d1414a898320fa21343288a0709421e6436284c9234d48be83e82f2a45b21f43fd87c4a45742e40f152298e66272290fc7531219487676090d2a4370dbc24652178ede0d0417a520f8ace04f2906c37521a739a4869520b9f520bd28f5c68522b92d5e7348f0501ed28e67938f4484071a943b241fd9472080c0fe80f916ad28e64b68971129e28e4442884311c5431e440874708ba1fdc42290c7150d479640b85c4a3c70a4474e86faa3c317c431a51d78a4e17126eac7751ba9475613e8278a3831e443664fd382423f4a71ec87f0e961c541488e3ca3730d1450d8a1d13f63c7c7b5815f054646b60e280f68f933a243a4870708960d1402884bf0ada11b434486950cba194c44080590ec60ea42bd88af0f9238146e18537168d469e236865b0e0e3a242258e69052209e41ba8ef51d81463e73480ee8f931d2c22583451102043c3b291b91a510ea63a5861d07521f2289dc733129543fe837844719753cb634085090955259602481211ce605740ad856d0aea0cf44b2461ba0fa3d12225cfdb1e5a020c02c844b03aa2a2c30d82b706f6420c02484510d02224c2ba88f2a1fb133c6c3444b80b200bc7968083032a2a2c33684f70c3639a465c82b706f609cc32a86610d5a048413e913b0896071487e8fb521fd112e02480f30896114407c833d112602442ba901ba03624c289dc66d1086217c36a8569227545fe3a481031f2945a63b785a2a26f048409c4bb789e62eda883c65d0ca6159487fc5690d9143f60e28049024204e475d894b067a40148708e730ada15d44b24f2d9fb6186c02c8f2d03aa2a2c15b80f301f213d43a684c920de26944de85570a12420e73492029e5b3cb47ed4fb58aca3ed2837c4c922452e061a783791701414609b830f03c5319e340850918ce32ea7edc2b71d693f461bc83230ef60c2a7d8c66b0d993eae3b3873c91e7132447991229e5b3cb402c8195005e2a2c30d812100920adc7d581c51cd232e48ff837b04e6196c33086ad0e8e09f433684f70da227a44f69005129e4384739815b027215b419e8569100e1fba7d5c2b723822a2c7348cb9056e47fc1bd82730d5a1d1c13e8f958cda13dc7ed86d09e5b0adc02c8195005e186c09080490aea3cb407990e112b225347348cb906f604dc90180f10cc20c3c43d801f138e0c2a796c61b00b23a1c7968a8a9ee313dc0484f2d81f2065427a8d310576)) (q (ReplayFast.packedGroup 6 0x126a29bc02122110c760138e89099201640248121063a1ac473d832b033639ac2798e691e0a14dc04880f901e203cc01081c522123a1c1a285751dd6059229bc059004e3a24019832b09e6214c2648049063a39ec33a8931126a3e8c83e8c51230e126c31e8ef90aca12b440e85750e0627f422d848714c90c7601391951d0e0b0483d8e89065601640248575099212b44d889b91fee3d644b990e101e603e417e8fcf09e6066c7f4809085fb065c88e40279d2e009c02c80331cf619d419585e70ef60bf422d885b07b20c744a58fa307a61ccc30a8e9d186a1fa40da88de863b0cac22d8059024239ec18e83b302790f662b286c8863b216c3bd8675025a016217ece970bce009c728806b1cf619d4195805905fa06440cb8fcf1d3a30d43f4827901520dd41cb803d006e2f040e281d707b2216c29b831d23e114de42d86750a6d1b1642d8675061e14de8d587a711020d1440b857302c50bf674b85e7004e01ac02c8e7b0cea0cac0868e9d0afe1fa413c839505fa005402880a90a1213240de82191a910bf674b85e7004e01ac74e87e904f20e541cb8375186a39ec2bf8675021a394402c803301de2d740e281d707b2216c29b86fb063a0c9c17e84f923e2179401b84951f110f6661d887f07b222b4215864b0d8a265c50490ce87b321fc3a583d8987719f4340846c96bb39ec33a8e97004e043403580ef0bce0cac02c8e9d0afe1fa413c839503c206f430484bf0a1213245c245e78656016418983771dea3f7438381fd93063b5430a410d80b2048403580331cf60cac07c8fcf039207e44b4896d1f46253c91586151d2a44dc09b87070ef6159418781fd0127205c0f14027865601640198e9709e6066c7348e7b218a1dec33a85e7004e116c42d810d025a252c4a88fa3200a0df449b922b01e203bc15181c5012618543838881068a10ba30ac6810c29237e151870723f6192c7b5409380b2066c2798033073e0ffc0498e99001215b491384be8a6f216c02c81210ef619d48d587a70fea205c8dc913b1109043673d832b08b6216c02c819b10a63a74734877b0cea03e4086812d12a224dc048827d0dea1d6c3d78277056630ea096c1211109009e2f3832b00b200cc74b84f3033639a4096870700a212fc7438881068a009c2b681c511be03c4151842d132e26647ae8a0918a227ec49b8e9923f60234320864b109e14dc38c48df840e08441098b7316ee14cc5bd412d9d3a01640cd84f30a1213246c28b851a9217d410e822121a21bac5ae40278bce0cac02c80331d2e066c4298e9d1cd2431473d867501ee03bc15182b301f20434013837504da04b486b837d11be216c37a875b1876429a86bc121246504b619580591d2e3a7473490c51cf60c3c096837d11be429e8d58edb91022df61a2917a91bf0df41e9832b10fe1d2c8868715068a3b6a096c30f024200cc279819b0ef624c44a58a3101220ef433a888510b621fc3a590d711bd009e02c8121065600cc279819b1d3a39a413c827d012224d44a790a70656016474b819b1cd23a7413c828d10a639ec862877b0cea0c2c1838027025a28bc1fe836306ce1e9c42d886503822df22f3c05906563a5c0cd8853218a39ec0dc84590bce0c3c8c0848916f943168628e96a467252c09b50c586560ddc8628ef50e0d3a5e1958059036e3bc484e82b704fa1fa41ba84f303363a6c498894b01223a5c07c9046a457010c028922789923cb28c0c77b0cea46020fec74b0c4621ec0fe4e9b8656016418981211f4641f417986470ede18543834b7d8e963a6c5be51f190a63a7473482770dea0acc3ad826aa37322041a285730f893b6e28487069d370cac3b282670d32121c236850916ed179e090819b005e040c22c81c903f2179c09b4e7b80b215a40198e9b0cd60cac18c84f11db612844d68e7b024224b47e191b9027d473602780f08ba33f3c2e84ecb8c623b2a8d3c7491f7d462e4968a108ba307542e84e9b80b20cac18c80330cde15a474d8e890992127c4d6892d024204f287bce871d4315d42564e9b80b215a433780331d423a6c19583191db63f3c3f48121231604fc0c880af09de12844d18733234e43da76dc0590ad219bc019832b063213cc0cd84a1135a24b476d51b983223a6c7e780590ad219bc019832b063209f41e080af09de42643b58707234f0124795518b80b215a4337803312962544399884d246243da8a9c8790f9539ae13e8e6aa1ef1c1c02884bf1d0e1dac8fb50d183860702852d0a51fb9433e8fd87069d433a6c02c81d5006619bc2b48ea11f9e0a6c3b9804300a21a0428490c789923cd2750c32b1fd201640cd8e9b03aa0c6415b8ef1213a0484079876d06ea03e42798ea105e53fa613e81b69d370cac02c831902423a6c7e9c4c9188d3efe3a2874d23990cde1b583368f9315d43e44e9b80b20484195819706323a24383846d00a212fc743876b0cb615b43e48033026e252c3998a771d6d1f260909007068626142cf8f1f1fd1112e01984cb1d350ea6265911486570cac3e483a900b2112c671921c8faf0c8c7b688590cea43cc3d483090fae201a79ec56d1aed3ba619e81649b37048402489169a6b19bc0198569093e26b44b9892d134640140908049039226743468c4704020cf407c8461196134460248fd299c71324340850912520c8c0248f2d1362) (ReplayFast.packedGroup 6 0x346c0c7838b04de32b20c7c0590ad201bc0138f650cb6195433086bf0d7a12f426083d90ada15ec2bb801f10ba3a2c2f281a1031d074e02c80b708da05e415180270d5e1d24278809303b201bc336850d04e6221c1c584bd0626074c4aa86c9845a19fc3b789871d2d05e605b84f10cda1d2435780270a1a016487f817904fa1b444f489ed07a6314438991230cfe133c5504179816e024c1d1805921fe009c357874909e20764037866d0a1a221c260804d04f20e2c116831302f22a8433f8cad0ede261a1d1c05921fe009c278866d00661d24357850d0caa19840e98aa10cfe1c4c4fc89f718a232dc2508e6f0ad2210c42486c883b30114090806701fa0e8a049c0931e2202dc02c80330126009c8fe806f21fe19b43a486af0a1a221c2608015003e20b400881d3154219fc38989f913ee2784799876f1fa1074e02c84cf0aca3652049c0b709e219b402c80330e921abc013850d008a048403380fd03b2074c049827d1483023c7ec86d0934f15dc2f248878cb6221c1538276910f1d2432d86910d1209dc13c8761071610e41a18d00905b1d2435780270a1a011402c812103a603e407f87a7835a1d060378886874700bc13f8e5d12623f5c4f886d106d7190c48b4093804e024c8ed801d0cb613020e9c0c50ee63c5c32489ff0e2502de013850d00b2074c1b583a30fd2009c02c850d03a60dac1d18a230e821e9c4d38065016e3a7461a8279071610fc21c8bef178a132441649a780b2009c28681d306d60e8c3a08033008a04840ec89170026252c4c2806f1d3a09e41c58cad1e1a2a8246fc85b02591e9e02c8033004e01140908b0d15ba1dcc26484cf00ca2a8474e8279071610e41a18aea874700cc022812100ce03f4279819b1482325c046436b83a60164013850d07461fa401380590a1a074c1d18a2301f200cc02281210e821dcc0328e9d186a0a9c13c838b086610e418987a706d6132430a8d4918ba26c41da894d026d0dae02c8313022205e410b88df15420d0c66c83b5188505e602c84cf19820dac0bc48df970a2d84416c4cf06862a823d3c05f02351d0611683c980de3a748b043a381f200cc022812100ce13cc0cd808d12623e2c48b80c5045a292c54782a31d3a0e2c2fa901d04f5074e02c8033004e1434022812107920e8c511829f0f4e03fc23481ad105a02bc27c84fb2066074c0ec85d180ca17420ecc0590066009c2868681099229f43a041d3804e016425f89a703b2074c2f288df0aed269e0138059045616d446fc56522891e9e52085d100ca1dce30b80c487470f2402c8033004e1434022812100ce03f42798a41123e24d45db808f08d209f41d143c987920a7c03785d08c2f247c4a045d186f624021e4c0f9004e04642348291074713cc013806700b200cc286804502420e8c00e8023079224c4503808d032217445c08809137218548b545d18a1a13641bc8fd107ee07e433785690ed644a21e4cf8b018a3a748ed43a3812603144a0891f045a28a2195c121241d07e6187831706f20fc2049c2a306f609ca013c32b03f20164049819b032e3f3c3b98e890092009c03581911cf613c4336906f0992268c6288fa3200a41f44f68f051df203c4079877b21ee00540e2868b015639cc40383a3111e45547c688e687471d344d341f983f20cac02c80930336065c7e7806b004e1ce41d18e3f20dd07e619580590126066c0cb85d0812701641958e7b004e237c0498e891f86185c0fc920d0092048483784c9134626b47d1900520fa24b44c88ef90ef643dc3458971100e3c1407981c50792116c6bb888f0ada3ba43f543c987920f0c4218849061e223c8aa87a692e300cc0908ea892cb15b4383c68b1aed07e607c8fcf08b2072483781f912e626b230bc0930582185c07981c5004e19b41608e89065601642788fbf20de268c628900513da269c4b2461781260b0419580271f863a2446f80591f9e13c47df80330cda41bc4d68c51125a27b474a8fef0da1043609083132149024e04988df00d6009c02c810d074611b68378f290c290e8e01384f10e9230ec357832b0e0e11b40288881068a196c07880ef054607141d18f6b04fa2804625899b073f0e7c217410d8126237c013832b00b203e47e78459039204340fc865312da2f042364093812613c40134093804e1abc46f806b1cf60cac02c87490cda3a6c36889e913da27c47d1894f12e21854915846d0ca6185c019812101f23f3c89b81371d2a0bf42b2830f0ef6024a74dc02700b209f415b827704e6196c1ba838b08da3a6c4d1906e9f2b10b4215833d06ea0c3277cc1210626400a77ac33f05d933c6024834519e139ae16a82a09433048c189837705e5237e73580270656016473d88df1d1201247348f050d7609dc77a80f120de13244d18fa320fa286487b868b1d7a1cf433c82d70541286618e8a189deb13d407c8e5d126a2f06628906e91bf39ac01384f5065609fc35787491cd22f0407c866d0da227a47d183d30e66185491588df01e11b4e2fa81c087471abc4408f6b068a27dc5008cb713361b4c21683a3085d39ae01384f50656016415b8d851cba24c483e8e6b23fe45e4775c3131d2f1dbc8034e6b856e36145e0c0270d5e1d245e04d8581f2040c8234bc18656009c13f8f94863b048c1bb9216804f009c18e8b5d9e0a30d22f3c4ef07b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1da41ba8ec10f6f0cfc17740b18c6211642df86270c56184c92390db00d602c42488051249a19fc3b5888107123f8c4fc89f718a226045048cb723ee392432d87b71cde2d941a287c296cb19ac3c584f1006612823dbc03b127200a476591f2871349343b58e7b0a2601ac14f8fcd13f226046ed8e9d04f23b2c1a082ef176a0e241878f991afd02c62df92470c2618ac318862721b601ac73d84590d02147c27484e316ca0a7c72284c90cde02c42b486f90df63cdc48288f70ada369c6d587b724892d96340845924a203e45b28bc113f2493a928c68124a649447f15253881e32ec928c9ff209a492a86dce7b08b2040c4ee86810a3e13a427190db0e9213d42ac89bb07a6493e65d840f1fc5436e86d92258cd2132427987ff230d27760818e7b0a2649343b5888113ba3f344fc89ff141241348fb8e490ca6196c9278745244a15628fbc67f23ed493e3298e5e9f9b49344408e691d3a0a4473682790e2a3f343a285770dea194c72449dd8e9213d44ee8558a49b25544bd52478c621164313861301fe0a941af8f8b1c2626ec500924d248e493c3a484f50ab1493e08c80b50a4a138c2f084f3224149362918cbb00d1491e31882a506be3e2c4dd80ff0c26492c31380b5248e138c292524b8e9249262788558a48f18c4152835f1c2628044a08f5d08b2189c05a829f0a4a1be427587451c8a1c542058f6ea2733e2c4b486132271491632986571699490e7348278a4833ecc18d830aa27b1a0c0248575095a3e3c06f5065854601bc35d906497cf1a0c0248575068a44f43e54be197ce2f843c58be8a47f046c16782dd0e7d48d613e884b0789119e263866f109e119c721502f8ca640ba919c3230ef61eaa915c1bb243f3a242d88f86a41f157c2c28774936707144d981d4a3f700bc0cd80fd0119162e1878e97065114162e985d90b11140628285cb0a0105260a4858aa3570c2c11e835d087146062e385d309f945d623f8fcb045545c6159824683cb19ac0f250ad8d9e42b4366516b89ae12428b4c6690ac61e5a24ac4950b0e1242182c563060a3ff28b0c563060a39d246bc76d024a0bcc7ee88d6a2bf47841045155805e310a238c4710b85451619f8f08a277417474b4f779eee12a289bc76b11021f0288ecf890052139c281510d8cfa19fc82550ff8d0212ba779cef3027543de29686cc93eb06b44fa50f188b645d280ec76d203943b66a68fa4a1af3c4438550cf86ea0ddc8af50c58d161fba853cf2d1eea27e465d87e8a14b17842905047830e18340f35007910219fc3b783410f9623f450d89fb1c4528663b783411432401a80ecf09200f3b2c17a5003854a031a7ecc56d0ae615c48874f8d839a01140ae4f299842300c29f8bf69dd321e477f4ecb86ea417a4a3c459128d229645088a50b113b263358f011ea244ca75fce8f01060fca754c3430ede1f1a74dc205041602aa74ac76105ae0b740564a178626285a749c6a70ec2098426e4e7381ea020c747921e98bb3f248744b85862643b2586c6830b4529f634085a292f71a443d1c05121d117ae116812512550e7e3d08d58858b143c4ad8f4f0e290a0e3ba90f0833b1ac48274069804e02d4287804701260a9402c839f161a0a7c01984c919c631744ad8a7d024626c44dc8f7513ca384c4fc806906be1c5c23f81ad1d1e35245c28d9f058a17ac141819d0f4625ea586c067005e011c152850f097e24fc6218ce2873f009c05a8093073e016225fc0671d7d0e7e28781211ce62e4a137cec10dbd02d625f8027012607340228ab3054a01641378aa111020d141cf80b50196031c1af806f1e2603e474e827906ea10bc4cc89fb0e2e3b2c38a40b580b2024c01382a5039a12fc1378aa111020d145598045073e04844a089431eba26640b2842f0ada0dd40378c35016a12f2362cf2522e10e7e0178067033603f4065893f12863fdc4cc808b073e10b2137c4bf004e024c0e6804500b2048455982a503a609bc7e0895d12b240144fd8943129a3c9438b80cb018e3be403280671e2603e474e8279161a15941ba866f0d8a04f225fc027012601640908ab31ce6009c04981cd008a01640908ab3054a09bc550834502ca3dbc2b684bf003a3a4c06580c700ce3c4c07c81ad20653a4e4408943133210bc62a8a2884df009c0228059024209ba739c1cd008a0a944ae895913f6250c792871701960d7c747847f00ca019c7898d95035a0fec62a833f24692ace28680268373066c07d81b9156536560328a2899b3315438448fd824631541a0876f11fa485a629c4c920de3ca44ad43c98fd20f22625ce9d0522476a621c22d0246279261dc22d22d121a63f4886897df0a7c4174b618cda2c3413e85650cda00cc090894b13d23a4c4b84b0d8aca00cc4a589a312e212840c884ef015d2a3e8e7894094970c4c17443f189ee019c019804502422a3c046819107ee0fc4421830f05d2292c1914a8f8cda00cc49889351fae245c62889f1045a12842b48af106460fca525c5690ed64262443c319026d20b640385c4831f019c0178045032a03ec0c7823282f301140bc823284df05740e9c56d0ae63b220c7d131011905e64a08f5d1d1502de74e837b18a5024e01380590a1a02dc3578749006619b4278809303b205e4151846d03a609f436889e913da0f4c802907d18a2448c25084cf1542) (q (ReplayFast.packedGroup 6 0x65c18c83c281d3040c2798554801716fc3c88e7b01d21454744800b0c5613240de84f109fa351c48389091206363c6c68d910f1a212c3658cbf07c6316a0dec5bf0f2203a47448e7b03d6002c318862b0d621d4c0de8b5c871301ac532893901ce07245ed41bd8992184c0818e4b244a13cc37989031a8d03a62df87911cf607ac00586270c6218ac3098405084e06f47d980e911f62424481896f249a350444081031c9613cc42991bf07122c9a4b7c51f0992124c27184e909d61bcc37c896f020648924b7ce511272010c85340e992de147c264849309c613ac6a384f31ca224e40748c7292df3ecc6a081031c9613cc42991bf15fe0e2601c811c837b109c309862b0c62189c2df800b03d61e444b7924d071222040cb88530ad227746b78b791162178c0de49dd8ad20c6447d848506d233224b7c1eb0d0224a6264892890c719bc2b480332461109e309862b0c62189c2df800b03d61e442028e7b084e147c27484eb12de218c4ff89f7209a32dc55848638c2618c42df800b03d61e443158627080a109c73d851f09d213ac2f085df0d021abc3a4870f0e26108c431884b10ea0784615890917d125be34086af0e9219ac4b7870f0e2639b420c886304fa065c18c884b0786451c367496f978227e2431c2a31671109e926876b1d0e22047f189f913ee282465b91f71c92196c7378843109627748924405845a1db4431833f080a26144f889ff1e12109c33586af156226ec53e8854884f39ec1c4866f0a3e41a427184eb1c891016092840487133a3c4ee8388880b4134431833f0eda39ec55d849100a2144c734840505ea109c62a86bd12de3e6480b4405957649344408e871cf6144c4c1840513f60c547f18e8f1f992aee4db8614884f1db417a901d12de3152202c9b7209a218c3b6822d130601d479289fb20da2654558866f080a18549268e870682220408a8e690e0231542134405957613bc279806b1ca239141bb81c908092aee2ac855302061324728924d11021c52558c7490d5e25bc03584f10ab203e4554c03b0cd61b34368884b04fa3e74054496f8206492a431c317024625bc431898492df0cfc7a24863925e15a4019813c90ab49343dbc8811c4510162028fa905e51e460f5800b0c62184c07f81cb0f6e0a943c8835e8f6f18c40e580ff03d6002c313862b0c2601143db81ff10aa031c061806f0546003c35d8c3504ee3d94425827d050e0dd435a8397072a21d40ee8ba1159a099408d46b5862a1ad48994855801618c407f913883ff072c0cc8c6903fe250c4b747b7808a072c07f87b70f2231a2407c04523f11ede0e580ff034a1e467c589690401101619f842487df1aec89243df839603fc100896912da3e2c4a78c69018606940078003032e221a0f5c5bf03d5002e2df800b03d7141c013850d0a163f242da84bc801718c422c85bf0016210c747866b07de07ac1ef84f10ad200cc25089a318a23e2c4f68e6f034a3a242648d86834b03fc0e59065018d01b603681a521ad0f7e0f5863108b2002c74785bf0c4e18ac27e85690bc2138c01381cb03ba302a0f5c3ef0c6211640058e8f11da21542df86270c56184c0c081eb09c613f20f5c4591f3a00ec42184f107be07c40f5812f0f2241941af8f8b1376155426489a721ad0f7e22c8b8d082210145a88b6f01c20f7c38543ef8c6211640058e8f0cd623b447588430b7e189c315880f07de06040e487b687df13d4081845908ae2aa45588abb158a036c06e80d110c60f841f78272958b13d45908aaf164e1d241f083ef080a0aec5684abb8206072c08c8ac1224205fc5574ab18206009c08c8b1a9553040c28185e109c601f401381191561203e318845900163a3c33588430b7e07ac0ca81810f6f13d431881030c261404097879122fa04649158ac08f233a242648b0b01b62fb2097ce6f101e492a058d0d30d763c1482c400b8c6216fc313862b0c2602c4097800b1cf614543db8aa90cd613d428184c9189a364453c86c30f212ade62891869553040c22c8753244a397a3dbc6130c62189c2df80b1025e002c22c862e8f2319ac26484f109fa1e443b58683161a43bc7bf479188ae149c447890d1b261cac2078c7c8cf71db418fc3170f21002e22c845701fe072c005906506be25047c5898112d23c4418f867b07ed1e4609182f2863f116422b8ec1063e0c5c1878f9d07f50fb63a986f9099213bc2aa431f86ea1e44760400b839603fc08c831f03ba05fc2f0852100160654558431f89922afa097c0b10c62184c90f922b01fe072c022812f046604644a08f8b159a26047ae8969063e2adc1f6867b0f6d222e3b6812505e11ede55b845908ae0fdc5548375032a3df43c8c76d0f6d0fb60e5845907da0f5c5548abb032a0ffc23c81251ef90c7e3c88ac4825f02c490f8631039603fc22c84570c2641941af8f8b12d20c7c187812f0cf706440fd431f8c6202c490f845920ca0d7c4a0898108ae189c315831f0ea61704486888f1116269c74b8a28863f18c4058921f08b241941af8f8b137625044c081cb01fe48ac7e484570b7e18ac30984f10ab21d1435d8bff121a413c40f85270a222d9427e867b1d2e0c7c5dd4bff89e20d7c4a08f5d0396223c5ff84fd0a22002c1a28f6e97ff2ffc39b8ba4934f0074038806d134e31725b2c06f1e223f24248904b04f2) (ReplayFast.packedGroup 6 0x314449689ed02761b44041827d0b3d01f601980730ad219bc00586270c6218ac3da807d1296268c24f84a1098e13cc049852509d201c43f483c904f20c5c091905506f501f60dc80831d1e0dec1488e9d07ee417c731807c837341f43da85690ffe04640dc47ff87921db43dfc123142d1ed63da894b20fa2a2c778909d06321db409191ca8f6b15a409d8a8a8b3f04844ce81f9027904ee18c81970275136633684f1094104a637a86fb0e8a13bc2ac40738c62184c03981290a12132407489bb1f461852094c63100e6040c40b800b0c56184c279859f0cea216c76787b1205e1dd43bd830f10aa136474b8051130643a47cf85b10ab2024c3a28e4b0251167e01888170cda1abc3c8885f11fe48cc817859f12dd1e46357819904fe45fa039c073102e002c315879100860034022924d0f7e024c28987b50b6a43a23dac67f205e12e442188eb10b639bc33684f10e921abc27e89e91bae378c3da85a28f7f01cc3c88043102e131c00385b10ffe25d43dbc85b205d1e463db86af00e6205c00586270c62184c33687ff098e23ec3c886530cba40bc34881e31086217c1878e6f0d9227b4194894f006640423c8c0930a0e23ec278866d0d5e1d2440b87910066241c4b7867f0b3e1efc1878323032e04dc4a5895107a63e7c83687130ab21b4415180ff04fa01ac1c147bf83c61eac32a8843025e03fc75b459f920e1dbc1a186c90b3e0c3c3df496f92aa415a483c6570ed21dd43bd83430d92167c18790948f23024c28388fb09e219b43578749092200ec3e4822d0f2203fc483924b0ed21dd44dd867f0b451e46116924d1d0e0b843b781150b463d644dd87910ab1241e3a481c70a4a1784274807109c6077c3338c030ce63a5247dc121024a1f223ffc4f10cda1d2440b861311ee21543ff8553000a40544df48f78cda1abc329865d205e1a440f18843061e39bc36489ed065223b662891228fff13c43a488170016184c42a8553137e1ffc628833d22460b8490a48558016141c286809300a216c487447ff89e219b43578749137626fc4de907d18a232dc8918e6f0da223fc1de83ad05da1f263bd8e288f6f01cc40b86310c2619d442d902f0f623b3c18787750ef60d0c0928e97130626147cf8f1f0f221f2426380070b621edc4ba850d00a11f26318815b038e16d472447b78ab615543a284ef02511e4607f8051213e43a2039c8170c2601cc3ba80491a2a0f8e26486810a1213c43a48ee680e7132434085090c2601cc1f1842789e21d240d243e3902e142433a885b0f62432419440738992205c318861300e619d442d8ecf0cc2109c3a283e309de21c2213c8170cea216c767877b0ed219843d8830f0dea1f2414f43e38d02142430981a580923b9a039c4c90a1213c483787491879002e00588170c6201cc28381a50a1214340138051249a16c444090e9205e217c475885b11da240c22c87491af906960398507001618c430981a507c6487c07f81cb068a0b9c7b78959200a3c944b4894703f6065435d8cad22490b9e31885bf05cd0f8e03985070a16096e2df802683d7217c91941a58a0e41142d889550a16009a039c00b03d6132412d807312aa4112039c63103d6131c264825b1d12072c07f807309e20d141f18f6f031e2574802894312d2251c0d243e383d6132412d83450c62131c74481cb01fe48ac03984f10016205c31582e70a2213f45e18ac106b204643bd8e43065211643d5890317b9096e03984f10cda07ac26484c70c6218ac30987490d5e096c44083e31c460b9c4ff89f7209a32dc92586d101f2040c07f827d007601ac28984fd0159096e00588170c4e18c43ba924d12aa1a445508b4d0396149412d88f709c6300a1f1c4f10cda00cc1f184a11102388c4fc89ff13ee3d748268cb7249639bc07f8843220e39240e483450ada057a1f1c9a3134a0f4c4de924b01fe2152039c1eb0992131c00588170c4e18c4315867510b6109c3c8902f1d9e0f8c33087750ef601cc724856d200d1e463d88ecf061e0cc4194877508b20ddc7ee833f03922204365cf25132a10a2213c85b0cea3bb47449173039601147898125067e3d8412641eb8016205c318861303d6109c33a885b0f623b3c187833106521da43ba834106ee0bbc4c189fb1f3e03a40da87e91dd9109e00586310c2619b427884270f6e154c3a4921f0f22268c24e80050002072489e9045111e1a2c2b68b970d960cf481547918c2618c421384f10f6e154c3a4921f00920f4c7d186130c62109c00587908f6f184c318842709e219b400589bb137e3e8c1e98c51093a00043c8c79109be1b2a3c8c9770f6e487a365c775249a489c79e84a8884f13c433680ff039615544dd89bf1f16314424e80010006030a0f5c6310c2607ac07f842709e21ffc89144278c6207ac00588170cea216c1f1cecf0f621da43ba877b061e048c1a082f1130a3c7c7b741eb8016205c318861303d619d442d83e3084e3b3c3d887690ef60c3c091834105e2260c4fd8f9f01d206d672888810e2a3a743f481b4884f002c0f5885b0cea205c88243e3801607ac42d8675102e18c4309921f220a0f8c4dc8f5919950f8e34184ab00120f8c5ae44058c7e12721f1cbb71ffe03a20f5c00b0c62184c27891231346269480289bd0aa61d2490f81eb199641120f5c56d1a2106f613e829f241a))) (q (q (ReplayFast.packedGroup 6 0x2a3c0e380ff049a0304283919683033fcc61a407d9d8e0036006862900fa06040edc8a10d1626bc2d98f62830300cc45086b1008a08b40c084c912aa317429b866f0ad20c5c3b682fd0fea1e5c50381db14210bf63b683170ad200cc3f6833d046906060c088a10d621a2c0228295100e1dd45a689550a1640dc88f9222852b08b4019866f0ad21db424f89a3135a076e83e8e208303228434584c70b6216f479787ed169a0cf414a877480fb1ac4345807d0a0e142c2488955221e2a8426984d50a6e131c2de81791eda3ab4862867706921d54155873c82f30cfc14a407d801a18a400585bf039a0484022807d0ada25540ae895d1daa13240c6407d8d16011403e85370cea1dd462e904b092614848a8407d839a048403e833f1472056a03ec1cd0d621a2c7b6866f0ad201f44a08997006a03f43f4912513b2409422d8375084a10ac19e8ee880fb00cc0908c511eba253c24f9013027a13241878e7d221d00d606180c700ce2442006c0450016184c07f81c7001a11741008969200a1a34745833d067e15b47b690c50b7a201c1f983de801b0484358868b008a228400685070a1625548878aa11ec614dc2638c4e801b071c07f800d04660602006c1c701fe002c30989411f163d746f7896913763a2c7b782fd03f608042b6833d0322065422b8eff053e195c3b48775025207e4421866f0ad21e62005c00b001a076c3a9904903b601f4005800d01ea18c4309803501fe05e4091838f1f923f848a681c706860a8c2838f7b08f10e3e091822d008a03fc3a986b10a160e3c0ca802f244a019c64b89d4871f142c3b7812323d226c47d18f251376285c747829f07d905e600680350c62076c03e800b01ea410c285857502f23cea01ac00d03b61d4c358807d001603d431386310c56487c160907b0d06189439d85070a2a197425a838f006a04840248575013626c44dc898b1eb20584870833d1da6115418484570106240c1ba830f032e11ac77644b5a0f6141c3418575206a0b9e7c7809a83b7002c00682e7243e16fc0ed8e87004e141c2ba809b13723d6477141db801a0b9c2df80270a2a002c16085b501ea189c31585270d1635dc86086ff096a1dfc2f2890903b60e4422842e789e200342da807d001618c4309858d200a3e2c17383f30b3e13247e4818f1ede315c1a18f3a8b3f011407f8555138a25cc07f81c7049a07ec032819724050b9e2c68f8b00fa002c00680f50c62184c263804501fe448c0d189ad134a24ec4c889bd05ce15742cf8fbf0546471a2c6c07d1346163426391228b1b26ec4d1863101fe16d403e800b001a03d430983f30ab21d142c680830d86205c42f890c8d8700cc2b484d88c4b194c312458d81fe24c417380f51312065c2c646258caa1cea2c6c74520923fcc35d8f3b00de1cec13b822d06261dbc0918b8515da16322cfc745001e004403290491fe61aec79d92030e7609dc189876f170a2bb40cb858d8cfa09f41e580750d861b1c08a43f38a0e142c7e484bc85cf06540179060831b15b4312407d8b6a0034173807d0a2a18ac1f984fd09e219b490f84c90346141c00580f50c4e184c6c485750a4e41143458d7721821dfc37f84b51f3217943a288eb189a3644425818c87e7003403e921f0992002c17385070c62184c3588753096a01244bb8fa3137603a4833407d8b6a01f20a7ce671d2e24e203ec00d00163fcc03e413b82de09aa03ec6130c62189c005800d05ce01f402280ff0a0e03d409d814f0d621d4c7f0873b0a42194c27186f71e2609320a7c6310016003417385070c2618ac03e80ff0276053c02284f107e63f242888c5d046613f402680f50d761cec4758e471d6a212c59243f389923e6c8f4414f808a205c47f824d04660b8400784791e7625643b78aed1e4a0bd209dc50701ea25047c58f75137647a47e48fe109e215643a28ff880fb011407f850701ea149c3458f030fda1bfc092833d038e01f439d87450ea613c4804855880fb0cf409280450a0e0a8c7b080c680e70c3c74b400d80e6002c318861300fa04ec0a7800c83731dac3b689551e050036006876b0eda466a006c1b90f223a740cc803109e6040c33783f31d6e466c28681c700ce19fc046893112763e2c4e280c70186156400687010b450fce0dc8791033213cc08183150b1a3fa41f980908b1b00c4279810300ce02341f9c93120fa0f8a0dcc3f30eda06e21f9cd41079203fc286884b025d06e6337831507c6260c0dc924d20ce1abc36441b981fe071c0dc43e3824a3a5c178869112aa315a0dcc50d1f3e250c92581819446031a0a7c07d00e619bc00584c90c2a26c44d29187029e127427890670a4616fc0c0414f80e619bc0058615136226948c38f250276184c00083e3144a0f2209dc1b900fa01cc337800b0c62184c1f9813b1f463e2c30a814f01fe071c06391fd00ce0114061414f86f6493484e8cb90ed619fc35786610b4608b478c413b810619bc4d1813b230e053a09dc9bb126204ec925810301fe3f6a09dc37b01063a3c1488e9d027613cc82f43f380161424286858d10a9053e7ce814e837300c403e800b0c62184c0dc85070b7e024a0dccf9d0106053e788837b1fb6417c1fb80ff1d3a210c097413b86f60fcc1fb8f9d029e051c68791be80fb01cc337800b0c6215a4019807d09e21d2435784d9135a) (ReplayFast.packedGroup 6 0x487c90685c1100e1dd4345833f0092049426c81c90c6218ac323899705ea1f9c4c288791e3e470c5a644d989b23b1a318c125001a487c024800b241a170440387750d160cfc0e4862b132e1f9c43c8b4d0ada16c40b2802712ba141c8a4462b824a003490f80492081170609285c089b3003426c8b5c8b8321f490b905d1ecd1366091800d241a487c91d88070eea003490f866d071e141c01385b121ea43ec1aa90c488c71b2c90b432f8ad22dc217cc6bb20e1080622e819709122d3a0fdc22d0d061dbc49341a98e16087c056413f80660cba094d06f08c63392045c4ab0c7a461a009c12506860592006c013011604a42df8ec70016004c02c85ff035200341a1876f007601140e386370606172c00f85210b6a3172094c013027e022c009800b0bfe04a40d4c5f10c6e069a094c0130f5a17fc009808b1d8e004c7d9803b001a002c0e386370b82173c2f78e4302de05440ef845f06522f843fb81a91595022e009800d008a002c30980670062022c09489a3135a26944268fa31f1624ec4de8a0d23d203f4279808d011e09f409f85070466030c2ac81cd0e9a3c748b9884707761dac3fb866f0f2904fe2df8058825304fc709808b002613cc0fd85070a160164263812883f7004c0229134827f004c045800d001626e427991e90252131c36d85ff1d8e03f40e381190c6e173c2f681df158104a6018849d1d0a19bc8b9408b8062019c0068045045a04943b7834308d6275c49a894113060bd4279837500ce004c0228ec701f632f404782a304fa1ffa009c00d008a04840948067005e004c045834318862812045c12909e600bc033808b0ed21984006800b0ef61fdc33785692312128462884d904023fcc13740138252019c00680450c2615b42ba8c5d003a004c0fd896912da40142358f6f068a4612009c12909e603f400685750ada00bc033808b0ed2197409080450016170409f87f70f761dec116846b1886292c009893512b22614046808f2026064413e8469210904fe27980fd0c5a16fc11284bd1c962c8a094c08b0ed21984090800d008a002c01982f90c5604a4116834313ae3c4c0c08bb510fa073481290cf0d8904a67cf884d00661da432b86610016184c3bd87830fee19bc2b484a1093e449418c88470f2e283c497813f032e18b42a1852b10d604a45528f1313ad18ae3b48661141a18ac3bd87f70cde15a43c98847224918ae4c1895d024228641a18a171d2e0bd47a28f6f08d206b4187837510b20fd217cc08b0cc20034005866d0c6218ac26c87770ef60d0c3468f6f0c5a18a43a684f1134e0be44c18cac85f341b47f9920305f209da346c9591e4a32b226cc66d0066022c3b4800d00161fdc2b488450f26283442684d88c63022c00680450016184c43e83450d1a1d3431486310fee211438088dc8c630d140e6887d0eee1dec4558359219e2f4c0ac8cd688531ac433386a10cea20942b4836d06ce3cfc657408b8b82022a0fdc1c701f607ea045c08b085224d4318802f00ce03f4279808e8fff1aec13a408b811618c4006827d005e019c7f986bb20e209d4525838a8853022c090800d13023dd47f986bb23d210a413e827506ea0e2c3b787b586860bd23a7c50b013510a631886bb01163fcc6f78067001a011400584911f92412c3348429145e11ac3b587f70ad21ed41374429805e019c09080450016247c326806701fa13d43a68a40811700341a281cd0c6200bc0338121008a1aec045820113023d745c981650ada03f462e801d085209e413d827d05220a8c27a80c12262023a214c375242e3b02100c6bb039a00bc033800d008a002c3098935128225b4100862901fa030c06085070a160a8c7e48743115620f413a827d052213d40474201839a117407d820081171aec0068345039a002c43e8631005e019c22d819b0e9e24d44cb842d08520a8c1ba827504fa03f4045474f801a0d140e68121008a4102318c121001a011431881cd068a41043a747b586321e5a3a7c00d068a0734005887d132e1d3c22d9065085e433c1f7477f92ba056a3a7c42d08520a8c1ba8f468d1b073407f845d1f421a32380c12114621b1e80290128c6316d42df800b0c563f2462e84bd002a007402680530bfe1444318863702ea17c42f6825f023602aa318c5bf0c5a086c0b98225015602a427e914f1c9918ae00685750d0601144798180865f19bc19746278d063a82009c033002516f63a692488b3f0194901458d867a1d3a25ac45d09122a620fdc19503f511e6166848c801b16fc00643df9ed2409403ec6a7104d0036005800d0e9a0114309807d07e60f7c27a806701fa15644dd89bf1f16030c0e681db08d708b409291ce8857201c71242f984fa0be21efc00d00fa0fcc336838f18ba013400e801515421444278800b0e9a184c1ef842b0ab203e407f862d09fa086c055442b82421a2c4dd89bf200a314436188070eea2d3486288a107db0cf480943df8bfe002c76381c70c6e17342e785c90bda416c0ef8e4718050e3e278800b0e9a184c2648d0719ca19144df89bd18a232dc89186cd1cb2210c42488070eea0cc43d5407d801a011400586130ada255428584c909523b84672400d801a3b1c03e81cd0d620114005861301fe11742df85b504020fcc4b48f8b00690bf6030923e80fb1ac402281db045a049403e818100ce)) (q (ReplayFast.packedGroup 6 0x13ac13c83750922002c019878714520dec11681230e2e27e45008981242e1a4475580450eda38823c3c5bf0ffe132400680b50bfe149427484eb04ee138c2e585df00161e7c16887870eca03f427990d1033609a47728aae8f3f1bdc37c886b0ce91e1e2df800d016a17fc29284e309d6002c2e58637035213a413b82790bb2177c24882d10eca095c34c86710fe20b0c33386fb12aa0f2421c84410f0e1e7c1a1887b1d211ffe006850d0016184c3ff874b0ab603f407f855309de03e440e821b015d2076006850d0c26002c3a587ff0ab603f467287e88fff16fc006850d00161d2c30989bb137a3e8c1e98ff7196e256c38b80930bfe14942e584e309d618dc40e87ff0e2a21e443d8955221e1a4400a842b03521fa44228e6e903b143403384b3006203f462684f30c7a18fc047871304fa23d2408c74b1c0a40f464c47ff944647f44248e6e8fcf0dec82f47d79d3a21a2380c04701891ad60e5887f08ba0a945f58bb308f20b3412982c28d670f9c1ea830a8b6b0c3c18c83171545169641888ac88cb210c4238464896b1fdc3b5848f809215d4777445f8cea179485086b30de50f6e1108ed71ecd06f633a81e282ff3c14074ce6901e10036006921f02fe08844dc8f59206a03a4763800d243e05fc0de82218aea012434186270c62026a0dec12113723d64678917881d305fc006921f0aea012434181bd0c26088428384af1f4626ec26480e88443003412d41c18bda140a0bfc5b5037a003400581c102fe04943b6822107b60cfc90682f5130641b410083dd8d6243621edc221001a420a1c2c1d5216908860e0817f0eda04940de800d00160c5442382bb241a0bcc83e898902d60f2a0edc315241a3f742d2808082ff07040de800d243e002c0ed8221108e116c906817f1d8e0c640cd83c7131a3144431417f88b6211c0e4819909120e142f881bf0bc605fc25a4385908e2dfc7bc8b6c8443003490e42018e9a0aec1c241c18eea201c3458b4d0c02228422f8201091e3b1c00588072182117c3ba868b169a18044508201218a123c11081bd001a487c3808007211e1ad402d806103820f745af41c1890e066c22d87bb04120f6c0e047bb89e62dd4524850122111c060de800b100e13cc3458775169a228400680270f76392c10d82270336116c5ba46b586a21dd484784db0d46078c767832301ca121c22d8873241a298c4fe448f8c6e002a100c00b0b9e18b42f785f103c207243d5923304020ca222fc8070d161dd45a688a10c02431411081bd00160d547d7825508be173c31681e1039211742468103023a2af222fc5bf001a0884403868b0eea2d3445090c506aa0afc0278601243e002c30980270a0e18dc763820f044a03b491e84c902510e3e3ba81e30cd20e3c33a438589ea19ac42286d687031a0c1168049024a0e9486e8626844305cc132825f037a003490f800b020604742df80270bfe18dc2f684c909e62c2a0dec5bf070a0884006921f0016184c01385070bfe18dc2f785f10bda132422f81db0e02136422e838110c626b44c881bd1a690e0622e802700d600ec5878e4307120e04385445f801a009c90f800b044217fc31b84c90bda17c42f785c90b9a1454283838500d6184c34183270d6a1f5c01d8fb31c86416c0b7903908be211c085848f14e91f5e33786830ad200cc2ba8f368d6b1ac43bd8675210e1c143d7881d0eaa117c194848f032e2dca1c2c221001a487c0058613070a16fc01385070bfe18dc2f784d90d060c9c5ae44d9900e1dd43808962870b1364006921f00161db43f38385098e068c8ca87f70fad0e163f3876d04420034035921f0016009c2ff84c90c6e17bc2f885ed0d6a211c14f8e450df20c5c2b48727070a22d46d546b59b5215a401d8e450e16117c576812504fa1ad23f3c221001a487c00588450b7e009c2ff86370bde17b426491648faf1a0c02485750686189c76b87c6844316fc0b982208f77003490f84c9100e009c28389b50fae19a41c74221801a2d74110800d004e141c90f87018cda0e3a332cf6d169a3bfc4088348844300340138507243e002c309868304420c9e3a684c91a0d0886006921f0d060c9c01385071f9e01ac00584c90cca1c0411084d910fa15d43bd84a713723d6476387bb01da07140248345224d1eee01380212016055c1a28cea844300340138507064e1c0433286b10a2a05c47e786290c5a01ac0ea80ed002a008402787bb03420884490866702ae1a1439184511da639341ad82df068e0bdc11c47bb815202ac72686eb10361a143554701801a487c26486830aea026c4d889a50d9704fc7634665801a487c264800b0cea19c43fb88252032369a193c00d004e487c00582c10e6e1cac398873509b20c9c43e86650ef613245468dc30cce1d3433a4327801a0b0426c80270e6a1cc439b82af057e141c0b8921f0016184c7b686cb169a13240c68fa3137633948ae826b1c9a00f433b82391d5a0c94193856915011b2e403881104d61b2c335838e8d973b1c33b84c90ad22a0475646c58d763c1452f468d81020c647634665801a487c005868310fa1dac024857517ce0d1476c8631898e141c01344d98c62003490684d90eda0cfc09282f5130a3c7c90f804920c63b1a318c00d243e1364906876d067e049417a89830c57213443145c18cca00a226cc00b001a) (ReplayFast.packedGroup 6 0x19d435883ab22d62a0a140c6750d620a642488fc90502199c1ac835b047a1de41218c5d0b12229428b87428533012426590351f1e189a140c2e10ae619d435884911f92199c3bc87770502145c0208589099e339a140cfc90ede15cc02c8281058e162430388e113be0a62163cfc921d23e1c00e8cd8853321f43fd8d2d1a2e181c45542818ae645343fd89df1a2e16242fe861d1a3d096e42387930bd21dac4d7424980d60b0428d80f084133f24267914d0ea625fc0208ffd0a9236920d9c4ef099e00b424d41a58066275a0d0c0511ea504be4aa910e820b141c55940198cfe2204152838c801b130428384c312aa146c44086af0e92388c4fb8cb709e21b42005c1a5064e1fa4097800d034a002c47d825b0a0e0c9c18889f91eea088400c8249041223ec2ff800d064e069427c851f0922002c12d850706220f4c51889f7025e0a647e7862d08be06cc43d874b0c2615fc421885910ae1b744538dc3168e31ac26882c7020a25244bc85b309720a0449188e303420ed45cc431190f61d2c5118714850320043b78f2520ce0a041a0831105dd16ce09780510922117c19386750016003447d81b304b621ec33f81a509860eac2b6876f024a0d0c400891a8aff04bc028845f064e19d400688fb03661bd432d8661098616cc4b14249864e06943f44209825e23ec2ff800d064e069427c851f00a20a64005825b10f601ac37386d904121d94124825104be0b440ea8447068a39441ae8c6e841304bc028849108be0c9c33a800b001a23ec0d9825b10f619fc344881b09860eac3d8856d0ede0d0c187913b0f95006622f81a5053204bc7e780af034223ec2ff862d0a26248403581a900320c9c10490a10aee1582104c299034a04bc7e780af041201ac0d48015064e117c006800b0df2258c40d8248864f069409782991f9e18b4005800d11f6141c12d867f0e96184c35784f10cda346c19389f70a2632dc27e8e6f0da2212413e882e8533002c00688fb0bfe096c43d874b053218dc2f6857f0ec616c62788de68aff002c47d85ff0c6e117c0d2857e871f370c70c84971bcd0a7641c885712c50a6630088a70b9a18da12dc12f04b604bc0d2845f001600342ff924d0a3e172c31b81711f9e138c309874b0a1213243408d070926201c1c78c6d0eea086c0b980af206e0a7414c869309b31a1c135438f801a04bc92686810a12117c40381a500161d2c30985b10bfa13641c780270f4a147c2648d070926138c3ba906b145e1a1c3af445f834a04bc006800b0c26117c2b685b10bfa009c2838629249a1a0428f809b0b96138c4d886371f4a269443146298e9619fc43d8a8714361ccc4fd8a311a36395c38a87f10d5a394442387e688bf117c3b5800b0fee003443d867f034a1d2c309866f0c52211c3f88a31146a28dc3998def20da1f0c2f48e6f068a0f22314c1a50c26002c006874b025e117c31487ff0ad219bc3b587f710f619fc721822d07b60d0c092805121d21f0c32d8a1b142a194479286af203a2a2a3ffc66f0fee21ec0358827108e211414f87ff1462239422e8fda8fff1dac33f87330f861ffc0db48278ed61fdc3f88b590f2518a6309800b001a1d2c097845f104e19bc3b587f710f619fc0d2862d0c523f3c47d85070346123c2898e491206194c32d89070ad200cc09f84a10a8613bc5a388a710621b0c3794827934626943998a33104d241e7e7866f00d63e9401d81a71a8213f405483431caa0a7a481ce490d121d7a47dc12f04b516fe02880f088bf16fc22f47878d4e1d9222fc00b025e009c2ff924d001a147c2e58637034a138c7d286810a1224a20d2c12f0b7e009c283800d00161d2c30984f308be1a0426481a488bf04bc2df80271ee613cc2ff8507001a002c3a5924d0a2619fc43d88fb0b6615dc3c38de71bc6229c3fb85cd0bc620c422f8de51e1621249194787825e16fc01388fb097216cc006800b249a21ec2488f7309e617fc3c382a30ec639a43af8e9d0ce2199c13d883f114e37ac3fb83ab21120d0c67d48fb825e16fc0138051249a3dcc27985ff0a0e1e1c151800d00161d2c3098e490ca6196c34488fb13fe41342ac80f902061d7c43d84f30e96379c223817c91f721ec3a58d1b1cd209ec3af86f31bce20dc45348f589e61d2c62685530c7e276a475c05b00c203c23c3c5bf025e0034005874b0c26009c283878709224934028887b0e2a27e44ff83d314124134518882709e6156407c810302fa18b42238e4b1922379c15487630eca3a7433a869909860eac3b791f690d3048c42a417d9cd205f242acc55242d209e43d867f1cd21dac3fb87f10f86211c4228a8b0fff0d045144787825e009c283800d00161d2c30984c90ffe31344dd863f07a61e1a3ffc4f30992154a3f8c87b0fee23723c3c12f001a002c3a58e570e261a0492642298bfe1492097c5bf001a143400587ff09921e1c09785ed0a0213f42ef84e309ca444c55091250cfe3c2a097c78709e2003400587630d5e14343a586131b9217fc29285df0b9618dc3f8881d249604bc59089bb108a08a41e98d591cae23344038de2903b03e407e8f11105d1fc642488731bc91e1e006850d00161d2c309878704fa3c4c3f4803101fa13cc2ac8fff011d1e1e00585bf0ffe132400680b50bfe14942e586371d8e16fc3ff84c9001a02d42ff852509d2)))) (q (q (ReplayFast.packedGroup 6 0xa66092822d202625744ac884d1e4a0bd435d904b0c8219e433986c11d4a42fc7514281824a15c4024816112ba256476a8f2505ea191c1d4414b9d8205161ba80cf02d2059c76386bb028a15b42b88fd91f0e00740218053039a052c7b683951d7a0a0424886bb019e059c7638299064e016214cc1cd1d8e145c02081e7099e158c5f842818cd21aec34588b30cf219cc1a490bf14be09dc16b873d0a0e05362678cda82971a2c092833f06aa056c4ac8f5d1e4a265c7848775208a43c477f414586ea033c05c81671d8e051402281cd0296141c0a6833f240a203c384831512ba19043238007109a3b541d484cf09e2336c24e803b00de00b474d8bec84b709fc812414d9eda141c35d8375029a0a04908849104b50a060e68045136226e44c58e131eb205740af800f067a0e6c06180cb11660c3c07e9025080e48d212dc6bb0d163ab433483950a2e079c28381cd099e336c5f9806f097624e20a6c04122d639e20a5c1450d760dd406781671d8e01648b5814b1eda0c9a0a5d16b067e1c243b48326828b1aec067868b01723c147348277028a0164685873d00fb01f444741459d8e141c28d84cd009212a44dc8f591916146c28380491d8e133425489b91eb226c44d280b9019e05a40b38e851f4a051427781c502ba001474141459e0a1aec7348fcf01da013c75e86c522ae19ca080cfb30ef60ca418540cf9d8e15cc05c80cf0202141c0a5822d024a1dbc1a184cf0cda13c414c8e89008a1b040b0895d12b221347cf8f2522ae3ee417a837515da05141fa414b9f66033c05c8ec7099e05340a58983109a455c7428a72829b13c433684cf1f6615cc015803b029a12742808d87135a36242b1893b02921dec744830b01fa019c760827f011d052e2678fb3020215cc12d85012302138c0a58e4309fa05442e485f30b1616244258db284b713c433684cf1f6604042b98a7b1b12052425d8eb100ca361c2b1858b02a206440d38fcb04fe3ae20a5c5f50a06069a067cec70ae602e426380cf0ff618742d689c9139e272c802907d109a0514140825a819f3b1c2b980b9019e286c50e8a15109a3c7c792814502960a06092876f06860a020a5c4c704b505164f18f25061e162c74b866b0ff21dac7be884b0f29033e76380b904120104261866b0ff21dac31680cf061e05140a5814d057a3df4425915b0f290d6e35d90bf0e850af63b58ec71f9215cc1a18548819f3b1c261862d0ed61fe405c866b041201047e4857308e2131c06783431d5219142af89c913d216b42d582bd06b2340c65a852d0a72470215ec61306863b1c3fc80b90cd605a440682bd2152243c1ad8745108643dc68142bd857a13422afc125200a41f4140c28105e9033e76384c30c5a08240208fc91f66033c2af838b0615157e3308628819f3ecc76384c30c5a1fe410480411f9215cc23883450afe340c68b8309096e19842af904f0e8616243ab86090bfa31145e78d1f0b82073429d80cf15e915fe76384c30c5a08240208fc902d20d7411e84d18d761d0a261c20900823b1c8b5816902ce130c07a84d10afe22cc1ae825709c115fe1708ec70ae604943b7857f05ea1c244c280511e3e26cc5ab44d185c23b1c2b981450662053419483770ede1c248de44c385c208240208fc91d8e15cc0b4816709a2130a2bfc37506ee0fd2261cfb3065222cc3bd91ab098513463b784d1028a052c0a685498642011468544d1824a01040b38ec70986134417a89851e3e057c0b081c5008601145ab44d186ea0fd41bb8ff287eb3f2c23f885f07e9130e020873f0eae1382140c12502c20114906425b9f663a1401d8fc48413135c76340b99d8e0a0405c87f90ae6130c104838d1f462724268420989863b1c14080b90ae61fe47e485491392273c80287331f162134313825b0afe141c10482a31fc218b643c80f5068a39da104c045097e00ec577866f0ac6127c0e681b300060824062425b93921ccc7e485730ff21874411825b0c5a010428b8db91b6218de31985c90b1118b62d986b10c533fcc3a1425b93921ccc2d988231396278c2b9876b0ff221e473b87c11e4218f42b1825a8c4f15cc028851b136639d414d45b38ae60d14916457fa29a23841a288790f8915262b987f909a3158c2d544c3899e3b1a1c6c0490c4d02e61c680491d8e15c414080b90947130c266866f09ae128c42744c3899a3e9427784d71ffa128e02c89a30a0e126e7d184a881730e3476384cd0ae20a0490889b11f4626944e480b90ac63ff42a385a688bf00ec0e687e9204a2bba05cc38d1d8e15c490889b91c26142c02486b101720ed60e6803481730e3476384cd050205a40b391ff2092128c05c438d9d8e133c14081691d8e0e348ff80410a36412405cc7530e561d443fe861d0f1236e46428225041e2c5c05c8bf8871b059c1da84910d620e343b48b6b09c23b1a1dac2810d623b1c36d8e890a0e01140e6866f0ac627bc01d81a70fd24094577894118a2127c0d98fc10e1600747ec438d8d161ac40b38ec700820e34619904e871b3b1c2488167071a27f433884e0871b049419f838d003a014462a91df20250e3624886b118ba1f6c193cb6b09c10a0676382810a6e3f64884849109960b1e163916b00b10b1e0038a830c0a1252140c1691d8e0a04459877b058e1a3c1ae8e28858f45cc0a484cb0ae6) (q (ReplayFast.packedGroup 6 0x26ec4df89bd171e3e2c6288cb70e72127400080031e7247f4062410b898e1d24357810b0e1a165c3ff805102ea04bc051814100663904417865b0b721e8a417ce6904ee3adc1518f6a8fff042c27780f9098e1d240fa45978e1a39a408584ef02f6018407c84c70e921ffc340850909ba155c35489bb137a3e8c65b84a70ada15bc2cb8c6d000e19ac87347ffa2d61c3408584ef02f603e426387490d5e01040288175013e3f3c0518f890c3e15744dd90050ffe20bc15180d91ed63fac0e485fb184120be0288e6901ee09dc0c3865b233e1e8a3ffce69056e03dc13b827312320714221865b0cc20e2c21d847102be0d0c3f5470d821613bc07c84c70e9227e44ff8c51209a155c2ae85090e1a187c2808fce8e1b131c2808411a2460502200c8431f62217a1d7c083122905ee16e87f0821f09f408741758a02042a087c27f06f639a4139410b8e92042c27a83af05aa0b7416782d918ca05d46468d5904fe043c7348273080e0dea085c4c70e921abc0858fcf0fe2100433684f103462a546e4850902f6187c311924d0cfe050489189a30b461dac40b85b911ee25d20a0d24d1a820d0c092814082f71d2427880611bba002c270826702f5100608587f10e92014406b850909e237221d7c7f100c21d2427a811d0ffe1044632840101b2300c13682b71a76106c20184131bce3564087821d171611dc223847f11de0ebc6f2440189ea1fc4030811d0ffe0104028840103aa4642200c74900823724646870d1bce014473480f703ae08446ac84070802043c69d883d116211de3f2897a882313d43a487ff00823724028827d04fe39a42088c8d04ee09cc07b870d0cb61af4760837b03ae379c3d1833f11621f94087441189ea1ffc13f87490546036415982b7180620bc4bd8857067e043c3f283551bce11dc2088d5890af3b0469d840304463562417c749098e1abc7b589f9104f314474247ff8e9213d407c84c703eb1a04284855721ca26ea0bac74905aa0b3c08584f502ea319413f8e6904e63b047d7837a82eb1404085410f8e9205d416a82dd059e0b6466e87ff021e042c27a8cf51cd209dc35f85030bea17b45b381f51a391ffe28690bb1a0105d603084c70e921fc453088270082340428687ff00a204740358883013e02848c0802916ce047c2fd8d1d0c3e07d49268cdd02820dbc0ba8eb08bf717ec00548278e921fc428481a31a011ffe3a4810f1f9e1fc427a850119e91fc6353876088ab01443488e690d763c14744851b0e7a1d0c07886a705ba11520decec7037a048426487b1988e1eae18c8dda837b3f3c76387ab1eda048401788070cea1ec40cd90511cd23a74778894f131a06f41878ecf1086216c22d83c7079a1f061ba91d4837b3b1c3d58f6d03791ec633a8323212d06f640381bc8f57048411089b91eb233c481a8ef08b2f37d470085971be11e5672584e30b8e147a3c9c8790ada39d44d18c510e6627b43ab8e9d0cce1f6c33f8ffa8eaf13cc33687490d5e09fc368443188621eaa252cd671ae2354425284bc8dbb183c0f346db8db62c0c58288cf160d1b6e36d88db11a62d1236dcb3b11a22cfa31acb4111b62d1a316c635001518a615280c7128a1c52313cb1f1616152c59045c18a9614e458581a3163515fe081811d16250d9619883fa82a30d940a884591c850d961b784851c850546005836502a215fc8f0436586ca2c3c1b988b30ff20d1466f457f8bfe17020a8c00b1f6600ec0a883290afe170602c85ad80c605ea2bfc1a3099e158c6a5455f8062011c28584c909e612fc4a08c511eea127431e84aa8a931aec13a82a11e8d130e0258a26828b158c0a242c78072069c03787e9022202a20b4c04d025d059e1cb83950af1052e0e681e717d905163fe8a6b1ada412c350878882031a2c3a9911681731a9c39e4017802e00ec01f82a104ed01f6763816702d202e4067814500fa3c6c080889b067a130c0e6814b240e057a140c68b111e1d6439d414b8d763ecc7b6830b064a15b47ec801d1d7a09ec85f814b0d461cdc02c407d828a434c14081451d8e01f47ec801d23060114092833f039a404c35d827b12ba256415189431e4a407403380fd018101f602282810eda0514067868b01720b1c19f81cd101e1c244ae86bb219e250c03380fd0186030428382a31ed2016413a807d0e8511563b3888e858f3b1c05c80cf028a0114140812511420b1c19e920702c10b1e7f9854885033b1c267857f0ae20a04163855e850305140678ec70b5a22840ea82c1241a115419e82808b5b0cfc2c5d20d050115fe24884c30abf3b1c26780cf0eea049411681450d1605a40b3904b0cd219cc33c86c1217e3d1a2a4c44d041a1152261c14521a50af67b6830a828b0af405c84c3000e13c476384cf019e1dd4283814511421a2c0b4816720921aec7f987450a923e8c37184911d12412c25986730076069c0378f570ece297c1a98b968a933fcc35d90490cda228434589a31376213c7dc8b970eae400215ec2bd028a0dd406780b91d8e466c092876d062a0bcc8ac89828987051406791fe857b05141bd429980b21a9c827414b8d4249120a2c375019e3b1c0a2858d0296049414082990eda0bd44c28f1f20263e1c028851b0ada057c0e28b5685333b1c1ba80cf028a16340a5828109221a2c0b481670eea133c14c908d1d11) (ReplayFast.packedGroup 6 0x1e8c2b691f7068a1dac85c8ece83e3220413e82711d820edc5be41ef908609f413b82730caa1984760884b078200cc09641a19cd20adc1c141858e921abc3898fe3054622041c140e789e2017433680e9004e141c3a486af13d227b41e9907d18a2253c3898fe30546039c03b924d0a32144c68d8881102e3f6c0ba865b0caa198435e87a30aee30ec7148121006612841ec885d09fa1794828819703dd05d6734827b1d6e0dd40a1c76f024a1ed2073c05d01d2009c28389e907a63f8c4f68def20fa13c433680e700ee050a0a7c52718d9050e3368e69092249343b588811fb6212c73387990ad2053a073c05d01d2009c28383d31fc61d2435787131f4619b4005804300a2035c0738f2d095e08842b681430ec6475a0a1c879054605d42a68a4502862b220bac87905462a9c61081438b46108c3b68f548283205c91940e98d0203a2085c05d004e141c3a486af0e2632ec074ce87249901de26487fe80bb042c0ba804100ee143402880e902ea01740a086af0e92268c1e980770a1a49341518f6b056d050603b850d02ea01742638e85082101de0ba805d09e2131c3a4814100ee05d402e84f10cda002c15480410e921abc73786d1108621241de83ad102e050c0d08dc9086a331469f890b2302061441e839911620bdc3488955045d06860a1807702ea39bc357866d09e21d2436883b700821fc416d81a10bea35520d0c17500ee1d5c357866d09e21d24368806f1cde0edc13e80410fe20b6c19c8d5504ee1afc27e414380ee05d473786af0cda13c43a486d1076e1ce40208b8f16ee0b6c3f84077828601dc737414382ea017427884c70e9205064f689f118a2413474291230aae1eb40a0407782ea13c4336804102161d2435786d100ee1fc416d83390b7e05d402e84f10cda0aa4020810b098e1d2425980c901fe2b74077c2a523f9032635786d104fa06b48198f43025e0c3c364832280ef210c02e800b055205d4020810b0e922cb46fc843503e621fc4658e051c02111c403405d8cda13c43a481750082017428681f701de39bc03b80ff01fa042c06487a7007615946f840ef898e27b44f88c51209a226c24c40c989e219b40fb807700ba03fc286817500821d2435786d10e720edc5c782191ac501760ba804102160144417817500ee01043a4805d0a76220c6f8405d82ea0144020810b0e9203246fc814309ea372402e81c109ce03ba0a1c1750082042c0d084f100b903260ba805100ee0104248810b0e9211b427285fb00d603c406480630b5a0dbc6b981f102862e52064c07708da14c43a484e50552075c0ea84711c5a08346b98857019223343ce85a51c5d215e3a48ddd02ea131c6b9845b122a210c4718e3f1cdd17ee03b846d0a621d242808ddc89cb05d402880410216463a236c0770a6205d402880410216463c02ec17500a201dc15480410922042c26387490d5e180c8af866d08da01ac07882a310ae17b42fd84fd03aa139447189a318a20f4c4f68f6b0da21dd413e80a900ba0c9a471c66d22462346016849c90af02bc055827d1d4e1c3671f86d088db19b43a486af0a023a145c58c51010a450203bc17502161d2423688d10a1a215c2788b3b0082014403b80ef0c061c34590407780d601dc27a81c1164123460ba804102161d24468446d82ea0104085874908da1434468c1f7165922962fa911c88db05d4020810b0e92215c596846d1665215e0ba88569137154c441c5a108e2380242bc0510082042c417c33901d11c362fd820e88db14ec2d0847116850ce616887f0855305d4263874909e20aa44f689f118a24134742912322ae05042868d18855313c40ba80410216131c3a486af1cde212c19c850d00a20aa40358aa901e200cc89182a3134626b44d283d3125a272c2368f6b1fb511b6263897b249a15b4195878d0f090aa60ba83390a1a014427880410216131c3a486af0a023a144d18e6907a603c415182b705523dac3f8924d0ac6373a19cc1750082042c263874908da1fc41688339096616fe73485be867311b43f882d104be096416d8e6f1096210c27881750082042c26387490d5e01bc5549123134a26f42ab85bf0d5e19ac3a486d104fa03fc0d68f4307ee0ce4760446d8d5e19ac27887490da209f4737884b02ea0104248810b165a3724280870d188203fc0d6903308da405a386c17500821d242788dc90a02042c357806b155211b62b48df082eb042c26387490d5e14240ba866d09e2423c0d187f11b92140403587ff0e1a11b455447ff93d227b47d18c510f0306bc796470d83461d24284908f0fe2135c00586810d5e39bc421870d102e242c43c870f07cb27e47ba861483e7002c40b89151bf203240f98b8f07ca10c2386c5090e92002c6fc8681119638046988806886b210c0058df9086a0ebc31188d308d2358a1d7c00b102e0eba21ac84300160edc1d688491ac634fc40b8435121505ee335884b215905d628486810216131c3a486af12b6148c7ba89f90e263f8c15182a502f63a4c596878101fe3044238820f02e905ee28487490d021abc263895b1eea27e438982a51fc6148c0858a1300162cb407f85c302eb37e443c8e01117e42a2085c4c70e9203e4085850d02ea256c7d189bb09e2155a0bac10b02f6010426381748b2f073480141758e92143407c866d09e212cc2ab8dc90142))) (q (q (ReplayFast.packedGroup 6 0x1d243578691008a04840e684c102ba00544ae900512860d7c25f859701f22d843d3407780ba009c04982a5001a1a0477b8f4f19750046305860d08a10036006805d002201640498c53021e2a82008c0e7001a148c278866d00ee14343a486af008a042c33f810f01921b0c3b589a3134a31442d183d31f1626f44f680110e26346c08a86d1080209348fe827d01fa053a064c00d0a46042c08780770a1a002c06483d31a36388c041881710be264a064c00d0a46042c08780e709e219b403b850d0e9226ec4f48af1019203fc09685590686188c0a040c9801a143403b85230216043c4dd81150d5e13c4336874913d21b4413e8af101ce053c07c80fd0191053e0a7837b07e1053e0d690aa825b143407f818f038e3dbc8fe8f7a822b020c23480ff0c4616f2087c00d008a13c433680770a1a1d24152812d039a0064440834513d205ec5008629133603e407e80ff085a115c064410b81ce0034291800b00ba2554085812d1346053a085c00d0a4604bc00f869112aa039c01980771702042c4b781b918ae15a418b8234821701dc0068523025e007c5c0895501ce13c4005805d105a00cc2b483170eda211484c40e7801a148c27881a1001a01dc0878523092213c428687490216077c874856d0c0a149427581151d6200e407341159e4219fc022866d0d5e08b43b786c9024a3c2c61d8115061e020c4f48f591e8605940e38fca83bf19fc278866d00ee003428687490d5e19740ef8f1900ca08b43b786c91e1630ec08a830f010627a44048f4300623e720efc0771e4219fc278866d0e921abc32d865d1e3208b43b78125187604544f480750da21f0417a410f825a27a47378843001a148c278850d008a0734087817b034305a4073417b854a19b4357867f00321dac4ff89f71e623c5c00880ca821f01dc006850d001601743a483310862205c403876310f6111c6e18e310a9a18a203bc00d00ba1d243578077025a27a408789f913023d74737866d09e21d5c42588490da201bc40b83bd02f6148c24881a10076042c7ee8eb08343002c2e28955030b048472d417b80ee04b44f48e6f0d5e13c43a4866d0da20edc13e805d001a1d5c037810f1402266c15280590746314c76d8aa0821f01dc09689e9001a0a9428687490d5e32ec7b587170e261c5409789550d22149c31e8879002a007441d86ff021d04b600682a50a1a1d2435783d3200a3e2c65d8f6b0e2e0d7c4aa86911d8e048462b9012821f212c35786cf02f609f413b823f228501de087805d01260034291800b00ee2554348812d1cde27b4628814f8d8620b2096c84b1092415a03bc10f001a01dc037866d0a1a04b433f805d01260034286800b0e921abc4f489ed07a630ec6288d1b0e260e2c36182a3102e09ec2e286bf0c0a1492096c67f006613c43a486af0da21b3439c827d1086212c1de86c907161dec0c2827913f219544a7812c821f0174006809300ee01bc336852309221d2435784f1021624e4097822d0ede0d0c092867f022a30ec03a89e905ea1b441d686cc821713c40068523009a039e763800d001601743a480ff038e042c29285e109c6077c073410b801a03fc005805d0e9218348c080e79582391c7944077801a1d2435784f501fa09fc33686d113e23f5c72e912b0121003633681f10cb6042c03b80510922039c27a8e6900ba1d24357810f04fe1b4400689f103423f5c0f78eb10f2208c40a741ef84fe13d40f78e5d01f205f2087c1f10cc2042c07384f500ba03a401385070e921abc760912f03ee0adc08786d113d227c41e98fd71fc607bc43c838483ef01dc0f8865b0f4615b432a810b00ba009c926850711020d1471189f9141247dc3e2876b0fea26d20f8c10b00ee493407384f51cd2017401385070e921abc75b88811c4627dc65b866d0da209f413f88328217017403b924d01ce03a4085414f9cd605f2085c66d029d01de07384f51cd2017407480270a0e19b408581f100ee201c8c384c913463e8c1e9818d18da439a03bc07703e208b402e80e901ce009c336810b09ea39a4357876d177e278429389f921ce196c33081f38d7e40ec28f407781ce01dc13f827d00ba03a4336810b03423db4671912e80ef039c33684f50e921abc03b86d083e3039c27a866d00ed07be08181950121042e27a87490d5e042c13e86d113d23e8c110410b8216053e27a805d004e141c3a486af045a1dbc61d89e113d227e436887131fc60a8c440810e821739a402e80270a0e061455b89f881cf39a402e80e9004e141c3a486af0cda13c407386d104fa042c0f7814f030a27e46288f7509921e020a7c6af00ba19b4278874901ce1b4413e81ef0342042c013814f0ada181428f8c6709d239b20a7c6af00ba19b4278874901ce07bc08586cd004e07c45df884b029e44920f8c00b00ba20b20f7c10b0cda13c40738e6903de0f9487341ef821613c43a486af00ba19b407386cd004e196c35f851f0c0a182c0f7814f108a10aa0f7c10b0d5e19b40fd89b70441042e357805d0cda13c43a480e70da209f473480e9249a07bc116876f021609cc1ba81250686261c17a410ba49a07bc3b7822d0d5e017433680e9054633bc08541ef80ba009c92684f10e921abc33680e70d9a210c368827d1cd203a42838d41030a27e45008a09129e266c0d081ef03e209e432d86550cc2) (ReplayFast.packedGroup 6 0x9442a48133031604d60f3860d0c1e0d6a099c00d026a073412b825102a604cc3a6876708b62f920a9c1cd0a160cf41a886830aea026c4dc8f5902bd04d6285825304a2121c242813306a21a0c2ba809b13723d645c9812100f904ce3478253049e095c12a8359111e0d6c29085d50bae0e62015c0190a16011419e834d06a6049434185751f22026a00cc04504860cf41278251001a31742b68019069a0d4c092876f014e141c01581331e9a1522099c0f5008a480c75a837b0106019407e8451038a02967de80128057003435d8019069a04941218c5d067a1a3c127825704aa09443a68767088a1cec21e8a0b0a9209d427a80fd022e2b2401580a4814f003435d868f04a6093c12b825504a20d6c39e876701e902960e281c708d208ac005813300f900ae13e80fd0ada01140c8901b012100660a98019039a090c0068c5d0ada1244022833d0d1e093c12886bb04ee09ec760839506020bfc17b82a1209600a449c86690056029c0528121010a13c40b284cf12ba15ec42681e709422d4409a8bba82a70064121800d18ba15b4248833d0d1e203c1ac895d0fbe1f9483686bb209609dc39d827b0cd209f43a2837509e21c2432586d081cf030407f807c80bb09f413f8ec104e90066121800d18ba0064073851709e2073412a825100de01e407e8501022e01720a5c9ef202d006612b82551e9100460228243067a0034347825704a21ae4008801918ba04bc288856d0e7a45b43a18767098e03d40e68359010a01ec00686b9092613b42808938810b04848918f8102c9006600686b90bb217842e9868f04ae094428580190e7a1d0c3b380f5111e07340f3858f0aea303200cc50b0bb217842e98045067a138c27880190ada163c3f2835306a207340f3880f18122e944ae84191daa1c2432384ae80bb079c560401989c617842e981a3099236242ba814b06a500462ec85d304860034347825704aa3f64008850b09ba13342c38d9709c613c46c440118d7217642e98c5d0a2216243f28742801b003426784f10022094412b876100ba1d246c680190342004434a805321d21814271852502a60212008c011034306e400684cd003238340d041b98372184c00684cd00321a04283842683730034266801900ba06e428f85d909c6074c2788d8b03be161c6c441df8ade166c4018d8e83a700342668681222a00344d889a522ad06e600c860523020034266805d09e215c46c441a989e236320d0c00d00ba1d243b1861d1b6d05ee1348a58829f16044bd412d861e10c2008c011029e021602e84f10032141c00687490d5e19b426781a122ae269462889bd13da154c2ab8e6f0da2187c425812d02f63e947e58085170504b600680190a0e13c43a484cf0342455c4d289bd0aa6187c0968c5113da39bc425847f0d5e19b4368827d108626b4496803303520fec187832a83430034267866d00ba13c409680190a0e1d2435781a10aca03244d189a518a241f44de89ed0aa6155c73786d10c3e03e4421827d03522e1c39c847f07ee0fec1158375061e0c8c0ea81231de906a600680c9135a24b40c8897083430034267866d00ba13c409687490d5e05ec6c5861f1f4a3a1483b8c51108627b4368875704fa11fc7e5836482f70034267866d09e2006428987490d5e13f428085f500d600ec0d080a904fa1b440bd89ec8343003426784f10032141c3a480f90aae26fc0bdcc5111c5053e02e801109e204b400c8507001a1d243578613029e2414484866d099e154c4df89bd18a232dc8919157093a39bc36888ff076e00b46a3414f80220064289814f02a717b427e412d803214640068763025a3f940a7c00d00ba1d240a7412d801a18743b1805d0e92133c6db40118032003402e874900221d8c30e80951b6e04b4292860502f504b6006861d0ec600643a484e3021713c46ee40958bfe344c1144011801a004426780190bfe08a42e5862d09d6138c3098507001a1d24357866d09e212cc2a989bf137a314465b8ea70da209f40d44011825a042c00c8507001a01743a4809503a6077c29286050c1a06e400884f1099e12cc6c58bed1b12054c2b985930b360e2c34881a120ad077e00684cf003213ac274800d00ba1d24357866d09e2362c13b827d05ae1b443b089ed0d4a31446c785a10931074e2488019001a017416887610d3e1a6435281d30c0a149427485050cce13c43ba856321f9074e006805d09e2133c6c78d890b36362a04ac095003106e60068473037209a43b041b988de18620d0c76d0c1a182c0088ed306ea0cf417a907d140e079475a417b9c3a1654707412d8032003402e8749025a1494271814f89e2133c6c6412d8032003402e87490c0a17fc0968daf1b6e164c6d2412d899e0032085c019001a01743a4810b05860b440e68115099e2fda085c2a500321d2408581cd022a2eb2087c2a50a0e1c5465289ff0c163c5c29285970bc2138c0e6854303ce300a085c2a50032003402e810b110201dc2678c8882171d8c1528019001a01740e6810b0976043c08ac60d03ce1784292410f97522e8c2ce8599175e24145d5410b839a0a9400c910f0c0a14942f084e303ce13c45d240778c1622c42ef85248033003402e80590126009c2868077003227e462880c881cf014c34a84c08193133c8914077801a017403b81d3004e143404982a500b2)) (q (ReplayFast.packedGroup 6 0x2eac64f80bb107a324c30588ac83a7183c306873e83870a2474e885308b607345f181c30312062c13c41c388b6214c14481cd17c6074c3aa815110a6070c0e982ab04160b7a0e9c45b10fe1b746bc41c388b612240cc8b7b10a63a740e581c317c607742e381be82a31aec128825f04c2074a02dc74d090e099c1b187671a3901567d9805b00aa405a02dc00d07de1324587807d00de461435d805b02a209440e9c2630b2105462648459161e1a2c242815114ca29bc0d184db0c46223c14c405b88b20984242806314c9015600683ef099201bc8c2807d08b22c3c02a82610096015c02d848501fe2bf202ac00d0992074c02a82b50021074e01083ef00de461403e8459161e3db435d804f0d8a098c5b5848507120162015c4591e0a42fc15580ff0376015c01541c18a161c02099c0452339033e02f811680ff004400680cf05b20b5409981c100fd04ce131826104be04ca0e0c1c1019e0b5422c811309ea09fc2808c368383033c16a82d9014e00343ac826304c2097c00881830d76297c13b828104fe007403c807f081a101c0e08fc918ba1cec303835d03ce2e6a0e0c06703dd033e053800d0eb2097c00881e505be074c22c80cf081a101c14386bb09ea0a040e0835d15d10706006818300ce07040f7c0470d0615d48bb41c1801a1aec7e4873b1ed2225427185030382173c2fa81e70455060e283850b1f923da2067c0a7001a1d640f281d308b20b7c14386bb09ea0a0456d80cf03362ab40c186d283cb029c008848305a6098c130825f001a1aec52f881904ee13d413f8199003a008c0128ad5114a2aaa0e9c00d15b22c1416f828709ea2bfc0e984e32232070457e854b1605074e7b48e4f1601029e006845b014e074c16e82d705b61aec569825b15b1074e3a6845b014e00340e986bb160a2b84169825b15ad074e131826104be004400682d905aa01fc099c27f1139029e22d88490e9a003405381330d6e074c0f287670d3e1a6412e8267090e29d4333883f0a91074e0068837106206843b3825d0a91068635b85df0baa1cfc39d85211f9104ce22d874d0342074c099887710e617bc2f981ef0ece07c40fbc48b044507c62788d5883df1dd4006868b08b61d3413388050ce6121c278839f14ce4032099c1d3001a0684345845b10921d340f287670e361c9c34f82670266121c3ed8a750ccd079622d8ca31af6121c24583630422349c20e8c2a83a700340d0868b0e9a074c07081df0ece3fe20efc68b08b6212412e8267090e35ec53a8c790d3e108c35d854917d2295c75641d38342116c43985ef0be6077c3b386a504ce074c27884871aae22fc6ad41df801a1a2c7fc41a18e9a21f40d080e110e617cc0e987670b61074e07085f308b6099c24384f11abd038622d88490e9a360c0708e3a834321243a6800d1156171c307860b0c0e21cc0d087670e3604ca0d0cc2b1c0602fc651413388b62124006826904ce1a1408b8487094a0f7c63c40a7801a04cc35d80a710fa068441888730b8e22aa0d0c45b0e9a2c240708b468267116c424874d168a2c1c070c76704ce121a053c45b109200440e680a7067e0ddc0708ab915ee2b9c41b8a5681c31d341aa826706c61d9c58240a7801a1a2c22d88490e9a029c6908487160e28f458288771d5a19cc3b340a79eda0734006868b01c22ae455a80a7083e226456740e199f218343078742814f003434588490e9a28ec5648acd1d5a1d9c437867280230034128825504a60044865801d01c203fc0e3811b014e06ec55c8ab5068a0cfc20f84070d7609ec5678abd1d82121c44740a784a20954070811b001a004486581c701fe014c2858043003a1a3c129824f04ae04cc45086bb014e09ec8c29203209204d41c98767172e212c19a831510ea2b92099c1a12309038600680112196007409980e1240506862ba868305ce004a070c0e1001a0044865805303721aec0d041b98c1a14842f081e68343003400890cb00a6142c347825704a206e2099c0e1001a004486580530a161a3c12b82510266068435d81b98e861cf4307876703ce223c2ee8575068a163c67e41a1814e04ce070800d0022432c029801d002a093c128860d0a421ae4271813282a7007400a80ad040e1c2a099c27705423a6a070c00d0022432c029801d04ae094407086bb04f604d40999185240623c41c9874d0ece212443990490686349a099c00d0022432c02980e1026a007435d827b04ee008400f868f04a6093c0e68133037214842ea85d70c160e640a981d3109646040d041d397a22ec420f8c308373007400686bb04f6008400f85df0bc2138c1cc81530342212c5e88e7d067601f20d0c4f1000e13245f6415390ea0eac3bd87a5061104d62e385cb0a4104ce0e68f1107ae13d488089131785038600680112196014c285868f04a6093c12b825504a21aec053835b0e7a07343b388f9174e2f7c2038bc48057121455e401981c218345e3827a802300ac0e680190a160954128800d0d7600447b2827b09ea03f408b8079026a2b048808ac2802304cc00686bb00560064008833d0d1e095c12883751d820d640a9889f111e14847d54153824a003435d81cd008a1a3c129824f04ae0954128835b0e7614843028767208a1db479182f4826b1a3c129824f04ae095409a413380560064008800d0d1e094c127825704aa) (ReplayFast.packedGroup 6 0x21f42b78df681773f2423884c080ff17f40e1401984a6054405d874d0032094c03f82af0d7639a413b913f05ae0b4c22d88490e7e0a046bd40f3898e3a2203fc0fd017613d400c825305561aec03f828504ea3b04089868b0e760b6c16e80f304a22b6c2078afe84a3140405d40f384a6006435d82ab01fa02ec03f828504ea3b04089868b0e760b7416d80f31612117403e411381761d3400c825f04a221f41ab834115f20b7469440f38032094c131826104be096402280f30a0e142c7e4835a81e700bc03380fd01761d3400c825305561aec03f828504ea3b0409180f318d2030c062847b081a108c58482dd1af903ce12982ab0d760a1413a8ec1045a185a068cddf118637aa00cc11305a20b2c150828701a20a8c00c827304a602ec3a681f109ea0aa416e80f30176094c139801901a20a1c150811305961d3427a82a905ba0b6c16885ef0be2002c151826101fa01fc57f8b2507f62114466833109622c8a168c1130b9a171c45582cb05420a1c06882a3003209cc12980bb0e9a13d4154871b05ba0b4415d827701fa007458f8b1b0c3a142c09742d198c22b5429d8c6285533da415d8c6482270a8414380d1054609cc12980bb0d7609dc7348113055203ec31184f512ad0aa613982530d76034415182771cd20a84143801901761d3427a82a905ba060c6e442a981a20a8c13982530d7609d400c82a1022602ec13b8e69050e03f403f8ec108f613d400e825f04a22bfc58f8b1b080e18742858ae906ae04ba089c00b0c0218ca068c25302a202ec129827301a214043a681510d7609dc73480fd09ea323416e8ada81a3094c15540798c4607c463b401984a6054413982530e6e1c9c06882df00f21cb405d82a9003211ec13f811285530aec0894019839603ec00c8ab481a301e4129872d0c161cdc39382730176034415482bb04ea09dc41e801d00f622ac305874d09ea1484646812f028a187464d42a98176044e3a68c3881a3044c3a6862303e2326a03cc25302a202ec13982a905b2094c396860b0e6e1c9c13a8277107a0074068807b115601e4305874d09ea14846ac812f028a18746b940798c16094c39b82730e5a09d441e88ab04ee01e403d82a901a2007439380bb080e10343a6852118ba1f940f38bcc8553094c393827301761d34150815109ea319459080fd05750a8605d8501050f094c0a8427384a6054413982848503145427a874d207e3562139c27305a60b5c05d8281106221cc2f984f50e9a3562140c0bb109209cc16982d70e9a35ea079c20f01e509ce22d828484e3117422d81ac84a7003405d424f906221ac00341f1801618ec2e3863883df35cc2a7853d1a9e068c6b041c39fca002a0a2ce65001502ee131825f10a63a7414480bb0eaa0aac0a88275038620f40f7814504b609bc0f8847b04621cf43458fc91156209428586011ac908c628381fb808a05320f8c14503de0a2474e80bb055609d40a8875510a6072c311811905be0f5437a86f90ca61cf47b98019158d053603381cd08d6250401a4145828a0a2474e80bb055609d40e1883d04ee01e41cc807b004a214c0a88ecd0eaa13fc2e382cb11561cf47568507026a19a40a6812e828b0a2474e80bb055609d40e1883d04ee116c0f7807b1d9a05443aa885304be1be437b879f0ca6195c33a85c70bde1cf445581a309e61484313812f05b205120f7c0bb02a203f442941c385123a7405d82ab04ee01ec0a887550c4a1bdc0e186f483bb414c00541c38be613fa05dc85304c60a9443f81fb0176143440840bb83e208c40fd81dd10fe214c15281ef0c1a1ad412980bb049e070c23d8d7d11aa35e2129c1fb10a607bc30686b503e208c407c81dd10fe0a2474e845708b608ac7e5825304b719d483a42538ad2073460d40bb83f6214c0f7860d0d6a21fc05d847b039a2faa05dc1ef0baa171c0fd887f10a60a9405d886b108e32ac1668d82817707bc30681dd017607ec429887f04a61874403425384be09441ae8345039a2f4a0f7c1f10462214c14481ee838707c411881fb03ba21fc42982a503860b3464f88d51949070e22d81f1046207ec0ee887f038623546be424f9b020b3465441ef81f23a7407e85250fae13e42ef85cb0f3e07ba118ce9d10a6098c130825f04a20b4407e8a5e83f70a2474e8853088e07ec16882310c1622b42ef85e3107a20c429482790dea007433a81cd03ce443c09787d10ffa093a118c1f110a608c4456883d01fa1f5a118c1fb05a20b340ee88530a1a08c2127c563183108c63078853039a08665ef8c0f11b630420fdc44710a60a941448e9d1d9a09d441e88ad0c1e182c303910f0a1e07345d341f183ba21fc42982a505123a740f8844703f63b3413a883d115a182c303910f0a1e324c76e8adc83f70a9443f81f1088e0b3c16682d10db620c4456860f0c16181c0fd845d08b608ac1f08279003a443c2878ac308062bea0fdc1cd157907c60f882cf059a0b4431a8b0883e3327c57182dd05b2329446d8c7a83bb21fc42982a503e207740fd8ae305ba1d2c65241fb859e0b443a58b4683e3002c30088ad0b9a18ca0eec85301fa03e4005828910a6098c1308c350fae0b3416881dd03de13e4270822900d107be37c83e1015d07960058fe517dd077643f845b0e9635f205dc87f10a60a941448e9d03860b3416c827515be))))) (q (q (q (ReplayFast.packedGroup 6 0x3fe402d80fd0ab226ec7c582b880b700d405081dd0146068411f873100b6062e0e6818b1841016e00c87d720be116c02d8d728343108420a8c211a86062e3068158806b028c11f80a1006a062c39b887d03ba068430681cd184d068639b887d0e9a07742718521008236f42a781a10fae07340ac8c268343077439b887d16820064067418b806a21f43a68019014207740518c35031603f40678b408317182c45580b38b9a392a01ac23f0e9a1ac405180a103ba138c34580350a42182c30681cd14a6309c45e88b71846309437686671d5a1f3c19f8bca806b08fc345874d0d62028c05081dd0a0e006424885170082073402280b30316153c01a89411eba064c19f812502b5064e248868b0d623ab433b84cf02d22554332418b839a36f45fa841702b2079c6dd8d3703121bb462a8eac81671d3424885072212010428b86b10e6e02cc33784cf19b6426c64140b38e9a12440229109039a1ac4097801d0316153c01a893f1316007461a827b1d9a02cc1ba827d08b607fc346418b839a08645fa40a3847e028427185070c461874022818b0e6e182c3968521092201040e680a30e9a233c2a8854b006a24fc4c5819311564424097801d04f63b34059837504fa1a320c9c1cd0bc620c40f38bfa814708fc30e80a109c6062c305852100821cb439b80190326028c45585cd09f9028e0e68169025e007410c8bf70a9a09dc56481170145064e11f861d0142138c0c5860b0a4212443968737032622ac097801d034208660ac827a8343073439b828102ae1bbc76641938e5a1cdc41e883902ae1bbc13a418b847e0284271850703260a8c35d873b0cfa1a2c7e4887d0a4218340c580450e9a15442a584ab1372384c1da41938142064c0d1854b11b6154446186231632354c10881cd17f9064e30e823f04320684652887d117222fc3458ca319421cec2f98193100d086611f861d0142138c00c87310e6a086443e82510c1a14842488169025e25540ac904703ce014c2e782371ca60cfc66984ff219d08de7b68ead0cca08dc1854251843222fc45c88c710fa08fc05087310c3a00640e68be5185630a4409848707aa0f9c1f48bd9082a2f3411e87cf06aa0c2c011827884330284271825104321482128c23f01421cc431184e30a2e01046e181cd0a9a30b45a3815903ce08442e78d7d08b613fc82f423f8142138c43f874b0a4a182c10cc60d0317073461640a180320964128887901421d2c28682a5088e37e464a861d058608fc09784c905890286128825903161d3435882190d1622647b4873d0142094c1318d3d050e1f4c1428cff0826303a143ca9b1d5635946fd88c91bfa17cc43586ed07ce199c7568cc30fba0b8c67f42858d161ac454d8eab1a7a1f343e9866719fe1bbc37683ff1bfa3584423837108f2084459580fd1882433c18642638e9a21e430e855111b6152c0e680c71282250c6288999085a098c8798775100e44447ca4263867a0cfc09f8f1a84a70964128818b04321a2c7b4874d0d621cf4050889f10f20dd40e6815914a23aac6078273119e3ab43768c148143227c44c868b0e9a1ac443c80190a1614e429e853509220734129837502b22b1c5fa8eab00c2045c27d80a30142025c5cf8b5304c628a4139c33f024a1db4905842e84c721ac1e08c2484a7073444f8253158e079c2e785e109fe1f5a129c491113e035405d812f04861ff48844243839a1a2c35880191a8a36e4611806103ce06ec1088117030e35d4867845b1d5a19c473842198316094412c8253039a0d1413182730c1e181c10c8bc5181a0d8c2ba835d04863172139c1cd1156178c41881e7182a233c6074263839a1d3435880190a1614e429e85351f921cf413188ab0bc6079c5638bf500c2045c3eb4263839a183c3038ac718ba035606a87d684a7062c3a6825104b2006441e88ab0c1e181c0e6834504a6142c29c853d07e6317460e8bcb158e0184029857306b2046c0728ec122e63b1c18c8bbc84a700646078219178a233c1b1848707aa30520c5c25304a20734608860f03ce173c2f0818b09fe13f43eb425384a209640c182530c3a326c397850b1f9212440e68c210c1e079c2f185cf0bc2062c0c48187115613f46a18eab18aa1ff47b6830d0fa638b2129c25104c6094c30781e70bc2062c3eb85cf09fd094e131850b1f9209641288253039a124400c8c210a6614ec5fb8ac909a6135408b80a304e630ac376866705020d145e6835906021f5a140cf6d0fba0cfc5e642739086234c46586f517ca30a433b83710176014c13542638a163f241288253039a098c4928aa1115617342ef85e3107a20c428181e720be21246154263839a09648c082631842079c2e785e109f9098e8c08251039a14ec13185cd0b9e17cc45581e71856211446588071851098e8c08501039a13f42ef85e103ce2b2405189d904c6170c614426391b2232c5f28c2b10e60f52129c1cd03061ae439786b1175a183c0f385cf09f9094612c825304c209446fc8e050c3a21f445c88bf0d16380c700819d209e17cc131880684a3142c12842638d6e21b2130c0190e9a06743458fc90d0a21f42858dff11aa233c46d8e091c1635a41b88825090e216212fc87f0e9638c212cc00b03860514089c5fd0226094e43f874b0a1a3812089c11304a33f247dd41138a16044c3458fba8227) (q (ReplayFast.packedGroup 6 0xdc08786b10ea23f24089887902a6195c33b8675036207fc2b689550c3a1ff418241ff92ea3bfc02683488363195c3348fc9045a0cfc092876d0d82433c80e8709130615b44268975248a3bfc7fe80532425054e00c8035006e043c7e486b1092227f4333833f003200d401b810f0eea054c0978c5d01761ff43ef8cf682a71da4092833f003200d401b810f1f921ac408988790e860a8c0e68745003a315417a89831e4a3e7c4ca842508ba116c463881d0ab9044e0e68019006a00dc08786b11f9212440898743054602840a989fd0cce0cfc1398cfb18aa1f7c00e897482a7006401a8491006e043c7e486b1022602840e68c090ea21b9437086771bda211c0a986030c1237844ba92450c3a014c026881304d5054e0e68c091cc6079a089c6b11f921ca444f81130cae1b94370867502a61f94766897482a707340a9833f19f2301c0cec84704dd054e0e68bc302b209d2089c89f0d623f2424889fd067e3fb40e687dd0fb62f0c4ba81592235043e0068787016900de2488035003200dc006876510fe0a9412b86710d120b0c648860b088e05dc333877d115900de01b80350e4e043c43e87f71bd61a944128367068a33ea087c0350e561c743938fc9006e010428384910032043c008876704ce1a7c3528ead067e0d5467b87ed0ffa2552087c491021e19a437280a3032631f466d902481470114051410f808a27f4051cc3501fa053201bc491006a006401b8fc90e4e1c7405180d190fa0282051cfc9092200d400c80a101461d9c8b98341014f0d6467d40a38d3e0eac4e9834119f502863ba91090cce1a7c3b34037892200d400c800d0eca21fc152867504ae1a241618c910c16111c0bb90e2806b00d405080370c46187405180a716b60344089853f0a9a132454b8dc91642054c006887f021e379c8a1860b088e05dc1208eaa82a7145c0e68c030422079c1cf8d590bc6201c46388ab1bcd044e053803501a2028c6c684f109e642c2088c36706b9034601a80a301a2028401b861d0c4640646e740d1814200dc05380a30a8e14fc58a80a70146028401b80350c4607341058f28814f029c06880a3014200dc311803509e2372429d8b21039a082c60140a781a2003405180a1006e188c01a80070082211409a810b10da37942a384f5168a044471d8737014e41946514111918e088c6bd40d19d3a028c05080370c4600d406881a31b92143428581830a763f246468b21033a073460182110c1e0e7c0ac811081a3068c068410b8baa177c29040d1814200dc296854701462cb400c8061022e028c05080370c3a188c01a80d1053e1bdc48e865309b60734608821102a635942db90e881a3028c05080370c46116c1118d628147028401b80350a8a233c2a58539014636440d18dcc814700d405080370a8a236c2a585390146351c0d18d5481471d3401a80a1006e151446188d5119e236c2a58539014603443a586b10aa2188c1ea83e90dee1704108810b039a2fb2085c035014200dc2a288d50a9614e42a8874d0b82042c33886530e961ac403081a309b61cf4088c0d50175042e6c781a31b95034600c810b090e0dc40688de91b1e093c6e5410b9aba351c6af824f1aa9028e3a680a1006e14e42a588db0a8a188c01a80a30222351c0858d54822300641b784868147219c0d885f8814300d400580a10c6617bc05181110e9a1d2c37c86b104960a7c37984cf0ac603f427986711b0e279c58e411183e20894051803503e2207400580a10c6617bc2e681110226089c5824113919a22ec5a18b4711561f4c5798409041e2b22088cde5168a14c42a18e031b82042e09a80408147002c05086330bde00d4051800b02223a740854111909242ba085c24b108e158c70b40a38016028431985ef006a1d343a586b10df2092c3f4884709e6158c6e940a1801618042ff811280b735842978d56806f006401a805b0142028c0378f11006e042c056870b023606b2085c1110e9a042a088c03b00de3a7483587d70e0a28a4334837508ca0cba01bc01904ca00dc056870b00ae04440308271091a07dc6b040a181fa028408b805700c207dc6e38df90a8236620fbc50d0a16280a051c05b006a006422d80a303ee045c1328061090e35846a7852b1aad07de22d805b006a01bc0fb874d0e96098483587e9186a1f5c32c86750cee19c437c883d10d617dc3858015006e00ec73390bf0ad2331c1b48d6a83ef00d402d80a308b600640fb8d728147028407e82190e9a37e42988ddc81432cec595852f163d016e01a805b0e9a028405181ff043341ac3f487d70cea1be405788370bee21aa0ffc0a30142016c3a68035053e2fbc37c80af08ba03fc1f58b02810302040d0c31900f9028e050805b0e961d340d180a30a8206846de87371869068600c88c5117a22dc6a78db91b760dc4246848704220f545fa841b1a6d028e0d180a100b61d343a586b1006a2a4c6c584c9099e3f2428b81cd18021fa40ac904703ce06ec10882070dee34e40c481531aae1c2c32b83ff025e1e84214803a814300d400c80fd09e62c7c08b825504ca01846c584c9099e05a41a2835d19e5016e01a8ddd09e600d4085818b0fad00d605081dd047e028c01a805b0e6e1cb40d0818b1ec9068601a80a30142077400c80fd019e2cea02dc035014608fc05081dd0a0e13bc718887d0d16) (ReplayFast.packedGroup 6 0xd044e98aea817f00d43538267054a01b401b850b00321324832845b090e3522036c037006a00642918135021601b413386a70ea202fc06a84c920ca116c42488731cfd035601b8523006a01b43a880d509e209a438e87270e46006407e9101022e2c9c51f80d081ab02fc01b8523006a01b43a882690e561c9c08581350e8a0064422886d01aa4194070887d03bd035607e84f52202045c59240bf806e148c01a806d0ea21a943958727021604d405f884510da329c65587fd117e002c64e40bf806e148c01a806d0d4e1cac3938019017e21f42648c88817f1cac38e87230992296c05040a3986a28bc7ef84f3099229ea04ac5d7214902161ba83770dbd01b601a80190ece00d401b85230e4e1c8c023850b039a06e4036887d0d0615d41a28a551db21da43b58a2e80db00dc0dc81cd006a148c395801900da19bc8be8c3480db1c743918007014213245274037806a00642488037112e01b40428507012a1d9c3b286d913fa1cac0514095806a021401b84e3012e01b43488019112e124412b82670d4a02fc38e8ead067e0d5404a89550fd902fe01a8085006e138c04b81cd003221fc152811505862eca04bd02d0e4d02560368085006e07740e68691092200d400c861d1796347c08a87fd0e3a0282042c06d0d2200d400c810f010a1aec04a86a7053205ec550409580da1a442488035003200dc44b810f0d763ab419f904b0ed21d9c04a84c1097a00742b68cd8812b131c0368691003200d408786bb092200dc44b8ead024a0cfc11680a10cde1b040c9901c810b006401a806d006e043c3948691112e124482587db010a12f2036c035003200dc44b8491012a3f24825806d0e521c9c41c88ab0c0e2494042c9750d4e00743b38fde80db025435d8fc910fa00d400c8037112e124405f81cd068a01b404287f707560d646918bd31a0a188c29d88d915f208446704085806e00d443e8095017e01b41a28fc90d761d0c15a8019112e124482580851a5a38d4704835906ba14ec1d5830105f609941338b4b19a21d9c08b809701aa399c5144085812a3f2435d80bf0e860ad401a803700da044400c86a50ece170c0424111868a21f430e87fb1a46044471a40bf806a006401b8897012a3f2424886bb0a2e1cac43e81cd068a02fc5e9835907561fdc61786a51381025643e8037006a00640068765054a043c03b86e704ae1a940ee82c31952327c4658caa80db073443e800b038606242b985fd183d00de089887d006e01b40b484f3003200d43c381cd09aa011404a8729008213c43f4806f0362131401d856d033906c600c870b015a09c408d8207043a2faa089c03700da05a42798019039a1354022800b0082131c278812f022600743f4870b015a09c408d8207043a2f8c2968bde82d300d403686a702d23f6402684e08327261478f901282d312440b48019006a01b43c3803709e244243fe81cd0c3a010426384710326308c6fd8e1f0a62160c59e81590485064e0c481cd006a1a9c609853113ce2b2a0c4c6030c66173c0f34169803200d40368787012a1ca41518041006e21f43fd81cd008a16cc1a285731436287423889431e3e382474c85310181054e30086330b9a22aa05fc1e702b2062413d4095806e13c40a9406d803200d401b84f100da21f404a81690eca0a9403b82570d4a0b0c6548c890ff614fc05f4169806a00dc278806d012a1cac0a9c4f31869025601a8019021e3f24042406d80da006401a803709e212443488095021e130425e921913fa00742b681b0812b073401a803709e213cc3f480950a7e133c0058169025e005400e80ad0e16391c10e820704e22f8a04ac045039a00d401b84f109e61fa40898095025e00740a980ad0e16188c10e820704e22f6a04ac1cd006a00dc27887e900da124430e8153221e181404a8bf5208e28ac0f34095812a18cc35885ef0df5054e00e804d015a1c2c723821f040e2fd2089c015007604bc090861d1fb215942d38f8302b901b600c8035006e13c432986550dca1a7c33a876509e64094089806d002a00ec09784c10ad2133c3958c8080db044c0e68037003200d427884f30cea1b94329806d09820164550801d009a15a430e84cf015a2fc46d1811b042501b608981cd003200d401b84f10dca195427990250d3e1d9433a86e10a0e145c393872b0146064c5d18c8703ce211c0364113803200d401b84f10dca195427990250d3e1d94329887d010a1c9c3958c890a7e133c05fc00b193d021626084bd00b20074021856d039a067201bc035003200dc0878fc9017e1d9c12b82670d4e130425e8059008615b40e6817b001625541a2835d010a33b42998cf2817f006401a8037021e3f2405f84c1097a016400e80430ada07340ce92190226054c43c819303630cfc3b68cd8833b048443e834502ca25647ac8f25143e21a43e287f722e502fe00c8035006e043c3588fc90922131c0a9819d03fe0eac33387f70f0606c443e8deb1b961ca44558c8f0c1e02fc60241ff833a131c0a9887d003200d401b810f0d623f24248834103fe07341ac8cfb1786199c3078777115507fe3fb81fe833b131c0a986750fee06740ffc34103620d6467b41b19046170a0cec6750fee00d4370865710fa006401b810f0ea2067405d8825003e0d9c1b68308833b1ac46f58de90e5206720a9c019006a))) (q (q (ReplayFast.packedGroup 6 0x9c7828e690d7603c439e80510d0a1372036c03700d2003401a80630a0e009c0358fcf1e0a1aec078805109ba1a7405c4037806a018c283803680d300d40318507004e11c430e807f011201a40a985731c3e181c2ed858880d30224036806900fe1ca401a80630a0e009c35384c70c3a135c270805111d63f640359161247901fe01a80630a0e009c034916b00fe01a40318507017e1a2c01a8d0a817f187401a887d1c6a02fc2fe8636817f3e1c2b78e2a80db01a4358803500c6141c013806d209e1a2c7e4868510fa1fec26e8e3900c214f45a5406d80c6022405f81450c0201b42b18e150a5e374205fc08900d21ac403185070c3a00d48d180bf0c0e3e1c2b78e1e817f18740348035017e22aa067d16b064d02fe41e920d1a890226034803500c6141c013916b00ff1ff43fd910880db18cc0e1807e80d300d40318507004e45ac30e801910fe1d2c284810f00d201b4348897b1fd6022445685cd0c6603ac3fe8110811300d403185090e960064283810f00d201b47f5887f0c3a097c71c863303861ff403fc5ef021101b643f87fb088e38e2034c03500c6141c238802680c7018c006807e80c701a40bb80d1006a018c028851b017601b203fc06902ee0344031844700fe01b402080be80ff01a4223874b01a2033c031861d006a0064044876500fe097c70288650a3218ca044c74b006a1a2435286a90f46097c702838f0c0a070a03fc069088e033c33a80630c3a00d400c80890eca1974330825f0f4601fc379406982ee0344067803500c600643ba897b1fd601a431981c30bde03840bd896308e21f44744874b0eca0e3a0bdc051001a1d343b3851b017638020bbc0cf00c600d43fa87fb0eea3fac03486330bde258c0b4c00d08a901a601a8063019e1dd4348849100d2146c089c00d145d0446006811304bd01a601a80631fd61a4406880cf0922187400c80271bfe131c0348111022705dc75540d1819e00d403180510922187400c887f10fa146c74480bb1fd6131c06888bd116a044c03481112211044e3ba86330bde380c070876712c503462488dfb038644242788dca819f00d403180510ffa033c43f851b0176158c6f940cf8ffa00d4031861d019e3fac068804108e237ec704863308ee17bc6818e071be60cfc42385671fe1034601a8feb12f61a443fe84910c3a006474480d101d61f44101825e81d71d2c00680191c6a38b43ed817721261d92068c74b006a009c3fe801903ba18cc2e688ad071e1d9435285631c35033e3fe8063006a208c036851b0082111c05fc4cf1b8901b630e8dfb02a63822031c4cd00da1ff4031887d0d061dac81440638032018c03680bf099a135c34587fd0c3a044c01a80271b72033c6db874d0d6203443c486a10cce1f343e78dbd0e7633a4075842117e903461b3837119d2353c20584071b7a1cdc64140cf8ffa36e435287270e561e246de8c8306ce107c67440bf8ffa133430e874b017e36e41018db6817f1d2c3fe861d017e1e1c716406d8c3a13340318113003201b4067811122121d2c3b280d0822745ac54241118e9a1d9c068cdb7000e37e2067c4cd0c3a1a0c2b787fb094e3e8c147406d80c6133430e80350ce601b440286a50d5221f42b78db7004e2a146de8dad0e96182c907815680db133430e806d0ff637ec0038db880db19cc266861d0eea1a1c0348027150a1aac33381f30e3901a63ba861d22d6001c3538df916d61d343a586b080c700d40348063099a00d400c81dd0bfe001c31985cd0b9217bc068877501c2033c4b1837300d903863ba8673100a3b3a068c87d115615bc2c28db480db13340ee8007019e17fc31985cb0a3e17bc2f885c903e220ac884853714f601b42798fce819f1d343b381a880db001c2ff86750d6248f437986fb0e5603b410a8fd90b0e15ac6d98b1117121fcc6c44069899a01a405f806d004d02fe35480ce80db17fc31985ef03ba07c42b18da91b0e211442384f31f9e0792034c7fd099a135c2b18da680c7135c013403780c6009a01ac0370a1601b403480bf006a002c3fe84cd039e135c6ce40cf8f12099426e4035806a02fc3f18036806b006401a80bf0ece1d94358806900da00dc023850b00b2033c34580e101a2132453f82951b323ab445c86e11b3d0386023850b01ab1324224819e81a3142c2648da10e5230d2067c069006e142c43e8683096902fe01b84c900da00d435380590d4a099c03480370a1600646ce87f70ffa002c6cc8623119623646cf8d49090e0fa41f38cc1062e3db435981cd041a088c6208abe80d301b401b850b006a006405f8069001a1d9c06786a701aa1ca438f80e114fe03446d040e1899200da06ac50b099231fa034c0bf00da00dc2858035003203543b2878700d2095c133845b090e0b0c63a40d58cea02fc0368037008e142c01a86b1019e038443c872914ba44241d5868301a9038601a80370a1601b405f80cf003203840508a9f099229fc8b5800b100e2a6c45f8a9c81c301b401b850b10fa2a7c1d5834106b23412067c68b0e4a1c8443e8c98817f03841518019006a02fc3b380cf186903861518019006a02fc3b38c3501fa19d415286bb00da00dc023850b1486442443e868316621c841d580d586821dbc2ba8ed8817f0a9435d806d006e142c01a801904d21a1434f80bf01fa045c52180a10756) (ReplayFast.packedGroup 6 0x287450a8f1f1e4a203c15682f4844f0dd41bb82910a1a02fa111c6810ae2012404d850f040d087e76a84cb071a087600c8214813f027c4a841dd80760ccc0ee4219801a13e210ac8030eea3452109c68b111e1faa107c01910063452106c67510b63a744384207895e18c425642058cea46a2101c60b216d0806151827483ff3dd4900419788ae20340cb83c283e7019c07e84f3115e02320f7c033099247a44d889a520de1ac43a9885b0cea179c12541e5909a1b0a0efc0ff128d0776145823883b7217c21841d7898e133474441d388fe39820e8c27d1d99073e26b8058837b09fc7b840eb8cee0a3407541b98ef644ba0d8c221035b26e47ac8cf08353245c4d1866b005e15a4066419f867e15c4384419d845a00c474289a320fa245c17a80672419062642680da830f019c07d819913a905ee3ba8807222105de3578a7c82af131c283805882a7315402291f9003a3f6409741458a1e032a094c1231351044676182f4821f0734139410d84820b0a084c67701d700fc11c40e188d6250206dc4cf1d0900a6005802881b32134742402980523a12069c19900f9034601880cd89ee128205fce9d248502ee0908565125626b424f40b98242404a050c7eb04763bfa04fc84d00c501fe867806d867e1c22034c56d0069018e336844a80b700ec7ce8740807b00cc09085651f5a057201bc4ef015900d600585c48053131c2e2401b98be032a00cc019006a00dc014805b249a01240b88ec7024201a4031806b1f9e06b4036807f053e2fbc054846109de006c01e84c90cde15a47e981791e5632c44fe8671069101fe0348063006a0034317406d805201a403181ad006a3f3c035803702e63b1c02d924d00321dd4403809f00da1d3403f86550cc626d405080270992141c0ab871d0252370c45f8dbe8143201c3ba80070b7243141aa823d239901fe031809f006a01a400c805b00d600a47e781ad00da11f43a6868b006e201c3ba8ec702e24934024807f04fa0284333806b0036124c47389f4814319a4264912309e21c3203fc06b249a002c054801b1966132489180270b8a268c283856d093501b6345829f0d6202a412d801b0141018e034803700b6018c3ba880721f201a401a800d00fe4872031c03700523b1c01a8063001a080403689e9067e186a031c069006e00a4763803500b649346ed833f00c63d14284898313f638f2034c03700523b1c0908173006a016c00c845b090e01a4017819b021a02e44238319026e253c4c68e69079a0f1c13e827f06ea240205ccec70336493426480b9001a02fa05cd24d0992201c7b68ec7005e04840248675037a41444a58fa31e5a3c1473487bb0a6e08140764069803200a401b8173090e116c763803500b6493405d8775100e027c3458069099202fc29b86b121e615ac00385b9053615844b1903703a202e205fc74d1f8613c489188490cda408a05dc035005200dc763812100b6493418c8fd28173124c850409f806e00d402d924d001a21fc3a585091ca20f9438a407f80b600dc01a924d024a0cfc906807f05ea02264c18081909a333203fc2bb09ea1d34320864b0da227b46288ccc80f3483417a406d806a487401a820113e6264415d8029241a0202031c03500c60f72034c00b113e075c28e861080c700d415d81da80b7018c02d868310fa00d41ed822113723b547ac8a1b115222cc0908cf080c7016c341806910fa00a401b8035067a402c024857504420d744d889b91daa08f44d28f5914361f2c320918700d63f3c76380ed02423b4202dc03500a200dc0058019068a01b402d800d0e9a3e1c28d8e890af602ec885806280b701b41a2803500a21244034887d006e002c00c80790d623f247c3851b1d1215ec05d84d309aa016c243807f115620e4333867704d60afc865407f9a4634b43fb88cb10b234ba03cc87d006e002c00c874b088e348c69487650f0e1a946758d2d0a7e232c67d86e71a5d01b61a2806910fa00641ae835904ae08f4122806d00f21d2c3b284471d3a09bc22d893c80f300d43d1856d10fa1ac428d8e8922e61cf43fb91bb0f8a41fc233406d806e00d43d1857b003200343b3851b0e7a1cfc35b88aa80d300a401b817280c721f46948d1d1a4a22ac46588311a4d016e43e8029006e002c01a8f871d1215b42bd8345098e016c1ac91730fee1f1450d884d0d95016e43e805b1a46338446c8d2c80b722ac418883912c61fdc68f8cdf11a634aa014c06d06de01a401a8063003200a403682670ece016c311845d006e002c03c406d80b600a4311845d006e002c01a8019091a018c013910b00da01e6028924d1f0e02ec43e857b1aea35e445587f7053901b600c848d00d300a401a8063111a009a031c623006e002c22e805b005200d428e87270e5635e403c8419084634cc5268be280b700a4311845d006e002c01a801910fe1e1c3b2802704ce12346bc84470c16305c92640298032486c0e4862308ba00dc0058035003235cc5f1874b0052036c0f78b02805307245f18a6f1ae6009c02d8d610a7a2c0c030811d013e034c06c80cd0052074c0c381e0806f00d400c861d00c6141c01380690e9a442c01b845d03e2486c6b94037803200d40318507004e01a4885806d006e03e401a806909ea1d340318507004e131c30e855d104e26fa01bc03500d2003401b80630a0e)) (q (ReplayFast.packedGroup 6 0x87e090866f09960f3c7da833d188e07342da421d8016149c48542159f3a00ec3854207862e0d3c2da41b9823e04945c041af8016210c4228893238906760bb919b062a04943b684c700b2141c022819d001a30d43eb88011792110421c82f30fda260c2b689551daa43fa0cec06f0cde44cc35d818120923fcc4c1884b1d921d1413b906d092e3e5a0bbc4c70282466a0b4c233226216ea0a0c06700b2141c022846b128244d2096c31702461db4116866f00661e5c503907d122e19ec0328375240605dc3eb40b380c6006442f80b30281036e0068e888167006403b8063016607ac3fa85730cda133c06d85650066422a06dc063037102ce031801910be200c91940638166018c0b480db033a02cc00c880300ee0034822856d101e257442680c911fd036e0ce80b300c6124400c880300ee0ddc096856d0b0606bc1038045039a203c902895d061e0c4c42684cf01b613c401d8f8911c6049c21881e710a20e645eb42078166018c0b4c16900ed07764c2892f1e1906be2b6804300a212dc25d920506260162096c0b300c61a4400c812d221d067605980630d2200644aa812f025b08bc0298e5280c701dc059801900c600348224063825a06740d781dd241a088c03b89b1134a018a0eec1dd025a15b40ce81af067a048c0248f0712ba256476a8f2511d2081a0eec1af033a006405988030eea084c19f8f071f1e088a0d7c12d035e009c28380b3042206742b681dd099212a20eec0771362269483741af816608442b6812d0032200c3ba8077098e06bc1ba920d06ee1a0442f82071d9e26c432a89a51d0a417a0d7c007098e02cc108833f033a048c2b6812d0032200c03b81af10be10c4187923905d906be00c8ef913063b54256867d0d0246820cec56d025a00640598803033a23fc1bb85b9024a0cfc0138507231a25744ac8ed51e4a23a404d419d89ae012419f8125099615b409680270a0e3e4a096c045025a26e47ac819d0ada47e20cec0b300324114340812d1eea27e428780770d5e0a9438c883b0d26200c43c8e530fd904b605980450032200c09686810a1e256c25784c70ada132c01a4163805e019c48f412d803202cc3ba880304260cf4822856d008a04b40ab864711fe0ddc3844157895a055c257412d803202cc3ba880304260cf4822856d008a01dc09690cf0e12191c479412d81660064822856d008a00bc0338c4312b247e2059c0df00ee02cc091812d06821dbc00c8163102e466401980450016048c116884d13ae019c86787090472448a0b1c12d01be0d043b780770ae6203c384895d0312433a096c0df0166048c03b920d242e260c42680f2821b002c8f240f3a24641bc07940df801a01da059c077001a0d6409283410ede02cc7e4810d242e037c03a8a1f025a146c7c38d0b0ada454a096c125242e261478f8bd4821b01dc00c8375219e48341bb84f70a0207341988bc303760fd206fc0b306b20d0403b80df003215b43de85730f723e1c40b8d2d19aa073444a8159179d037e0929217130a3c7c4c1884d0cda0d043b7870900a23a1c28d84c71e0a3a1403580f11f9e037c05fc4f1035d02ce03b84c900921a0c09283410ede0e940ce90ce814f141c68540858cda194203bc01910b6029c4c181dd042a01dc10e876f068204b203bc215016619d400c837506ee200411381631d3a397c05f8c55010a1d7407e8025021a0b0c7558255047a22041a0811715d601dc57c421583ba006471342118086012409741dd8166029c50d80190fea205c8dc8802836b1dbc1d8412d825a0bba059c01910b619d477680b322e6058c0538983024a0cfc90b82ed0eea200c18787a882c70ddc14840b3814e286c4c1895d0032216c33a82150d0615d41a280730fea205c7548f070ef60ca43d740739d9e10c4039877a814f006442d867502c6205c74f801902c6205c0058ed51d3a087c053875312c2083c110888e814f00640b1881710b619d4882821f1daa088410f8163249a01440da81dd068222044298e691d3a006440b89fb109a216c10880b50a3213cc05987450e2a0a8c7ef827b0406029a059c00b0032216c33a89670de602cc4584211a49a19fc028800b098e010426a884f0c7e1c6438782a30e8a03c407b8915023a08420eec76f0032058c40b885b0a0e40bc2188975061e44ec8fb41b582c6493433f88811d3a006440b89fb109a216c33a8e51041a1fa40da84ef0dea04143a284c709aa1c4431f849d00660774218832d23e1087e0b189fb0032216c33a821f04760a0c11f850d036908fe4a1850d01fa165a11dc81700163b54023850f12b61a042578239898e474210fc01902c6205c005885b0cea3bb43a989610522245443c888f06ee115c1a08125039a118a0b1c9370032216c33a821f02c63bb43a986b112fe09f427787e9041e3c4c07e8031011d083e7e4851b0cbd05fe028851b02fd081609182910fd20c4c18e819b1eb5058e10f849113f6006411c877b041e0d142b98a2f0d2a058c6ed8205024208ec3db40e382423c7c49780e302c108ee440801910b619d43fa84710f8a041450e81b5125e00bc0cd8884840b0064459832906ba0d9c1024163841e15cc1a28881039a0a9411d837502c508ee15289430fae019c099c0fd0265083e11c877b041d08e600c885b0cea375411bc33f024a19fc3b7857314ee) (ReplayFast.packedGroup 6 0x1324285808a802b010c3ba80d70d22124400a801902262282021c0d70152005400c814f045a0494021924d0422019c087802f040e15a4120823a821f035c021924d029e049411680a9002a00640bb80878cde1b02021c087002a1ff4021814f021e02a400c88a110f21434127884703fa28c451a83d31bde3c3c2f44087802a02a406b87fd003222843a5897b0fa207c430e88a302aa085c0e182250ac62cd46e880871721085e2b18e1082ab005405480d70ffa0064450874b12f61f440f88051042e05f2021c0150c3a0064450874b01ae02a44518043008a443c23b87d103e2075412d81551a3e086c12c425b9846070c112821b180a2b2c0438b5484b3347c5b481c3044a33dc0438af483e3187408181f11c5a2cf416e805f0239093e2868e9d0522476c0568945097d09060188916829f043c00a8019029e3bc20fec74b0c3a23720a7c0150032466c00a8019069e3db406b814f025e007c240414f81ae005400c8207015200bc0338045021e1ff41958951125a28440908f6d0d22124474e8667034a193c8b4410f802a006400688a0820f275c81040df83363bcc33d40dd8722427206bc0a9002a00644508509099218544d88f75134a27e4787884e8153005400c88a1001a02a2056c74b0a1a1c52054cc3508821f5a042c6ad0fcd005643c8893112222244478015010a00ec06f80ad0152035c7a5800d0fd1035e7d2806b00b2037406b800d00ee39447228801020e147c26484930bc231c41cc8938820f35040e48272815302b400a80df00b2021401d888f1112224410c80a9001a147c27d84911f3240e2054c015010a00ec056806b1126041c0e481a70152093c3f44107911e0214056801501be2224448889310f2041c0068e50820f01ac02c803b020e02a408780db1a8201dc14f837704e5043e10c851f00b1041e10c90810a3e053a056c01501be0164042888f1122224c43c80ad04321492056c00d00ee0a9402c803b10021494291849300e2073413987e9127202b476680532285037e447889301be0054042888f112621e40fe8e430482043c01d8f9d04b201ac926800d21f63a3c14f80a9020e136c12e86a323e1096672182590483003440041fd810a223c4498879048207f41bb82598346003426b810f1ca2014413981c503920a6a0fec377021e49340fe9144821f0034728810e84a7003487a908f058630d2120c085002a223c448889310f200340668c350fd201bc4008e510076185487a908f13720b0c4cd8241034e3f3c054424183920b92066cd41039a1a442488f6d161e3ecc01d8e9d00de3e243eb87e9186a2dac333804d00a6056433b914304d602a416681a708b203fc55e4085802a223c44988790482021406682a500ce094c12c84c70cde00c42b1849f13463e2c099425990f2224c4478015048202140668253039a019c02282a500b2141c06582579282314473a4253839a019c02282a50cde094c02c8507019625044a1846b13323ecc7b68d091f29094e26391928037143c00d40cd911e033492691ef048109464298fb30cb219c433b83490072130a066c085048200544478891112603343f087db0fca125433780310ac6133c24f89a31f4641f4111914500a239a400687931d62214c338814d807245c475940cd8482223c4bd82231362269401883a6810b090400a888f1122224c43c80cd235e0214097924d1a1a00741528273001a3152042c76d045a002c092858d009234340428e9d05220944731850f029a079c07c80fb22e9021602486810d5e02143bf42519d3a0a441568e6d04e50336120888f112621e412880cd048209443b6822d0ac600c43378015111e224c2b681250b1a094c0228067101e27944ac4253824a00c4267849f134641f417a800d055903362b1803123da08b4018866f12f6443c09282a5008a019c0e6801d125609cc4d680cd18a9094600a91ae84830904449424f801a223a00ac893002a090606f888e802b0054024888f0d02142401985690cde431a11fc293027d08ee4a5813c802b223c44988790d2200540978955249a149c62b82a5048608ec92681cd054a2554097800b0242404c11f895d12b23d74426894d132e00cc216842f026e0e842e2846706450056348888f112621e400a897b221e0a94026823b04863db4127833d0481093e090901312b2253401985650279090e090806303270cfc0c98f44847f007c0e681211cfa404c4ac8f5d1e4a265c2178375057a3d14031423b803e0734090830f1cfa404c7ae8997085e0dd415e831700c5005644788930476005400684c7024201dc0bc87b0802b08ec00a8026847715b444981211f1a25644a6895d109a073402280150476131c01e813f0cda01da00ac1210066223c44988790a0e010411f8565002a15b43e88245027a093c7c6895d001a133c4268242849f159406d84cf00ee0c646d38e8f0f1a36a2122c12112962544802884d1f1a036c2678243827e01da00ac56502421a44019897b221e01140e6804d002a04f44a5900502b60cf419f8f6d048312c43f74015802a07341528121061e39f475d9013032225747ae8943132e032c2cb842d00ce03e41d98740847f002c4aa91d6847704843488033097a130455087db0fca007c2b2813d061e32c403183088473003429280b4845f01dc3b68c55063d089e152850f0e31)))) (q (q (q (ReplayFast.packedGroup 6 0x1a4187885300063a7400c815904e204447b68ddb1f662c3c30a83090cde13244d88251134a461c3f4823102120ff41a48ead10162a740d18a88822300640ac876d055a0cfc30a8125022101a60348e69044600640ac861513623c940b38a290476222a0b3c069044600640ac861513623c944d281a10a4e09c44298e9d04ba3db47d98b0f0cde13244278c350fae1fa411882b3021209ac33886870cce47c4087849310c2059a111ce6900063a7405b8eb7056e1db4163898320fa3b5450386150202074633785e8834339a474e84cd034202dc75b876d058e260c76a86150dc6141c8ff41a1800601a42b88049099a00640ac82231f46272414b84a280db39a405b806d20cd01a674e806903a23ada04dc6810446026c293856d01ad01a6001876d0c41000e74e80031cd201a465c8a29067e0ab43b6812505ea260c4c2884d034209e443180e392f649342b6856701c509e60d080031cd201a45148e9d19720ab43b68125067e0bd44c18ed5109a006474783dd0c2a09e49268215a04e478a0d0c0031cd201a45148e9d19720ab43b68125067e0bd44c18ed5109a0f74148878f062e18549268e7503660852034c0030fea01a40d08319062a079a0d0c00300d20144926869109221fd474e81a103ce1db413c86670efa049c16fc2c71306213473a42c7824a3f7481882f2824f1f5c8339017024e0e6213cc7f50006079c092876d12f615b492686910cd2195c0aa84cf0ac60cf41788983130a213478f8e75093e06cc8338fd51f49079e34884911d3a3db4756825102a906860018069249a037e09080cf899e311a036d09d06ea037a034c0030fea01b400c827102b21a04067876d062a0ab412e897d1306131c2668ed500d2026a067c0cf051a079c084c3250211033e0f38f6d00060684159806d0032056413888530fea3a747d98b0f23de13243eb87e9072a0e5c118826b0ce21a1c3ad8ead23e2043c355849310c2033c2bc42318076214c16384c308b2121453281a314d1079e001806d03a300640ac868104e224a20d0c00300da00640ac91ef18690566782810080db000c00a8e9d20ce3adc0fe909d036e0adc3b68125062a0dd4179898320fa3b544c486152092040437487fd108e002c1e288c111b238da01bc31503fa037c0cd878b0795000e3fa800300561db401b806700da47fc283804280db03f434580151d3a006411888e0806f30d40c090cf056a01b42b682de80571a2c00a8e9d1eda26bc0aa81d10032073469088e10202141c0d1903b006e47ac3eb87e900de449417b81591772293c18c8e670342042401540038fea1434001801b006f3db402284f30cde00c40e8849d19b6268c1a78fa309be055200dc1e71eda14340228c350fd201bc1e48a23039a19bc0e8801b01961a444a08155021e31441a889551d4e3ff48a1803683cf143402280670792288c0e681e70d0224a401d82d883cf3db403381d10cde0f240e68f131d3a019413c83951b2a0114348810f0ada25542c1803d0ac6079c0668bf083a31324267869112aa043a001c50d008a1fd474e81d1000601940338f1304f209dc511837506160c44267895505c610e406b43118cde3a7413c8375024a1db414a803b06220bcc4c1884d1286127457784ef038e069c38543119d3a0a5433783150f1e0dec24f85af08bd0c2e337876d0d0213244be878f1e6907463b6850d008a1fd474e81d10fae01bc5118375062202dc18583150d0247d2188c125039a0cfc0658437055d0c2e348806f0fd21f5c61a8125045a005474e80b7087210fc21980d705ae05544aa89830cae158c267884d034a46d40d991dc83a31434021c0fd024a08b402284f30cde11ac01888090d8224d43b98043099e023c15181d1025d0c164a5812886030bcc761822085ff0a441bd8ebe85f724d44a78128830f061c76342a79d3a0a24153827482d305a476342b1864a3ecc1c5831b068e0ac4186827b0cba43aa177c12103360b2a173c9b91eb24632102c34100ee1dac33780330ad23d1418b84a1040a41f42778efc85cb1a0c1a2857500921f1c50d8a1d1daa3c7c110815702422e4a168c57505a10b8e00c8527025e255402982df9ca6035a16ec87b138d0b6e146833302110b660068f848143005405041d989ea076216bc31511ad05a6022816885ab15c490842d38d063bba168c04722ed006e023801a844f1a0411342cb8066221a0f9c03103e505d615b817484e709cc03142c5a3ee2552161d1690ce90afe341848e857b346c18842b980ce47ea0fcc31903f10abe80e80628557048c50c42a98cfe44da150caf110b10a760228e32849b011412642998cfe29da149cb6300c503ce00680f2851f217c1d7428780c60ca20bcc17900c50a1607e8d8485031a0c1d242718a0e4692137d1f31f65099e005896684670114119426386864442130c66b1e01097e00a8452825704ac2b0425da28a018a10ec0150439083e35d820e8407080c00a41f78a0e07da080c6b10201096e28683f2804f23ac01340b19cd202c212cc0150855093e077906484773c842c642259d3a09ba10dc3771d95085e78985d083fb09fc7f441e99eda07a20f8c0151ec5070e00a8efe82ef00545cb4155802a1faa0a7c8b10029044e4538014821f00545a640d7802a1fb2054c0150dfd022e0188067008a17ac021c9ad1372) (ReplayFast.packedGroup 6 0x1fdc75b80fd044a09d442384f300be2d243788b2280d3014c001803f0fee01a4004838b054e3a7475b80fd0ed609a408b8b430e963fcc8f586850dfa1cf443c8507057e0102029c003007e00241c58e9d1d6e00ac41180531fe646141128275003a09f403686a903ee00c40b4406d8006010c132882480a700fc001882300d200241c582a71d3a3adc015887b00f6124402980970085014e3a580fd1d3a09a433886a90d36045c02c8667012a2d1a01fc06900120e2c1538e9d1d6e011403380fd0056000c01f82690ce2045c03687f900a61aa434d80590a0e02dc03d84910cce033415182570189033613d899f003a181487440b781ea28b2029ce9d00a603d47f986fd23d501b6338800b103e01b405b868909a61aaa05bc50d0aea148c04985b9165100fe0158009008600fc0b64097805605b203dc52308e2024a036ce9d01ea3fcc7db90a90e763f8428381c70cfa0b4201fc02b0012010c1328e9d07160a9c01f80691d6e03f400187f90ae620a403680f51fe63f840a484cd166e01846d8406d81fa014c08c806100ae016429184911d6201ec11485250c1642a2034c00907160a9c74e8eb701fa00ac001806d0eb61d4c034803f00861fe42b982651052014c08c806100ae203402c84f30a461244758807b0452149404b8605121e1b9c6ec40538ae614345978b370f66148c282805280db00241c582a71d3a3adc07e802b00061fdc03682690ce21a6435387510d4a045c02c887b148e2d2c33380958c161e0c089406d80061fdc004838b054e3a74015876500863fcc132822504ea209442386eb0dd213cc6f44069801200ac3ad816d0085014e302823880870e2c1538fb31d3a0ac476f80eb068d00fe1c58fb3007200fc896400980563ecc00180190012010c42980530eb61d4c034856d0aea1e8c8df8695007200fc09d40538086002400183450056014c034820f05ce0882034c00900060d14015876b23660a62029c8531cd2002c00c8fb31d3a15b42ba8f870f46124402891bf0ca6197434a8689007200fc759924104d60e5c1b18821122a3e9c4308203029e174c30784ff01ee09b437b40438012000c1a28019005603f40e680430a1a0a9444085970c52250c3a28999012a34242164043839a011403380fd0012006401580031d3a1d4c021893f1fee0254034856d0aea317400e8053009a05bc03686770ce209ac85f884080db00ac74e8031030d01a601580190ea6002407e8067008a073402189411eba000c1a2918c8013000c3b58573001203f40368068812b44bc32b8e5e80db143414c898f0b2d01a600481cd008a019c07e80030ae60d1400c802b0ea6010c4a08f5d217a01f2021c0c10306030a004c0030ed61fe41728573068a376c02884f31cea158c8c489a3001e0024802873302ca0aa40e2851b16ad006e07e8067008a006a015ce9d00563adc1c5802f00061dac337856909e607cc2508191032a066c4268469052228341fb81f9225100ae017866f0ad213cc25089a3135a3e2c49682ef145208946ed8065054604ca00dc1cd068a00640b2895d1eb2250c50f80c301820a643a98182800701a4022806d0036000c015804301aa035a021c00300d2019c00d80428057000c034801b008a00ac05b8257097d00ae036820701bd000e04a80028037033400c810080071f5c1ba806d00d2000c084810b07920064293801b0055042e03680030eda0c5c31041098cde15a406b867b1ea2316206bc9550d223db40f8810f0032149a04ac06d00d2011474e84cf02420a540368e9d12d64492036c06900da025408081091d3a1f9c0c087d7186a10cc21f843901ae0a8c01d806f0fd2011400a82d71306213476a89430c2a2bbc0e381a70e16158c0d940d7802a067409282d71792260c06b8ed5031a2552084c069012a0404036806700850406283850d23fd038e187831505fd0256036876d00d2011400c80b7012a049419f80cd019e12fc4a089811eba054c17a40cf867e049474e82af086e117a066c5070a1a1c0a04ac01900da1db403480151d3a03343eb821b019e1a2c3a988e1021602541cc8e8f033e0872067c0cd00d2148c1298058819b01a42af80b780320a8c152810080db01a40228e9d23360734036850b0cde45f426480b708be15b47bb40b780d201b4285919b039a00647b680451d3a19bc8be84c9144600ec22f82d912821c1c7ba86e280db466c0e680191eda44bc58780451d3a12443488ead0cd219dc338806d021e070c8878527003a0134267834909c20a2402c825b04ee27bc85f82cd059e40cc08a82eb17b501b62488e9d0d223ab4334919b039a00647b6912f1f6601144aa8583099e01b438180590a1a27bc066406d8922141c25d814a80d33a74734885300d212444bd869100a201b405b8eb71eda079c758801910161f640a640b780da01a44bd856d249a000c3b68125016e0c3c08883150736006415682911d1e0bd44c18985109a27442678e75052e074a05bc069024a1db4036924d0d2212440018e9d016e0064156833f05ea260c83e884d140e0b0c333877d019e3a3c10a40cf80a2124473a8126816f1db4034924d1cd202dc16f906680db01a49268e690ace033c18b806d062e0cfc11780e31309033e034924d0242376c18c80ce80d301a40888109062e1eaa088ce691d3a02dc18a8eb68213)) (q (ReplayFast.packedGroup 6 0x2614497812880e703c401380f700af04740ea404f899214240368009213a0dd40db828d1d3a32e442982b71d6e000417d805701f2040c0ea817d0042013c02590c31d56097c26c405780da002474e8cb9033607f42798090801300bc0368e9d00ce03f400480470a46024c263895b136226e47fb8c431c26017c1c582010381002607e8067005e00244ff8fd700be01cc02b84f3011901ce00489ff1fae019c5db406d800201da034c0010ce90186031877a80bf000c017806701fa09f48594057800201dc0c8819b06f611a442c83f6801f0024001803100020a0c03b87c9000613cc4ff8fd713f2260403380fd011e023413e8191001e0eec74b400f800201dc1bd885906620fe2004c0010006019c03b800f0f920024022846a8057395c40b4009800624d401880010006003c27980770f923a7400482a318960a0c03380fd011e023413e819103323b1413b80230ede3b1c2b9804505c20c82007c0091896000c00789350035003e00184f300020a0c0048c4b008a253c4c08eeb02420004001850d057224c40cd802f00ce19d43bd82410c9a395c46f4009801e1d143a580011d3a216c12584ef0cea1bd413e850d0006019c07e802b011e0024498402b8062000a007c00105061434001806701fa1c5443d800f005613cc2ab89bb00133e2c004402b9302000442d82830cea00aa021c121008a058a015c4cf102e01ca007c00300ce03f44a08009808a0312001c00100ee30d40c082a30a1a002401589f900060a0c33f82bd001e1c4a001c02b13f2002400080770302143461a82a30d02000c389402b800201dc0c089811eea00ac264895a80571f5c1ba800100ee0f240a18282801f000410684ef00ee06042868c350fae0dd415183c90c7e192c0018283001e00ec0228343024a0bd44c1884d12862bbc0e38ec7099e2342007c0030c9618fc000820d09f213bc03b81811d3a1f9c1e487bf0066260c426849d098e133c0498239102e181401a40038c96191400080770302143474e87e70792011c264800309563b0c3df4009800201dc0c087e90cea3a743a2874b203d000e00080770302143434084c9008e12ac4dc8e130a46024c61a82a300762bbc0e38208800300ac001800100f9000e0048c3500020ad40c08b5d0056000c07f81cb001e016c22c834503762ae455e836306b9003e004800102a206045ae802b0fae0dd461a82a300061dac08d806100ae07dc1af894113023dd413791e90139000600480031d3a19bc000850d001e006415e87f707921f9c4fc8def0bd1000601580090fae0dd461a82a300061dac83388810002010c6a08d0d04e5010e44084c917cd0006001800920ce2204337867f0ed61fe42678563008615bc28482d300023cda021c00920ce00ac00182371a81003e004802b007601bc3eb80030a1a003c3fc84cf0ac6010c248857300be01a41e48eb11102073410181150976307a034c0450056002400180cf0686038c164405f8ac601642388df28087148c0e7400f8a1a002401587d706ea30d415180030ed6010c02391e90a4626c44dc80591e4a384c12987ad018a0f24071800f05e5010e286802b00121f5c1ba8c350546000c74e80450086220422f834520f1010e0158009008a00ec61a82a300061dac1e480e307c63b1c4c181c712862bba015c0090fae0dd43f48e9d00560f243f38123062e19ec19b8983130a2134497866f0ad200cc09f84a105962dc4267853f0782002c61f402b80121f5c001801900562d743a980430cde15a4019813f0942133c29585410a7e002c0c58df880870d1409080378d8e268a015ce9d001200ac892831900060d14090806f0fd21f5c61a876b110219bc2b48037134626b4426837d125a28348bd83b9059500de33785690066218c09f84a1098e133c29f80b50016080c6918ccf047a0392015c019001230d4151806f00063a741558983109a27ec01b87450ea619fc440802b11fa08fc38a40378006002474e82ab13062134102402b8012000c74e82ab130627ec4268c350546143444087150e8a081200dc4f305710026015800900061dac1a18125006e010c2b9801b01c601b474b905d2361010e01b802b0012000c02180e300d2017a036ce9d0cfa19fc3a980b680d3000c01b80090056010c0718e97130621340298985125e250c022856d04b612fc11982a3007e04a4763405f9d2e261478f8045024a0d0c0b04043806e0024092822d00061dac00d856d0086096c2638086808700dc00480fd1d3a07ea01bc00900060d0c01580431306261403a884d1daa24bc50f822100da19fc8d88053006e15b43d186950d1201ec02f806880f7214c01580091d3a32e40db828d006a2084135812902d900de00180090086260c76a8221068601d450f802b00da19fc8d8907d1312261478f8937024a1dac74e82991d5232e40fe909d06ea00dc27980311d8e058408190de80db1d4c10740699d0e3a2444081b480bf000c3b587f50ff2014c74482c50069014e263916e808739a40928e9d10aa05d2015c0030fee0064004802b007e0c5474b907d140e074201fce9d05224762015c0030fee0064004876b05460adc7f9867f10f602b44fc8a0906861f0a004c0031d3a002475b80fd00ce011401f802b05463fcc286887b018a2514056402b8056002403480431d3a0e2c0298003007e) (ReplayFast.packedGroup 6 0x29e4548854b03b1009e017808f1cba009a027c56900023cec5058ec906f5012e01781210351004e3418575008a3cec5388983130a3b5478f84af017a004a01fc033149500e6116803e8043133c0258021009e01dc01c800d03ae15cc1a2806b00da268c891406d9e0a017a010c04f00ee00e4059800d03ae008202fcfa3200a08840af80510a3646b2027c039009e017c034c00d2105017e027867510b228843b78343099e00e42b28033046a0c3c21887f508e23a1c2b985ab24523aa2027c039009e000400691788043066c010839d12e1015e0ea829a8047008c186404f8626077474b40398ae604840228039068a0734121901312ba25648028f59109a250c4f189c9143e013c3b587f90ace3bec14c85ab0b5218f42a685330f2e030c18c806707dd013e0648076807301142b98121000200e40b0895d109a032201cc0010686003401c8f3a809715cc3fc8785139e213409f404783363aba01fcfd10046461201cc067008a04842b28039068a404c4ae884d034a190c068800080731594033802f008a15cc09080010cda03444d189ad200a1ccc120892d10123a2c0b0815d0c9225c409e838b067a07140cd830f060e11a43bd844f10f23fea01ac0fd00ce133c015c03109ee2684742402784fa0be2012c7f50861008601785652441006e2b6833d0385003e11e801080130c541494007801a0002001c031000619b436a400380ce011400181210d5e001c02c84c71d0a26b449d808f01f601f2003c1211f16141c119807c80070dac36a864d122d000603680010006002416d800f1cd20adc429909d01ba0dd401280070cba1dd43bc802100a21e8c03986050082144c850801b004e16240b6402780e618143bc87750cba009c2c4800b1d8e205c311857e804f01cc3028431065a09ac123843b01da162408e8ec680370004003877900da000c0078e69056e214c004909d06ea0094010805100e619743d1860501ba144c85080410a0e1dd400d81b709e601a4013914f1b1e1aac6c8875b119623d2013c81b102a187447a40218eea0a043e44007804a006c036800f213a0dd40db80010006002427987c900d200ac34085090042001c01f856d0f2a129c53d89b1106a269479291870c82009c12a8269009600e434b8a270faa047c0f1830f05e5009e0368003000200240108007004a13cc00d802b007e003c3ca86050a3e176442980350b0e3b1a010c02b004a006c036800f213a0dd442982b71cd20004001800909e61f2474e8059050a009c03981f5050200843a2874b002a2dac26e8266807f00ac012801b001e214c000806d0006002427980070f2a362401f804b0ae200d4763403f800201b4001800909e6001c012801b00561e5453d800f01ba3a7465c8853007e066401a8b83007206fc5138147126500fe6c485711d8d00d6081811d161500ae036800f213a214c0db82b71cd2000c034849100a220d403984b9005601b40018009000204ac007909d036e01a424888350d121a5400d82830cfe01441c980dd10a60b6c3e485130a3217948508933065a09ac01c8a27023e0b842b98130805700041418025001e214c03682b71cd2000c2798e9d02ea260c4268035005600c4202403580a2001c26a80f700ae03c2015c0010506003c0368e9d02ea260c4fd801b020a00ac01a402580da003c84e8853036e0004001800905b601a426784c90922009441a86950d1205bc8e44025804a01b474e800f0036131c04980010006002426485130a32133c141817500ea287c17087c90ede002c07480dd0cba1de43d190a10ada1f1c3e587f510f221ec485402580da3a74007801b098e024c0008003001213242898519213a133c1418175130624dc248800b01ba32e40fe81b7056e39a427980691fbe1ba401289210bf2064486a81aa804b20d476786990ebe205a00dc00f0036131c2648e88803701b400782b71cd2000400180090f92006c7448031070241243ba868b0145006e036800f056e00040018e9d000e3c54018804e801f00040368003001213cc07e800f004a016401f84c9026a392c4bf8a7b0036442201fc06d0006000400480250062003c7f9803f1d3a03f403387c9045a13cc7e489c3008e133c0228125122e24c40b5808c808f016428385570aaa1d1405b86230c3a3b1a012c06d001e3fcc01f80030002002427987c91d3a001c78a802500ce08b402281250481009607e8067126200c4047808d07760ba200dc50b008e25dc7d189bb0aaa3f1c4af400f80da000c07e80670002002427980691d3a003c2868523008e01642638f2d136226e47d18ff71c2626ec06185550aae071430987450e96216c37a827d051202440c881ed101a312411540038006419a004c00100da3a740048ff30036412478a82830eea1a2c91e80070145006e03680091fe600fc74e807b00363adc744920d02460c4c3b78300803701b40048ff3007e00040348e9d003609d413d805f004a24c449a8fa3129e04a43bd91730aea44343a7407b80da00247f9802f00023a74263804f00ce006c13a805f12623e8c7469173008a08b40918240803701b40048ff3007e0dd41c5812306261dbc1798983126e006a027c001000e131c0368ff31d3a39a475b909d07023f240288743088603da004c00100da3a740048eb719724274091831306ea013c141876f05e6))) (q (q (ReplayFast.packedGroup 6 0x48409b830f002d00560028007000204841168313004e00dc27b817b002a483404482ec806f009c0cd81210271009e0088129004b06244a84021a3161e6a00fc5670656462c1304017800a0e2c0f4401580ce010c49a802680230014348895504b1003e00a80058022003c02485750d06055c4dc8f59002e001400f80210c5e474c1f74021803e0014008800f009215d434181571daa286c14c876b0165007e00b800514da001400b8011001e01242ba868302ae26c400086af003e3ccc1168e42800b0014008800f009215d4341815700420d144dc8f591a9a01f2002c011001e01242ba868302ae00841a28f7513f23b5450d89b91eb2000435788810532089c3208025000a46341a280170022003c02485750d06055c4dc8f5913622694265849d09de43b2012c011001e01242ba8683035a055a010c0170022003c02485750d06055c4d88f25000e00943b58f3b024a0d0c0104025800e004417087c9002e004400780490aea1a0c0ab89b11e4a04943b7802195da0bd200fc011001e01242ba868302ae3b5450d8f4106620b74754885f0049005e008800f009215d43418157136226946668000801f00040088007003e0d140078e891f0e131c2b680171a8204943b78063241a0bd43358983130a213478f80bf02c1005e00b8007001e146c028801f00323f240bf90d31a162d5c1c3889503c2082a00bc01100423ecc007801f0032001c0008011041e3c1435d91bf0eb2005a010c00109ea001c00782bb003e018c0358745041d003e008800f0042390c007801f0042001c008876f00fe016c0a8856d18ba013408d803e8043007c0e6800101fa13d4032811903761404560400f803e0d1400380110042003c7d98065005703fc0dd8459039a12440a89017009a046c55e87711571003e010800f003e07340228345000e04947919132804300040078007002203f427a806d01a606f2007c01f039a0d1400380010022018c459807d08b200840b7800f06b9008607f8573217a187c7d0401f803e001c8418007003e146c7448fc9000200dc0008021000e007c160851b234e3f0c74484c709ea01ac7f789aa8043001c00f851b00023a247e4803700220b84003801f00023a242639179004203644c14021824a1dbc03c401f800e00ac79d80210ed600ac022800700220d0c039805700b2017403e81c7003e16e462e401f9f3a00ec00f830280bb004402b8059098e001c1a180210ae61fe401f90bd1f060a5a02bc00700e6167c008802b1f3a0d0c010876b0076141c02f805d0ada015a02ec01100ba3b1a02fc0070a0e01cc2cf80110ae6017a039c0210056001c7e480011fe601bc35d807b04ee09f4278806a804300ac0038f3b002200ac0038fc90002008401b805880cb0044003807c806f3fcc0a886bb0e861cf488580f48043049400380110a0e0104010859f006e017e02e807c8043004400080410cda13c43b7812505c200ac02280071f922bb417a8983130a41b478f8ff300de1aec03d827704fa1b5c424802102c101760e380ff00bd00ae003800100ce017403284c701fa00aa032c00700220164283806480af011462e801f00ae3b1a035c0010cd6212c18a86d721223a5a032c00109ea03f402e8067002200c404789311f1600e2030c05d0069017e02280a480bb09f413f82f880af071c181404780fa0a5c4e6824c807f004403e4039849a01f201bc01100b2141c170856d0ae63174763824d1ebe11d2010c56d0ae60432009c1c700f900460908011007206c40008013002200840068036807300040088039044226c47928175001a1aea01cc0010026131c008805100820034079866d09e20b047c389a3134a31448d3856d137a27b401c806b00ae092407c805f0aba0cf41a186231fde0e2c07a86d1089a3f0c041403981e626b449d800d058213c41428e5d210500de2dc8f86802700440908013000206c406d4013802200040068e89044226c479286bb02e9004600980450242011c01b800100ce00840098345007e00040068fc90922048403183ef202640144b48010806f004c1a281210072131c00080372245011e2ba850b0d06452c5c940398072000401fc03f03ca257201fc185002500e601c800100260d1400c80210242018c0308817001a07bc7e48491202640144b481eb0023003403081cd02a2412c0ef86730cf200340b9817122ce00441354039805e000400981cd068a0114010812101fa003427a86bb007e24c401c808f017225744ac89431e4a03047a282a300b900fe02290051f16059401f80c280730064031881709ee24c40f58027805e011a009c0270002003401c80650b3e460c8c280131fe61aec1ba831314e23f2413b898320fa09f4836898900f60034010866d00e613c403b86d680f7003435d87450e9a02da03bc00b1086212440b80f5032e243a03ac84b063200cc2b484f1213101ce0068121009d00fe2b6825a8073000400680271e76282c01f837a804f019c07e8039000e000427a8027000624d46288052800713d407e8067008a3fcc013893112763e2c4f9806d24060be41bd801d04fa07dc001818f0186211423481c520e501b649d89f31262212c13f8002807303f403380070072131c00084f5004e23b449a4039800213d400380fd00ce00840058027126213d4033804502421404120864d0072) (ReplayFast.packedGroup 6 0x2402280e68027005c0048012802b001400180170d62004426780091fea08b400f81b9008a141c01189411eea479c48f802d1c8a1c1400e80151fb2011a011c507002e002400f8038802f000c008829f099e00247ce850d004a18743a580171f1626ec01191630aa5005e0018005004a143400880ef053e0dfc00f80091f3a00ec02280cb018a09340e280f908d20d845f7822b002e40cc27785ed1fce009c88740258006004414f80091f3a020c74790aa80230014007804500ce03f400881cd000e1a2c012813301860a8c28384d0804b000c0088009003708ec0e6804512823d740ad8125003500460018005001200a402c80251fea08b40dc8067008a090404589a300a60042014c0050006001c0048ff500ce011428380e1001200e2012c00700c20002011c61d0e96156a00dc005000646ba00bc21900e202aa004c0030012001c01183ee8013001400d850b002e073400c800902420114033802f01fa00940618941127e3dd40b18c430c923db44b2874e804b005c00d8121004a00c44a040238046005c09081928047000c0028009002e0064293806303d500860068a6c802f00140018021002e15a43378033003600240228a6d0fce1a04287865b0cc21afc79a84c7012614a42be903b03e21fd40964021802e002402280670002000c0028569040e00cc02581af09ee193c84c40178066008c0018005002e0024403801b008a00040108c430b3e1a0428780290fce27e40ff80a88043001400488070eea048402289f712b20084014c0030036002404280ef0d02143c38987450e8e0a3a011c0170046000200bc0030646005a011c005000619b400484f700ce201c3ba8033024201148aa846b101225644f689ad005215b40b0802302f60a84817401b800a002406b82e30035007e0018217001a167a00dc00500060024008856901ae1db418b8045006619bc00d8217035e04844a987988037001406b822d00220c5c0908569020d0026002801f043e0014090801b1eda1a44015800912ba213400f84cf027d00260028008805700140018691003e006c090834f06f207c4103856d005625644a68033065500ae001800f008a0a740ae84690131007e00d8003000a0c8c00b80191006076a00dc0030486001c2cf8001045a0114019866d099e02ea00ac0030fea1ff47394009a026006c7c64003801e001400f8009002a4934264800109e2001c34580030032434c685827103461474015805500fa0e5428081c903c22fb2015c0050012005492684c9000213c40038003241a3f0c12e8063062a1db44c1884b12fa41b4740401f800a002400a924d0992000427880030032149c108800b000e3f0c336906f134631440bc8fa313da3db400f87070c8a15b42564015801e001400a8009099e000433680070d16000c68584550a0e1b8c4d889a51e4a461c12e8054802b001400484cf000e00047e1866d024200cc2b2849f134626b46288fa3125a27b44b8813d077e13c474083a908a9002600280010cda000c02281cd002a002401a917d0056015201ac0050006035c015c12504ba0cfc7914009800a00540018001001215c401a920900c60152004c005002a0004003868b000600d427884cf006e158c8078009134a3db47d989cb00fa00ac30f833d014100de003800300c60a1c7d9839b005601f201ac00104fe00d200ac005000607340228001000e006409080150a4e00f401f83190ad200dc7b68707042615b419e81650c56257201fc005002a00f40018019024207340228001000e1a2c82281770ada0cf40b2923712b900f600280010022035c3b68074802b001400181cd008a0004336800700323ed4267803d002a15b4822400980060cfc004403780060cfc14940158632048400180330cde311c19584c7048a00042ce884b002900c6002850f00323d747ba83ed013500960248067054a07340a240218d16008a001c005000e000c01080012336412403781510d763fcc0928aed0e8a09dc13e828b00620094335884b2266260c83684f10dad00960028211024a1a2c3ba880702aa05bc0b68353004a09ac187867313d500c60028007000600848cd8aed024a000401885631d9100c600291ff0a0e466c0928a0b02a21a2c267803700921b8c4dc8fa31eb226ec002877509e23ee40184037800a1dd41c98391233604948ff9049092211542889103008a19cc3b38803208a009c42e8431061e0092018c8030045009e00285810b061792012c0050d16098c0118f2705d9008600381210006013c00380031e7600940008313000e000c576802724720082013c09f1e19009600080110cda3c342b284cf00662e72011c00502aa043c19e909e80430014090867b02f60bb2001c0050006466c002800700460c543b6800120921d1401091ff109619ac13f8125000613dc0d186d7028227a4906922e80470014003802102f6000409280050d1609642b6801104220584040895c804300040038125045a133c0108005001e012434591b70062268c7d189170dc6019c05340218002001c002827f006a115200fc00f0daa1b4442190a28007001c00180051eda0d3c1c58023230900562b380210655000e0028001002a081c003802f003e000c182822d005e41f46cd834b0cf5000e00291ff249a01040014015800a001c000819b002a26bc4038025005e)) (q (ReplayFast.packedGroup 3 0x8ec2c540118022003c00480070a36342a009c0030012001c00084cf02f24872008c007000a1a2a006c0190003000c004806900010026001800f0022004c12781cd00120004006801501fe005c063850700b60bf402c40178006002400d8012802b00540004013800600445368003000a002400880130f5a007c022800d01de143401280c50e9625047c58f7513761854097801d1c8a13bc4af8558802b003400a40138006004c0088020802b002403e4013800600140048ff5045a007c0dc8045002e1ac400a8f150546004c01189411eea0b54013802d123d009e007800300120164008829f1f3a02bc17e807c8047) (ReplayFast.packedGroup 1 0x38009001e0034000800b0006434c73480b1219a0f4448740018002001400685268017002c000c003000a004c8d78003000e000400480130022)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4456 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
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
  have Z5380 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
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
  have Z5636 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5873 := (m.poolC false [5] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [6] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [9] [] 0 0 (by decide))
  have Z5877 := (m.poolC false [15] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [20] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [24] [] 0 0 (by decide))
  have Z5880 := (m.poolC false [29] [] 0 0 (by decide))
  have Z5881 := (m.poolC false [30] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [34] [] 0 0 (by decide))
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
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u12 := (R u76 Z565 76)
  have u20 := Z989
  have u84 := Z990
  have u98 := (R u34 Z1712 34)
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u85 := (R Z5878 u21 21)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s529932 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3068,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z802 u12 12),Z3825,(R Z802 u12 12),(R Z802 u12 12)⟩,⟨Z1555,Z5280,Z1555,Z1555⟩,⟨(R u109 Z2411 109),Z5832,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z258,Z3229,Z258,Z258⟩,⟨(R Z1099 u21 21),(R Z4564 u106 106),(R Z1099 u21 21),(R Z1099 u21 21)⟩,⟨Z1651,(R Z5466 u106 106),Z1651,Z1651⟩,(R u49 Z2587 49)⟩,⟨⟨(R u40 Z363 40),Z3304,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1274,Z4851,Z1274,Z1274⟩,⟨(R (R Z1973 u98 98) u104 104),Z5628,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,Z2791⟩,⟨⟨(R u109 Z651 109),Z3557,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨(R u85 Z1478 85),Z5147,(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨Z2229,Z5751,Z2229,Z2229⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3097,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z819,Z3861,Z819,Z819⟩,⟨Z1572,Z5303,Z1572,Z1572⟩,⟨Z2454,Z5855,Z2454,Z2454⟩⟩,⟨⟨Z288,Z3255,Z288,Z288⟩,⟨Z1128,(R Z4657 u106 106),Z1128,Z1128⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5503,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,(R u84 Z2669 84)⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z3322,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,⟨Z1320,Z4872,Z1320,Z1320⟩,⟨(R Z2025 u104 104),Z5645,(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z2818⟩,⟨⟨Z699,Z3620,Z699,Z699⟩,⟨Z1503,Z5206,Z1503,Z1503⟩,⟨Z2254,Z5767,Z2254,Z2254⟩,Z2983⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3153,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u84 Z969 84),Z4017,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1594,Z5341,Z1594,Z1594⟩,⟨(R u49 Z2492 49),Z5875,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z321,Z3271,Z321,Z321⟩,⟨Z1175,Z4775,Z1175,Z1175⟩,⟨Z1814,Z5543,Z1814,Z1814⟩,Z2734⟩,⟨⟨(R Z485 u12 12),Z3385,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1354,Z4897,Z1354,Z1354⟩,⟨(R u40 Z2042 40),Z5695,(R u40 Z2042 40),(R u40 Z2042 40)⟩,Z2838⟩,⟨⟨Z722,Z3692,Z722,Z722⟩,⟨Z1520,Z5236,Z1520,Z1520⟩,⟨(R u76 Z2287 76),Z5784,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3020⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3198,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1017 84),Z4456,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1629,Z5382,Z1629,Z1629⟩,(R u113 Z2515 113)⟩,⟨⟨Z341,Z3287,Z341,Z341⟩,⟨Z1235,Z4809,Z1235,Z1235⟩,⟨(R (R Z1870 u98 98) u104 104),Z5607,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,Z2771⟩,⟨⟨(R (R u11 Z536 11) u12 12),Z3430,(R (R u11 Z536 11) u12 12),(R (R u11 Z536 11) u12 12)⟩,⟨(R u84 Z1422 84),Z5119,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2133 u106 106),Z5727,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R Z2889 u104 104)⟩,⟨⟨(R Z773 u75 75),Z3769,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1536,(R Z5261 u106 106),Z1536,Z1536⟩,⟨(R u109 Z2326 109),Z5810,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3082,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z807,Z3843,Z807,Z807⟩,⟨Z1559,Z5284,Z1559,Z1559⟩,⟨(R u109 Z2421 109),Z5836,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z264,Z3238,Z264,Z264⟩,⟨(R u85 Z1106 85),Z4580,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1655,Z5472,Z1655,Z1655⟩,(R u113 Z2604 113)⟩,⟨⟨Z381,Z3310,Z381,Z381⟩,⟨(R Z1285 u81 81),Z4858,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u40 Z1983 40),(R Z5633 u106 106),(R u40 Z1983 40),(R u40 Z1983 40)⟩,Z2802⟩,⟨⟨(R u109 Z659 109),Z3598,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u85 Z1482 85),Z5151,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R Z2238 u75 75),Z5755,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z2946⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3102,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z823,Z3875,Z823,Z823⟩,⟨Z1576,Z5307,Z1576,Z1576⟩,⟨Z2468,Z5860,Z2468,Z2468⟩⟩,⟨⟨Z294,Z3259,Z294,Z294⟩,⟨(R u85 Z1158 85),Z4751,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨(R Z1787 u33 33),Z5507,(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u84 Z2674 84)⟩,⟨⟨(R u65 Z440 65),Z3326,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1324,Z4877,Z1324,Z1324⟩,⟨Z2029,Z5649,Z2029,Z2029⟩,Z2822⟩,⟨⟨Z709,Z3637,Z709,Z709⟩,⟨Z1507,Z5216,Z1507,Z1507⟩,⟨(R Z2265 u12 12),(R Z5772 u106 106),(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z2994⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3173,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,⟨(R u20 Z1000 20),Z4148,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1598,Z5364,Z1598,Z1598⟩,⟨(R u49 Z2498 49),Z5881,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z325,Z3275,Z325,Z325⟩,⟨(R u20 Z1200 20),Z4780,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u40 (R u34 Z1819 34) 40),(R Z5571 u106 106),(R u40 (R u34 Z1819 34) 40),(R u40 (R u34 Z1819 34) 40)⟩,Z2748⟩,⟨⟨(R u76 Z496 76),Z3393,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1371,Z4901,Z1371,Z1371⟩,⟨(R u40 Z2046 40),Z5709,(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R u40 Z2843 40)⟩,⟨⟨(R u11 Z730 11),Z3725,(R u11 Z730 11),(R u11 Z730 11)⟩,⟨Z1524,Z5241,Z1524,Z1524⟩,⟨(R u109 Z2314 109),Z5792,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3024⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3203,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u84 Z1021 84),Z4524,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1635,Z5406,Z1635,Z1635⟩,Z2522⟩,⟨⟨Z345,Z3291,Z345,Z345⟩,⟨Z1247,Z4829,Z1247,Z1247⟩,⟨(R u109 Z1911 109),Z5612,(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z2775⟩,⟨⟨(R u76 Z603 76),Z3469,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u84 Z1431 84),Z5124,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u34 Z2156 34),Z5731,(R u34 Z2156 34),(R u34 Z2156 34)⟩,Z2893⟩,⟨⟨Z777,Z3810,Z777,Z777⟩,⟨Z1541,Z5266,Z1541,Z1541⟩,⟨(R u45 Z2333 45),Z5814,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3086,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z811,Z3849,Z811,Z811⟩,⟨Z1563,Z5288,Z1563,Z1563⟩,⟨Z2433,(R Z5844 u106 106),Z2433,Z2433⟩⟩,⟨⟨Z271,Z3243,Z271,Z271⟩,⟨(R u85 Z1111 85),Z4601,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5480,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2615 113)⟩,⟨⟨Z390,Z3314,Z390,Z390⟩,⟨Z1293,Z4862,Z1293,Z1293⟩,⟨Z2015,(R Z5637 u106 106),Z2015,Z2015⟩,Z2809⟩,⟨⟨Z671,Z3604,Z671,Z671⟩,⟨(R u85 Z1487 85),(R Z5175 u106 106),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2242,Z5759,Z2242,Z2242⟩,Z2965⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R u109 Z3134 109),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u84 Z921 84),Z3887,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1580,Z5312,Z1580,Z1580⟩,⟨Z2480,Z5865,Z2480,Z2480⟩⟩,⟨⟨Z298,Z3263,Z298,Z298⟩,⟨(R u85 Z1166 85),Z4760,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1796,Z5515,Z1796,Z1796⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z455 u75 75),Z3372,(R Z455 u75 75),(R Z455 u75 75)⟩,⟨Z1333,Z4882,Z1333,Z1333⟩,⟨(R u40 Z2034 40),Z5653,(R u40 Z2034 40),(R u40 Z2034 40)⟩,Z2829⟩,⟨⟨Z713,Z3644,Z713,Z713⟩,⟨Z1511,Z5220,Z1511,Z1511⟩,⟨Z2273,Z5776,Z2273,Z2273⟩,(R Z2998 u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3185,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1008 84),Z4224,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1603,Z5368,Z1603,Z1603⟩,⟨(R u49 (R Z2505 u33 33) 49),Z5887,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨Z330,Z3279,Z330,Z330⟩,⟨(R u84 Z1215 84),Z4787,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u40 (R u34 Z1831 34) 40),Z5585,(R u40 (R u34 Z1831 34) 40),(R u40 (R u34 Z1831 34) 40)⟩,Z2757⟩,⟨⟨(R Z510 u106 106),Z3417,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1382,Z5064,Z1382,Z1382⟩,⟨(R u40 Z2050 40),Z5715,(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z2867⟩,⟨⟨Z752,Z3730,Z752,Z752⟩,⟨Z1528,Z5245,Z1528,Z1528⟩,⟨(R u109 Z2318 109),(R Z5799 u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3031⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3207,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u85 Z1064 85),Z4540,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1640,Z5444,Z1640,Z1640⟩,(R u113 Z2549 113)⟩,⟨⟨Z349,Z3295,Z349,Z349⟩,⟨Z1259,Z4833,Z1259,Z1259⟩,⟨(R u40 (R u34 Z1936 34) 40),Z5619,(R u40 (R u34 Z1936 34) 40),(R u40 (R u34 Z1936 34) 40)⟩,Z2780⟩,⟨⟨(R u76 Z609 76),Z3473,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u84 Z1438 84),(R Z5131 u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u11 Z2198 11),Z5741,(R u11 Z2198 11),(R u11 Z2198 11)⟩,(R u49 Z2911 49)⟩,⟨⟨Z791,Z3816,Z791,Z791⟩,⟨Z1547,(R Z5270 u106 106),Z1547,Z1547⟩,⟨(R u109 Z2359 109),(R Z5819 u106 106),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3091,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z815 76),Z3854,(R u76 Z815 76),(R u76 Z815 76)⟩,⟨Z1568,(R Z5295 u106 106),Z1568,Z1568⟩,⟨(R u40 Z2446 40),(R Z5849 u106 106),(R u40 Z2446 40),(R u40 Z2446 40)⟩⟩,⟨⟨Z283,Z3248,Z283,Z283⟩,⟨Z1118,(R Z4621 u106 106),Z1118,Z1118⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5487,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,(R u84 Z2661 84)⟩,⟨⟨(R Z403 u104 104),Z3318,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1307,Z4867,Z1307,Z1307⟩,⟨Z2021,Z5641,Z2021,Z2021⟩,Z2813⟩,⟨⟨Z685,Z3610,Z685,Z685⟩,⟨Z1496,Z5189,Z1496,Z1496⟩,⟨Z2247,Z5763,Z2247,Z2247⟩,Z2971⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u109 Z3143 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z934 u81 81),Z3891,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1590,Z5323,Z1590,Z1590⟩,⟨(R Z2486 u104 104),Z5870,(R Z2486 u104 104),(R Z2486 u104 104)⟩⟩,⟨⟨Z308,Z3267,Z308,Z308⟩,⟨(R u85 Z1170 85),Z4771,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1808,Z5522,Z1808,Z1808⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z481 u12 12),Z3378,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1338,Z4892,Z1338,Z1338⟩,⟨(R u40 Z2038 40),Z5675,(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z2834⟩,⟨⟨Z718,Z3651,Z718,Z718⟩,⟨Z1516,Z5225,Z1516,Z1516⟩,⟨(R u76 Z2277 76),Z5780,(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3007⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z3193,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u84 Z1012 84),Z4272,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1609,Z5372,Z1609,Z1609⟩,(R u113 Z2509 113)⟩,⟨⟨Z334,Z3283,Z334,Z334⟩,⟨(R u84 Z1225 84),Z4802,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z1866 u98 98) u104 104),Z5600,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,Z2763⟩,⟨⟨(R u11 Z531 11),Z3424,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R Z1390 u75 75),Z5077,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u40 Z2054 40),Z5721,(R u40 Z2054 40),(R u40 Z2054 40)⟩,Z2875⟩,⟨⟨Z760,Z3759,Z760,Z760⟩,⟨Z1532,Z5254,Z1532,Z1532⟩,⟨(R u109 Z2322 109),Z5804,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3035⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3211,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u85 (R Z1074 u81 81) 85),Z4553,(R u85 (R Z1074 u81 81) 85),(R u85 (R Z1074 u81 81) 85)⟩,⟨Z1645,Z5462,Z1645,Z1645⟩,(R u113 Z2557 113)⟩,⟨⟨Z353,Z3299,Z353,Z353⟩,⟨Z1264,Z4837,Z1264,Z1264⟩,⟨Z1960,Z5623,Z1960,Z1960⟩,Z2784⟩,⟨⟨(R u76 (R Z615 u75 75) 76),Z3528,(R u76 (R Z615 u75 75) 76),(R u76 (R Z615 u75 75) 76)⟩,⟨Z1474,(R Z5141 u106 106),Z1474,Z1474⟩,⟨Z2218,Z5746,Z2218,Z2218⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z798 u12 12),Z3821,(R Z798 u12 12),(R Z798 u12 12)⟩,⟨Z1551,Z5274,Z1551,Z1551⟩,⟨(R Z2381 u106 106),Z5828,(R Z2381 u106 106),(R Z2381 u106 106)⟩,Z3055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3079,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z803 u12 12),Z3826,(R Z803 u12 12),(R Z803 u12 12)⟩,⟨Z1556,Z5281,Z1556,Z1556⟩,⟨(R u109 Z2412 109),Z5833,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z259,Z3233,Z259,Z259⟩,⟨(R Z1100 u21 21),Z4568,(R Z1100 u21 21),(R Z1100 u21 21)⟩,⟨Z1652,Z5468,Z1652,Z1652⟩,(R u49 Z2589 49)⟩,⟨⟨(R u40 Z368 40),Z3306,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1277,Z4854,Z1277,Z1277⟩,⟨(R Z1974 u104 104),Z5629,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2795⟩,⟨⟨(R u109 Z653 109),Z3559,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1479,Z5148,Z1479,Z1479⟩,⟨Z2232,Z5752,Z2232,Z2232⟩,(R u113 Z2937 113)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3099,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z820 76),Z3866,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1573,Z5304,Z1573,Z1573⟩,⟨(R u40 Z2455 40),Z5856,(R u40 Z2455 40),(R u40 Z2455 40)⟩⟩,⟨⟨Z289,Z3256,Z289,Z289⟩,⟨Z1129,(R Z4661 u106 106),Z1129,Z1129⟩,⟨Z1765,Z5504,Z1765,Z1765⟩,(R u84 Z2670 84)⟩,⟨⟨(R u1 Z414 1),Z3323,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1321,Z4873,Z1321,Z1321⟩,⟨(R Z2026 u104 104),Z5646,(R Z2026 u104 104),(R Z2026 u104 104)⟩,Z2819⟩,⟨⟨Z702,Z3632,Z702,Z702⟩,⟨Z1504,Z5212,Z1504,Z1504⟩,⟨Z2256,(R Z5769 u106 106),Z2256,Z2256⟩,Z2985⟩⟩,⟨⟨⟨Z88,Z3158,Z88,Z88⟩,⟨(R u84 Z970 84),Z4020,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1595,Z5344,Z1595,Z1595⟩,⟨(R u49 Z2494 49),Z5877,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z322,Z3272,Z322,Z322⟩,⟨Z1180,Z4776,Z1180,Z1180⟩,⟨Z1815,Z5561,Z1815,Z1815⟩,Z2736⟩,⟨⟨(R u76 Z486 76),Z3386,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u11 Z1357 11),Z4898,(R u11 Z1357 11),(R u11 Z1357 11)⟩,⟨(R u40 Z2043 40),Z5698,(R u40 Z2043 40),(R u40 Z2043 40)⟩,Z2839⟩,⟨⟨Z723,Z3694,Z723,Z723⟩,⟨Z1521,Z5238,Z1521,Z1521⟩,⟨(R u76 Z2288 76),Z5785,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3021⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3199,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z1018 84),Z4472,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1630,Z5385,Z1630,Z1630⟩,(R u113 Z2516 113)⟩,⟨⟨Z342,Z3288,Z342,Z342⟩,⟨Z1236,Z4812,Z1236,Z1236⟩,⟨(R u109 Z1899 109),Z5609,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2772⟩,⟨⟨(R (R u11 Z537 11) u12 12),Z3456,(R (R u11 Z537 11) u12 12),(R (R u11 Z537 11) u12 12)⟩,⟨(R u84 Z1425 84),(R Z5120 u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u34 Z2150 34),Z5728,(R u34 Z2150 34),(R u34 Z2150 34)⟩,(R Z2890 u104 104)⟩,⟨⟨Z774,Z3771,Z774,Z774⟩,⟨Z1537,Z5263,Z1537,Z1537⟩,⟨(R u109 Z2327 109),Z5811,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3083,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u76 Z808 76),Z3845,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1560,(R Z5285 u106 106),Z1560,Z1560⟩,⟨(R u109 Z2422 109),Z5837,(R u109 Z2422 109),(R u109 Z2422 109)⟩⟩,⟨⟨Z268,Z3239,Z268,Z268⟩,⟨(R u85 Z1108 85),Z4584,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1656,Z5473,Z1656,Z1656⟩,(R u113 Z2612 113)⟩,⟨⟨Z382,Z3311,Z382,Z382⟩,⟨(R Z1286 u81 81),Z4859,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u40 Z1984 40),(R Z5634 u106 106),(R u40 Z1984 40),(R u40 Z1984 40)⟩,Z2804⟩,⟨⟨(R u109 Z660 109),Z3599,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u85 Z1484 85),Z5161,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R Z2239 u75 75),Z5756,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z2958⟩⟩,⟨⟨⟨Z35,Z3103,Z35,Z35⟩,⟨Z827,Z3880,Z827,Z827⟩,⟨Z1577,Z5308,Z1577,Z1577⟩,⟨Z2473,Z5861,Z2473,Z2473⟩⟩,⟨⟨Z295,Z3260,Z295,Z295⟩,⟨(R u85 Z1159 85),Z4752,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R Z1788 u33 33),Z5508,(R Z1788 u33 33),(R Z1788 u33 33)⟩,Z2675⟩,⟨⟨(R u65 Z441 65),Z3327,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1327,Z4878,Z1327,Z1327⟩,⟨(R u40 Z2031 40),Z5650,(R u40 Z2031 40),(R u40 Z2031 40)⟩,Z2823⟩,⟨⟨Z710,Z3639,Z710,Z710⟩,⟨Z1508,Z5217,Z1508,Z1508⟩,⟨(R Z2266 u12 12),(R Z5773 u106 106),(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R Z2995 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3176,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1004 20),Z4157,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1600,Z5365,Z1600,Z1600⟩,⟨(R u49 Z2499 49),Z5883,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z326,Z3276,Z326,Z326⟩,⟨(R u84 Z1209 84),Z4781,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u34 Z1820 34),Z5577,(R u34 Z1820 34),(R u34 Z1820 34)⟩,Z2749⟩,⟨⟨(R u76 Z497 76),Z3412,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1374,Z4902,Z1374,Z1374⟩,⟨(R u40 Z2047 40),(R Z5710 u106 106),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u40 Z2848 40)⟩,⟨⟨Z732,Z3726,Z732,Z732⟩,⟨Z1525,Z5242,Z1525,Z1525⟩,⟨(R u109 Z2315 109),Z5793,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3025⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3204,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1022 84),(R Z4528 u106 106),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1636,Z5414,Z1636,Z1636⟩,(R u49 Z2527 49)⟩,⟨⟨Z346,Z3292,Z346,Z346⟩,⟨Z1248,Z4830,Z1248,Z1248⟩,⟨(R u109 Z1912 109),Z5616,(R u109 Z1912 109),(R u109 Z1912 109)⟩,Z2776⟩,⟨⟨(R u76 Z604 76),Z3470,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5126,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2159,(R Z5733 u106 106),Z2159,Z2159⟩,(R u49 Z2895 49)⟩,⟨⟨Z780,Z3811,Z780,Z780⟩,⟨Z1542,Z5267,Z1542,Z1542⟩,⟨(R u45 Z2339 45),Z5815,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3047⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3088,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z812,Z3850,Z812,Z812⟩,⟨Z1565,Z5289,Z1565,Z1565⟩,⟨Z2435,(R Z5846 u106 106),Z2435,Z2435⟩⟩,⟨⟨Z272,Z3244,Z272,Z272⟩,⟨(R u85 Z1112 85),Z4604,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5483,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2616 113)⟩,⟨⟨Z393,Z3315,Z393,Z393⟩,⟨Z1294,Z4863,Z1294,Z1294⟩,⟨Z2016,Z5638,Z2016,Z2016⟩,Z2810⟩,⟨⟨Z676,Z3606,Z676,Z676⟩,⟨(R u85 Z1488 85),Z5181,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2243,Z5760,Z2243,Z2243⟩,Z2967⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R u109 Z3137 109),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u84 Z922 84),Z3888,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1581,Z5314,Z1581,Z1581⟩,⟨(R Z2482 u104 104),Z5866,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z299,Z3264,Z299,Z299⟩,⟨(R u85 Z1167 85),(R Z4761 u106 106),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1797,Z5516,Z1797,Z1797⟩,(R u113 Z2712 113)⟩,⟨⟨Z459,Z3373,Z459,Z459⟩,⟨Z1334,(R Z4885 u106 106),Z1334,Z1334⟩,⟨(R u40 Z2035 40),Z5658,(R u40 Z2035 40),(R u40 Z2035 40)⟩,Z2830⟩,⟨⟨Z714,Z3645,Z714,Z714⟩,⟨Z1512,Z5221,Z1512,Z1512⟩,⟨Z2274,Z5777,Z2274,Z2274⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3186,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1009 84),Z4236,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1604,Z5369,Z1604,Z1604⟩,⟨(R u113 Z2506 113),Z5888,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z331,Z3280,Z331,Z331⟩,⟨(R u84 Z1219 84),Z4788,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1852,Z5594,Z1852,Z1852⟩,Z2758⟩,⟨⟨(R u11 Z525 11),Z3418,(R u11 Z525 11),(R u11 Z525 11)⟩,⟨Z1385,Z5068,Z1385,Z1385⟩,⟨(R u40 Z2051 40),Z5716,(R u40 Z2051 40),(R u40 Z2051 40)⟩,Z2868⟩,⟨⟨Z753,Z3732,Z753,Z753⟩,⟨Z1529,Z5246,Z1529,Z1529⟩,⟨(R u109 Z2319 109),(R Z5800 u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3032⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3208,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u85 (R Z1070 u81 81) 85),Z4544,(R u85 (R Z1070 u81 81) 85),(R u85 (R Z1070 u81 81) 85)⟩,⟨Z1641,Z5454,Z1641,Z1641⟩,(R u113 Z2550 113)⟩,⟨⟨Z350,Z3296,Z350,Z350⟩,⟨Z1260,Z4834,Z1260,Z1260⟩,⟨(R u40 (R u34 Z1937 34) 40),Z5620,(R u40 (R u34 Z1937 34) 40),(R u40 (R u34 Z1937 34) 40)⟩,Z2781⟩,⟨⟨(R u76 Z610 76),Z3475,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5138,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u11 Z2199 11),Z5743,(R u11 Z2199 11),(R u11 Z2199 11)⟩,(R u49 Z2913 49)⟩,⟨⟨Z792,Z3817,Z792,Z792⟩,⟨Z1548,Z5271,Z1548,Z1548⟩,⟨(R u109 Z2363 109),(R Z5820 u106 106),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3092,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z816 76),Z3855,(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1569,(R Z5297 u106 106),Z1569,Z1569⟩,⟨(R u40 Z2450 40),(R Z5851 u106 106),(R u40 Z2450 40),(R u40 Z2450 40)⟩⟩,⟨⟨Z284,Z3250,Z284,Z284⟩,⟨Z1119,Z4632,Z1119,Z1119⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5499,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,(R u84 Z2663 84)⟩,⟨⟨(R Z404 u104 104),Z3319,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1317,Z4868,Z1317,Z1317⟩,⟨Z2022,Z5642,Z2022,Z2022⟩,Z2815⟩,⟨⟨Z688,Z3612,Z688,Z688⟩,⟨Z1500,Z5195,Z1500,Z1500⟩,⟨Z2248,Z5764,Z2248,Z2248⟩,Z2972⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u109 Z3145 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z962,Z3984,Z962,Z962⟩,⟨Z1591,Z5327,Z1591,Z1591⟩,⟨(R Z2487 u104 104),Z5871,(R Z2487 u104 104),(R Z2487 u104 104)⟩⟩,⟨⟨Z309,Z3268,Z309,Z309⟩,⟨(R u85 Z1171 85),Z4772,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1809,(R Z5525 u106 106),Z1809,Z1809⟩,(R u113 (R u85 Z2720 85) 113)⟩,⟨⟨(R Z482 u12 12),Z3380,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1340,Z4894,Z1340,Z1340⟩,⟨(R u40 Z2039 40),Z5676,(R u40 Z2039 40),(R u40 Z2039 40)⟩,Z2835⟩,⟨⟨Z719,Z3689,Z719,Z719⟩,⟨Z1517,Z5226,Z1517,Z1517⟩,⟨(R u76 Z2278 76),Z5781,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3009⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3195,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1014 84),Z4332,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1610,Z5373,Z1610,Z1610⟩,(R u113 Z2511 113)⟩,⟨⟨Z335,Z3284,Z335,Z335⟩,⟨(R u84 Z1226 84),Z4804,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5602,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,Z2764⟩,⟨⟨(R (R u11 Z533 11) u12 12),Z3425,(R (R u11 Z533 11) u12 12),(R (R u11 Z533 11) u12 12)⟩,⟨(R Z1391 u75 75),Z5091,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u40 Z2055 40),Z5722,(R u40 Z2055 40),(R u40 Z2055 40)⟩,Z2877⟩,⟨⟨Z764,Z3764,Z764,Z764⟩,⟨Z1533,Z5258,Z1533,Z1533⟩,⟨(R u109 Z2323 109),Z5805,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3037⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3216,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u85 (R Z1075 u81 81) 85),Z4556,(R u85 (R Z1075 u81 81) 85),(R u85 (R Z1075 u81 81) 85)⟩,⟨Z1646,Z5463,Z1646,Z1646⟩,(R Z2574 u98 98)⟩,⟨⟨Z355,Z3300,Z355,Z355⟩,⟨Z1265,Z4841,Z1265,Z1265⟩,⟨Z1970,Z5624,Z1970,Z1970⟩,Z2785⟩,⟨⟨(R u76 (R Z616 u75 75) 76),Z3533,(R u76 (R Z616 u75 75) 76),(R u76 (R Z616 u75 75) 76)⟩,⟨(R u85 Z1475 85),Z5143,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2220,Z5748,Z2220,Z2220⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z799 u12 12),Z3822,(R Z799 u12 12),(R Z799 u12 12)⟩,⟨Z1552,Z5275,Z1552,Z1552⟩,⟨(R u45 Z2383 45),Z5829,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3080,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z804 76),Z3828,(R u76 Z804 76),(R u76 Z804 76)⟩,⟨Z1557,Z5282,Z1557,Z1557⟩,⟨(R u109 Z2419 109),Z5834,(R u109 Z2419 109),(R u109 Z2419 109)⟩⟩,⟨⟨Z261,Z3234,Z261,Z261⟩,⟨(R u85 Z1104 85),Z4572,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1653,Z5470,Z1653,Z1653⟩,(R u113 Z2602 113)⟩,⟨⟨Z374,Z3307,Z374,Z374⟩,⟨(R Z1282 u81 81),Z4855,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R (R Z1976 u98 98) u104 104),Z5631,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,Z2796⟩,⟨⟨(R u109 Z654 109),Z3560,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1480,Z5149,Z1480,Z1480⟩,⟨Z2236,Z5753,Z2236,Z2236⟩,(R u113 Z2939 113)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3100,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u76 Z821 76),Z3868,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1574,Z5305,Z1574,Z1574⟩,⟨Z2458,Z5858,Z2458,Z2458⟩⟩,⟨⟨Z290,Z3257,Z290,Z290⟩,⟨Z1149,(R Z4665 u106 106),Z1149,Z1149⟩,⟨Z1770,Z5505,Z1770,Z1770⟩,(R u84 Z2672 84)⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z3324,(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,⟨Z1322,Z4874,Z1322,Z1322⟩,⟨(R Z2027 u104 104),Z5647,(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z2820⟩,⟨⟨Z705,Z3633,Z705,Z705⟩,⟨Z1505,Z5213,Z1505,Z1505⟩,⟨Z2263,(R Z5770 u106 106),Z2263,Z2263⟩,Z2990⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z3169,(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,⟨(R u84 Z971 84),Z4033,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1596,Z5346,Z1596,Z1596⟩,⟨(R u49 Z2495 49),Z5879,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z323,Z3273,Z323,Z323⟩,⟨(R u20 Z1193 20),(R Z4777 u106 106),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1817,Z5562,Z1817,Z1817⟩,Z2742⟩,⟨⟨(R u76 Z488 76),Z3388,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u11 Z1360 11),Z4899,(R u11 Z1360 11),(R u11 Z1360 11)⟩,⟨(R u40 Z2044 40),Z5699,(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z2840⟩,⟨⟨Z724,Z3696,Z724,Z724⟩,⟨Z1522,Z5239,Z1522,Z1522⟩,⟨(R Z2289 u106 106),Z5787,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3022⟩⟩,⟨⟨⟨Z194,Z3201,Z194,Z194⟩,⟨(R u84 Z1019 84),Z4516,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1631,Z5386,Z1631,Z1631⟩,(R u113 Z2518 113)⟩,⟨⟨Z343,Z3289,Z343,Z343⟩,⟨Z1238,Z4824,Z1238,Z1238⟩,⟨(R u109 Z1905 109),(R Z5610 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2773⟩,⟨⟨(R u11 Z538 11),Z3460,(R u11 Z538 11),(R u11 Z538 11)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5121,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u34 Z2151 34),Z5729,(R u34 Z2151 34),(R u34 Z2151 34)⟩,(R Z2891 u104 104)⟩,⟨⟨(R Z775 u75 75),Z3773,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1538,Z5264,Z1538,Z1538⟩,⟨(R u109 Z2328 109),Z5812,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3084,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u76 Z809 76),Z3847,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1561,Z5286,Z1561,Z1561⟩,⟨(R u109 Z2423 109),(R Z5840 u106 106),(R u109 Z2423 109),(R u109 Z2423 109)⟩⟩,⟨⟨Z269,Z3241,Z269,Z269⟩,⟨(R u85 Z1109 85),Z4588,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1657,Z5477,Z1657,Z1657⟩,(R u113 Z2613 113)⟩,⟨⟨Z384,Z3312,Z384,Z384⟩,⟨(R Z1287 u81 81),Z4860,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u40 Z1987 40),(R Z5635 u106 106),(R u40 Z1987 40),(R u40 Z1987 40)⟩,Z2807⟩,⟨⟨(R u109 Z663 109),Z3601,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1485,Z5164,Z1485,Z1485⟩,⟨(R Z2240 u75 75),Z5757,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z2959⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3104,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u49 (R u1 Z850 1) 49),Z3881,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1578,Z5309,Z1578,Z1578⟩,⟨Z2474,Z5863,Z2474,Z2474⟩⟩,⟨⟨Z296,Z3261,Z296,Z296⟩,⟨Z1164,Z4753,Z1164,Z1164⟩,⟨(R Z1789 u33 33),Z5512,(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2681⟩,⟨⟨(R u65 Z449 65),Z3328,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1330,Z4879,Z1330,Z1330⟩,⟨(R u40 Z2032 40),Z5651,(R u40 Z2032 40),(R u40 Z2032 40)⟩,Z2827⟩,⟨⟨Z711,Z3641,Z711,Z711⟩,⟨Z1509,Z5218,Z1509,Z1509⟩,⟨(R Z2267 u12 12),Z5774,(R Z2267 u12 12),(R Z2267 u12 12)⟩,(R Z2996 u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3182,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1006 20),Z4212,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1601,(R Z5366 u106 106),Z1601,Z1601⟩,⟨(R u49 Z2501 49),Z5885,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z328,Z3277,Z328,Z328⟩,⟨(R u84 Z1213 84),Z4782,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u40 Z1823 40),Z5579,(R u40 Z1823 40),(R u40 Z1823 40)⟩,Z2755⟩,⟨⟨(R u76 Z499 76),Z3413,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1378,Z5058,Z1378,Z1378⟩,⟨(R u40 Z2048 40),Z5711,(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R u40 Z2854 40)⟩,⟨⟨(R u11 Z741 11),Z3727,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨Z1526,Z5243,Z1526,Z1526⟩,⟨(R u109 Z2316 109),Z5794,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3026⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3205,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u85 Z1051 85),Z4532,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1638,Z5437,Z1638,Z1638⟩,(R u49 (R u34 Z2528 34) 49)⟩,⟨⟨Z347,Z3293,Z347,Z347⟩,⟨Z1256,(R Z4831 u106 106),Z1256,Z1256⟩,⟨Z1920,Z5617,Z1920,Z1920⟩,Z2777⟩,⟨⟨(R u76 Z606 76),Z3471,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u84 Z1435 84),Z5127,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2189,(R Z5735 u106 106),Z2189,Z2189⟩,(R u49 Z2902 49)⟩,⟨⟨Z781,Z3813,Z781,Z781⟩,⟨Z1543,Z5268,Z1543,Z1543⟩,⟨(R u109 Z2357 109),Z5816,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3089,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z813,Z3852,Z813,Z813⟩,⟨Z1566,Z5290,Z1566,Z1566⟩,⟨(R u40 Z2440 40),(R Z5847 u106 106),(R u40 Z2440 40),(R u40 Z2440 40)⟩⟩,⟨⟨Z273,Z3245,Z273,Z273⟩,⟨Z1116,Z4605,Z1116,Z1116⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5484,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2617 113)⟩,⟨⟨(R Z401 u104 104),Z3316,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1295,Z4864,Z1295,Z1295⟩,⟨Z2019,Z5639,Z2019,Z2019⟩,Z2811⟩,⟨⟨Z682,Z3608,Z682,Z682⟩,⟨(R u85 Z1490 85),Z5183,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2244,(R Z5761 u106 106),Z2244,Z2244⟩,Z2968⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R u109 Z3139 109),(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u84 Z923 84),Z3889,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1583,Z5316,Z1583,Z1583⟩,⟨(R Z2483 u104 104),Z5867,(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨Z300,Z3265,Z300,Z300⟩,⟨(R u85 Z1168 85),Z4769,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1798,Z5518,Z1798,Z1798⟩,(R u113 (R u85 Z2714 85) 113)⟩,⟨⟨Z478,Z3375,Z478,Z478⟩,⟨Z1336,(R Z4886 u106 106),Z1336,Z1336⟩,⟨(R u40 Z2036 40),Z5664,(R u40 Z2036 40),(R u40 Z2036 40)⟩,Z2832⟩,⟨⟨Z715,Z3647,Z715,Z715⟩,⟨Z1514,Z5222,Z1514,Z1514⟩,⟨(R u76 Z2275 76),Z5778,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3002⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3188,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u84 Z1010 84),Z4252,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1605,Z5370,Z1605,Z1605⟩,⟨(R u113 Z2507 113),Z5889,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z332,Z3281,Z332,Z332⟩,⟨(R u84 Z1220 84),Z4790,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1853,Z5595,Z1853,Z1853⟩,Z2759⟩,⟨⟨(R u11 Z529 11),Z3420,(R u11 Z529 11),(R u11 Z529 11)⟩,⟨(R Z1388 u75 75),Z5070,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u40 Z2052 40),Z5717,(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z2870⟩,⟨⟨Z758,Z3756,Z758,Z758⟩,⟨Z1530,Z5248,Z1530,Z1530⟩,⟨(R u109 Z2320 109),(R Z5801 u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3033⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3209,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u85 (R Z1071 u81 81) 85),Z4548,(R u85 (R Z1071 u81 81) 85),(R u85 (R Z1071 u81 81) 85)⟩,⟨Z1642,Z5456,Z1642,Z1642⟩,(R u113 Z2553 113)⟩,⟨⟨Z351,Z3297,Z351,Z351⟩,⟨Z1261,Z4835,Z1261,Z1261⟩,⟨(R u40 Z1940 40),Z5621,(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z2782⟩,⟨⟨(R u76 (R Z612 u75 75) 76),Z3498,(R u76 (R Z612 u75 75) 76),(R u76 (R Z612 u75 75) 76)⟩,⟨Z1447,Z5139,Z1447,Z1447⟩,⟨(R u11 Z2209 11),Z5744,(R u11 Z2209 11),(R u11 Z2209 11)⟩,(R u113 Z2921 113)⟩,⟨⟨Z793,Z3818,Z793,Z793⟩,⟨Z1549,Z5272,Z1549,Z1549⟩,⟨(R u109 Z2364 109),Z5824,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3094,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z817,Z3856,Z817,Z817⟩,⟨Z1570,Z5298,Z1570,Z1570⟩,⟨(R u40 Z2452 40),Z5853,(R u40 Z2452 40),(R u40 Z2452 40)⟩⟩,⟨⟨Z285,Z3252,Z285,Z285⟩,⟨Z1121,Z4640,Z1121,Z1121⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5501,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,(R u84 Z2664 84)⟩,⟨⟨(R Z405 u104 104),Z3320,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1318,(R Z4869 u106 106),Z1318,Z1318⟩,⟨Z2023,Z5643,Z2023,Z2023⟩,Z2816⟩,⟨⟨Z695,Z3613,Z695,Z695⟩,⟨Z1501,Z5197,Z1501,Z1501⟩,⟨Z2250,Z5765,Z2250,Z2250⟩,Z2973⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u109 Z3147 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z967 84),Z4008,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1592,Z5329,Z1592,Z1592⟩,⟨(R u49 Z2490 49),Z5873,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z315,Z3269,Z315,Z315⟩,⟨Z1173,Z4773,Z1173,Z1173⟩,⟨Z1812,(R Z5535 u106 106),Z1812,Z1812⟩,(R u113 (R u85 Z2725 85) 113)⟩,⟨⟨(R Z483 u12 12),Z3382,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1341,Z4895,Z1341,Z1341⟩,⟨(R u40 Z2040 40),Z5682,(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z2836⟩,⟨⟨Z720,Z3690,Z720,Z720⟩,⟨Z1518,Z5230,Z1518,Z1518⟩,⟨Z2285,Z5782,Z2285,Z2285⟩,Z3016⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3196,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1015 84),Z4340,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1616,Z5374,Z1616,Z1616⟩,(R u113 Z2512 113)⟩,⟨⟨Z336,Z3285,Z336,Z336⟩,⟨(R u84 Z1227 84),Z4805,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z1868 u98 98),Z5604,(R Z1868 u98 98),(R Z1868 u98 98)⟩,Z2768⟩,⟨⟨(R (R u11 Z534 11) u12 12),Z3427,(R (R u11 Z534 11) u12 12),(R (R u11 Z534 11) u12 12)⟩,⟨(R Z1392 u75 75),Z5101,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u40 Z2056 40),Z5723,(R u40 Z2056 40),(R u40 Z2056 40)⟩,Z2881⟩,⟨⟨(R Z771 u75 75),Z3765,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1534,Z5259,Z1534,Z1534⟩,⟨(R u109 Z2324 109),Z5807,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3038⟩⟩,⟨⟨⟨Z247,Z3218,Z247,Z247⟩,⟨Z1076,Z4557,Z1076,Z1076⟩,⟨Z1647,Z5464,Z1647,Z1647⟩,Z2575⟩,⟨⟨(R u40 Z357 40),Z3301,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1267,Z4849,Z1267,Z1267⟩,⟨(R (R Z1971 u98 98) u104 104),Z5626,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,Z2786⟩,⟨⟨(R u45 Z622 45),Z3553,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1476,Z5144,Z1476,Z1476⟩,⟨Z2221,Z5749,Z2221,Z2221⟩,(R u113 Z2930 113)⟩,⟨⟨(R Z800 u12 12),Z3823,(R Z800 u12 12),(R Z800 u12 12)⟩,⟨Z1553,Z5276,Z1553,Z1553⟩,⟨(R u109 Z2409 109),Z5830,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3081,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z805,Z3842,Z805,Z805⟩,⟨Z1558,Z5283,Z1558,Z1558⟩,⟨(R u109 Z2420 109),Z5835,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z262,Z3236,Z262,Z262⟩,⟨(R u85 Z1105 85),Z4576,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1654,Z5471,Z1654,Z1654⟩,(R u113 Z2603 113)⟩,⟨⟨Z380,Z3309,Z380,Z380⟩,⟨(R Z1283 u81 81),Z4857,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z1977,(R Z5632 u106 106),Z1977,Z1977⟩,Z2801⟩,⟨⟨(R u109 Z657 109),Z3561,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u85 Z1481 85),(R Z5150 u106 106),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2237 u75 75),(R Z5754 u106 106),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z2942⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3101,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z822 76),Z3874,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1575,Z5306,Z1575,Z1575⟩,⟨Z2467,Z5859,Z2467,Z2467⟩⟩,⟨⟨Z292,Z3258,Z292,Z292⟩,⟨(R u85 Z1157 85),Z4693,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R Z1786 u33 33),Z5506,(R Z1786 u33 33),(R Z1786 u33 33)⟩,(R u84 Z2673 84)⟩,⟨⟨(R u65 Z437 65),Z3325,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1323,Z4875,Z1323,Z1323⟩,⟨(R Z2028 u104 104),Z5648,(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z2821⟩,⟨⟨Z708,Z3635,Z708,Z708⟩,⟨Z1506,Z5214,Z1506,Z1506⟩,⟨(R Z2264 u12 12),(R Z5771 u106 106),(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R Z2993 u106 106)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3171,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z988 u81 81),Z4040,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1597,Z5363,Z1597,Z1597⟩,⟨(R u49 Z2496 49),Z5880,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z324,Z3274,Z324,Z324⟩,⟨(R u20 Z1194 20),Z4779,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z1818,(R Z5567 u106 106),Z1818,Z1818⟩,Z2745⟩,⟨⟨Z491,Z3390,Z491,Z491⟩,⟨Z1368,Z4900,Z1368,Z1368⟩,⟨(R u40 Z2045 40),Z5708,(R u40 Z2045 40),(R u40 Z2045 40)⟩,Z2842⟩,⟨⟨(R u11 Z729 11),Z3707,(R u11 Z729 11),(R u11 Z729 11)⟩,⟨Z1523,(R Z5240 u106 106),Z1523,Z1523⟩,⟨(R u109 Z2313 109),Z5791,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3023⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3202,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1020 84),Z4520,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1634,Z5405,Z1634,Z1634⟩,(R u113 (R Z2521 u81 81) 113)⟩,⟨⟨Z344,Z3290,Z344,Z344⟩,⟨Z1239,Z4826,Z1239,Z1239⟩,⟨(R u109 Z1906 109),Z5611,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2774⟩,⟨⟨(R u76 Z602 76),Z3467,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u84 Z1429 84),Z5123,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2152,Z5730,Z2152,Z2152⟩,(R Z2892 u104 104)⟩,⟨⟨(R Z776 u75 75),Z3774,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1539,Z5265,Z1539,Z1539⟩,⟨(R u45 Z2330 45),Z5813,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3085,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z810 76),Z3848,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1562,Z5287,Z1562,Z1562⟩,⟨(R u109 Z2424 109),(R Z5843 u106 106),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z270,Z3242,Z270,Z270⟩,⟨(R u85 Z1110 85),Z4589,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z1658,Z5478,Z1658,Z1658⟩,(R u113 Z2614 113)⟩,⟨⟨Z387,Z3313,Z387,Z387⟩,⟨Z1288,(R Z4861 u106 106),Z1288,Z1288⟩,⟨Z1996,(R Z5636 u106 106),Z1996,Z1996⟩,Z2808⟩,⟨⟨Z665,Z3602,Z665,Z665⟩,⟨Z1486,Z5168,Z1486,Z1486⟩,⟨(R Z2241 u75 75),Z5758,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z2962⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u45 Z3108 45),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z920 84),Z3882,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1579,Z5311,Z1579,Z1579⟩,⟨Z2477,Z5864,Z2477,Z2477⟩⟩,⟨⟨Z297,Z3262,Z297,Z297⟩,⟨Z1165,Z4759,Z1165,Z1165⟩,⟨(R Z1791 u33 33),(R Z5514 u106 106),(R Z1791 u33 33),(R Z1791 u33 33)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u65 Z452 65),Z3337,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1331,Z4880,Z1331,Z1331⟩,⟨(R u40 Z2033 40),Z5652,(R u40 Z2033 40),(R u40 Z2033 40)⟩,Z2828⟩,⟨⟨Z712,Z3642,Z712,Z712⟩,⟨Z1510,Z5219,Z1510,Z1510⟩,⟨(R Z2268 u12 12),Z5775,(R Z2268 u12 12),(R Z2268 u12 12)⟩,(R Z2997 u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3184,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1007 84),Z4216,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1602,Z5367,Z1602,Z1602⟩,⟨(R u49 Z2503 49),Z5886,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z329,Z3278,Z329,Z329⟩,⟨(R u84 Z1214 84),Z4783,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R u40 (R u34 Z1829 34) 40),Z5580,(R u40 (R u34 Z1829 34) 40),(R u40 (R u34 Z1829 34) 40)⟩,Z2756⟩,⟨⟨Z502,Z3415,Z502,Z502⟩,⟨Z1380,Z5062,Z1380,Z1380⟩,⟨(R u40 Z2049 40),Z5712,(R u40 Z2049 40),(R u40 Z2049 40)⟩,Z2862⟩,⟨⟨Z748,Z3729,Z748,Z748⟩,⟨Z1527,Z5244,Z1527,Z1527⟩,⟨(R u109 Z2317 109),(R Z5798 u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3029⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3206,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u85 Z1058 85),Z4536,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1639,Z5442,Z1639,Z1639⟩,(R u49 (R u34 Z2530 34) 49)⟩,⟨⟨Z348,Z3294,Z348,Z348⟩,⟨Z1257,Z4832,Z1257,Z1257⟩,⟨Z1924,(R Z5618 u106 106),Z1924,Z1924⟩,Z2779⟩,⟨⟨(R u76 Z607 76),Z3472,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5129,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2197,(R Z5737 u106 106),Z2197,Z2197⟩,(R u49 Z2908 49)⟩,⟨⟨Z786,Z3814,Z786,Z786⟩,⟨Z1546,Z5269,Z1546,Z1546⟩,⟨(R u109 Z2358 109),(R Z5818 u106 106),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3090,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z814 76),Z3853,(R u76 Z814 76),(R u76 Z814 76)⟩,⟨Z1567,(R Z5294 u106 106),Z1567,Z1567⟩,⟨(R u40 Z2444 40),(R Z5848 u106 106),(R u40 Z2444 40),(R u40 Z2444 40)⟩⟩,⟨⟨Z277,Z3246,Z277,Z277⟩,⟨Z1117,Z4608,Z1117,Z1117⟩,⟨(R u34 Z1723 34),Z5486,(R u34 Z1723 34),(R u34 Z1723 34)⟩,Z2626⟩,⟨⟨(R Z402 u104 104),Z3317,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1298,Z4865,Z1298,Z1298⟩,⟨Z2020,Z5640,Z2020,Z2020⟩,Z2812⟩,⟨⟨Z683,Z3609,Z683,Z683⟩,⟨(R u85 Z1491 85),Z5187,(R u85 Z1491 85),(R u85 Z1491 85)⟩,⟨Z2245,Z5762,Z2245,Z2245⟩,Z2970⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u109 Z3141 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z924 84),Z3890,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1584,Z5318,Z1584,Z1584⟩,⟨(R Z2485 u104 104),Z5868,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨Z302,Z3266,Z302,Z302⟩,⟨(R u85 Z1169 85),Z4770,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨Z1800,Z5520,Z1800,Z1800⟩,(R u113 Z2718 113)⟩,⟨⟨(R Z480 u12 12),Z3376,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1337,Z4891,Z1337,Z1337⟩,⟨(R u40 Z2037 40),Z5667,(R u40 Z2037 40),(R u40 Z2037 40)⟩,Z2833⟩,⟨⟨Z717,Z3649,Z717,Z717⟩,⟨Z1515,Z5223,Z1515,Z1515⟩,⟨Z2276,Z5779,Z2276,Z2276⟩,Z3005⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3189,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1011 84),Z4269,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1606,Z5371,Z1606,Z1606⟩,⟨(R u113 Z2508 113),Z5890,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z333,Z3282,Z333,Z333⟩,⟨(R u84 Z1221 84),Z4795,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z1865 u98 98) u104 104),Z5597,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,Z2760⟩,⟨⟨(R u11 Z530 11),Z3422,(R u11 Z530 11),(R u11 Z530 11)⟩,⟨Z1389,Z5072,Z1389,Z1389⟩,⟨(R u40 Z2053 40),Z5720,(R u40 Z2053 40),(R u40 Z2053 40)⟩,Z2871⟩,⟨⟨Z759,Z3758,Z759,Z759⟩,⟨Z1531,Z5249,Z1531,Z1531⟩,⟨(R u109 Z2321 109),Z5803,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3034⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3210,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u85 (R Z1072 u81 81) 85),Z4552,(R u85 (R Z1072 u81 81) 85),(R u85 (R Z1072 u81 81) 85)⟩,⟨Z1644,Z5459,Z1644,Z1644⟩,(R u113 Z2555 113)⟩,⟨⟨Z352,Z3298,Z352,Z352⟩,⟨Z1262,Z4836,Z1262,Z1262⟩,⟨(R u34 Z1943 34),Z5622,(R u34 Z1943 34),(R u34 Z1943 34)⟩,Z2783⟩,⟨⟨(R u76 (R Z613 u75 75) 76),Z3510,(R u76 (R Z613 u75 75) 76),(R u76 (R Z613 u75 75) 76)⟩,⟨Z1448,Z5140,Z1448,Z1448⟩,⟨Z2217,Z5745,Z2217,Z2217⟩,(R u113 Z2924 113)⟩,⟨⟨Z797,Z3820,Z797,Z797⟩,⟨Z1550,Z5273,Z1550,Z1550⟩,⟨(R u109 Z2365 109),Z5827,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3095,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z818,Z3857,Z818,Z818⟩,⟨Z1571,Z5302,Z1571,Z1571⟩,⟨(R u40 Z2453 40),Z5854,(R u40 Z2453 40),(R u40 Z2453 40)⟩⟩,⟨⟨Z286,Z3254,Z286,Z286⟩,⟨Z1122,Z4648,Z1122,Z1122⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5502,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,(R u84 Z2667 84)⟩,⟨⟨Z406,Z3321,Z406,Z406⟩,⟨Z1319,Z4871,Z1319,Z1319⟩,⟨(R Z2024 u104 104),Z5644,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z2817⟩,⟨⟨Z698,Z3614,Z698,Z698⟩,⟨Z1502,Z5203,Z1502,Z1502⟩,⟨Z2253,Z5766,Z2253,Z2253⟩,Z2979⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u109 Z3150 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z968 84),Z4016,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1593,Z5335,Z1593,Z1593⟩,⟨(R u49 Z2491 49),Z5874,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z320,Z3270,Z320,Z320⟩,⟨Z1174,Z4774,Z1174,Z1174⟩,⟨Z1813,Z5542,Z1813,Z1813⟩,(R u113 (R u85 Z2726 85) 113)⟩,⟨⟨Z484,Z3384,Z484,Z484⟩,⟨(R u11 Z1353 11),Z4896,(R u11 Z1353 11),(R u11 Z1353 11)⟩,⟨(R u40 Z2041 40),Z5683,(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z2837⟩,⟨⟨Z721,Z3691,Z721,Z721⟩,⟨Z1519,Z5231,Z1519,Z1519⟩,⟨(R u76 Z2286 76),Z5783,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3018⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3197,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1016 84),Z4445,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1622,Z5380,Z1622,Z1622⟩,(R u113 Z2513 113)⟩,⟨⟨Z340,Z3286,Z340,Z340⟩,⟨Z1232,Z4808,Z1232,Z1232⟩,⟨(R Z1869 u104 104),Z5605,(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2770⟩,⟨⟨(R (R u11 Z535 11) u12 12),Z3428,(R (R u11 Z535 11) u12 12),(R (R u11 Z535 11) u12 12)⟩,⟨(R Z1393 u75 75),(R Z5108 u106 106),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u109 Z2121 109),Z5724,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2887 u104 104)⟩,⟨⟨(R Z772 u75 75),Z3767,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1535,Z5260,Z1535,Z1535⟩,⟨(R u109 Z2325 109),Z5808,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3041⟩⟩,⟨⟨⟨Z249,Z3220,Z249,Z249⟩,⟨Z1096,Z4560,Z1096,Z1096⟩,⟨Z1648,Z5465,Z1648,Z1648⟩,(R u49 Z2586 49)⟩,⟨⟨(R u40 Z362 40),Z3302,(R u40 Z362 40),(R u40 Z362 40)⟩,⟨Z1273,Z4850,Z1273,Z1273⟩,⟨(R (R Z1972 u98 98) u104 104),Z5627,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,Z2787⟩,⟨⟨(R u109 Z648 109),Z3555,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1477,Z5146,Z1477,Z1477⟩,⟨Z2223,Z5750,Z2223,Z2223⟩,(R u113 Z2933 113)⟩,⟨⟨Z801,Z3824,Z801,Z801⟩,⟨Z1554,Z5277,Z1554,Z1554⟩,⟨(R u109 Z2410 109),Z5831,(R u109 Z2410 109),(R u109 Z2410 109)⟩,Z3066⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529932 ok529932)
