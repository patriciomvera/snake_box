import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s530008 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926621089857) (lf 57349) (lf 57349)) (node (lf 35736342732817) (lf 8855301925681393827856) (lf 35736342732817) (lf 35736342732817)) (node (lf 69823216672815) (lf 9372026958916594040896) (lf 69823216672815) (lf 69823216672815)) (lf 15906676901)) (node (node (lf 80999653353768227677749252) (lf 3522847) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304812916909) (lf 7527046288075924013086) (lf 130304812916909) (lf 130304812916909)) (node (lf 98531217785703672605851654) (lf 1933420) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 132507192090799)) (node (node (lf 6493974569610265067656) (lf 3244397) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 103916265447603) (lf 8855301941074556616748) (lf 103916265447603) (lf 103916265447603)) (lf 7584096333) (lf 112434676557187077582389332)) (node (node (lf 828750302433935496) (lf 1008906383028650038) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 138001394393267) (lf 8265042163909842763828) (lf 138001394393267) (lf 138001394393267)) (lf 1663131) (lf 139105067245805))) (node (node (node (lf 1204359) (lf 141304224555201) (lf 1204359) (lf 1204359)) (node (lf 10805813393) (lf 8855446040869469945872) (lf 10805813393) (lf 10805813393)) (node (lf 9371810785588751548590) (lf 8855365009061525962828) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 9076870068535266164902)) (node (node (lf 7526974222789667537028) (lf 3277107) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 61027123585039) (lf 7600923336363444011038) (lf 61027123585039) (lf 61027123585039)) (lf 1646729) (lf 8855513644349823500462)) (node (node (lf 14161207443) (lf 3162487) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 963864884029325356) (lf 1499191) (lf 1499191)) (lf 133055269986450) (lf 113039213253971786519593014)) (node (node (lf 33537050976269) (lf 1144050653250650179) (lf 33537050976269) (lf 33537050976269)) (node (lf 95509714830349899919687724) (lf 8855364996966898057270) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 8523604055) (lf 9335178535360133824700))) (node (node (node (lf 1543626759) (lf 3285391) (lf 1543626759) (lf 1543626759)) (node (lf 15503581351) (lf 9297933718055750565916) (lf 15503581351) (lf 15503581351)) (node (lf 141300197744829) (lf 9150593980134220103758) (lf 141300197744829) (lf 141300197744829)) (lf 68727060930667)) (node (node (lf 87420906365067) (lf 3547567) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879702673) (lf 9150512888952648220702) (lf 11879702673) (lf 11879702673)) (lf 130306960629901) (lf 1153054011731837160)) (node (node (lf 12147990677) (lf 3211649) (lf 12147990677) (lf 12147990677)) (node (lf 135801968418967) (lf 8265006131814288850990) (lf 135801968418967) (lf 135801968418967)) (lf 16577650839) (lf 9372063017957162926262)) (node (node (lf 8117414155484147122316) (lf 7379409277394614468624) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139101174472885) (lf 9371864826031473524794) (lf 139101174472885) (lf 139101174472885)) (lf 17248821471) (lf 141304358887647))) (node (node (node (lf 13490069641) (lf 3293455) (lf 13490069641) (lf 13490069641)) (node (lf 1908921) (lf 7600923335263932383260) (lf 1908921) (lf 1908921)) (node (lf 13758963845) (lf 9298240000213807661152) (lf 13758963845) (lf 13758963845)) (lf 9298240007368016167116)) (node (node (lf 7600842263877932630150) (lf 3359063) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 102816619602099) (lf 9297942734051098345516) (lf 102816619602099) (lf 102816619602099)) (lf 1071970524325265550) (lf 16577880243)) (node (node (lf 14429708439) (lf 1080950779504255006) (lf 14429708439) (lf 14429708439)) (node (lf 16711622839) (lf 9298086850338686091310) (lf 16711622839) (lf 16711622839)) (lf 2040009) (lf 9445854497302812360888)) (node (node (lf 87421577519247) (lf 6862972500923845558288) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738356244527) (lf 8855355995265201438784) (lf 35738356244527) (lf 35738356244527)) (lf 1892581) (lf 70927023841393)))) (node (node (node (node (lf 90119) (lf 116061638510497148659695680) (lf 90119) (lf 90119)) (node (lf 10625756950164884652048) (lf 8855337954478412857360) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 96114251527134608856891438) (lf 8265069196502723313736) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 7986864231)) (node (node (lf 81000834017453136196747268) (lf 3277089) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130303739076749) (lf 7527055295275178770462) (lf 130303739076749) (lf 130303739076749)) (node (lf 113812943986823) (lf 2097280) (lf 113812943986823) (lf 113812943986823)) (lf 140203907735759)) (node (node (lf 792721505079378056) (lf 3162479) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 134702859460787) (lf 7600959372857044434988) (lf 134702859460787) (lf 134702859460787)) (lf 6510157841) (lf 139104933028069)) (node (node (lf 10537361555) (lf 927847081589628992) (lf 10537361555) (lf 10537361555)) (node (lf 1126004373065261234) (lf 8855446060660679245876) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 6510321693) (lf 141304224719069))) (node (node (node (lf 1335443) (lf 9482770506747171700928) (lf 1335443) (lf 1335443)) (node (lf 15100813457) (lf 9150666003643397701648) (lf 15100813457) (lf 15100813457)) (node (lf 9371806279240076607646) (lf 8855446073854818779212) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 16175145161)) (node (node (lf 7527046286980976582788) (lf 3178813) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 105015105872015) (lf 9150449838557864919070) (lf 105015105872015) (lf 105015105872015)) (lf 13758980235) (lf 1974385)) (node (node (lf 1220629) (lf 3277175) (lf 1220629) (lf 1220629)) (node (lf 65425170161687) (lf 9150666019036560490540) (lf 65425170161687) (lf 65425170161687)) (lf 47834326425623) (lf 113039213249465437307715638)) (node (node (lf 103914654638235) (lf 6862891436130552741904) (lf 103914654638235) (lf 103914654638235)) (node (lf 95509714830349899516968988) (lf 9371954895824997842998) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 17114603743) (lf 70927023792191))) (node (node (node (lf 13355786375) (lf 3350935) (lf 13355786375) (lf 13355786375)) (node (lf 466993) (lf 9371729701549977747484) (lf 466993) (lf 466993)) (node (lf 141300197728441) (lf 9298239990318203011150) (lf 141300197728441) (lf 141300197728441)) (lf 110016824881924623630630956)) (node (node (lf 113809185431687) (lf 3260743) (lf 113809185431687) (lf 113809185431687)) (node (lf 16174686381) (lf 9150593953745941037086) (lf 16174686381) (lf 16174686381)) (lf 5302181903) (lf 1153054011731804336)) (node (node (lf 47830836371463) (lf 783715955024183312) (lf 47830836371463) (lf 47830836371463)) (node (lf 135801968320663) (lf 9371810776238875213870) (lf 135801968320663) (lf 135801968320663)) (lf 135804653068439) (lf 13872528070710259417144)) (node (node (lf 34636831121431) (lf 9297870661063897497616) (lf 34636831121431) (lf 34636831121431)) (node (lf 103915996946589) (lf 9150593969139103825978) (lf 103915996946589) (lf 103915996946589)) (lf 17248821409) (lf 140204578889919))) (node (node (node (lf 106507) (lf 3227925) (lf 106507) (lf 106507)) (node (lf 3959808011) (lf 8855355975473992138780) (lf 3959808011) (lf 3959808011)) (node (lf 125358017413252) (lf 9372081019704308629600) (lf 125358017413252) (lf 125358017413252)) (lf 9298226494919463764140)) (node (node (lf 1187857) (lf 3408225) (lf 1187857) (lf 1187857)) (node (lf 102816619585683) (lf 7600878308063751618604) (lf 102816619585683) (lf 102816619585683)) (lf 6510207053) (lf 68727597867123)) (node (node (lf 10805764245) (lf 864785690951942188) (lf 10805764245) (lf 10805764245)) (node (lf 16711688377) (lf 9298167915131978907694) (lf 16711688377) (lf 16711688377)) (lf 1827037) (lf 16980598971)) (node (node (lf 122608365592719) (lf 8855220860888101011472) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738356211743) (lf 8265069192104676802624) (lf 35738356211743) (lf 35738356211743)) (lf 1925351) (lf 70927023808609)))) (node (node (node (node (lf 548875) (lf 141304359002353) (lf 548875) (lf 548875)) (node (lf 10625756967207516209168) (lf 8265060158517142978576) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 96114251522628260181950494) (lf 8855446071655795523656) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 16577798375)) (node (node (lf 112709673787531) (lf 3195179) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062946280693858444) (lf 9150368773764572102686) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 963883583378350214) (lf 140203773485231)) (node (node (lf 3422724115) (lf 3285391) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025301) (lf 7896125292435443646508) (lf 134702591025301) (lf 134702591025301)) (lf 12396644405983100600336) (lf 1117027414004498612)) (node (node (lf 12550660251) (lf 1080976068271767619) (lf 12550660251) (lf 12550660251)) (node (lf 1126004372998078618) (lf 7600923349557583544374) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16980353229) (lf 139104664527069))) (node (node (node (lf 9463472261) (lf 9482761497348356702400) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 6420178592157042720796) (lf 1466531) (lf 1466531)) (node (lf 70922862583841) (lf 9372026965513663807564) (lf 70922862583841) (lf 70922862583841)) (lf 893035)) (node (node (lf 43433863553039) (lf 3309885) (lf 43433863553039) (lf 43433863553039)) (node (lf 855780697969049742) (lf 9298059819944828796958) (lf 855780697969049742) (lf 855780697969049742)) (lf 1679437) (lf 8657969261)) (node (node (lf 46732801122309) (lf 3449251) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802102669491) (lf 7527091332868290822190) (lf 135802102669491) (lf 135802102669491)) (lf 14430134471) (lf 140204444672183)) (node (node (lf 103914654638229) (lf 8264843985735028801552) (lf 103914654638229) (lf 103914654638229)) (node (lf 139101174472891) (lf 9372062982216054931510) (lf 139101174472891) (lf 139101174472891)) (lf 14967038111) (lf 115457138711704186634616894))) (node (node (node (lf 11208417415) (lf 3244301) (lf 11208417415) (lf 11208417415)) (node (lf 1368201) (lf 7600869292068403839004) (lf 1368201) (lf 1368201)) (node (lf 7121298999747529801888) (lf 9372081009808703979598) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 110016824881924623227781164)) (node (node (lf 113810124955787) (lf 3178833) (lf 113810124955787) (lf 113810124955787)) (node (lf 8855301943827497320592) (lf 9298239963929923944478) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 113813078204559) (lf 7852679219)) (node (node (lf 10256777044239291965458) (lf 1080953530431176720) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 9076626847213796245654) (lf 9371846805035894243374) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16711950551) (lf 17249018103)) (node (node (lf 88521357615255) (lf 7379472327789397770256) (lf 88521357615255) (lf 88521357615255)) (node (lf 7084401006900703232156) (lf 7527172407557188288576) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 942181) (lf 140203773386943))) (node (node (node (lf 13624254603) (lf 3162391) (lf 13624254603) (lf 13624254603)) (node (lf 1342130966965354506) (lf 9150512887853136592924) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 47834058006599) (lf 1163278) (lf 47834058006599) (lf 47834058006599)) (lf 110621361578709332567834702)) (node (node (lf 2214731789) (lf 3162467) (lf 2214731789) (lf 2214731789)) (node (lf 8929043885775664726162) (lf 8855274919476792344620) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 7583948873) (lf 68727597867109)) (node (node (lf 1319063) (lf 918829986596020270) (lf 1319063) (lf 1319063)) (node (lf 4228358203) (lf 9372026949020989390894) (lf 4228358203) (lf 4228358203)) (lf 1827027) (lf 2072701)) (node (node (lf 8191210140627843104910) (lf 6862999522521609830416) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823350956063) (lf 9371873836529263165504) (lf 69823350956063) (lf 69823350956063)) (lf 1990819) (lf 70927023611969)))) (node (node (node (node (lf 1138821) (lf 141304358772929) (lf 1138821) (lf 1138821)) (node (lf 10805829777) (lf 8855364976076177129488) (lf 10805829777) (lf 10805829777)) (node (lf 105015642808479) (lf 9298239987019668127816) (lf 105015642808479) (lf 105015642808479)) (lf 16040911015)) (node (node (lf 112710479126669) (lf 3326251) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719375) (lf 8264961087021922041886) (lf 3288719375) (lf 3288719375)) (lf 1646665) (lf 131407143362735)) (node (node (lf 12013707411) (lf 3228021) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 927836086876094508) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 12396716473472743178256) (lf 69827109511255)) (node (node (lf 15944730714125) (lf 1080977171206242382) (lf 15944730714125) (lf 15944730714125)) (node (lf 33538661785629) (lf 9150503894947532996662) (lf 33538661785629) (lf 33538661785629)) (lf 6510338135) (lf 9445872513900345131228))) (node (node (node (lf 1155205) (lf 3219847) (lf 1155205) (lf 1155205)) (node (lf 8412526040113556504708) (lf 7084324429206577840156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 96718788228421268019740704) (lf 1135020364117213262) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 15906726091)) (node (node (lf 81605370723237347941498886) (lf 3277119) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8781505959783715618958) (lf 9371864810638310735902) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 130305886871693) (lf 141303419363561)) (node (node (lf 10182981059645083369476) (lf 3359103) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015642841239) (lf 7084387489496965791790) (lf 105015642841239) (lf 105015642841239)) (lf 16577716439) (lf 9372063017957968363734)) (node (node (lf 121508719730829) (lf 6641539514444890226704) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021037) (lf 8855301948771138011194) (lf 139100906021037) (lf 139100906021037)) (lf 9371954918370892693662) (lf 141304358985919))) (node (node (node (lf 9731907719) (lf 3162383) (lf 9731907719) (lf 9731907719)) (node (lf 1515697) (lf 9371756723147742019612) (lf 1515697) (lf 1515697)) (node (lf 9445602264933327044768) (lf 9150593984532266614870) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 139104396091565)) (node (node (lf 113811198697607) (lf 3293521) (lf 113811198697607) (lf 113811198697607)) (node (lf 11289920815357227335731) (lf 7527055302971760164908) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 131405532684431) (lf 16443662547)) (node (node (lf 10671546515) (lf 1080949679992627228) (lf 10671546515) (lf 10671546515)) (node (lf 8120639543) (lf 9371864819434403758126) (lf 8120639543) (lf 8120639543)) (lf 2040023) (lf 16712114409)) (node (node (lf 105014166282391) (lf 8855211853688846254096) (lf 105014166282391) (lf 105014166282391)) (node (lf 9298010295745849426076) (lf 9298059838636526469184) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 843843) (lf 9445881521099197104318))) (node (node (node (lf 15944059559947) (lf 3293463) (lf 15944059559947) (lf 15944059559947)) (node (lf 7315365933) (lf 9298239962830412316700) (lf 7315365933) (lf 7315365933)) (node (lf 47833655336967) (lf 1458226) (lf 47833655336967) (lf 47833655336967)) (lf 110621361578709332299202606)) (node (node (lf 88520417992841) (lf 3309923) (lf 88520417992841) (lf 88520417992841)) (node (lf 33538661834773) (lf 7600923344060025405484) (lf 33538661834773) (lf 33538661834773)) (lf 7583948817) (lf 66528306044981)) (node (node (lf 1220745) (lf 1080959579020197934) (lf 1220745) (lf 1220745)) (node (lf 105016045559987) (lf 8264979113515059462196) (lf 105016045559987) (lf 105016045559987)) (lf 1728715) (lf 68727329366077)) (node (node (lf 35736342749213) (lf 8855274904083629555728) (lf 35736342749213) (lf 35736342749213)) (node (lf 34638576082975) (lf 9298167925027583557696) (lf 34638576082975) (lf 34638576082975)) (lf 15906709733) (lf 70926889525345))))) (node (node (node (node (node (lf 90117) (lf 70926620958785) (lf 90117) (lf 90117)) (node (lf 53328528777233) (lf 9298023783451228373008) (lf 53328528777233) (lf 53328528777233)) (node (lf 69823216672799) (lf 9298276011418640646208) (lf 69823216672799) (lf 69823216672799)) (lf 2007269)) (node (node (lf 81000833945388945089052676) (lf 3178785) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 8855211861385427648542) (lf 130304007577741) (lf 130304007577741)) (node (lf 98531217821732469624815622) (lf 1949806) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 140203907735783)) (node (node (lf 720655664502898824) (lf 3260781) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134702591025331) (lf 9150449846254446313516) (lf 134702591025331) (lf 134702591025331)) (lf 6510190609) (lf 112434676557187077582389300)) (node (node (lf 2080612379) (lf 1116992774085738550) (lf 2080612379) (lf 2080612379)) (node (lf 105015911276699) (lf 8855355988668131672116) (lf 105015911276699) (lf 105015911276699)) (lf 2056347) (lf 139105067245757))) (node (node (node (lf 1335431) (lf 141303956250849) (lf 1335431) (lf 1335431)) (node (lf 15100813469) (lf 9150593946049359642640) (lf 15100813469) (lf 15100813469)) (node (lf 9371810785588751548574) (lf 9150512914241415659596) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 8121032777)) (node (node (lf 7527046280383705464964) (lf 3309875) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015240155279) (lf 864777995511398430) (lf 105015240155279) (lf 105015240155279)) (lf 99740291179273090748661770) (lf 9372026984762365821102)) (node (node (lf 12013756563) (lf 3211639) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680279) (lf 8855446056262632734764) (lf 34638307680279) (lf 34638307680279)) (lf 1531287651155091538) (lf 113039213253971786519461942)) (node (node (lf 51129237020685) (lf 5829873768000938803216) (lf 51129237020685) (lf 51129237020685)) (node (lf 95509714830349899919687708) (lf 9371873831031705026614) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 6376054815) (lf 9445872510601273245884))) (node (node (node (lf 4764852231) (lf 3293443) (lf 4764852231) (lf 4764852231)) (node (lf 12282290311) (lf 7084333436405832597532) (lf 12282290311) (lf 12282290311)) (node (lf 141300197744825) (lf 9298167932724164952142) (lf 141300197744825) (lf 141300197744825)) (lf 62129722662957)) (node (node (lf 113809185431691) (lf 3162439) (lf 113809185431691) (lf 113809185431691)) (node (lf 16174686383) (lf 9298086841542593069086) (lf 16174686383) (lf 16174686383)) (lf 1062970472097464460) (lf 9445818464107210014896)) (node (node (lf 810733704834072708) (lf 3277185) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015642742935) (lf 8855301942174068244526) (lf 105015642742935) (lf 105015642742935)) (lf 135804116164807) (lf 9372058511608756486326)) (node (node (lf 8117414157133615890572) (lf 7526983229984559317008) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557073053) (lf 8265069188806141919290) (lf 106115557073053) (lf 106115557073053)) (lf 15101321377) (lf 141304358887615))) (node (node (node (lf 1646729) (lf 3326223) (lf 1646729) (lf 1646729)) (node (lf 1908873) (lf 8265006121918684200988) (lf 1908873) (lf 1908873)) (node (lf 15369609349) (lf 9372026976508780085344) (lf 15369609349) (lf 15369609349)) (lf 9298240007368016167084)) (node (node (lf 7600842271574581174410) (lf 3490139) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 100617462112403) (lf 9371729710346070769708) (lf 100617462112403) (lf 100617462112403)) (lf 1071978770998050958) (lf 16846315699)) (node (node (lf 14429905047) (lf 810742501865848876) (lf 14429905047) (lf 14429905047)) (node (lf 12953526453) (lf 9371873826633658515502) (lf 12953526453) (lf 12953526453)) (lf 136354475983048) (lf 8523833459)) (node (node (lf 105014032031887) (lf 7084333429808762830864) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356244511) (lf 9150503900445091135552) (lf 35738356244511) (lf 35738356244511)) (lf 1925349) (lf 70927023841377)))) (node (node (node (node (lf 155655) (lf 116061638510497148122693696) (lf 155655) (lf 155655)) (node (lf 10625756967207516225564) (lf 9371846788543219826704) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 96114251527134608856891422) (lf 8855365006862502707272) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 7449927751)) (node (node (lf 81000834017453136398098436) (lf 3293473) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 130304812884109) (lf 7600842271570151194654) (lf 130304812884109) (lf 130304812884109)) (lf 127008023109831) (lf 140203907735727)) (node (node (lf 792721505079361672) (lf 3211631) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 134702322573477) (lf 8265042159511796252716) (lf 134702322573477) (lf 134702322573477)) (lf 7583899665) (lf 1135043461982863588)) (node (node (lf 12550643867) (lf 1008911880586788928) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150620029082) (lf 9150593965840568942644) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15101305037) (lf 141304224719037))) (node (node (node (lf 729663413244969092) (lf 9482770506747171569856) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 8265006124671624773776) (lf 9298239956233342550032) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1581121) (lf 9150593979034708475980) (lf 1581121) (lf 1581121)) (lf 9150666052579048063176)) (node (node (lf 1171471) (lf 3195197) (lf 1171471) (lf 1171471)) (node (lf 131404458746023) (lf 9298023791147809767454) (lf 131404458746023) (lf 131404458746023)) (lf 15772278987) (lf 70926084202605)) (node (node (lf 46731190509587) (lf 3309943) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123407855654) (lf 9298239971626505338924) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 65427317907527) (lf 140204444672243)) (node (node (lf 103914386186389) (lf 7379400270195359711248) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557187765) (lf 9150666024534118629430) (lf 106115557187765) (lf 106115557187765)) (lf 15101321375) (lf 70927023726655))) (node (node (node (lf 10134610055) (lf 3514795) (lf 10134610055) (lf 10134610055)) (node (lf 1368229) (lf 6715425576528734748700) (lf 1368229) (lf 1368229)) (node (lf 106115557105825) (lf 9372026966613175435342) (lf 106115557105825) (lf 106115557105825)) (lf 110016382146554406048989228)) (node (node (lf 96217938927759) (lf 3293511) (lf 96217938927759) (lf 96217938927759)) (node (lf 12953460881) (lf 9298167906335885885470) (lf 12953460881) (lf 12953460881)) (lf 7449731087) (lf 1153054011597586608)) (node (node (lf 47832447049751) (lf 819744752043212816) (lf 47832447049751) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 7600959373956556062766) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 135804116066455) (lf 141303956300021)) (node (node (lf 34636831121423) (lf 6420241635954756255760) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100905971885) (lf 9371954898024021098554) (lf 139100905971885) (lf 139100905971885)) (lf 1153045214564941984) (lf 140204310388959))) (node (node (node (lf 122891) (lf 3277077) (lf 122891) (lf 122891)) (node (lf 1342104577880981514) (lf 9298077833243826683932) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 15302459524) (lf 9372063014101892137072) (lf 15302459524) (lf 15302459524)) (lf 9298240007367613317292)) (node (node (lf 18143082831885) (lf 3440993) (lf 18143082831885) (lf 18143082831885)) (node (lf 133603213598867) (lf 7084387488397454164012) (lf 133603213598867) (lf 133603213598867)) (lf 7583948877) (lf 66528306159701)) (node (node (lf 12416376981) (lf 837765199141748782) (lf 12416376981) (lf 12416376981)) (node (lf 2039993) (lf 9371954891426951331886) (lf 2039993) (lf 2039993)) (lf 1810635) (lf 17114816755)) (node (node (lf 7010483411371519295630) (lf 9150368766067990708240) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 69823350956087) (lf 8855365002464456196160) (lf 69823350956087) (lf 69823350956087)) (lf 1990887) (lf 70927023808577)))) (node (node (node (node (lf 548883) (lf 141304359002337) (lf 548883) (lf 548883)) (node (lf 88521357631633) (lf 8855355968876922372112) (lf 88521357631633) (lf 88521357631633)) (node (lf 140200686117047) (lf 9150593976835685220424) (lf 140200686117047) (lf 140200686117047)) (lf 15638257863)) (node (node (lf 86321394720901) (lf 3244331) (lf 86321394720901) (lf 86321394720901)) (node (lf 1062952877763625100) (lf 9371729702649489375262) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1035941177416278150) (lf 131407411798191)) (node (node (lf 3422740499) (lf 3309935) (lf 3422740499) (lf 3422740499)) (node (lf 134702859460773) (lf 8265060173910305767468) (lf 134702859460773) (lf 134702859460773)) (lf 12396716463577138528272) (lf 1135041812513980596)) (node (node (lf 12550627475) (lf 1117004868713644108) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 8265006136212335362102) (lf 1548349) (lf 1548349)) (lf 14832738461) (lf 139104664527037))) (node (node (node (lf 1122437) (lf 3162371) (lf 1122437) (lf 1122437)) (node (lf 12148121765) (lf 7084261378811794538524) (lf 12148121765) (lf 12148121765)) (node (lf 70922862567457) (lf 9298276018015710412876) (lf 70922862567457) (lf 70922862567457)) (lf 909419)) (node (node (lf 43433863667727) (lf 3326269) (lf 43433863667727) (lf 43433863667727)) (node (lf 1071961176731410598) (lf 9371846796239801221150) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 7315496973) (lf 132507192107241)) (node (node (lf 10182836931262867980292) (lf 3187075) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015777091735) (lf 7600878309163263246382) (lf 105015777091735) (lf 105015777091735)) (lf 16577650899) (lf 136905775440055)) (node (node (lf 103914654638221) (lf 8855139796094808195088) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916399665325) (lf 9372080996614564446262) (lf 103916399665325) (lf 103916399665325)) (lf 17114587343) (lf 115457138711701987074490430))) (node (node (node (lf 13355901063) (lf 3260685) (lf 13355901063) (lf 13355901063)) (node (lf 1908903) (lf 7896017197248293535772) (lf 1908903) (lf 1908903)) (node (lf 9445602264933595545776) (lf 1135024762163740756) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 132507057873101)) (node (node (lf 113811198697611) (lf 3211601) (lf 113811198697611) (lf 113811198697611)) (node (lf 1466419) (lf 9372026940224896368670) (lf 1466419) (lf 1466419)) (lf 131405532717199) (lf 7986896947)) (node (node (lf 10256777044238822162438) (lf 783712101566103580) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9076653869361651826838) (lf 8265060175009817395246) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1843415) (lf 16712130793)) (node (node (lf 88521357615247) (lf 7527046280379342618640) (lf 88521357615247) (lf 88521357615247)) (node (lf 9298023808194401697964) (lf 7600959383852160712768) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 827459) (lf 9445881521099734106334))) (node (node (node (lf 10403045515) (lf 3211543) (lf 10403045515) (lf 10403045515)) (node (lf 1342130966965370890) (lf 8855401011470265925660) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 56630151028807) (lf 1212436) (lf 56630151028807) (lf 56630151028807)) (lf 110621361578709332567834670)) (node (node (lf 79724190736521) (lf 3195235) (lf 79724190736521) (lf 79724190736521)) (node (lf 8929061900174174208146) (lf 9297996777246626889772) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 5302198289) (lf 68727597867093)) (node (node (lf 1237129) (lf 927837191689322542) (lf 1237129) (lf 1237129)) (node (lf 4094124083) (lf 9298276001523035996206) (lf 4094124083) (lf 4094124083)) (lf 1827019) (lf 70926889558125)) (node (node (lf 8191210140627843072142) (lf 7600878292670588829712) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 34638576148527) (lf 8265105220901695832128) (lf 34638576148527) (lf 34638576148527)) (lf 1089999768121016482) (lf 70926889590897)))) (node (node (node (node (lf 1204357) (lf 141304224751857) (lf 1204357) (lf 1204357)) (node (lf 12953329823) (lf 9150512881256066826256) (lf 12953329823) (lf 12953329823)) (node (lf 140200551833775) (lf 9372026963314640552008) (lf 140200551833775) (lf 140200551833775)) (lf 16577781959)) (node (node (lf 112711552868493) (lf 3162419) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243471) (lf 8855256897381701435422) (lf 4228243471) (lf 4228243471)) (lf 1646791) (lf 140203773255855)) (node (node (lf 14161191059) (lf 3277173) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 8265069181109560524844) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 5839167571) (lf 66528440148023)) (node (node (lf 18143888187405) (lf 1080977167783411779) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723570810925) (lf 9371864823832450269238) (lf 68723570810925) (lf 68723570810925)) (lf 8523620447) (lf 9445872513900345131196))) (node (node (node (lf 1220741) (lf 3227907) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 7527046286976412385308) (lf 1368103) (lf 1368103)) (node (lf 106115691421881) (lf 8855401038958056620110) (lf 106115691421881) (lf 106115691421881)) (lf 16846282987)) (node (node (lf 81605370723245044590043146) (lf 3350935) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 1071961176664227982) (lf 7896134291938117009438) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 15906611405) (lf 141303419363505)) (node (node (lf 10182981059645553156100) (lf 3383707) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 135802505322675) (lf 8855274920576303972398) (lf 135802505322675) (lf 135802505322675)) (lf 14967038103) (lf 9372063017957968363702)) (node (node (lf 6936696433977169445004) (lf 6715326490739862650896) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139100906021021) (lf 9371810782835944980538) (lf 139100906021021) (lf 139100906021021)) (lf 1843297) (lf 141304358953199))) (node (node (node (lf 13490004103) (lf 3211535) (lf 13490004103) (lf 13490004103)) (node (lf 1450121) (lf 7084369465202851627036) (lf 1450121) (lf 1450121)) (node (lf 581699) (lf 9371954913417183887446) (lf 581699) (lf 581699)) (lf 139104127590605)) (node (node (lf 113811198828687) (lf 3342673) (lf 113811198828687) (lf 113811198828687)) (node (lf 11289920813158069854226) (lf 7600842279266732589100) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 131406606491791) (lf 16443662515)) (node (node (lf 12282159251) (lf 783713201077731358) (lf 12282159251) (lf 12282159251)) (node (lf 12416639157) (lf 8265069182209072152622) (lf 12416639157) (lf 12416639157)) (lf 16711950537) (lf 16712114361)) (node (node (lf 105014166282383) (lf 9150359758868735950864) (lf 105014166282383) (lf 105014166282383)) (node (lf 9298023808193998979228) (lf 9371846814931498893376) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 942187) (lf 9445881518900173848766))) (node (node (node (lf 15944059559941) (lf 3326231) (lf 15944059559941) (lf 15944059559941)) (node (lf 7315234829) (lf 9372026939125384740892) (lf 7315234829) (lf 7315234829)) (node (lf 47834057990151) (lf 1540156) (lf 47834057990151) (lf 47834057990151)) (lf 110621361574202983892762670)) (node (node (lf 97317584773263) (lf 3342691) (lf 97317584773263) (lf 97317584773263)) (node (lf 64325524299827) (lf 864785692092792876) (lf 64325524299827) (lf 64325524299827)) (lf 6510190665) (lf 66528305913909)) (node (node (lf 1515669) (lf 1144009973803499566) (lf 1515669) (lf 1515669)) (node (lf 105016045559963) (lf 8855274923874838855732) (lf 105016045559963) (lf 105016045559963)) (lf 2056403) (lf 141304224768245)) (node (node (lf 53328528793629) (lf 7527136352371890192400) (lf 53328528793629) (lf 53328528793629)) (node (lf 69823216705583) (lf 9371954901322555981888) (lf 69823216705583) (lf 69823216705583)) (lf 1908965) (lf 70926889525313))))) (node (node (node (node (node (lf 155653) (lf 70926084087873) (lf 155653) (lf 155653)) (node (lf 53330676293649) (lf 9371810759746200797200) (lf 53330676293649) (lf 53330676293649)) (node (lf 69823216607263) (lf 8855355999663247949896) (lf 69823216607263) (lf 69823216607263)) (lf 1876133)) (node (node (lf 81000834017446539126980612) (lf 3211553) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 6715398556030482104350) (lf 103915460010125) (lf 103915460010125)) (node (lf 98531217821735768159698950) (lf 1998964) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 132507192058063)) (node (node (lf 792713258540826760) (lf 3309933) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 103915996995749) (lf 9298023798844391161900) (lf 103915996995749) (lf 103915996995749)) (lf 7583932433) (lf 136905641320629)) (node (node (lf 3959660571) (lf 1080966176089964602) (lf 3959660571) (lf 3959660571)) (node (lf 138001528610995) (lf 8265069185507607035956) (lf 138001528610995) (lf 138001528610995)) (lf 9224371956932425629850) (lf 139105067180221))) (node (node (node (lf 1204363) (lf 141303419248833) (lf 1204363) (lf 1204363)) (node (lf 123705863938193) (lf 9298167898639304491024) (lf 123705863938193) (lf 123705863938193)) (node (lf 9371810785588751483038) (lf 1080976068271833164) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 16175145189)) (node (node (lf 7527046286980976582794) (lf 3326259) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 131404458762415) (lf 8265006123018195828766) (lf 131404458762415) (lf 131404458762415)) (lf 13893214411) (lf 9372026984762097385646)) (node (node (lf 14161436819) (lf 3228023) (lf 14161436819) (lf 14161436819)) (node (lf 65425170161715) (lf 9298167914032467279916) (lf 65425170161715) (lf 65425170161715)) (lf 1761367) (lf 113038991888536552793096246)) (node (node (lf 85835946946058649289785356) (lf 6346382602065745772560) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 95509714830349899919622172) (lf 8855446061760190873654) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 15101321431) (lf 2089087))) (node (node (node (lf 4764917767) (lf 3318163) (lf 4764917767) (lf 4764917767)) (node (lf 15503646887) (lf 7527055294175667142684) (lf 15503646887) (lf 15503646887)) (node (lf 141300197744817) (lf 9371954909019137376334) (lf 141300197744817) (lf 141300197744817)) (lf 68727060930605)) (node (node (lf 87420906365063) (lf 3211591) (lf 87420906365063) (lf 87420906365063)) (node (lf 12953460909) (lf 8855401012569777553438) (lf 12953460909) (lf 12953460909)) (lf 1695823) (lf 1085498367919587504)) (node (node (lf 1237015) (lf 3309953) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 9150449847353957941294) (lf 135802505322663) (lf 135802505322663)) (lf 135804653068487) (lf 2039929)) (node (node (lf 1302559) (lf 7600770206279531741200) (lf 1302559) (lf 1302559)) (node (lf 139101174472877) (lf 8855364999165921312826) (lf 139101174472877) (lf 139101174472877)) (lf 17248821469) (lf 141304358756543))) (node (node (node (lf 1138699) (lf 3178773) (lf 1138699) (lf 1138699)) (node (lf 8560118009300832780424) (lf 9371810766343270563868) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 15302492360) (lf 9298276029010826690656) (lf 15302492360) (lf 15302492360)) (lf 8855504637150434525356)) (node (node (lf 7600842271574581174406) (lf 3318163) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 133602945179827) (lf 7084360466799689891884) (lf 133602945179827) (lf 133602945179827)) (lf 1071978770998018190) (lf 16309182643)) (node (node (lf 100615985488019) (lf 837764099630121004) (lf 100615985488019) (lf 100615985488019)) (node (lf 1515701) (lf 8855446057362144362542) (lf 1515701) (lf 1515701)) (lf 1007711) (lf 17114833147)) (node (node (lf 105014031999119) (lf 7600842263873569800208) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823350956091) (lf 9298077853035035983936) (lf 69823350956091) (lf 69823350956091)) (lf 1990885) (lf 70927023841345)))) (node (node (node (node (lf 548871) (lf 116061638510494949099438144) (lf 548871) (lf 548871)) (node (lf 87046201075363972919820304) (lf 7600977371862391160848) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 96114251527134608856825886) (lf 9150512912042392404040) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 7986798663)) (node (node (lf 86321394720907) (lf 3326241) (lf 86321394720907) (lf 86321394720907)) (node (lf 846773498580074636) (lf 8264925058224903012382) (lf 846773498580074636) (lf 846773498580074636)) (lf 118211393151111) (lf 132507191861423)) (node (node (lf 1204243) (lf 3244399) (lf 1204243) (lf 1204243)) (node (lf 134702322573461) (lf 8855337969871575646252) (lf 134702322573461) (lf 134702322573461)) (lf 7584096273) (lf 9298276040563618513076)) (node (node (lf 10671579283) (lf 1008911876090257472) (lf 10671579283) (lf 10671579283)) (node (lf 1126004373065261210) (lf 8264979114614571089974) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 16980386013) (lf 141304224653501))) (node (node (node (lf 1089541) (lf 9482770506746634698944) (lf 1089541) (lf 1089541)) (node (lf 1351843) (lf 9372026932528314974224) (lf 1351843) (lf 1351843)) (node (lf 35738356260897) (lf 9150666036628746534988) (lf 35738356260897) (lf 35738356260897)) (lf 1925227)) (node (node (lf 25840603766799) (lf 3244349) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384938639) (lf 8265042151815214858270) (lf 131403384938639) (lf 131403384938639)) (lf 13893197963) (lf 7584211053)) (node (node (lf 46731190509573) (lf 3342711) (lf 46731190509573) (lf 46731190509573)) (node (lf 105015777091763) (lf 9372026947921477763116) (lf 105015777091763) (lf 105015777091763)) (lf 65426780905495) (lf 136905775538359)) (node (node (lf 103914386186381) (lf 7526974222785304559632) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187757) (lf 9298239977124063477814) (lf 106115557187757) (lf 106115557187757)) (lf 14967038159) (lf 69826975227967))) (node (node (node (lf 11208351879) (lf 3178765) (lf 11208351879) (lf 11208351879)) (node (lf 1450151) (lf 7379508363183486566428) (lf 1450151) (lf 1450151)) (node (lf 141300197728417) (lf 9298276019115222040654) (lf 141300197728417) (lf 141300197728417)) (lf 110016824881924623630434348)) (node (node (lf 113810124972175) (lf 3342663) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174817457) (lf 9371954882630858309662) (lf 16174817457) (lf 16174817457)) (lf 61028197523471) (lf 1990771)) (node (node (lf 10256632915856606773254) (lf 927820693310562320) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925158) (lf 8265042160611307880494) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9076798001593970114710) (lf 16712130805)) (node (node (lf 34636696838159) (lf 6862963493724590800912) (lf 34636696838159) (lf 34636696838159)) (node (lf 139100905971869) (lf 9372026955618059157562) (lf 139100905971869) (lf 139100905971869)) (lf 843877) (lf 140204310388927))) (node (node (node (lf 9597722763) (lf 3293461) (lf 9597722763) (lf 9597722763)) (node (lf 1342130966965370924) (lf 9371864809538799108124) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 15302492292) (lf 9372081028500401651824) (lf 15302492292) (lf 15302492292)) (lf 1957999)) (node (node (lf 1140973581) (lf 3514795) (lf 1140973581) (lf 1140973581)) (node (lf 6863008549520194945170) (lf 7527109346167288709164) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 5302231057) (lf 68727329415253)) (node (node (lf 1237141) (lf 864786796906020910) (lf 1237141) (lf 1237141)) (node (lf 1531963) (lf 9150666020136072118318) (lf 1531963) (lf 1531963)) (lf 2056413) (lf 17114816699)) (node (node (lf 8191075032088930599054) (lf 9297942718657935556624) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738356146207) (lf 9150512907644345892928) (lf 35738356146207) (lf 35738356146207)) (lf 1892515) (lf 70927023743073)))) (node (node (node (node (lf 9518817189505810874372) (lf 141304358969585) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 106113677910173) (lf 9371864802941729341456) (lf 106113677910173) (lf 106113677910173)) (node (lf 105015911309471) (lf 9298167929425630068808) (lf 105015911309471) (lf 105015911309471)) (lf 16577847527)) (node (node (lf 112709673787525) (lf 3260715) (lf 112709673787525) (lf 112709673787525)) (node (lf 8707709976289488437388) (lf 7527091324072197799966) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1035945575462789254) (lf 140203773452495)) (node (node (lf 10134659219) (lf 3342703) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460757) (lf 8855355984270085161004) (lf 134702859460757) (lf 134702859460757)) (lf 12396716473472877428752) (lf 1135043461982748852)) (node (node (lf 6862900449933387776138) (lf 1144026466477916236) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570860085) (lf 8265042165009354391606) (lf 68723570860085) (lf 68723570860085)) (lf 16980353181) (lf 139104664395965))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 12148056197) (lf 9371657643955939688476) (lf 12148056197) (lf 12148056197)) (node (lf 96718788228421268288241696) (lf 9372062994310682837068) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16040960235)) (node (node (lf 81604190059559036492267526) (lf 3211583) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1071953480082833550) (lf 8855355976573503766558) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 15906480331) (lf 141303419363565)) (node (node (lf 10182981046450943836164) (lf 3219847) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802505339063) (lf 8855256906177794457646) (lf 135802505339063) (lf 135802505339063)) (lf 14430134423) (lf 140204310421687)) (node (node (lf 121508719763613) (lf 9371648630159615164432) (lf 121508719763613) (lf 121508719763613)) (node (lf 103916399665309) (lf 7527136375461634375738) (lf 103916399665309) (lf 103916399665309)) (lf 14966972575) (lf 141304358985975))) (node (node (node (lf 13356032135) (lf 3293453) (lf 13356032135) (lf 13356032135)) (node (lf 1450149) (lf 8264952078723155656732) (lf 1450149) (lf 1450149)) (node (lf 9445602264933595545760) (lf 1135039055815114836) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 132507057823949)) (node (node (lf 96217938911367) (lf 3244369) (lf 96217938911367) (lf 96217938911367)) (node (lf 32439284441139) (lf 6862972516317008347180) (lf 32439284441139) (lf 32439284441139)) (lf 131406606491847) (lf 16577896691)) (node (node (lf 10256777044239291965446) (lf 927827290380328988) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9076653868811560468630) (lf 8855355985369596788782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16711868617) (lf 16712130745)) (node (node (lf 105014166282395) (lf 7600833256674315042832) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298023808194401697948) (lf 8265042170506912530496) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 876647) (lf 9445881521099734106302))) (node (node (node (lf 13624270987) (lf 3227927) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 8855446047466539712540) (lf 1417261) (lf 1417261)) (node (lf 43435608825863) (lf 1228822) (lf 43435608825863) (lf 43435608825863)) (lf 110620845065368920025317422)) (node (node (lf 88520417992845) (lf 3228003) (lf 88520417992845) (lf 88520417992845)) (node (lf 8929061901273685835922) (lf 7379562415175108132908) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 7584096335) (lf 68727597867061)) (node (node (lf 1515671) (lf 927837185984978990) (lf 1515671) (lf 1515671)) (node (lf 4228341811) (lf 9372062977818008420398) (lf 4228341811) (lf 4228341811)) (lf 2056415) (lf 70926889558077)) (node (node (lf 8191210140077751713934) (lf 9371765723749927010320) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 34638576148511) (lf 8855446067257749012544) (lf 34638576148511) (lf 34638576148511)) (lf 1876069) (lf 70926889590881)))) (node (node (node (node (lf 1335429) (lf 141304224751841) (lf 1335429) (lf 1335429)) (node (lf 15100813471) (lf 9298086833846011674640) (lf 15100813471) (lf 15100813471)) (node (lf 140200551768223) (lf 9372062992111659581512) (lf 140200551768223) (lf 140200551768223)) (lf 16577781927)) (node (node (lf 112711552966797) (lf 3195187) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449600047) (lf 8264979101420431556638) (lf 7449600047) (lf 7449600047)) (lf 15638012103) (lf 9372026984762366017742)) (node (node (lf 10403111059) (lf 3309941) (lf 10403111059) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 8855364991469339918380) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14430134419) (lf 69826975031351)) (node (node (lf 33537319477269) (lf 1080987066810892384) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570810909) (lf 7896134305132256542774) (lf 68723570810909) (lf 68723570810909)) (lf 6510338079) (lf 9445872513900345000124))) (node (node (node (lf 1351813) (lf 3252619) (lf 1351813) (lf 1351813)) (node (lf 12282355879) (lf 7600833263271384809500) (lf 12282355879) (lf 12282355879)) (node (lf 106115691421873) (lf 9150548944137946316878) (lf 106115691421873) (lf 106115691421873)) (lf 16040943819)) (node (node (lf 81605370723245044590043142) (lf 3375425) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11879702701) (lf 8265069173412979130398) (lf 11879702701) (lf 11879702701)) (lf 14832738445) (lf 141303419347177)) (node (node (lf 10537312403) (lf 3506559) (lf 10537312403) (lf 10537312403)) (node (lf 100617327796375) (lf 9371783754641110941742) (lf 100617327796375) (lf 100617327796375)) (lf 16577650887) (lf 9372063017957968232630)) (node (node (lf 8117288054694580748428) (lf 6862900443329807499280) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557138605) (lf 8265042167208377647162) (lf 106115557138605) (lf 106115557138605)) (lf 8657838113) (lf 141304358953183))) (node (node (node (lf 9731907717) (lf 3244303) (lf 9731907717) (lf 9731907717)) (node (lf 1908913) (lf 7084387479601361141788) (lf 1908913) (lf 1908913)) (node (lf 614467) (lf 9372026971011221946454) (lf 614467) (lf 614467)) (lf 130307497500845)) (node (node (lf 6420178585566483398790) (lf 3391829) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11289920815357093109778) (lf 8264925065921484406828) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 1071978770998051014) (lf 16846348531)) (node (node (lf 14429642899) (lf 918821190502998046) (lf 14429642899) (lf 14429642899)) (node (lf 12953526455) (lf 8855364992568851546158) (lf 12953526455) (lf 12953526455)) (lf 1843401) (lf 17249018089)) (node (node (lf 122606352326799) (lf 9297933711458680799248) (lf 122606352326799) (lf 122606352326799)) (node (lf 1564735) (lf 7600977398250670227520) (lf 1564735) (lf 1564735)) (lf 876611) (lf 9408965512754617893054))) (node (node (node (lf 42333143965709) (lf 3490077) (lf 42333143965709) (lf 42333143965709)) (node (lf 59927477723149) (lf 9372062967922403770396) (lf 59927477723149) (lf 59927477723149)) (node (lf 98531217821735768226848834) (lf 1556542) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 140203907735787)) (node (node (lf 88520417976457) (lf 3178861) (lf 88520417976457) (lf 88520417976457)) (node (lf 64324987412501) (lf 7896071249239915102252) (lf 64324987412501) (lf 64324987412501)) (lf 7583932489) (lf 68727329300565)) (node (node (lf 1319049) (lf 837769597188259894) (lf 1319049) (lf 1319049)) (node (lf 138001528627387) (lf 8265006135112823734324) (lf 138001528627387) (lf 138001528627387)) (lf 1728667) (lf 141304224768237)) (node (node (lf 53328528793617) (lf 7600923328666862616592) (lf 53328528793617) (lf 53328528793617)) (node (lf 69823216705567) (lf 9150666030031676768320) (lf 69823216705567) (lf 69823216705567)) (lf 16443613413) (lf 70926889394241))))) (node (node (node (node (node (lf 548869) (lf 116061638510497148659695712) (lf 548869) (lf 548869)) (node (lf 10625612834976808796176) (lf 8265042144118633463824) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 96111964126363120197550110) (lf 9150503904843137646664) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1892455)) (node (node (lf 81000834017453136398098442) (lf 3244321) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130304812884133) (lf 7379481342685233922078) (lf 130304812884133) (lf 130304812884133)) (node (lf 127007486189767) (lf 2015350) (lf 127007486189767) (lf 127007486189767)) (lf 132507192058031)) (node (node (lf 792721505079378060) (lf 3342701) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 103915996995733) (lf 9371810775139363586092) (lf 103915996995733) (lf 103915996995733)) (lf 7584096329) (lf 139104664576181)) (node (node (lf 10671595675) (lf 918839888039215168) (lf 10671595675) (lf 10671595675)) (node (lf 855787295844221082) (lf 8855364995867386429492) (lf 855787295844221082) (lf 855787295844221082)) (lf 6510321749) (lf 141304224719085))) (node (node (node (lf 1335435) (lf 9482770506747171700960) (lf 1335435) (lf 1335435)) (node (lf 12953329809) (lf 9371954874934276915216) (lf 12953329809) (lf 12953329809)) (node (lf 9371810785588483047582) (lf 8855401037858544992332) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 16712081641)) (node (node (lf 7527046286980775231620) (lf 3359031) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131403519221903) (lf 8855301933377975222302) (lf 131403519221903) (lf 131403519221903)) (lf 15772262603) (lf 9372022478413690945710)) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258007) (lf 9371954890327439704108) (lf 65424633258007) (lf 65424633258007)) (lf 65426781003847) (lf 113039213253971785714155574)) (node (node (lf 88521223397517) (lf 6641530507245635469328) (lf 88521223397517) (lf 88521223397517)) (node (lf 95509714816837451367415836) (lf 9298167919530025418806) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 15101321423) (lf 70927023792239))) (node (node (node (lf 9597689991) (lf 3326211) (lf 9597689991) (lf 9597689991)) (node (lf 8486322024707295297670) (lf 8855220867485170778140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197744801) (lf 9150666037728258162766) (lf 141300197744801) (lf 141300197744801)) (lf 110016824881924623630630988)) (node (node (lf 96216999387271) (lf 3227975) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879686289) (lf 8855446048566051340318) (lf 11879686289) (lf 11879686289)) (lf 7449731143) (lf 1153054011731837104)) (node (node (lf 47830836371475) (lf 3342721) (lf 47830836371475) (lf 47830836371475)) (node (lf 135802505322647) (lf 9298023799943902789678) (lf 135802505322647) (lf 135802505322647)) (lf 122609976533143) (lf 70926621139061)) (node (node (lf 18144022421519) (lf 711647911599128592) (lf 18144022421519) (lf 18144022421519)) (node (lf 139101174472861) (lf 8855446063959214129210) (lf 139101174472861) (lf 139101174472861)) (lf 15101304993) (lf 140204578889967))) (node (node (node (lf 1006739467) (lf 3195157) (lf 1006739467) (lf 1006739467)) (node (lf 3959808045) (lf 7600959364060951412764) (lf 3959808045) (lf 3959808045)) (node (lf 13691846788) (lf 9372063005305799114848) (lf 13691846788) (lf 13691846788)) (lf 9298240007368015970476)) (node (node (lf 7600842271574514024582) (lf 3375457) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 102816485367955) (lf 7084369473998944649260) (lf 102816485367955) (lf 102816485367955)) (lf 5302231113) (lf 2007157)) (node (node (lf 7896026205551422750854) (lf 864785697394393132) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1581241) (lf 9150593962542034059310) (lf 1581241) (lf 1581241)) (lf 104576584825608356753915930) (lf 16980599027)) (node (node (lf 122606218043535) (lf 8264925050528321617936) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738356211759) (lf 9371864829330008408128) (lf 35738356211759) (lf 35738356211759)) (lf 1876131) (lf 70927023808625)))) (node (node (node (node (lf 155659) (lf 116061638501487749844697152) (lf 155659) (lf 155659)) (node (lf 10625756967207516225552) (lf 7896125277042280857616) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 96114251527134608588390430) (lf 9298086864632337252424) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 16040927463)) (node (node (lf 95117487743115) (lf 3162411) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062952877965025444) (lf 8855220868584682405918) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 1035945575865450695) (lf 140203773485263)) (node (node (lf 1543675923) (lf 3260783) (lf 1543675923) (lf 1543675923)) (node (lf 134702859493557) (lf 7600977387255553949740) (lf 134702859493557) (lf 134702859493557)) (lf 12396716473472877428808) (lf 1135043461982863540)) (node (node (lf 10671579275) (lf 1008918473160097859) (lf 10671579275) (lf 10671579275)) (node (lf 1126003273486450842) (lf 8855274924974350483510) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 15101304989) (lf 141304224522429))) (node (node (node (lf 1409392645) (lf 9482770504547611443392) (lf 1409392645) (lf 1409392645)) (node (lf 1368227) (lf 9298275985030361579536) (lf 1368227) (lf 1368227)) (node (lf 70922862583869) (lf 9298239989218691383372) (lf 70922862583869) (lf 70922862583869)) (lf 7449976939)) (node (node (lf 43432789811215) (lf 3277117) (lf 43432789811215) (lf 43432789811215)) (node (lf 131404458745999) (lf 8855337962174994251806) (lf 131404458745999) (lf 131404458745999)) (lf 1053955576194228362) (lf 8657969263)) (node (node (lf 46732801187861) (lf 3375481) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957911) (lf 8264952088618760306734) (lf 101717107957911) (lf 101717107957911)) (lf 12618104422856248672278) (lf 140204444672231)) (node (node (lf 88521223348365) (lf 7600761199080276983824) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557187741) (lf 9372026953419035902006) (lf 106115557187741) (lf 106115557187741)) (lf 17114587351) (lf 115457138711704186634747966))) (node (node (node (lf 13355835527) (lf 3195149) (lf 13355835527) (lf 13355835527)) (node (lf 1515687) (lf 7527082315773431414812) (lf 1515687) (lf 1515687)) (node (lf 141300197630113) (lf 9372062995410194464846) (lf 141300197630113) (lf 141300197630113)) (lf 110016824868412175078228012)) (node (node (lf 113811198713999) (lf 3162443) (lf 113811198713999) (lf 113811198713999)) (node (lf 16174686353) (lf 9150666011339979096094) (lf 16174686353) (lf 16174686353)) (lf 131405532717255) (lf 7986913395)) (node (node (lf 10256777031044682629126) (lf 1008895936393117712) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653869361651925142) (lf 8855337970971087274030) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101255881) (lf 136905775554745)) (node (node (lf 86441664369572614550798350) (lf 7084324422609508073488) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 139100905906333) (lf 9372080998813587701818) (lf 139100905906333) (lf 139100905906333)) (lf 876645) (lf 140204310257855))) (node (node (node (lf 10403029131) (lf 3326229) (lf 10403029131) (lf 10403029131)) (node (lf 1342130966160048138) (lf 8855364982673246896156) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 1630279) (lf 1146892) (lf 1630279) (lf 1630279)) (lf 69826572574767)) (node (node (lf 2214731791) (lf 3539297) (lf 2214731791) (lf 2214731791)) (node (lf 8929061901273753084066) (lf 8264979109117012951084) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 6510207049) (lf 68727329415221)) (node (node (lf 12416458903) (lf 918829992434565166) (lf 12416458903) (lf 12416458903)) (node (lf 34638710399027) (lf 9298239972726016966702) (lf 34638710399027) (lf 34638710399027)) (lf 1810587) (lf 9372081034555501134010)) (node (node (lf 8191210140627843104918) (lf 9371729694952907980816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823350956079) (lf 9298086860234290741312) (lf 69823350956079) (lf 69823350956079)) (lf 1990891) (lf 70927023743041)))) (node (node (node (node (lf 1106053) (lf 141304358904033) (lf 1106053) (lf 1106053)) (node (lf 123705863954589) (lf 8265069165716397735952) (lf 123705863954589) (lf 123705863954589)) (node (lf 105015911243935) (lf 9371954905720602493000) (lf 105015911243935) (lf 105015911243935)) (lf 16040911047)) (node (node (lf 95118293082253) (lf 3309867) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 7600878300367170224158) (lf 1433647) (lf 1433647)) (lf 1035945575865442438) (lf 140203773452463)) (node (node (lf 10403094675) (lf 3178869) (lf 10403094675) (lf 10403094675)) (node (lf 134702322458773) (lf 9371864818334892130348) (lf 134702322458773) (lf 134702322458773)) (lf 12396716473472877395984) (lf 2023543)) (node (node (lf 1286173) (lf 1008919577168183374) (lf 1286173) (lf 1286173)) (node (lf 35738221977629) (lf 9371846809433940754486) (lf 35738221977629) (lf 35738221977629)) (lf 1135030266232406172) (lf 139104127525053))) (node (node (node (lf 11074117765) (lf 3195139) (lf 11074117765) (lf 11074117765)) (node (lf 15369412773) (lf 6641602571436743295004) (lf 15369412773) (lf 15369412773)) (node (lf 96718788228421268288176160) (lf 1080977167783460942) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 16846266603)) (node (node (lf 81605370651179753903570950) (lf 3244351) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1071961176731410574) (lf 9150503881753393463326) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 13758980237) (lf 132507192107185)) (node (node (lf 10182981059645553156114) (lf 3416479) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 105015642841255) (lf 9371765740242601426990) (lf 105015642841255) (lf 105015642841255)) (lf 14967038151) (lf 140204310192311)) (node (node (lf 103914386137229) (lf 6420178585559972954128) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100906021045) (lf 8265006138411358617658) (lf 139100906021045) (lf 139100906021045)) (lf 17114587295) (lf 141304358985967))) (node (node (node (lf 7305658333200028598407) (lf 3326221) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1351817) (lf 8855247889082935050268) (lf 1351817) (lf 1351817)) (node (lf 9445602264933595480224) (lf 8855446079352376918102) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 139104396091597)) (node (node (lf 113810124955783) (lf 3260753) (lf 113810124955783) (lf 113810124955783)) (node (lf 11289668611578937106450) (lf 7084333445201925619756) (lf 11289668611578937106450) (lf 11289668611578937106450)) (lf 122609439662223) (lf 16846332147)) (node (node (lf 84023517546408279781031942) (lf 1008892084880957468) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362543159) (lf 9150503890549486485550) (lf 4362543159) (lf 4362543159)) (lf 1761481) (lf 17249018101)) (node (node (lf 88521357582479) (lf 8264916043329066860560) (lf 88521357582479) (lf 88521357582479)) (node (lf 9298023808194401632412) (lf 8855337980866691924032) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 942183) (lf 9445881521099733975230))) (node (node (node (lf 1155085) (lf 3277079) (lf 1155085) (lf 1155085)) (node (lf 4094009357) (lf 9150666010240467468316) (lf 4094009357) (lf 4094009357)) (node (lf 56630687899719) (lf 1310752) (lf 56630687899719) (lf 56630687899719)) (lf 110621361578709332567638062)) (node (node (lf 97316511015053) (lf 3260771) (lf 97316511015053) (lf 97316511015053)) (node (lf 1482805) (lf 7527136367765052981292) (lf 1482805) (lf 1482805)) (lf 6510206993) (lf 66528306045013)) (node (node (lf 1319061) (lf 1008901984982138926) (lf 1319061) (lf 1319061)) (node (lf 3959840795) (lf 9372080992216517935150) (lf 3959840795) (lf 3959840795)) (lf 1826971) (lf 70926889492541)) (node (node (lf 1318945) (lf 8264979093723850162192) (lf 1318945) (lf 1318945)) (node (lf 69823216705591) (lf 9150593972437638709312) (lf 69823216705591) (lf 69823216705591)) (lf 7852630117) (lf 70926889590849)))) (node (node (node (node (lf 1138823) (lf 141304224686305) (lf 1138823) (lf 1138823)) (node (lf 106113677910161) (lf 9371873810140984098832) (lf 106113677910161) (lf 106113677910161)) (node (lf 7084410014100092207262) (lf 8265069198701746569292) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 15503777959)) (node (node (lf 6346382602072256233604) (lf 3227955) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468943) (lf 8855274911780210950174) (lf 7449468943) (lf 7449468943)) (lf 1908937) (lf 9372026984762366017710)) (node (node (lf 12013723795) (lf 3342709) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 9298086849239174463532) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 16309182611) (lf 113039213253971786519593046)) (node (node (lf 33537319477261) (lf 1144046257687216240) (lf 33537319477261) (lf 33537319477261)) (node (lf 95507501207548606221221916) (lf 8265069186607118663734) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 6376054863) (lf 9445872513899808129212))) (node (node (node (lf 1105927) (lf 3260675) (lf 1105927) (lf 1105927)) (node (lf 11745419399) (lf 7895981168451274506268) (lf 11745419399) (lf 11745419399)) (node (lf 106115691421857) (lf 8855446074954330406990) (lf 106115691421857) (lf 106115691421857)) (lf 1941613)) (node (node (lf 81605370723245044522893318) (lf 3506497) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12953460911) (lf 8855364983772758523934) (lf 12953460911) (lf 12953460911)) (lf 15906480269) (lf 141303419347121)) (node (node (lf 12147925139) (lf 3178881) (lf 12147925139) (lf 12147925139)) (node (lf 135801968418983) (lf 7600923345159537033262) (lf 135801968418983) (lf 135801968418983)) (lf 14430036119) (lf 9150697582724241866934)) (node (node (lf 8117414157133615939732) (lf 7084261372214724771856) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557138589) (lf 8265060181606887161914) (lf 106115557138589) (lf 106115557138589)) (lf 12987084341976450695200) (lf 141304358953151))) (node (node (node (lf 1187977) (lf 3260687) (lf 1187977) (lf 1187977)) (node (lf 1515657) (lf 7527136358968959959068) (lf 1515657) (lf 1515657)) (node (lf 15369609417) (lf 9150666047623862812768) (lf 15369609417) (lf 15369609417)) (lf 139104127393965)) (node (node (lf 7600770206283894702214) (lf 3424597) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11289920815357227327506) (lf 8855220876281263800364) (lf 11289920815357227327506) (lf 11289920815357227327506)) (lf 999912930287337614) (lf 16577880275)) (node (node (lf 12282224791) (lf 1008893184392585246) (lf 12282224791) (lf 12282224791)) (node (lf 1515703) (lf 9150512897748741242926) (lf 1515703) (lf 1515703)) (lf 2040033) (lf 17249018041)) (node (node (lf 122608365609119) (lf 9371720687753653223440) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738356244535) (lf 8265060184905422045248) (lf 35738356244535) (lf 35738356244535)) (lf 13060808272824844976194) (lf 2105473))) (node (node (node (lf 42334217707533) (lf 3359007) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915728511117) (lf 7084324430306089467934) (lf 103915728511117) (lf 103915728511117)) (node (lf 98530627489893313900199942) (lf 1622086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 132507192090831)) (node (node (lf 97317584773261) (lf 3195245) (lf 97317584773261) (lf 97317584773261)) (node (lf 64325524299797) (lf 8265006130714777223212) (lf 64325524299797) (lf 64325524299797)) (lf 5167980561) (lf 68727329169461)) (node (node (lf 1515681) (lf 918834390481076278) (lf 1515681) (lf 1515681)) (node (lf 103916399648923) (lf 7600959377255090946100) (lf 103916399648923) (lf 103916399648923)) (lf 2056395) (lf 141304224768189)) (node (node (lf 53330676293663) (lf 8265006115321614434320) (lf 53330676293663) (lf 53330676293663)) (node (lf 34638307647519) (lf 9298239982621621616704) (lf 34638307647519) (lf 34638307647519)) (lf 1941733) (lf 70926621089889))))))
set_option maxRecDepth 524288 in
private def p530008 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3866493889e9c2f0dcc13541b7836e31ba70ac85f122222e2709c63104f209c2481c8411205384647e86469c1f382c1384e0d9a9e248a701c841112934a66948e031c17227c49388929c070dcc7014e098bee23f448b8ca70e05381e36e86370edd38067008c709c0b09ec1374e03800633de3198cf69c03013c30d854509ae125a6ffc83d10ea05320d8c1b118ed332e1188cca9bfb0dcc1384dfb86da09c26f4c27b0c9532366468de905b537e6318827b04e121e663c833b1a91211643c82db108a228a6fbc6d50e9617f43c3870a9beb0a741394df3862a1e2c387430784620464370830705e137c636a874b0e7537be14f86749bdb071c0a64deb80da013c6664de99142244447b4de7839a05326f2c93310e1378e02784d9092d03d607a8c709bc31ddc6efc2790c9d341e68388709bbb00040a94ddb8d5a18bc3384d698c9619342fa85f70ee21ddc6428c7b0daa35a26ecc36d06e20dd463d8c7903620c1c1ec40e5880a10040ab40e381c6007c0724dd78bee1de413e819f0c9e37560438dd3920a374647288549b9f07240a7482d8c6609dc137478d8f1a11344164dcd8c62000c1378dcb8c963726447893311f9371e25384a50d4d371600280030002053c6bf80be9b8735fc05b4dc18c1618bc35686748937126c2334dbf8d5a32046dec5ff08d936ee43c88e5125536e664287450e2935de30d853d1aed36de4168c88905f20bc6444d6f9ade231a6c1c06d01ea06bc05044bf8c1612fc64084c71b0633ec2404db59266230a6d9c8711266220a46bc91111ad046e08d81170b0933361188ccc9b6336b40a94daf8056179c2364dad99e221da6d5c5f508d936a649988589b4f21746d2c29f0171368e3d48c888f871f0c63e4da18bfe32026cfc49b0a7e12526cec8cb0bbe211447c4d9b98f60c1c63c4d998c0611b22a5c54b18fd36462f286dd0dbe3642257c4b700e212ba6cbc85d1b2b249c4634d938bc618ec31e8d919aba16126c7c0b90cee21864308d8d91ca244a6c5c1c5029d36266ba846c9b0f1b8463c4d2986e634a26a2c231023235126c2c6cd0da235aa6c1c6ad1ab536061b682728e870cec3a14d7f90ba35f6493887490f7212443d4d6b9ad632126bdc743190d34a60028d289af303fc164809e899f133c63f4d77893612526bac5fb0c0a09926b9c933122d35c64928d6f924e24326b6c8a31a8e054a694c6d11a5135ae30185f29ad30c543894d6798f2359608c830706f20bca6b1c4b10c8d358608c830d028534d630a8d3499d733ac32643978d9e1a9c35087a50f861aa464487470eea1c7c40485cd072e1c0a6afc6310bbd357625e846c9ab712c42894d59800609d414582710c62320268ac52d1a2a31fa6abc6cf0bee355641c88f30bbd354e16f8d5190e6353e49a889c9a9b351c0a64d4b8a4a14b463f849b091d352608c8231060e0de41764d47908a21e26a2c6e105e9350e4268d419266223a69fc29f15ad34ee69d88969a7b0dcc67b4d3b817234e642288609a6f31cc17b81429a6b1f343534d3382220be41b782dc9a630a6c697c06b017d34b61b782d89a570ca40ab4d2985f60b72693c2c7020934964488d23926a216a690c4c90901347e13a826e9a3b0a6c01f80b9016a13240e6805398fe014c63a4d0f9a1e31d268dc5ef0e15346649a88909a2f1b841784d15893611aa686c5d107b60f5c17b836d06f23432689c37305b904ee2e7829b06e209ca09bc13b000a04da3a8c10f026d111e2238c7689cb1d4464344e189c215cc2724d118c6a1ad43314d0f809631c2686c2dd18f1342e0cd8210908f21244234d099186341e499884c9a0b0684681c19f02ef31cc0bb8c769a03005c2354cff8902143c67dccfb118533f6167810499f724cc4684bed99f62fb4620880117d12fb63ff880517d933ee6238c3f10062faa67cc2ed18f133de13b827099df33bc6414cf58e5233ce4948cf192222322213c42718f933be31a86b50d4533b63858c8480a3014463a45c98b9231da063c2c100b2031c0824ceb896211b2674c82d0ab620a2669c11319a5339e19182de99cb2244671c9351189338607680b899bf008c30a8cca99bb12fc6374cdb86060c2c1324cd98e8e1c7a66bc02f0029335621787750741334e191807b86ea0b7a03cc07900f60052668c499098a14942388c7f009e1242667c84910ad333608c802a99971b842f94cc98ee2193a663c6d50bfa17ca662c2f90265055641e887502a305440058154998718cc2ef4727807200ec637819b18e51c8e39185d70e4d330601d8cbf88ce11ac2c885ff0f4132f6640878d18f532ee301803b08d532e613e860300ce03b42598085005a11aa65bc60d099232d60218480996711b4658c03b18e532be02784d90c2e124a656c6070c1218346418c7f09b2013c2494cab893631fa654c5cd0baa193a653c5d10bb6193a652c321064e31e411886db19470c3408c82f0994304d437d8132993f116c23e4c9d8672047c0b34c9b8c0e18243068c8318fe1364027849b09253266319829d06e209dc1364c978dc208c417a833f0dc20bd41798331060a099264ac27504fa324e6378039014d324617d82ff18f231cc1188119006a00aa647c633053a19ea646c6d10bbd120622d848099170a741b8826c811709f40d08087810e000c04540bd839602ee05d80090179) (ReplayFast.packedGroup 6 0x60218dc2d307261b9c094831a851b01dc1c9828c889f32242278c76888b32242228c7c8d7f322435f8c80889731ec2258c76854f320c1538c7081f731dc07d8c70887b31ec21e8c7c854b31f41528c8281ff31dc07f8c6e81ef31bc07b8c70854731f41518c70905720ac644470d8e1a3212389c71319091c5638a8c848e1f1c3c6424d119912320c6888c8087af0f5c63d43d587aa31ea1e9c3d318f5198e3318c808cd319a46404d0d98f6343463e46598cb2320232fc65f1901349e05580771a4d025e04b8c6e84ff31ec13f8c6e850f31ec1438c80850332041408c7a850732041418c6e850b31ec1428c6e851331bc1448c808387070c640428f8c7e0e4c14747078e0e3212182cc79060a31ea186cc7918e60c34642430998f632141848c7899b7321466d8c7885cb0b9463c43b7876e31ea1e5c3cb18f50f361e68c7a877f0efc63d431f872604a4373831e876b0ed463d4315990a31ec18a8c7287930f2463d43bd877a31ea1d9c3b318f505060a08c7285c70b8c63c413f827e31ca173c2e718f1088e1118c7683bf31f40ef8c7683ab075463e417f82fe31da0d7cc7718e606bc637416998ea31cc0b48c7681eb31dc07a8c6e8427084c63b4221844231da0d9cc7b18de06cc63b41b198f606c46394c97990e31ec64b8c78891f123c63f4cc198e60e4c3738cc0997731cc65d8c84997f0e4c3738cbe8c231844643461599061854643461d8c3a321a30dc61b18fd184e3098c7e8c2f185c63f46198c32320a36acc850daa321a1a0c341190d361e6c38c868f9b321c63e87cd1905337e6418c8719be31e22a0cc750a82321a2a5cc750a96321a1a3cc7518fa0d1c643474d990a1d34643453d8a7a31fa1bfcc7b06fe31e2180cc7b060231e2197cc75065e31e219dcc8718fa0cec63c437998f631e41bc8c7c9b37366c6394119823231ca174c2e918f1327663e8c75193a31e2350c6a1190519863308c80886f10dc64046658cca3202329c653190112f625e8c6e897712ec64044b5896a320232ac6551901130663784c11901027604e8c6e8cbb1974640465b8cb63202261c0770c7e130a04ac09518dd12e664084b918dd337666e8c80852b18fc03b839305290a4e31f807707260a4a3edc7df0cda1c5c1ee87da8c4311bc33687170c411386055866d08de138202bc145015611bc02b4cb999723212301c6031909326e64d8c7085e71b6c00e801b06da0dc4179830918f53a0e3048e818f5a323a73fc10f1c5d39f600b8613092539ee0878dec9cf318243d6867281bb0374638433186620cfc132486f82221b4417e82da8a7b14f46434849909221ba39dc5ad0a9a13743e6873a9cef0bdc17e82f08e7f321c3a2873e868331d41a08c7882cf059c63a4827904e322273ac74310c939ce07480ba870b31e41c28c7c9ce3007400d8321064e0bc61788c789cdf01040878e6d838e053a735c6091bb539a61988c789ccf19543654e65821e01142968dce9cc7131c6e04df19be2321a1edc3db18f537863188de084630c841184e618862397e0e4820a9cbb0d0c19982649cb718bc35586469cb31cec6434e5789ea13a460247398e72321a72ac73f190d394e17c82dc9ca318342404e4f8c6209b2726c2f318f1392e3048cc2996b182c65a4497892e31fa6dec6d30bbd105e20b8c7c996b133465a4d8f865e0cf41324d178c6218243568dee87b30f6463d47c9990e1f2463e466b821e010400a45ff807217fc234466780d60a7c3198d8e851700e46de41c398f60a2c6374107820e096c08141bb838615bc0dd44378cd6178c33344358036009404f4249886a092421b404b809601b401542ed86720bb23a0c5e90bde1ce239ec73d0bd61d0230dc61b190d08c6191832918f2321c1188d16949312942d9858482d705a40b5845094871b6c3864a31948628c452483ed146928c61f783f11461290e5328a43080a28ca724c33b05dd391e31486c50cfe1a142f94c6b98d630b44018c2898d720044028c2a8fd702bc63587f118bd02be40187eb18c502b60e280e318e202b44f480b3143102b605780ad16b9029e0538c6e9c8b0e8444dc89b126622a26f6c0411bd9390e01f804f029a071c6384e4184ea0e7a608c7e30fc2304271fc1c503ca07646388c7700ce03ac05b4d998b9e01a4138403b807636626d1c5d10b9a1d143ab8da30e4138f629a86d90a4133466688c709a371e1c3ab8d1b0cc138ee09181250b09323600380050da20bf46464e3984621b6c2f94e37817220e642d8839112209ba452c849114938d61b982de9c67180c3894441888231f23e1c7c3190535b617b8d6d05b538c64808919924e2462431c84910c51ae635c8c829083210442f4e0f9c1e0b7a25bc4b718dd21d62928152907b21d4104883d110d38be0e4814c9c5b0014000822b1c5707140a6469d8d3a320a48fc91f05b535ce6b9889a9c53212444c4e278bfa1e4c18a870c9c4b0b24362487d912224d4485470b8b221c2a425c84b10f9388e1188c789bd737ac63c46178c2e320a6a4c32106520c9c63e8d4918f1381e1be87851c0d38861188ca281bf037c6384119823231e270fc74311f9359611886db1ac938762c884c30afe1e62363c6c704ba1b0241ac5f30046125a3a1c83511351b863708742923f22943818849123d07560ea8c769c37185c35a86350d3d)) (q (ReplayFast.packedGroup 6 0x1e04640479199021e4464243bb877631ea3c5cc7b19121e2c6424795990a1e5463d479398f61e5c64043cf879e31ea3c2cc7b19021e4c642471198f61e1464043b9877231ea054c0a918dd02960528c6e813f027c63740a3814631ba092c12518f1048e0918c78822f045c639415d82ba31d20acc15918e904860908c74823b047463a411598ea0454639411f98ea047c63c43d187a231ea0f8c7111909050e0a18c7283d707dc05583dd03e106f60fb814501560f740f54129825201dc0fb81bc837704a403b839303ee06ea0afc15f18e9058e0b18c7482df31d40b78c7682eb05d463a417198ee05c463a417b82f631ca09ec13d18e50cf663a833d18f10d0e63e834318e90d26643834918e90ab664182ad18e10aae63e82ab19051d4e3a98c868eb31d64642417d82fa31da018c03118dd05e60bc8c7282e705cc63a449d893a31fa648cc81190a331c64346df8dbe321a36ec6dd190d1b8e3718c788dcb1b9463c46db990a1b6c63c42eb85d631e2341c68319051ace64186b31901195e32b8c808d871f7c336863f0d851b1e3ef863f0cda1b1a365c7df0c7e1b2a384c709190917f664285fd190117e62fc8c808c03180464040a1814231ba0dbcc73036e31ea04cc09918dd1f0e6488c6e8127024c637403598e600d46374039807231ba036cc7100da31ba307c60f19051a1e3438c828d77320c35d8c888d6f320c35b8c808d031f0c644467f8d02320a33ec67f1905187e33e8c828a7f187c63f449398fe14fc63a405580aa31fa024c04918fd0e3e2498c7e85770f74055866d05750b4e1698393071d0e26169839307ba0e22656ccad18e10aa663e82a918e132966398ca51909049e0a282d30252049a360c7df0c7e19b436046c58c7e19b4362429180ee18fc14847998fbe18fc37387988f371f7c1c986e70c7e1e6a349c69319051a463488c828d1f1a3c641463d8c7a320a31cc639190118de31b8c808c7718ec6414635990618d464043c3878631ea1e2c3c518f50eb61d68c7a88b31f7c0fb83dd08b10f061e08c7a87570eac63d44538fbe0f741c98452842b085463b421b843631da209c41318f9110e63e8443191110ee63d843b18f9206640c8c8887630ec463d445183ee0f741c9845088ab1f7c0fb83dd0726115222bc7df07ba0e4c0fb8456878f0f1c63d443f98f631dc21f8c7c889332242248c7a875f0ebc63d4825904a3222410c821191108ae1158c76906320c464447bb9912320c3dd8c868f1f32243c78c7a8d731ae46444815902a32222e4c5c91911206e40d8c88889b322463b844d18f51af664486bd19011d2e6448c870e9632123c3cc8919021e1c642475799121d5c642478999121e24642475d8eba32223dfcc7d19121efc64344e589ca322235acc8919061ad464044479912111c63e44419912110463d4cbd997a322220fc41f18f9039e0738c708a7314e4643454598fe151464347bd99121ef464347c199121f0464147cb99061f2c643454798fe151c63a453b8a7631d20f3cc7503ce31c22a4cc750a92321a3e8cc830fa231f23e7cc7d0f9e321a0f4cc7d03d231c23e2cc7d0f8a32222e1c5c318ed077663b81dd18e114de29b8c7e8b83170464447a38fbe1b9c1c9863f0f451e7e3ef863f07261e7a3d0c63f07261b9c3d04225844a31da065c0cb18e103160628c70843f087c63b4219843231da113c22718ed08a61148c76820302ac03b81f7020104260fb80ab0211042e03b81f70215041e0fb80770156041a081c0ab00ee07dc0814105815601dc0824cfd815601dc67e40c780ee031a07ecc7701fa31ba07ccc7701f231c204dc09b18dd03060608c70811f023c6374091812231ba061c0c318e133a66748c888847108c63e4429885231f21c6c39307ba0e321c8c3dd05a60e421c3c2d307ba0e4c1c341c1825201dc1c981c0837f0e4c09481f7037d0e2e1ee839305a60e2a34ac6951905122e2458c7e8d131a2464146858d0a320a269cc8309a631c226dcc8309b631c2267c4cf19051a6e34d8c82890f121c63f40db81b631c2346c68d19051a6634c8c8289ab320c26a8c7e89bf02ac23784de89c702ac33684e281af035c63844dd88de19b426e40cd819a31c2064c0c918e103460688c70819f033c63840d981b231c2246c48d18fd12262448c7e89b331fc64184d918e1135e63f84d718e103860708c7085eb0bd463c42ef85de31e2212c42518f933be6448cef19011a7e34f8c828d471a8c64146a78d4e320a352c6a51905038e0718c708e7b1cf4643416d98ea05b46394495892a31fa39bc737190d1cb63968c868e631cc464347358e6a321a399c733190d0d3e38b814505a60f741a74e699cd2321a1a6c71707ba0b4c1a643518e2e0514169835086ab05141ee871705a60d52170c2e118f10cb663e832d18f10cd6643833518f90cce63e833318e90ce663e8c75067231e220ac41518f90cde63e833718f10cfe643833f18f10d16643834518f9106620c8c7c8837106c63e415b82b631d2414c829191132be63f8c83195e31c2079cc7101e631ba0edcc7d18ee076c63844d198fe134463842af98fa320c1578c70809b01346384047808e31c2027cc71009e31fa248c49118fd0d4e1ee8717028a0d4a1a5c14507ba0b4c1a5431985a60e4c0948318863b04a437382d3063906060fb81450252) (q (ReplayFast.packedGroup 6 0x5dc03683471b0619aa36ccb03094a2bfc36c84dd0d122c1c71387e90986164441546d99606129457f85690b66130c58386570fd220aa0a4c6d91c65051e01c804a80f3162c57e89cf12d215742af8af515f613cc2858af91602169c2528c7f03ee0874111817102ee29fc51c8149028e052c0978ae715ca01e47338e85802e007c04f4e67894a399a73ec5eb19d9399e01c809f08d601b42f084df092901e60d084c300f2195c41f83d712220db417088a105ad39760ed80dc9c9332c42354e478b66138a721c5010aba2bfa1cec39d15c938fe6d0846a8347068c71ec55315fd068e0d189cf0a1238ee2ab8af48347068c02f85570aa62bd457f84fb0a0e2bdc58082cf0212042c066809914fe07ec51c41a38b5a155c57a8e3b034608a410c822102ee156457f8a7f14722c0c57d84fb025e2bdc57284a509ba137c344868d01ea2c1c56b81a1080a1fa421283b71055068e0d1822915fd068e71e853d1c761aa42ab8af501d216b426284fb15ee129427180cf01ea0334110817715ae29fc51c802f0332068c2cec59d0c1201a414e8633010a073c42688811266230448488ef0ce21e9c2df4e3d8a62124c2468e3b0aae2bd44b38caf0d121a3456b822915fe13ec57b805f043205dc67e829b01220254212842700560ba40c981268e0f1c1c2f94e3b845238e65808aff0a0e140457a8af7094a155c2b0817119562bf4581852d0ffe20bc2d984dd0f751f7e31287de9c671b5c2c244878d0a13742434e2d9a1e01341a94e278cae1ad43f18b049c4b2c0457b84fd1901388636586570fea2c12671c83700291a9600a8ce3106d1a8e35285e90d4538762a7846a873b0e741ed4e1b8996185a703c18b077616540df4d8f819a29fa68dc04f0929322657e8af50d121a0c57c8471091d321e5818afd160e1c6430a8c858daa1ce2640c55d15e931fe5818afd15f6204440b8b05160e1bcc38c86d50e7217846764c7d893231e625888bf9b421192425c84b117d31d616482c510610bce64282f318f10cc6643833118f11cee73e8c7e88df31e46c78c74828b11bc0a2873b18f90bb663e8c7505da31e2639cc8718fa392463c47418e82321a637cc851c7a31d201dcc85007631ca145cc81051631ba2ffcc751c7e31f21eece4318fd0e4e63785ff190105ae63a839307ba05ac6394c7198fa397463a47df8fbe399a336cc89190a346c640463f8c7e19b4712404b98ea31c40258c6e948732145218c78886b10d46374e018c7e391a6d1cda3190935a66438d6918e537c663c8e391909332e63c8ccb190d046e08d8c72906b20d463f4d49990a37c46444c7b98f635246394df798f231cc7108c8490f331ec6398c7d10f2321a183cc7318f2321c1838c7a9acb31cc63d8c79190a359463e4c83990631fc6408e1b191137ae6388c7318de37ac63f4de3990631fc6f18c709bb3321c7008c7e98ef31cc6ec8c768dcf38cc642407780ee18fc37387df1c3937ce63e8c8118f6381c6434dc79c7631e2385c70b19091b866438c7d0dc231e26cfcc7318f632246f98c849b2731cc63d8c851c4e32026c8cc87190a32246fb8c809b0738b463b4d799b8e320a24dc49b18fd35de63a8d9f18fd12be2578c6e9abb35746374d4598e631e46a28c868f1b322463d8c810f1a31da6b3cc871b2231ba6b0cc831b2631ba666cc73199a31e26accc771af231ba25fc4bf18dd34d663b8c7318de360c6384cc7990e35dc63f439799060e5c63e4ca398fa321c69a8c828faf321463c8d6118e51c5e63d8c731ace31f22e5cc6f1ab231ea10ec21d18ed085e10b8c7683b331dc63e81d918e9079663a8c7d03ca31c20b2c16518e9075e63b8c7503ae31c20fbc7df03ee172a0fac7df0e2e0f743eb41ef83ee05141ee81ee815705141ee80ab03e907b60fb8145015607b20f9c1f7028a0f7405581f28b8f171c63b45c58b8a322240bc8171911204e4098c888fab1f7c33683dd0e2e1f523eec66d07ba1c5c3ee47d98fbe19b41ee87d88fa71f7c33687170fa5078663a81e118e1078e63e81e318e1074663b81d118e9074e63b81d318e11ee664487b918f91ed664387b519111ede64487b719051f1e64187c7190d01be0378c6e80eb01d4638407380e631c2038c07118dd0e0663d838118f10e0e63e838318f10dee63e837b18f50df663e837d18f51a2e3458c828d2f1a5c64140d581aa31c220ec41d18f9034e0698c708a6714cc643454d88de1c5c0a2854c8a6b14d463a416182c231d2298c53118fd150e63f8543190d10862108c7c8ec31f7c38b86e70ec1207640e8c889047208c644472f8e5e321a395c72b190d207e63c8c731946321236bc6d719091b6636c8c848e0b1c14642475f8ebe32223aac755190d0c46639831119090c3e63d830f19090c0e642830318f11d3e643874f19091d6e3ad8c84862732141898c7a862f321418b8c72861731e41858c84806f00dc63742b387ba19b415942b187ba02ac15846c98fbe19b436442b98cda02ac1ee82b8856b19b405582b4856f19b41ee80ab056d069e63b81a718dd06ae63981ab18f506a663d81a918ed06d663d81b518ed06e663d81b918dd06b663d81ad18dd02360468c6e9023207c644479d902232223bfcc7b0efe32223becc890efa32023cbc7df0dce0e4c3ce478398f61e0c642477b99121dec6424781990a) (ReplayFast.packedGroup 6 0x3952438c8a3027221b6472886c907f20fc00a4815895a135c03985848f3b0b3c36447498366029236cc773185d19ae34482c90d91188e301801b08d9168e16782c301b916862fe86608b3f24ec49c459d89ca1efc39e4599888e109a297c633053a0dd4139451b8daa11c630181f0873b18d431b87d886b30224134cd4304dd073e714826e834724cc47885de8333180c23241898c2e0e3a0c1c7990c69056e2f085e30d3902a634a868f0be502960528019015104fe2a08562827b14b40b640c791f6177a049c6330ce101e6022848480bf024c57a807915ee04f457c8e431602157457f8503139e018c02f8cfd059e18a42b08039027d017e0498af5027a2be403c8afb00be05dc57b855d15fe140c4e78221147204bc5728e4316020b3c10c8629018e03d40c184b30b661a246558da10d9213743ce84ab0cd1024e02f807915ee13ec27f8092827b017c03c8af709d213b4049caff0452273a02fc05f027a2bfa02fc07915ee13a4281850109f62be44e78b0115ea017c16785610c52042c4388a39012604fe581866b15fa01e4145846d0d8a17842f2868911ba1ce209ec07915ee38942ae8af509fe273c02f82cf0216040e01c8466818f01e457b80c715fa068c57c84e91c79031e03c8af70b32167c2d08aff15f22c1c71288170d121b1c63e8c8080f319ac57e80c700f205640ad85a314fd01e603c80c702062bfc114813d14722bec2ae8af50abe2c0c2c5866b15fa017c0c48269027e3344572839d15f21bec2d384a5023607dc3bd415b8cd62bf40818aff15f6146c2af8b030aba2bd431180790452162c063815b15ce0d6438d873d0a5e16a447081f7127624bc3a44103818e00843358afd00f216640818c7f0ac228e457a8d830a0e13bc10c817102ee363c5808af914fe052c57282cf094a2b9c171819908e2060c26f84e30d0a12520c1ca7f0306162407a80cf0342073a238c627102a1b2464441cf95ae29fc5838405039e109444083b711822c1447787e30b7d040e063866b00f2017c58184710b7a040c09e8a3903f629fc066815915f213bc27a8af5160218a41678afb031204fc572839d0df6195c3ce86c5190d06260c0812f06ca2b9209ec59301320624094813c8207031c03c805f0206042404c82cf14722c040fd84f514fe2be40c685b503da0562238cb03018e00843358afd00f208640b8817714fe052c5738471094a16740e6887f19562bf424a86d90c36106c46ec719160d21fe29684df03320cea36cc4951a7e185a2cec5bb160611c471c86a9098a01e410c8a7f044228e40c1858902ee031c010866b01d212c407a80cf0db200bc56b84d9195612542ce861a88e305c43358afd00f2086453f814b15ce088451c81830b1205dc0bf8599018e00940108af909de13d457a8b01059e18a457d8e21025e16fc57288e705c624ec43f847101ce073c244c23d069511c657c80c7004219ac2648e1b092d06662b88577024d031e3358afd00f203a42588967018e2bfc114855d15ea122446e8091012a00ac0cc826900a611c425b8af90b4e137a46ec19b010e206e108884f126a2212244c0c715fe157457a866b15fa01e40b6826919620662134c07915fe08a402f80e90212071c02082cf058229fc1078b0115ae16ac0f6888309e206444998aeb10b209a405b419992ce33444b48af8818f01e402f896709122be427a8b01059e031c04c8091012a28e4015819902ee07ec08480c514fd066603c80c7012a259c04c8a3909122be47138afb025e2b941b2819909531324655419980be03d40c0804a818f01e42448af909ea2c04167881b1606389c3148e2115f6161c3358afd0b32017c4b38cfd021605fc10c822102e205dc2df8a7f1472052c0cc88e711d22b9c49d893710fe23740e784611cce12a401580c71c5a013c26387bb0c2a35e2733c66b15fa2bec28d8cab0a46131c37986b5160a38ee2c884c28913389c2dd807912ce122471d846112d138ee02f810319fa38e2244c4a51c4e206c581866b15fa01e402f89670132024404a8a39005625a424484df0b6a16cc53f8b0703f61c640b8873d0486015a713c5bb103619ac2b149698192030c015481b80f225a42af8aff0ac22bd42838b01059e189c40d86cb0cad363e0bb812f15f525a663f89690739360e2b08af50a0e13bc5808af9059e21c263fc07900be03a4258819704420264043810b109e0b3c49a8b01110a0844283856115e925a603c805f0abe158457f8af50a0e2c0416789690442042c04c49698abe2bfc2b08af50a0e2c043138079059e13bc57c836b0cd62bf402f8967147221c40b88177043229fc0a58ae712d233f404880950056090c132823708d525a607a80c90186068401583d7046a0b84132831d048a1d34296849490e3017c0fd81091b1d19ae0d18af90aa62bfc2778e3a873b2c141ce8a3880f3273c03c81a315f213dc71e4079939e01e457f850915ea2bf42868b010c522bec2b08b0309ee2be425284b11956118422f86d9097a337433584dd09c21b142ba85770b6a16cc03682c314fe2c1c04f8ad703fa101438c81b3084a109c169833a8cd72c0c5808aff15fa273c4b489670cfa1a14344868d0be62c1c6438ad70fd21c6437986f70df620ac665873d0dba194457287a1076e0c8447e83cd15d624cc51c809f06ea09a443888330406)))) (q (q (ReplayFast.packedGroup 6 0x343c6de8ddb1b823cc42fa87a50f5a0a5c250846d105e079422280dd0072042c22341fd85161ab465584990a46129426e85690aee169c2da85b3098607f40b68f550eae209c0b8878b033a06fc53b8a7b0e3229ca0fec52d008a315c5628c5d097e07f43d387ad0eae3c82291c28b0d5a32ac24c849f0942180c23680390966309c29685270a56148c2ae8c288a471ab4301846d007212cc6128c27098a161c29188df126223ac3ce87570b7e30b407887190a262bd67528e6a8f3b005c3d385bd18622bd42d987da8b470be40d0802f02650a2e2ae828b0942127c7a88cab0aae13142d184a519ba12ec32b84dd0aea15dc2d9816d0222227c3ce87570d7e20ac220844706e60b4c0d081c101e2042c4d4479d82e203c43ce45a39a1e17f401d846d0222006c00c803d113e079446585a30d7d0a2e2ae828a9197343c0f28f288517128424f8f5119561264319828b0b5a232c46cc4a509b90a2e262828b094a13742d98f570cdb1e1c3ab8826851718cc68785fd00760a2c236866d02223cc444f891315ea239407888d918fd3d5e3578f558f4e318c7a9c5bd02e136363c38826919717f4655860b08b6131424c852508fa19b44658d8d1e613d462fe86d31956182c22d84c50a5a044c1938079118a232449a8911113a24a416d87250e520bdc3a287a70f0e1c52661c93511e6330a44cc60900d622642974f4f807200aa7a6c6031be13d2e19081c508453c6e2b484e29c971eb43048e4b1e36323a7a4c927124a1c8264ec90b00d224d444882728efb079464e46378c6e1b8c1c2877d1e8f1ee43b74f45870616127a1c933124123be36d8e231b8e23bc1c18e4c91df1b6c6e388ee9e832454714826c9d1f005441b829f1d1d21c643882da9e7f1b4c67687130e8a0bdc3928f3d9c1a0b6a79dc75719d93ce62e381b504551d6e3ad830f0e293a3674983731d193cde1bd81949e6b18cc7984f3385f2067416d8e759cea04ca798c6090d5e3cbe3d3867095eb075c00d8af502cd3cb621f84249e5718bc14b867500d23c8e13d81cf839e2452740c2f91a2538ce2208db6902b18dc40a4af583ae006401e8c7101f60a8c06e4ae58c06006c0908af51c65226644c8ae51d0138ce08e8f231c653ca663881669e4f18cc14f826e9e4b02044268633053e223a791c6370b093c86223882e9e3f1c5417b813298b716f43d38c6718b61c6c5d44f1d859e04223cec6af0b7a1e9c631879d144d3c6e48688f5924e23d244fc3250da63a0c4868927113e01ea78cce19116d3c5e3c385a092f716d4271858103d525ae14e837512d625ea78ac5f1029201bc0154f1380ce020a788c8d31e1f24d44274f0d823a0484719863b0b093c2e36983251e130dd47468e269abb00e43018d5c911f24cc447826e9e0f0ac415f882e9adb107c34d84229097044c6b681428b330bdc783831486ef1a042cc41a586e60ddc0d2884b04913c1e1b982d89e0b1b6c711863115ee0db41b883091c993c0e358878a9e030ca46f34eff8156048c0c882f49dfb1d5c3408b069df706741034ef9862a1e2c6cf8ef78bca1c5277ac0ef038e370a40fce230db6207a422c11302860bdc422814c9de705c405ec0ef01793bc62c981429ddf09ec0424eed81de3bae0e380b69dd3094c130834c95eb17f457a4ee78d5209d43314ee5924e21a40994ee38d021a7a1aac3730f090d3e1a7824f06a938ce014811d024238cc2f94e2d80d638b2770c7850e193b7e0a485f29dbb1e1433144c18f2213042d04edb85ee0f4276ccd7f02ad3b5e71182f705fe0de467c4ed58dca1482769ce23070a1b8c17a4ed1847a0ac412c83529d9f05c4766c0ef03963b22765c19b01053b2614d80ba99d3110465e8ce89d8f09bc6e486489d8b1a6c39c4ec38c6a32422d1c5a30d913b0617b87129d7f1c2c2614ebd80d20a742978da590fa19da42cc93310b2369275dc2a50d3d3ae61ba82709d6f24cc4844eb587122612759c78719d93ac616186c89d5f12942364ead85860ad2755c74d0e713aa6301846c9d4f01ac1ba892e9d4b244c751c8e511b13a861ba8e269d3f180c74ec03908d93a6e14d8b649d331b543a587bb0e713a5e142827f066134b636882fb1a59379e0208de69d2b053442fc8771222217c6984e938c6634f2748ccdd051534f60348d3c9d1f24d442d80b89d1b224c70c82de9d17093412c834a9be71f246f94e899afe02ea743c0e901de399e03680a29c8732f46884e3d81d203b40d984349c730a0414382649c5b0a6c1354e278c622bda712c0690a5d388614d89b69c371d144154c81806a32026c7c7731cb519e615086af0f5619de33b85d50cf1360e01a8ccc9a7f064453f496b94fe25aa691c35f069533460e6804102260dd4035829b05be02fc691889c9913071c0bb4c8781de05da144c28305120992640c1b70386029a63fc6af0b7a145a583c441105d2c0e089816c960307240bb4afd83ca059a57dc19702692be6272859d1caa0c8c6c34af780d60a6c1394af5897611b2575ce7505b92b9e25e80a695cb22ec48a4a7f8eda0e4251cc8ff126a234a4e7cd25017d259e13d84b3162924e63c28712926f0db4497c633053e09ca47dc2cd0d9123be290858491d30c8c0b648e78d5219d2470c29706da09d413648dd8bca35ea460c447084522062d384a50b16046a43fc6d50e96) (ReplayFast.packedGroup 6 0x9dc16e80891ec322847afc91110a536f66558499098a36f40b64f59833e3d5e07880869b7b18340898f569abf011424088c5126a20dc0348014912b1b4c655860d1e66136c26984c50932180c01c8d5d1d22357c0888f591a1e3c347af832506ea0b7c44e893511a611b444a80e91ab614ac3588da38eae1e2c67648958072180c306845b02220dd4369832505be227449a88c508da12c424080091142244447b88951246234c6ae8f591a1e3c34036852b064a18c41388dbd04ea190c6d1809f0a1e33b40d985bd0f153d7e79984d309b6180c01c8d5d093213146558d5f1eb2343c7868e9100da1b4c3068f5d00c203dc2958f158c06127c1578d0f061e23aa786c5eb1e1a3c52187c30f062631c41328f55845e1864123452b8c62044417c827906e60b7444e88a1126a244446288950a55357e24c8cab098a05b401c86030c1a044c19380451a2a3d52478c93311e2357a7aecd0f03ca0abc06e4f5b886605c27acc1110c1a3d5e19380450a5a3d566d884809ea321dc0a94f35918a23ce49a88f31abd3cce65584e1028134ae0e68d2a9e5f18bc3558f2e9e5301ac4974df78db637dc190816d02ee14b40e381509b831efc29145bf822216fa66bc06719ad322e369852d064e1ca253dce2305e20bd417b836d074d1e7636d8cec8c4303d4050447d8f56323a181ce230682047c687879d02cd05060a086db0c421d5c18183090f161c3a181c6210eae050436d8cab0c16116c262849912720c0c29285ad08fa230c49988fd14f5315e7118c5694f718bc65586ad09ba1294301846d19da00e43b884b304fa1932181c1410c420c0c42a89390c5e1d5c36d8cab0c16131424c86ad0c0607c467682f7061a1dc453d846d094a13742d9873d0682011424088c5126a09e44488c8a94f700b401c84b304fa19344808927198924e63ab893890ab0cec2ce43038c421d5c0a086db1956182c262849914f6215425284dd0b5a16d42d984a10c0607c417b830d060637044868927118e331400084809b8339ac6e087ad052e1df40c084471d67109417084268efb343c3be4cc5918e21a4240800b008a04cc62ec19d02e1215653d862f0c421d5c0a086db1956182c26284990d5a180c01d846d19da00b401c8771034212cc13e864d11fa241449988e5118621542408009011129ee3108757028224e636d85fd1d6518860a086db1c4632ac30584c50932188418486c10c5e1aac49c86710f4e1eac1bc8c729273388c305845b121a242c4938935118e2244240847d007e00240228525023e1df4726836d1be91b062fe89388c43050436d8cab093e180c3578a7b094a13742b485750b4e16b42d986210e9a3314676879f0cae337432f82771659188662e86c10d92194c12686211e9929ee3018a7b028232ac305845b098a1264236802d007206847998f290a4a1504034847d008a043c3524847908e0052794c6030db61d340f882f70d5e182c2628cc51e52024a47fc93511fd3cce53d860308da00e40d0802d028232ac26284990ac21b6c30581f105ee3cd4794c90d124e231c43484811d4b002c0994c5d8d5e1e9c6318c5d0b7a34d62968170998b1e943d5833b0e79315e19d838305e923d647a85de9213242449988fd184b09e43244b118db617f4562c56119d929ee0a08a738db60c3430188ea926300d40a148eb8ac207c246fc0351a691e76068802a8f1308cc18c47198242148231fc36f06460b5a2dfc19d198914ae240800904e1148e1a3873c83fb0444799414183fa1b54291852b0c521b04362863f0e96095412c82cf0c0607c467687890f160c64658803b094a130c0368141013d14ae29181fd0daa32ac305845b098a12643a6852b0a4a16b42a7847d09ba231c2bf856b094a249c4868ddb0f4a16fc413882f0f16180c01d846d03e200f41b183188b7f1ab430181f10b0e33b2295c1fd0e9a148c35686d51956182c26284990a5612c425284dd0ad215d42d385b50b66130c39c873d093e1284301806d0c3a0c840f88ced05ee161c417878b0b7e04441b982d7113a24d4462890b11a612046e08513007e0a5c07480dc8b7f0d940b683170696111413245878f3e1fac1e08c0117fa1fa45fa452b83fa1d3429186ad0daa14ac301803b08da07c46768039007a1e2c259827d06322c5412c82948a5707f43a685230d5a1b54301803b08da07c46768039007a12cc2ae8c6b06ca2f8418c83c08a4714ac31485fd03fa1b54655874d0a4616b426e8ced095612943c385870d91148e0fe874d0a5617f436a8cab0a4616fc32b8cec8b7f18a42fe85870d923aca2c3c5fd04aa0964164866900761e1418c81f08a57155c0fe874d0bfa1b54655852319da1e043c387850d5e14ac2528cdd0cbe13742bb827706e60b4c578452b8e9a17f436a8ced0f0a07c401d86650466149e1b283188a4712ac3a085b309b90a2e26e857f0fb107f61458cab0c16116c262849903fa18a4362863f05860b3c29185250b5a11f426e88c70af212b4493854d121a343c6ed80dd0f5a0792291c60b098a148c25284dd0ad216d4261806d01ba00fc68784810a5a044c1938db08a47180c262803b08da044400b801900720374259889f04f607942968b1083fb0a2c3178cab0c16116c262849903fa14942d6854f0aaa11f426e88c5118e15e425284ad126a249c2a688f3121a)) (q (ReplayFast.packedGroup 6 0x10c799845b098a126475584b301da3dc401d8cd7106e20cc49a8933118a234c4268cb70a26022c7818bce9ee3129426f8ec38ad2130a755c603007211b425284df0b5a16cc76186d50c2a3aaa761c603007211b425284df0b6616d42d384b10086131465b88c3118a232449989351222234444888771d861d5c7b681711bfa03bc3c58d5b1edf1aa44134f6d82260c9c78bc52d02a53b0e358850f0a2616f40748c87022237f40d9822b02e210fc1938de69d5f1ad478b466d8c06026c7998cab093219b436a86151d861d34429801d1d5e137a336ce9101da010c22d84c5196e230c4628933126a234441b8cd7007612c425285110a261aa426f85bb0b6619b47b3c5bd02ed335e0888cd69bfb09e403586311bf9363635a8d8c9e2f18d478b4931836e24c277ec2a504c9300e5ff8bf90ffe300a75ac615064236f42a08e549d67175c16f4e0f80d618c41b9827904e2382c16b4dbd8c2a0c841918d5f8f9a3962662c6290d95214e2d685b30e710c2e3d287ef0fd50a4e0758080828b0444740409b893232ac799809b0c2a0a4c74c8525098a116c0a286d51c46180c0548d490682011423f88c9122221dc19f833b06421d2c7a6867d093e12845398cc50a9e39fc66d844f105d0a4e0a2860305260c2466242939e66214c13c809b0c2a05147a6863b0daa388c30180a90e9a2f3c6628e590f3e0c2c170833b1aba1c2c1b884b305262bb2662c09b130b1d3436a81f092cb09e43bb865090a705147118f330136161e30a8ec2828b3ccc04d814510a6161a44ec7690f3d214e30186150daa1d345e7854103e23a6466287390d620edc44e4587828a3ccc04d86151d86007430186d50e9a2f3c2a0846d1caa1e143c0865f19ba0d1c1b98277071225920a2c14510a632ac02286031e66026c30a86d508b6131424c849f0e9a2f3c0f8878b0f060f043ca83b7062a1ac444e8e590e7214942a7847f0b0e232434686cb12223a2c43b8895084922763e6868901520dd44c241459e66026c42984d31956126430a86d50c060dcc022811308b613143a681f105ee3314292853308fe231449a889d0c7e0b5c1908144998b185436a83731d321ce435887cd0d121f1c75a80a890a7026c4298920979f180c36a874d19d9214e799809b1956131424c86151d86007411786350c061b543a681f119da11b44298657147f1f34157869e92431d3436a88ef8bfa1e1467648578b221e7a429c0450226116c17b863f113a24d4462847f0a4a3954243c35b06950c3e30a80291d85026e79984db09a60c3c71186db01360c24429811f1c9a0dfc1c08603090d214e1878f33013632ac30684db09a6131424c80450a5a120446489111252180c18486db10a61e5438948538c060c2436d81f10e2615543c188ef06522eea243cc6f0e261e542c2409b861e28fc243809b0c0632ac262849914e62b940d0802f023e12cc13c86db0c1a2f3c426885110ae214c4998927117624444908907115e357c3b88ca714f60c8466282f703e21d143ab8d8b8f521c826afc71319da0bdc3ab8777085e0ea25e7c4b301162c460788170947f121c04d84b304f20c3c655860d098a12640228481118624cc4268a73005e06841f8c0690111026e1878e230072026c08f804a81370c3c36d8e231e66180c05484871956183426d84c50932011424088c3119224cc48888a911fa21dc494852d008a00e430182790db6183424f84a108da12c4539810f01360ca40ab8bbb19da07c43b882f7194e1ca41f883fd0741026e258852d008a01b413c86db1c460abc3188895013600ac02687f70eae07c466d84451d651fde3bb86b10c99026e296806d0042049406e854d01ea026404d819d147d121e18786db090e1b0618486c0890f17f47998635061e136c2698e911e9a121c34c87f7179e047c5888c6f0f231e043c88584979f343c08f8e2300e6078401580dd08c200f433282c705191fde24c84c5195618343fb8e91005e01a422d8045021e1a942404bbb8e8a1d5c3d4872295cb155c3be4895821e362a3fbc30f14e514ae66e803a861f32ac3068f3309a6131424c86d3112a36f4088802f061e09ec29587f7064a213e318806906ea383a3fbcd5f0c1a079413d86030fee03a40788f5d087e006479c84c308d91fde25987f711a2234c49989351186213c240800901091fde28985110d521ac42dd8efc861f0c3c7b68785093213146558f33112a36f47b38d0f0c6a180c088860d09b6134c24f84a10eb63dc457287f708c212ec7b2802b0be22b123fbc3250f0a18d436985a10cd21a2435a87a906ea0b7c44e893512461c843a2871507660ef45e787f717750c3e7b68499098a32ac44a8dbd1ece0c3a78ac5f100550c3e18784bb08c21e146878f330c6a180c26d84d3093e12843ad8f6f1ee22b9401585f1045e3c547b9ce390d6e198a7b8c63509b6134c24386191c72198a7b7c4db09a600940398f6518de05242c2869506fa1dba187c7851e6618d430184db09a6168433486290d0a1adc1438ae5055e343c30184a1061e232c2aa87149edb12642628cab1e6622546de8f670c0600bc08886d305f206847b184b108da3db4192836f1cea0b7a7b6c6d300323d740748f6b80d20dcc13b80811ed33d8416e4f67805e04446afc60d08b6357a7b2c02700e63b7a7b1c02f02220be40d0806906e6) (q (ReplayFast.packedGroup 6 0xabc07147a38aea15ec2a6479b8f4615b43cd4f8b80d63bb27c0c2af1eff1a046774f7b8d9e23ca228c03508a200fc6c1806d00863c761c789658bc211aa4a0c4b7095e178c234445192ca3e0c228862f128232ec2fb8e4911d623e42f084b10ef2123c356853d0c8e23f475b8d1692cb11444b2816c889311241b5882a88a325047c18cbb006a392423388f90bf612f40bb817b1e3a13247bf816d1f0a03bc2f285e1038e3dec7c084e51e1a1aec227853908a210b40f98aa09f031de43d186cb059e28727bdc1c702b62afc3e581f30f993c7601a817b08ce05dc07784bd1c92178c2f088f91f0632ec247838f0a6e012402a8d751f023c747c586a10d7609e47bd4f8b857a0b0413c89d49f0339242f0838f00aa01246ba848f0a6e03bc7c086bb059e16f40fb8a069f0339242f0848f0a6e232465d87790bc617dc0ad86a11f020a5c358806b0c6209e47634f81838e1edc3408cc103e62ac278ec17701de23e43bc84bd09e213bc7c087a303ee289478e8c609f0305dc07785e30bc205ec2a98d750d761a841608a209eff32ec36789411f0617dc0b6860d0992116c7bf49418232388c5628147128225963058f830c5e32ec2fb80351c92119c47c85e10bca12c43bc86ad098e191c47e8db51d6e12146ed85250a5a1e9439c86e10f5613924a0c06d1b0601340238ac508b60464711814719763e0c2fb80351f02392423388f90bc2178c2f284b10ef209e44a0860d0d9e14b447988c51246120c2788651120224644b287471f1205ec6ba4f898d760a9c35049658d9e1c94381832105ee0bc24a0c8f90c0a17ec2f285e30bc201b46c1804d008e3df47c2896511fe25040bb85bd086605ec4058d750f4a0a9c3534f358d9e17dc79a4f878d4e0b0c34e4f858d521ac43dd815a9f0733741c94f8180da360c0238ac508b604647118147197600d47248e9108ce17d42f085e30bca17ec30284bd11f209e47bd8f7d0c1a1b3c7bfc52d1e6a12127bec4e50f76396435382a706613dee3bc86b10f46312458f82c90fbd344e36882fb1a253de61918cb102ee07244224a3f8c2a28fa765c0f11d953dde02281709eeb07340b8491180ce03ac4884415918e10541784eeb80ce03ac7754d819b0e046403486331eda21e46cd829d1b02231a7b6c06904ee35141384f6581d607ac0e589c29e671eec34f48e59b6a2392797c113064e0b6a795c62f0cf53c363dd8f0589ca1ce257dc10f15f506be08c8d87032e06bc53d8837085a0cea781c6150f9a113c2aa86e09a8b0db41b8833b1a893bfe3ba87029a570a5c71b4ce39142380c6fe493b8c1618bc49ac45b1b3a1202499c6150dba1f1c39c49278bbe228247bc7ad11ed24962f782f49223072c05b490f808614b469548f98232366c49848f786521ca2472c48110a701140b646c18a5a231403c466d9e6619b436086151e9a18f436d809b19561d3442984de9177020445d80828d83131424c8cab0136010c30686c1090120de1d283a906da0bdc46346c19b6a23444628f0f013604ec33686db1c463ccc24c84c501da180c53980a90d8212cc289851101161ac42dd878b0eae20da360c13b0cda29cc01786030136019c79986c10c6a06847a6808101061a1445dc27509621992253c36d1c4e0de209dc66d0db6026c7998cab02761d3430a88530c0600e47a684df094e11b2459c8bb1165223645d888c802b239400a488b91ca222a2efc9110bbd20fe488883e91db2444487483b924e20ea434c92710d1238e4938924919f24d467148ab926a22aa433c93510cd20ce499883288bb24cc22e456791da159a453c93b114d177e47b85de908723e42ef456791c6159a22ec8cf08b900564218014907720ec00a4833906600522e7c275038601a42e7826e9daf014c24a4eab8c3612566558494872f0e5c6514e998bca3c3262dcc5b0e7906961ba81a49d0f3cac1574ceb996233aa427c27b109d01d603a8f649caf388c77f4871822221c26b3c0391acd35866588d609807300c4184bbb97761d3244ac89503c916662cc830c95f30c8457c4e4d9d423c12660ccc119750f761ee80529a2f132c68b4e3d808a3db2360c6db0d8138063048f2e991718346454df7822618fa6f5c2fd1dad19e626586789bc703c47434d8f8bee363a4b5c96b1c4535de0778e3c95cf00e45734c739c4631ca176c11f05d901e622d80789a2b32c468a40af900202ba251c4ef1cad117622e84a2890b116c242448388b6120a23fc45b08fd113e6c3844e94e729cc65d4c578246315a6afc6151d310bd671182f499f3388c67c42ef9c460bba178ce2305e12b1601a8dea85e70dd417947d799621f5a475ccb1093523260298d768e2f388c38b4239845a08e2123c22f048d231e7118e4c9187185c6f1489186121b6c0f8444f8c2a0cec6af413b9956026c3368499098a010c30684811192244443b8df7118e249c42e88c5126a2244461893311fa22a474886db1c463ccc3018039093e1284054846d0962129426f85a711d61d5c67681f10ee21e2c09d882f0d76380209dc2f7098a04ec30c8cdb089e3b34222413b885637c4316806b04f2193c1d4813b033a111a475ccab01363a4433680390c0611b425284df0aea1b6c6ae88eb0f3e2b12475c6db061223aa66bc5bd0866084241bc82710561aa422680ef0a2519b63368cab0136) (ReplayFast.packedGroup 6 0x23f4480874312320b6c38183210e8a11ac2f28e5880ef12cc35687730d8e312403b8c209313044c4c44169839a05a270ac52511ed35860e6832302ad339e0868ce70229354e70a840c9a5314cc29c85849a3b079407349899e5e24be00a88a288a320cc42641699aa6055a09ec13d02d23e820bcc77f02f106966b38d610be505ee16f82db06da3b6a0b4c16908a204f40d2817b202e06dc30b838f00a600fc010900b091d069609e84510da218cc0bd85f70d5a069417d83730ef209e449786490c1223f46a088f1002209c20d2c13d034a3e824aac6330cea23cc4854397853e25d4756899a834b05a40db817b0d5a17dc31984510da2182480f806b053e132c68b8899121a244c48588f51a7234640068955133602e479486c701de11040d2898882f73e0c0b4c13d08a21b44034817b05f60dcc13b81690c2e32bc247838f01da1494029811305ba22843a18d4f1c0621044548917127e248c6fe826b1a3a3e5c31a82970eea0e5c1d3416982f609dc228837305f601a409e86d11d2634a44978893112e38646e88f2f00a60e3c2f08cb108d212c404280f102d105ee034813d1f8a17dc13d84b302f6185c657838f002e00fc0298ff9111e114409e80691f8a09ec259817b0c2e0e3c0298113195e00fc0108017091e149407686d1064e212c0cb81b1010e071c4268de502ad05ee31885f7027a1ab432588fd1a8209bc14f817aa04304144f2501f827a05ee027817aa03b07540ca501b9c320b7280bc617195e0e3c6fe80531126044c70c8d12a0171b442928035064e212a7fec11306463c22497c61b091e0e3c2a5804f022601ac4978f479c160b720bdcffd071d05e61be8f46827b1144368845b1f8a17dc80581790c1a23cc46289230c1a11440bd813d202e131c0b690198a5a01e280bc681055e405a09ec60d0086132409e8484a02f39247ccc5e11f313fa631885f700d209ec259864f0c9609bc7f487730d520a5c7f2c6810d453c1668781e501bd05ee30686d10e8e05b4193852d0e4905e67f2803520163f1431885f708b611443688e490bc217942fd860508ce05b4258804502f2182c35684c7198623c4462890b11fa12143388d8f0a4a1e9478241798bc617840bd87cd19463e1c155817904c940462209010a02b14e42dc4fe59f8a09ec80585f708a21b442598cb11fd2223e7f2888e9fd318c422d860b0d5a23c447e864a911f09ec03486311fd2328c47e8297111d4046272882aa0173f1431885f708b6114436890110c1a177c450900aa023404401a8fc50c6217dc22d84510da239242f085e508ce05b42588113008a0c8c66988a11146240c2ef8d470c163e14323877302ee3c340e490138a4a055a49dc009127535366a688a2a02311441ba8fc50c6217dc368806904f63ffc1388d4111fa32c47f4c4b31fd2192a807c0e901c540360e580b4a017334c0b6493185ee24c2804c8a119e2120a668c32319a1401e2c290058a6614826c5c7471b15400e4668863017115261a38d0f03ca00ac0b380730a921612800c2cb02153ffe22d860b0c663efc297445188a232ea7eac7710e25375645a84069a9735d4235485386be0d4a228cffd1f8a17dc22880690c6209ec7ea86cf1baa214c7cd8d4b1ffe1c5c3bc838f009e0a7c475826f0962350447e8dde9fff17947244d4b8c120a74137889311c623dc6a58ffd8bc239227fdc4b108d137562288fc510a6185c1c78053195e00fc7fc827b0bee23ac72484b10bca1c5c07687791bbe34146ea4fd59f8a1144429861b091e0e3c2a5803f009e3fe47e28fd510f13fe613d863100d20a6c0e6826f112e34e407680b49fef17f430b86351be13fd613480849fe70ce417a4ff19b5221327f7c7450e453bfe3a38efe9fdb1a9c7c382b09fd722d4208485390a632ea677cd411e861c9439185db0f4a1eb43d48cef04e53fa67c2846a9fcf17dc3b986ab0c913f962f1846a9f6f0db46fcc0691bf1214e7e285f71f6e116c429860d0d9e39242f2816d0e2e31ec2968fe311e621ca429cfc51f6e366c22881191b0e0c1c43c8853118e0c841a0836d00d218c413d8271112635f46588467028612c40bb819703923f1c002814c9fc705dc0e481509fc31a7435087a5052e10427efc45b098e392a7eec1c90862102a7dbcfb719753f5665885f708a21de47ea4fd18c2a3f427edccb108cd3f6625880889faf073405a4fd58c623db46a088fd1fa73ef46ef4fd18c6a332a7dbcfb708a232c472484670bea368425887791b9318c46ef8dc91ed93f3e3bc8dde9f9b0a5c6514fcb8c2a1f3431a82af0d4d3ede7db8cba9f9315d42bb838c9f8f01a431880891a8609c27e2ccb11c7d3f0e033837104ee0a6c0408d4304d53f066e888b099df0a5c6774fbf9c52031a7dec4b108cd3eee2428d97016d3ee63d2840a9f6f1b3c306845b1962392423385f51b4212c43bc8fac9f6b39242fa8cc29f67091402a838e9f63186c1c74faf868235ea0f9c5411b8106f60f98577037918ae3ae862a9f5b18c47c78ddf8c62377a7d5c5f90d6618aa7d4c5830fb13e9e45989069f4b0ca40e481569f47160c0554fa18c3614f42474f9f8c6a185435a87bb0d393e7647e8de502a13e6e029849309213e662f186a69f2f18d435a86810d393e5603680de9f2733c42424f9199e6120a6cecd9d09093e3e0d188fc9f1b))))) (q (q (q (ReplayFast.packedGroup 6 0x131c33d5067a06e00bc20d80691fde228482e81db087e0efc7e5863320cd41b600b801901bd419e22d810f008a0054489860b098e1abc33a8671052e1e94213832110de248282ec3bf20ba41ac8338f82a0d70de46c38ff2a0cf01a481b819b005e0efc82e81e51a1e044423a886b1ebe419c06f801920d300bc7608ecaa0cf40dc1df802f033601a4088847510d63d7c0748c79010541761df841b206e40f47c150519b0e0bd281ec10f005e066c7f7886b026611d417b902b867636e61bc8cd99b0e0bba23ac13305ee0bf43c285fd20550efe20d9037195a0efc1578475087e076c22b80e901ea139c0b8470586f20ce420f44e780d200bc22d810f008a14b47f7883b119e22844948851118a01e424184e7010602140cb827502f60de421283d10f4a40b4184417b8da60c9c0bd4475877e0abc656841b206e1c1468781e501ce038c0328025003201b4074802f033640f442688511e861d0c4348cd90a4a1df40b381110da60c8423a813310de1e9417b87850bfa36e43904cd9a06e066c81e884d1e8641441bc83391fe610a436686db0f4a3362828d037033640f44288869109a3d0c01781110da611d43d2871f205a1d143c285fd1e3d40f681b802f01063b066d08ffa88eb40dc0cd802f0c6a116c35386a30bc21aa42de8ffb01062134787883311a6146423a85148e0b106c81b80450a5a1c1444a903d10ed1c1681b841b195a0efc157870506f214b4022810f01c603a476087a5207a21dc4948153205a0c8418486db05dd40f67c18fef805e01a48314ec1a06e01140878425085210ac19085bd02a63794441821103363e0a382c52d021e18d46dd83271c7a1e9443986a71a9e17842f59050877f106c1df8ec106f218cc0b887a7195a14b4382902d0f0a17f418486db05de290c1908feea05b1d1c367871e9d83106c3d383bf1b7605c2382c92911da11ee2638f30877f0efc3c285fd08f6173e18486db0e2511ee7c1903708361e9c6dd8ec10a4a18cc0f286d302220efc2fe8785195a116c0178069033640f423d85ef0b9e21ac38283210e421d1478f470583ca343c2fe878502ce05d40b9801b004a3c7c07387590e0a0a8c1548e39205911ee369811108f60c84390874519d911ee2928d0f08b6059c0128a7d01ce219414b8eb7106611ec33d4ec19d823e0a81ed037033600bc20d87a71b7607943698111077e17f43c28cad08b624a449585cf10da17bc53e4dbb991636ec71e4ec18c661b4c81b8111077e17f43c2841b195a1e9c22d802f00d2066c81e81e51d821c7c3a290650bde173c4358f1e8b9f066c0178e031ebe177c2e7905ca0cb17f46764ec1a06e066c01786d30bfa1e14656845b125224ac7018f5f0bbe21b42e78ec10bde417633484b11d953b0681b802f022217f453ecec102650efe20d8cad0f4e40dc3a386cf20ba0efc494871f0a4a14b43be43bf86f2388c3a387a71f0600bc034819b20c6047c0f283390efa0bb429d8ed30ab21f4c21183bf14f9418e22d810f008a20fa82ec6cf195a417438f8721191614941908d0f03ca059c0b9802501ce037c151810b1f05417681b82fd022224ac4368f8320ab00bc829c19b0265341e1bc830905dd106e6579029204e013c30487a70bc2106c3558d0703b6417c034827b10120a5c8294d07995e106c35590270c66013c24885250bd6178481487a70c1240dc7cd810f20aa0de40ff8309118e0bbc0128321065a341c831841920ba0382831c2ef065a231c012906181be417607981809a0f00bc034819b04f6202414b80e701c2071407481511a0e0202404c633039e19ca0ffc7730e8e1b3c2fb871f125224ac7a185df1a8e24fc0068807101207fc0a750558c66182436983270e5224a449588ed1a8e19cc0a88297038a414e0738d71803211aa20dccaf204e18cc02784910a4a184c29f85eb0bc240a482a843f03b6414c1bc85370836417421183210c121d1c36790611ae21c9220dc37903b610fc3e99063060a0c04833841b01c603ec832506783b63b4c20f80250546037c832c0f904c9418e46382ef004a106c07350618f4e182421282970d5e19ca7f9c11f1fe5414e0278caf2052409c24885250bd61784829505f80da03d406f505b8d52198a82ac5250bd6178481b905506f23e6c087905b20bb1e141848712a0b71e9c30487470d9e1c7c495886d1f0641662f585e1005e066c09982f7118e415e00d846aa0ab1494829c7a70c1240dc08886d31f360c9c39489231a9e414643787851e7d3e363b4885688af076c7c6445588aa096422b504f89620282826c2750962399a825c04102a505a6089804102d141260298188a0130c9c80450478bda012a822c48519e61c7a821c8bb0d52203267accf5090940263698113008a14b480482dea083076c071503f822601144978cd2a07b044c0228c8b108e24b281dc6bf0cc540e6369804113110a4e033819f05253a363698113064e3a3281bc13d19753bf665182ab1df940d6035829f0cea218405f503385be383439050318d5619ca817c8d10a252bf6687834715f940b611c82648b9f09d42e78081052e403a815c6d50e2540a630d9027809e0e3a812c75f04c9408e43b8de6a03f10c410350178ee61a7462487c7201b16443cc500b920624a27fcc06701d640326b0c1131ac13b6e29285629d5b1de417d85f70da2) (ReplayFast.packedGroup 6 0x1b40738021009a38c42fd8d750d8a0d941af8deb170d3fa63a1886e9f7f17dc26386ad0c16116c81889550a4a14b436888549d0f17ac2f481789ce3409c2f0816f1c6300e42354d0d9c62191a447c16f1f05105e042808304ea065c6864135821e04d21dfc275011105be81b802f082e07940b7827b0c620efc7438e710bea178c2f28603201e1b44447860b0c1a0abc651488f88b618c40d188f511fa224c7f443bf882e05bc318827b00d2079481b802f033609a41df441b9a8602021dfc41b02de0efc2e6860b0c1a223a1dfc41b08b640dc0cd841702de18c413d806903ca00bc0ff8441077e020404480e90962038c23482970bea1794301826f201e1b447df43bf8c6209ec034884d1ba235041378271052e0db4382841f21060d1a0b7c41702e207941df8e3e81f300f407d80f902de099220dc417204e079420d500f86f23fca20bd037005e07fc0878417195e3e0422d804509663fec6a5c0e901e2115a20bd037021e00bc20b81db1a9618bc743845b008a422407180e909663fee034827b10663fd642680849d0f076c81b802f204e178413d8e7188d61b0c836829701d212cc20c4d4ba06e043c01781ff197a01a46a5845b008a3fbc42388a1119a382e30584c700f214942968bcf10aa1674190886e9a9707fc65e841703b6110481b90291c7e1b0c836829701d218cc0348da1021e00bc6a5819708ca12c420c827507ae0db41bc82731c1605ea6a5c0691b4200bc23284b10832020c13a884d10a23504434827302660db417b83d2883b3d7c040441980d23fd220bd037021e00bc0cd841708b6011430584190c5e422420e8017003241cc070441d808a116c81b810f005e422420e80e901c6071423585f50c0601a466c88470d9e031a20ec02f20e11066022819b021e00bc6d0903d1fde11ac296886b10ee006c09981531c7a0bdc190837919f1105e81b819b021e00bc8149027009e17842f5853f0c26124429280690c66106c0e2841d04f611ac00d8019082e03840748081109a21446f2886902a204cc17b8e70882f071414b8419082e09bc17a8893064e055220ec5e90bc207fc65e846b003200cc01e841d01c2042c14082cf0cc51076151841d04ca154c2244269a0da1b0c074829704d2020220dc5e108d60efe019906d0d860a8c08541ff877e07fc6a58d0f083640dc0ed905f005e01a413d82af08ae1b0c07484b32102374c042441b9a9607fc0ed8d0f20be0efc20d860b0d563fec36184c71d0d3fee1df841b03fe076c6a58d0f1ff6417a6a5c1ff03b6403c07a905f01c641b4023804d054605fc6a5500f83fe076c20d845b077e011481b810f005e422436180e301f6403c7fdc4c700ee1bee301846a8d87005c00c80e683ff0efc20d8ffb00da07fc68781e501be039c35885bd01d20a5c1578e63098e244c751851500723ef20ffcffb00da07fc36186fb1946178c8458d0101c1422e07b908a8df71b0c20d83bf1ff601b437d80e301c207a400b908ea0a30cec1bc9050a1270c4c11c509186f20bd2847c6ab0b7a131c3638c3f03ee36ee25e84668df71aac81b80f30b7a131c3638039187e06042af836508d630dc6238b870df6180a361c1ff077e106c14b82af05461aac6dd8419083a423c292873d0ea61b0c2de84c70abe30fa847c3bf2062106a6ddd03708360efc7fd81ff1b760abc03680df008e423c35584c70d8e2afc0a58181066a2e82847c41b077e0abc14b9030a0cf04cc82ec2f703e140c630584c720ba398a6ddc2af0d56182c14b80f30196131c3638e63157e24340c08d95066a01e40a58ba083ff106c02283bf1ff618c40369037195a14b46dd81c5112a21dc6f288ed110640c483380e1004207fc03680e1002e0114678848300f216f42798209032e403c13f809e83ff14b408781fea0cf32b407b9067211700e48075031852e0abc3d390309b77106c2968cad206e043c7fd806d077e18c484580e301be0abc01081ff8f4e1aac6dd81ff211b0de418486db118d422e20d8cad00da0efc07b9067055e039c00b900ea0eb17dc323500f88d6119c2f085e30fbe1a827fdc3bf206e00bc0cd9075201e0794318827b00d2422c07480e320da0a5c157826f112e35046e888fd01123f9c3018ffaa11701a40f28d0f010221346a0826f052e039c01290858a822bf2807d075206e066c1df841b021e011480781c519b30114087802f08b618c413d80691fde00544358877112e04cc0a6827105ee0c841b682d519b1403e20d845b077e40dc0179089201e4212844c297055e18bc843c27b00d2005444b826ea10b40dc01783bf0836116c838507b90d2214283ad037033600bc1df841b08b632b483d90751a1e0794073863104f601a4071801901d202044268dd11a8209c41b690831fe61b3436d85f71085420e369907f1085420613d863109661ac4325907f8bea11aa83ac3bf195a41ec81b841b008a14b483a80e3112a41f67f78876a0f70a5c15787a70d5641e613d907780d2202283ac41b206e0114087819b005e0efc22d907381d241c613d906f80d220cc426808089cf10ac27350678d6214b43d3862f098e19c482ecd6f00f10efe82e81db077e01b40e181b301ea41b404f43bfa0ba05c40349037005e41740ed843f077e3f2c319841b0c16116c0878045002a244c833833b06f2108c20f87a5052e)) (q (ReplayFast.packedGroup 6 0x24fc48b85f7086216f43b9870310161d143d285410e71402e02287829eaf066c13d84b31ead3d8636884750bee07fc22d816f206e32b4192886f114218c42ef4aeb8966021a23acda108ea1e142e784751b4201dc5758f198b0e00742354aeba06e04447c180f1033600bc6d0807702de1b4c1928aeb1c8609d4034837501023d8416f4aeb864a1b4c81b81111b423e0c21887a908d63efc1ba81c5081626ae78c82de88eb3e0c07890370336368403b863503fe05bc57584751fa201a48058cbd0d6a390c33082810976410c0f081291c7e00cc08589af136613c44d550439b423e0c7df846a9f57183c7d5500b9f0603c481b819b005e368421885bd0e8e1ea440d81c5041a22244458f5f128a410a40dcf8301e240dc0cd8fbf103641a27dfc03320da1b0c160810a88eb40dc0b78f830da20bf47df816f206e04440cd802f08e93efe7c1802f1b420c9443788a108ca3d7c25880691d952bae6d08f83008a1e0c7e887b5a0fa39923c1c3231cfe11f66a8886e80ef01dc23e8170879b1b541a083cc8c3b1ed43de858488fb1874301847d0f0607fc0b784c71dce3cfc51ec78b179d187623e878300ee07fc0b7861d206d212608886d105fa031c42481328c3b131c30883411b0e047c17a8e2305e2051c1da83b304f6066c51e4611898e17dc317860b08b61b4406388f5114a24344378ddb0802398a23ec783124240dc7c1819b1b421e0c03b81ff0c1605bc263854108fa32f42728aeb0682361c08f8e5505ea0bc42f486110c3a0ecc180830502e6198c35f826495d73e0c01781110da20bf423ac37515d611d223ec0f1086216f423e891311160842782c4c71d051e0e03b878302e1368e450886e9a8740b48058d8e9487350c044478382de07fc22d84c70f06290c01c86fb0bee1b3c7254a43898e1eb43058ddb12263744751890d1b2a242c356862f08b640dc01784b301e23cfc28a8ecb0b76002424285251aae1d5c2b1478383fe131c0b790371f06368423284b1005e01a47418ecb05df333c48a40e584fe028a03bc0e50a4a290c1778f05206e05bc0ff845b0c16011452180e50a4a131c1778da30d5a18bc3d586c71bb6312c48588ff0f0601dc6c78fe7007203d482647838e9a2f3c2b187830b861f626d1cf831b463c1627285c90ac5368e017810f0f563efa177c1ff098e03942928a43008a182c22d816f206e3c1417785e10bca180c6d184e515f21ce473f87a510ee23b46ed4da38d5a1eac21885bd1b461dcc4a1880a85df40dc0b781ff08b6182c0228a4301ca14942638f05021e3b9c79f84e520e2376c486890b1afa21a468c8e7f06420c8c6c38e31005e066c7db813305ee0bba838c0450f4a1cf41908e7f10ee23b4818c29d1cc53cfe35687ab0d8e16f46258c21187e16a42c581f69e0b07240878f83005e066c0788f0509ca3cfc190873d0f4a3efe0348c8f108e245279fc1c91cfe379444185630b760822782c47d0862244c445820681cb290c0ff903701ca05ba66cc1c9033633626d1c6ab0f5618bc476829d0ce50396022810f0c16131c03c88cd1b2a21ec4868dcf1ce2368c07290309ce3131c305847d197a113464787a509ca17244154dcf821e373a521c16f03fe1eb42968a431b47182c26380791ade376a521c16f03fe1eb43058da1098e0ca4296804500f233d467886cd0d9e1b4c494878506122eec38641ff83fe3e6a429c29d20f107fe52181ff009e124429290270bd617848148cad195e05bc35688531ce2368a773c4b1096600e42344e718c5e1b3c47b892911da0a7473c4853995e1ab4814816f009e124481386130a7e1eb436385370fb6214c6258c1b09e628b2521c04f0922149481385eb0bd217848148cad195e05bc81b8f830c6601a414e802f065239c465e8a430d9e23dc49488ed1c0624ac773826e948701a47828a431d0613e44954f05853a01a43198a431d0624ac35484eb0cc609d420c4a438f5a243448588e31a321c8c29787450612290a738c329021e1abc73887850e263cfc1844e718f5a40b449488ed12570a743198e7890a71abc0b783290f5a03ec3648853175d223e13d8418879b047c18482f083ff013c248816f195e40a465690270bc217ac2928f9b0f5a072419481511a8e24ac47b87230d9e1b4c3a2830903e105be0b781ff03b603d482f84571a1e41c4027436b8c16131c24041ff82de01b41b58f0502de00e40ff9083206e0dac73881ff20e207141e6888f1c0f0114087814f029a149429683210b39223e43b887319e2353c70543cd9ce20dac0b78039111e01b40ff90370f163efc14b80e1004211ac2f285fb0c16116c35684c7079a09fc1dc83cb0d8a231c17e8b86879b17dc3b886310146027c2588e07079a191c46388fd0da223c2838c88f03fe038c14b90711f7f3efc3c5436b82de00e4738845b111e01b41b58d0f03ca039c14b82af0c161ab426386fb0bee255436686d1201d0dae0b7803903fe0dac841c2af20e71a0481ecf9908d50dae81b816f01e603dc738888f0d5a131c81e8e310c0617ec3628c4903020d941b58b870dea311a838d0311f7e14b45e7503d82de39c4263888f0d5a40dc07980f70072250403681ff0f161dfc3c7903d03d2031423585e70bf600ac3628dc705fa06041b28b86a07b07fc0b7888f1ce21e2c7df8297098e1ab481b80f301ee) (q (ReplayFast.packedGroup 6 0x1f560408fc1073d082e10381e504160abc07180e91a1e039c03680770faa18c42598dd68fab081c0f28d0f04160abc073806500ee3e042de8433103509a603482688417081c319820b0c16116c03b9037033a0bfc3ea87790bee09e4356864911fa241c47888b30d9a1b441d3836d1fe51f560f2904284173e6c103ca511f0a40dc03b819d05fe409c3bc85f7040e09e44b2842d03920ea445488b11bca222c73287d50416361c30a85250b7a3c324b2c07704f218c41578965110a19224b2d037021e0674480890710d222cc09983a9005a10cc83948858d521ac47f24207a06e01dc17f8f85204e17dc3bc819d12ca10b40e4862f008a043c3568885026600b423384b10c8e23f44828db51116081a442c86510ce36d4442820786d6082c284820692cb40f481b807705fe3e1452890270bee1de44b2503f85460a3a4b2c62f0c160114087819d098e1ab461288fd120236d475b8869090a376c09985250f4a00b44b286e0a04f40dc03b819d204d40f67c2860b008a116c81b8077033a0bfc29690270c5e355c46284c70909409e0878f83005e401e7f78ddd90d604ca528cf85206e043c03b819d05fe1b448058ddd14a21b447e5877904f20dcc6aac3a711360b72528cf850c1640dc80586d1008a116c03b819d098e29440dd8f8300721de42fb862f109235540dc8c8d118a06fc242858303c6052c65f8ac294a30bfc5288f9986ca0c6a6eec52d1bb93e1681b8077204e178417f8f619c620674078810f005e04cc4358f5f04ee3d4603480809bbb043c7978327114607f46a38ddc9e330ab40268f549d2f149457c49418a4a3c32470c32102ad1f6e087804510651f560228dce89e30a745a48c0105860aca23ac6cf1b160ca40b841ff8fb615d43ea416f8da60dd4318892720e104d61ba907080ef05bc01c80770df503562e6864a80ef03540b781b3007201b407a809f04ea02842588077026a3e0c84581ff07e618546c38475089a1eec2e484e5105e396435c817d1d2d11d60ff80d5026a05bc7c1908b00ee18c403681b3007203d405084b1013e09d41f98d870bee09fc25e89410ee6193c47e8d4108ea07740e984f11b8e401a278c6150c761f1c66587df0d3911d60ff80d5026a05bc7c1908b0c6201b40d9803901ea0284258809f04ea0fcc13f905f01c6008402388e1192e17ec23543f38bee0114318845b195a1b3c2968d5711e2231447e8485090613c4325416f80ee04d406a81ff02de11d46dd827b02e218c40349037005e116c08780451fde20ec43b889304e209bc1fc83f3029936ee6d08fd088eb07fc0b7903708ea03540b84475821e01147f783290a5a3d4209ac0d500ee07fc0b7903706ea04d40368f83007206cc07a80a1013e12c413a84750df5336668781d720bd11d6318811108b61b4417e85f705ba228470189030bbe09b4327864b0c1a0a5c3b986a90f761a8a09ac16f00ee0dd406a81ff206e11d409a86150daa01a44a281d714ce09ec3188271112e35046e888fd19b21d2c6af87bb02c6396266cc069206e00bc259808501d241b48404a678c063c624a2c069005e0dd4088845b008a40fc41d85db112609c413d8920826b05bc81b80d503fe04d40b847b58d6a20a209ac375022204d483845cb8c6209c223ac0d5206e05bc0ff847502e10fc631a8da1197a1ad4721866104ea12c41f844758da20dd408882fd05ba04d67f788a081ab03543018e3101aa3d8423a81ff02de40dc09a8cd9079904d67b0847504f640dc0cd802f01aa0c2436d860303fe05bc3da811f118e0db484140d59ec240dc0b781ff00ee11d431885f714ce422c84a8d870c2a0724022810f007225040dc80d507020dfc6948f0d0b7a1dcc4a28799029a0c846bd87cb03ee07bc56540d594ce40dc0ff8f61211605bc0e481b9026a065c03b84750c6217dc84a8d870c2a011401c894100da388c2e589450f763c3429c8ae71b8e34a4015819501aa40f2573c63b0efe1dba4a2cde5110621dc48185f70d6210c42de87730c92191c10782750962378a2e5cd870c2a0724087814d1b9e0c842928d7b05ea1f2c3e38dc6837300e46dd4135a06e07fc7b08a67211605bc0e4807708ea18c42fb90951b0e1854022810f0072250403690610e7e1eec78685250a72053c43b88731c06240c4338f85026a25142e5838106fe34a40dc8ae69f0b17dc318903708ce11ac2588f851f32191c14b86ff04e639860018132928b04d409b800305ee09cc46382970042048c0f780e68e7f072408786b1086216f43b98e611106222c6f28945029a373c40783210a4a1cfa830cd870c2a40dc845810f007201b471190970f763c3427285391cb20cfc73490610056011c23585e31f1235d2830c06d0042048c0f79060a12f072435884310b7a1dcc7308883111637944a2814d07ee202a84ac45b195a1b3c732887b018d422e711811f028d299e23a85f704f640dc0cd802f02de3d5c25980f11e1e374444289050c623f1c20c864b07c20fe410684f50a0e299c5e983c316113d867b08603211638c2847c36708b1422e7b0860302de0dd481b8475005e066c13d9083a0f23f1a83ec08720f312c423250718da60c9416f4f61a06e05bc0ff900b05fa1b44088807706ea0b744508f5f08ea3d8430a8f571c6217947c2904d20d31504786504d85fa1b4408882dd0e86) (ReplayFast.packedGroup 6 0x41ba6e2c71d0299350e2fa86030ef2193a421c01510852756033802f0082066c07589d51dd52c263d38d42835306a480e49d59fe2020a416c067053e20b2493c6090da6249c2484975853e09e44ba4397810a374c325400380ee0a7c00142078bee1922001c077040e0e5c13a89750005035606a867492eb1ab431784cb00d609bc6a08d1911fa242c33a85cd1d8e192c3bc8dd68df714c42c24397872e000c7f28039040e1ab43178077099640dc035829f04f209bc4ea8b09163a2b6c68c84ff0586242c37d82b500aa3ec21cbc077053e03a403b84cb00820e5c03580b8872f081c356862f00ee132c69c89131cc619d43048fa080073f9401c820700ee132c020829f072e000c4ba8eed017206cc0748dc504ea000c356862f00ee132c1378d19121619d47d885cd003e413c6e64dc580ee132c020839700063f9414f89751dda02e407481b30072081c81b80a51d0a12c437d8f1c92eb000c10386ad0c5e01dc2658041206e043c42e885b1a7235f468c8913126e398c33a86770c0e1e9424785251cda37140a9843f1e950e5e03b8fe5053e00e4103806b072d1bee356862f1cc61bec486890b0bee365470c88ff0c8e363c3b88e0a872f1ab431780770996010481b810f1f1203bc0d98077206e043c02084cb0c5e1ab47c480e9072e007c74280a104ea12c413788931a8220ec47e85d30c950e5e35680770996010481b810f1f62243441d845b072e25d4120838e9f6301dc7318d171f613f961038077206e00bc07684b31d1d3efe2e988329f1302e47928d390bb2244c33a4e8f8c5e0a7c4474da7802a225a4a6c06b1e4921660358e8e840f081c7c19037034200bc03b80411f0603b403384cb10b23e0c076806704ee0202103c0771f0603b40339037005e132c020810f040e2534747420780ee3e0c0768067206e00bc2658041021e081c6d3845b1075081e03b8f83020e10fc1038197206e00bc7df8f889fab346449b4fbf9f0603b413a8d27053e18cc0198ec108313e2603b80ed00ce40dc2658041021e0a7c05c885d1a7238644898fa102f60de41eb86331e6232f27c2c2f705fa0de41e8420780ee3e0c81b802f0082043c103829f1e5f116c076806709963c9605c883b10b9081e03b8f83206e00bc0768d4b040d216642c884c9a97019c13a8f24840f01dc7c180ed00ce40dc0178da109960a7c05c885b1e1e020c2588ec1002e00cc1c78cfd0bd2199203bc077206e081c0d08d4a9a3b343c1578d1c91c33c343dd852511c23962727c2971c9d3c5e30a8f0c94a3043c17c8a509bef34647f54dd78c063b9a6a5c08b19df180c71842078116180c1038e3094cf00bc7e3440d881e1034190836d05e9290e17c836f073d18fe08782f90c7d259602283291e2d20de3b8864c84d312c40cc420780ee09a413e9037005e12cc7f2820689231b4c797439581d203c4820420784d212cc03b827d206e00bc045863100d23f1c044836d06e621446e886db1fe621a44828491195e1ab43268395040d206e03482771a7a352c138426980ee40dc4b282690b9706840ce8cd884d3259403b85cb04d210b40b8426992ca01dc13485cb06e232bc04585fd206e3e0c017827700d2375c0eb8a67195a206c07480e320da0a5c7608a4304d5206e034802f0bfa206c04082f705f221347af86db023e34d4457883705e21dc4190870d0e8a33ba6ebc069005e03c440d808105ee0be47af86db023e22bc7ea88368923116c03487db092125961348caf011617f403b90371f06068413b802f08b601a43ed884d1bed172e134808b0bfa0abc4b281e50b95352e1b686db1fe5335e0ce8cd692cb09a46578045206e043c22d80771f0600bc0d082771a9641ba484cc9900d209dc5214491909a02221d4cf5f20f909a61348dd700ee40dc7c181a1005e022c2fe8f8484d3375c03b90371f060684017806904d20ea40f281db021e03c40408457a0f604ca20ac11f05e109a63198dd700ee40dc7c181a1005e022c2fe841503b609a220ad037011601dc17c86db05ee11ac00d84151f7d081e0878132811725942fb80770ef2081c81b82ff011601b401c80f508ae124413c837112120e9c66a8197013e11ac2f085e30c0a3e241475027809a03827e9c5250e8a158a484c07712ca022c01c85f70ef222bc4818fd2892301dc10389650ef217dc045845719b240dc17f862f0d5a242432488fd120e3adc7a188b30922182c2638e631bb60fbc1fd83a09213259413c807688af03d40ed845720be038c31786ad009e0a5c4848e62811725942fb80770ef2081c81b802f034212cc13e808b1fcb0dc47e3408b8966076c0458dd1120a377a70ac6ad1109022e13e81a1005e022c04480e9001e0024008908901c5259603b8f831fca09dc657845b12ca0dc481b81a1005e3684103806908d611942588089109a35043ed826b03ae0a5c3614491a052013c2488cad0d9e38527f2cdd700ee40dc7c181a1005e36844b28f85993201a444b8dd11bef41e40444dd780ee09dc7c14a519cea37da4b2c20703b636841d482af0b971b0c23543a980ee3e0c13b9037034200bc6d0863304d309a4235420b86e201a42e5420780ee082c2168207206e067417f89650ef209e41d488a9115e1d0c7af8f5721160444689496580ee082c2169037033a0bfc7c1802f01e2206e1b8806904ee)))) (q (q (ReplayFast.packedGroup 6 0x13244878d3102ba217413a8d95014e11fc0cb81b30a4a1cfc78648df80c60dc4031810309323a4401c846d0bea178c84480450c061de44708021004a1f0c24d8ccd0bc2237c13c8b87074e22a44578db51a82240c72786311a86192427586a90d62120434f860d0f752e1e0cb819d0c4123861b58d95121a40c246fc021004a00e423686030f86040c24d90890bca1784748849900c6132446f86ad1b1213845c382e71789237e086890f039a01140128c95118a22ac46f84e511c13256264802508fe149478688df1152350471348df885e1de466a83a3032e325224dd089007211b430185e50bc217d474881030932018c012810d00420c8c368807b1142228c3a18d4f19e2351c4548917116a126c022836b21320dd43e187790e061d1484d88df039a243c6b085251e1a1ce42178fb891bf237c13c842d0741426e3bc83752016426c07a82790142065c1d3509b8646379a84cc32300f622844518d471c060dd484c900b0366028471380f4a13301141918e271c5e237a03dc6d100f5422601c846d0bc2232401c846d0c06047c08a8e9100c6184401c846d0c06045408f82fd0da23a44031810d06ea0b743a188a92112065c84c81b30ef209e41d3509986ea17d484c904d8bca1784826509988b6425e306816ea113043408f803908da180c368811505fa018c1ba82dd11423a4401280a11c060dd422d86d10bca17842fa8e270c6203d42ef860d209b3a74358904ca10717cc0ae8634921f243c6d68cb6a0fb185472a507b808a0ca464d852d02ae36b464f50698b02137a830c18d0b6a02aa81fcd2501693bee15080ba955f2b1c55a84fb155d3a762f285e120d12b9e03b84d309b642542c287bb07022b9a41cc29b20bd110e2168efa82bb18c414d806b107234c2031c03908ce3a740ae903f06be18543e685e51af60d1401c80250bc6110c19a80631ae9417e035826e82bb057424d804508b63a4401c852d0c1a040c24c8483118a3aa68398ea8a0b7116c47844af8c7a12ba81fc557020535ce6b9886e893700e424d4443854a110c34f435f86be3a4262dc3270da61c922aac4c7008a182c3178039093212046ca890d1bb61e9423685f50bc2179430184990902231422d89351aae1b4419d8d7b0aaa39621afc0251b121ab4317815d004200e462d84c506be3334475803b0da2119c30580450bee126449a4c5b8006126465585610c160114263846d186e311c2fa86030dd624d21afc0251b12057401c84c50206126465580630aae15842ae860b008a138423684810c0a365481f890d0302376c1af83670f4a316c417503f804a00840ed80f50142028c06e903f0365413e26e8caa9b1300e46c4904f0bf611a209dc13b1bad413e3148d898d8a110e16482cf0145057601c815d1d510cce1998443084d1aae190842682bb057435581030932045408f8025004200e4655849f0942416c748846d0c0a417c82788a119e232dc1578f5d01ee31c46c4504f821a047c08a82fd0da6183422d85f711e2245c4378e8106421c6c8398703118a1dcc65b81e5209d417e74885f70c1a116c36984c720c218bc356890b0bbe19c4450871d10dd1ed63408441197a1ed26c4c4a11eaa05d46c4505b82ba1aac0818cab08b6126482d905f20c2231282dccab0c1a116c012905b118a3a44839c6311aad416e24c905aa0df185c24a50618c1200e4748846d0c5e355c301505f8c16131c64f505b8c1a32dc64f84c51a39413e340860d08b611044798427118a32dc15747c988b6182c0d146ab8072119c24c80211d561aac2b083470e7a1e943e684cb209d1aae1a385610e7a1f341a38dc10e7a1e943e787c90d55413e3058cb51b2a243414f86330cf51aae0128021068e00e482081e50c161aac07380dd098a03a407a86af08ce126463f895591a23adc04946ab8c16116c08f802900720a5c82780771f0611a426286ab0bea17842f18d8512a9413e14b81e50932182c31980390d5e131c339890d12263654751836b007e0024022880902ce09d4090811d2086399c0748c7f01e9410e25e84b70b09410630d903d809e12526b7c60b196a35bc33d48478226211a635cc6b17c13ea62668cb51ade19da4b5c7a512d615dc7d44fc38c6a1a727b6cd3d1ed90aee15d824d056d3cbe03b8d2f000640dc7e18f83099a010c22d82a1005e019c670885b1a323f946c38f2f0682047c49b82f49e5f00bc02182a1021e3cba7e1c0771a5e133400182a1206e3f0c81e8ef299c3019c670503d9a72244c7824fc3899a043c81e890e9f3700bc0d080ed1f8534be7cd807700060734020902905423e846978d3912263a0a81ec1cd0082217a753ce031d4d40a62658076a03b36a444182089fd70d1c2ce4f4b9202191a001c0031f063c744ba807685df0bbc700400380ee03b47f58f1d206e068403b8f4b099a000c4d790371fe306ec0b84feb9e3a40dc0d08077005e03a420d4f1d80ee000c78e80ef02e13c7603b829f1e3a3d2c03584cd0086398c43080b89fcb04444674f1da06e3e0c03b8f4b099a010c22d800302e203b4033802f1b42066c6a58f1d10b204448354f1d853e18cc42c80b9022234e480789130bde3c7220dc06704ee106c416474983861d22702c0670c5e0a7c7024f4b80063e6a78ec6091e6219d465e905a98af361c62b4e6d80ce369c4164dd384ee) (ReplayFast.packedGroup 6 0x66c765884d1ebe3504444820907da0f8c13543f38aba0fcc7c1482989ca1eec41443f38b7617242e0855d04020f242f6842b0bee18c44708275007225a42f085e507e613943dd8e9d0e7220a472c81c90a4a1aa4190846709623e7432543f3807218c42fb80c708ce05b425883f292d3157471840c788b6031a470c2010b7617242e0855d079217b421685c511c203a401c846b0c6217dc036845b0072027c0db81ad15ce031e367860d212a031c84588a506ea25a2573c5e50bc213943dd8e9d0e72402c2998ae691c315742dd85c90b8208041e485ed011618c421588e111a2234c3a189c709ca1eec414867d1b66154c8544db38c2a392466589c986ea26f6368896985fa26f2470c55d0b7617242e08201079217b404586fb0a2a1aa401c846b007210b4036808b085617842f185e711c20f6c1eb809f019e25a434f819314fe0b9a470c5e10c6217dc22d81b7137204344708e9d212e422a470c1b7039223846d986f29373179c2f185e1007201b4045802b028e036484a8f328df712c477380630072179c4b48e668bdb10b421580ef0396010c2f6829b017a217442d8da91c32346444186fb1f0626e437983d6938f116c3068d56938b1b441ba89bd82220b724dcc42d0856129c4dc82fd05ee06dc1ed49b986da129c36882d905ba0c8c40bc11102d91bee13a815d038517b60e580ef020e17b40f581870b02137c81b819b135d17b64e284df0c7a12944e184b30d6a429a1e4c2010b9216ec30b9089213203bc0e588c9008217b4775810710ba36a44e48e191afa220c37d89b907921bcc4dc842d08560f5c4d1836d0336366c368832305b10f260e5842d07920ecc4d189bd03360f7c6f681131b351bee37f89c68bdb08048448617119201042e481cb01de10b421585bb053602f46d488830bda0bdc37983d507b60db413a873e8de7065c10445ed840215742e49089085a0a6c05e885d1afa386430b80391192157c2f687bb09220ca473d88f88bdb36a446885c901de10ac2dd88290d523ef428a4071803e01c403786fb20dd08062e4855d0b8216ec40b8f4100da41dc027897b0c121b3c3d68f830bee1ab46ed890d1226242c70c88e310d23a8c47f90ad1a3617842f690af216242cc10087210652422a100c6f50de6422c773875104021452859c62f0d5a3b9c32350b18d9e0dd419282fd05b142be01a8d8300560dd467350778aba205c2dd85c90b823d0404584dd094a040a7a8cd7d0072422c23485e111c13d0604580f115ea182c26e84ab094a3d0435684b30a2a234475b8e6307de376a7a0c60b1b4219843348d1f0d5209d41f783e50c663d0433a4d1f8cc219a43548275053a41da57ac0f112f61b3c3d68af520822434489890b11c63a8c6e88d19215a346c2f085e91a3e1aa428a84b11d8219a4016872704ea3d4268fc29d1a3d42b6304852511ee124a68fc5e10bd2198c31980691a3d4106741897a95eb1ab42598af50a2925ee29e9040902f172415080bd10c62454855897b102d26de259851492f7041c15081cb01de34bc4bd82bb136d42ae2708e631e5d205e2e482a1017a218c48a8da911a203bc2dd88170d5a18bc33b85151cf21e9477384e50a7a42a240bc5c11a5e205c25284e2902f172415080bd10c6245442e8d7d085a170469781c309c610dc25684ab0d52208c40b8c810cd219dc2f085e507d61eb439c8e7b0a8142a62f085e50e71429e25a90a59b4219827d2cf5707e105be2fb816e9f231834022852d090636b47d24aab896626b2554c60d008a14b41948f910e512a8e5548aa30de62aaa851c10905820b3c35150a19b42344284fc3210e794276216819d148539f62f08e7ca1370c2436d870ea133185c84481bd11914226657854f118541ee11683191c4540c63a184909d73350475c500384f6400a80fc89708da37447ec500389663f1a75dc6d102263aea7dcc6d119a134ee03586331a7609ca7bec2a109962a2a14ac295096609e44e94dc98966372275dc323109d3aae033802f1fc93a5e6ac86ca9ce719b466c4d2d864634b26e7c72b0be5350e35b86350c2a1f3475d4c7f81e231fa373c113007612c466e8dcf10ee21cc4818d4f1a860dcc13c82df05ae329c36682f70ee21b9a6a1cdcf10ee33c465d84990c060c546a18cab0ac2120c0f8860d0da9350e6a18cba9b9f044c65d81531a8701146554c95887e108a2a5c54b1d552506305848491bf132402190028e7f01ac69d826a893700e46d78063820632ac844804508b6126c01c846d0bf6181430185e50bc617842fa8e91020612640318025021a128439f887710e633c4420890306d6237c64a87730ef218840e48941098a3df43069072992b009408184991d2200e423690890e7e21dc678810d00c617d42f085e50c06210448188df0c6201141b58de51106350c13a82790146029c0d980e9032e072464a8209128213d427486469283011423f907b1281350e1b586490c9e1ac4275848108fe18344a04c958146029c07480f5032e407a46fc04506d60734264890f090211fc2ea85251e1a1dcc358864904ea028c14d8e728e7f040c84480210072009424d8ccd08da180c2f285e11d22018c46f873e91c3011473f8e651d2e373a39fc0450932009408688e1008a126439f86211cfe373c19085251cca158483e46218366188239fc045039a)) (q (ReplayFast.packedGroup 6 0x43c19382fd1c3a21bc01687271ce91f0e6558003111632c44758e491f8a12c425285f50bc2178c2f285e70d5a18bc1e484e31192013c562806d022600ac08d817900da1de41b987c30c8e387c16e488b8d9e1b4429e88549113044c24882db0c3614f457c4829838e05b20bdc11302f5207636883788e2b13940f9436386c6031c2e0840b0aba000a1b1c3630eae031c2e485c50c0632ac65d846b08ca000c0cd802f002e129466384c30f0e39f4676871511921b6c17b810f0922228c4368f1e90331e1c73e4789995633ba1d4c5531a350d8e2ae8cee818f172406387570c060d8c3c58ef90b9e2f3c38a8111064a1b4c17b82db1142228c476886d07521eb43c48e9119de39ac408c4c719551e260cd802f1e3d0ea606383630f162f3c30185cf0da61d5c77c8111064a1c5417b82db1146351c4508f5f108233b473e85c10b9217141d490891cca343c308819b005e3e92308c60300723a6425b846c875339ec46484c91d990d8e06385c90b8a16ec1d486110aba10b43018757197633bc2358465033a06ec00e881100ee134c26187870c6a161c6888e7d0e2a37c43c4832506c60d6c52d481181e210b42648813122118461d480c70b9232ac8449099197633bc07781cb033a06ec08389a28753031c2e085c90b760ea4263840b0aba10b4677807701e2010c488440b8c0619b41f8c4dd07cb129423243a98c0632ac65d8cef08ca0674106c02f09622422100c55d00ed048e0878f90822b353c45a840a818f0454100855d0b92031c6d08f8301e2066c091837105fe09dc1cf83a9115d048e2e481150aba031c7c1819b005e184410085bb07e23d7c4448ae6818f04542ae8a15011618442698caf040217242dd8123041a0f94063881d20161dfe31d87b70efe1b8c1c0876e87cb0dc40ce82ff0ef209e41d088a911621d0c44589c51cbe422a106c1150aba2854045861109a632bc1f282010b9217142dd80f10336130c259827b1eae3d7c444820d1022206452281bb1051291653689ad080a033c522482987860ebc58b83fd15d920467ab827b0966066c0788a5f00be06ec1e78828824704542ae8a150c2232bc1f285c90b762094408812301e220a47ab41239022209441181150aba28543088caf011608042e4803902462a8c8058e231c892a8e08a8611142a031a091c6110aba285440888251046045465782010b82172406381c92016048c55141158c22157450a808b07ca08042e085c90b8a3f141e48cb11c9217842f185e719ce375434f8823104a20447228115022e0724551c1ef15453916036802b0096035c0e48aa29bab01b404584d3195e1e943dd87b70d9e32b408d802b009600fc194852d19e9339e036829701b2360c01586d106ea23a467381151a9e07246ea49b7875a198a308c9b707ca285482086110b82157450a8a810115342e4128821214d26de2ae85bb0b92080430889b69503137425288be936f3f1468589128c2316ec2e285c90b82157410083e5142a18440458a8109ba12944db8f411226242c75188ff1c893d062dd85c90aba08041f28a150b8a1844540860b0c5e1ab474e49b78c1618bc35689b71d3b0a7433a4af59f4e19224dbc90d12263d4475180f1136d2a062fb897b0d9e32b43d68ddb121a244c4858d7d11c63a8c47f90ad1c8a346c2f090b30ee22bd4725800d21160ca473f46118da2184474e890512263f142fb862f1c8a23443e48a809d3b184458186111d4623a403d88a112063f14722c6ad0c5e0f2401a806d1f7a14540748db3806a17dc323864b0ef209d40db809e8c23272445088a311da1844685c88b1f062b9e0788d0a8c231844540c97b0f5a39aa518c8d70a2928562e483e5040216ec1f9496985f6391468949118396067c488820d10822222409c043008226e2246c0411ac10fce0e580ef041e220c6d48ecc87cb15741f242018aba08041f2c4c500ee132c26486170aa6123a100c3e504021574081420187ca00e425883f307ca17242168201197a17dc409877f10221dc42ae85bb096e123403b80ef11c2056c23548e18d5a18bc3238a390a2912362fb85c1091a273447080c7a11617dc2ae85c9195e18c41ba8969018e41324e6c4df09c626e630b88c8891b17042e485c50392043c4dc84df09c6010430b807105361e0c05e8e231b8e21740158d7d091a05341948af8937317dc2e0881d11c31ab431784dd0c8e25ec47e86090f5a3adc338481d8bee15742e085c90b8a32bc318900b12d2371c4dc43f387ca17242168201197a204c40e877f0aba04f40db83f31102392447c816d0bc2179436883230226154c7bc8f090e72227c0228cae87e700d423343e58b9210b41008cbd102615742e085c507e60f941e448db839205b21f2c4b301e210b4215802f0bda236c47083e5019a033c51883cf04f63f1c1f18a8087cb12cc4d68a1507760f3c1f2827b1399238607881cb020e270c7b281871359236e0788077020e28322f6c0f109861604252812900ee041c4d743c9827a32c41e4846687e717242168201197a15742e2819b027a236c1e4c4a5098508062e4842b0aba17042e285bb04020f242f6808b09a60fcc07888e1096609ec2618829010e236e3938466905312cc2fb845b109a333c46d85150d5220a4367860d11e1238607886350d6a36843308d11096209d40348fc5005e) (q (ReplayFast.packedGroup 6 0x5e40fe80c7027a1a042e485c501de084408884510c2e26e46418f97038e0c9c14b84c51d1237b2228c111102603bc35a863508b617040cd802f1b42019c22888ba8b831b4c08886b50d0219144628d4f1d0233a47c14211827a171440985c902f207f406385c10b7619044dc83390422132407786b50c6a1a040cd802f1b42019c45d884d1b5233842ff8297084e3dfc68584de84231324320833901de1a040358645119a218c44680b70172071414b8427085611040ce82108c8b32dc24c8f828c8303bc34081c70c82185c6418f97052e0a9426280bb00d636a449388830a4a082483781970336067400b801f0092070c3224641899214b403589268b8b04f40bc86b50c6a07f406386810b8217242e29089055e3e0430689a30d3e131426985eb006e18dc6e38477021e01142968079118a2334455887b02a62254190842708520bc4215844110420db417b819d1c82344223bc5530ef900de7c084c5055e1a0408886d3006e11dc0f288230642109c214844106da394a23bc60d0a5a38f4199cdad00f100de7c084c50d021ad415789a30c1a22846788477203201b431a86810d6a0abc34f860f0c32268c0f283331eba03cc07b828904ca390c688803704720c6c3c3447791423d7c31a80f1033600bc03488ba82f307f4063813d0d0217042e485c50aa611dc84482af08b6157403b84d30c8232b43a08d0f03ca1df436986ab024205e408e81670642208c4508f5f1eae33ba411c11105b60b7c17c836d088210920bcc1110d0205242c2877b0c7605e43b782f906da0b7431888a11c06177c69e8a148243048463746ab8bee044415786810c62177c4508e8110de11043554741995a01dc262845b0a5a01e44628f0f1eae1bce50a8f7b19dd190609e84770aba01dc26980c7055e154c0fe86810b8217142728d5f0c2a3c3442a90a9126637043a08a3f15f217dc43786df0b0a209445081e3120610941bd8ee71f9d11de2ae888908ed17b6479885a88ef04f42a986f3121219046d488130b923e2c09e85530de624243208da91026172407781fd018e17144dc845b08ee066c0178067020e33842f685ff135a0a5c41981bb02221c16220870488ef1724063813d03fa154c3208db51b521bcc48489c50d02170401c8a1519de11dc4118e3108ce056c25b89cc88ef26e422d88d903e611dc36788f0938b204c7c589b9196e3faa379c6410e8636d42a981fd018e04f424c855b195632dc6af86151e06370457c886e8c83172407785bb11a221c42e481fd01de213447285bb11a204f42a989090a2a031c03589c50c82285435488fd110617042e2803919de38c440980ef0d0217842f185e513463c340bc8297054a02e4318885b0c9e271c13a89b920de01c40e380490de61916084809e8c831aa409e85531212204c2e480ef018e1a0432286411c6234ac4d1c5e113452716077884d11ca285447e89c51bbd28562fb8cee938b1de467749a38bc61a7a493cef51cdd242626284c90c2e123a438c49910e232aa472c19b005e3c4a46cc8131b6a379473789b903e61324458c60d0909222625884b3020511fe2928c9f08fe1834022854090e3132428847a1832e027a0fec55d03f9125617b849088af1d0465141fd9962031c09e86810b9217142dd8cbb206e119c7248fc5098a12c42f085e3079207f484489b9111603bc409882908ae1a7c354851511a236a47c5445793720a5c05d863100d6217442d8e191a3209cc137836d04ea09e422081b711f20f4417b888883fb171465d8fc5079239242f285e30bc217d465884670962031c81b84a5098a04f434085c10b76137c157806d0d3e1aa40fe88d111fa145407486311b6507f609e81fd0aa63c320fec6cf195a416a09ec0c70b8207f424a8cb1027a000c1b1c8d908cd04f62dd85c906c607f424a813d1962182c26380c70932115c47288d088af126426387a101e23a44356850f096211b40318456827b32c426380ef09c204f424c8cb51b6a23443d0c5110a2e12c46df449583fa031c2e085c90b8a15741d444578aaa179c0a343a9800613742c084a508ca119c6d0803300721c9c35684b304f603c409489ad147629a4164810a837f1de4356819d09ba15fc2c084a5095a1e840df8a6b14f212cc6c441fd86c6031c2e085c51956000c3e183a905fe154c48484e31a3617840fe8f610b9107f62a98cab018e000c2e0890909c6346c2f0804f075217141b187c3111617243be81e508d600b400d81fd0642059a1d4c5c50b82031c1b187c31956000c44585c9075217a42f185ef0c5a12ac46484e3021e346c70e887108ca00b400d80390e4e0de446384b105ee115a1d4c5c50b82031c1b187c31956000c2e488b1075212542f0848b1212138c23284b10a421df417e81111222066c017845780d2115c76549118072411c08e8121208514862f08e31021e12c42f0819b005e01a42358ecb0036214429088690b0a04cc1bd82fd20b124260638cab000612542f083e4892b17040638cab0006154c68d849509c6005c252846690e314f43048525021e0bf41938889114622946a3892d02a6316c000800d10e21bdc49344639c46371c2f9846300550ea62e080c71956000c2f58909094a138c1d449098bca32ac23248b18b8a170406383630f8632ac00185c90afe3a1c0bc84e31192179437186dd1a36) (ReplayFast.packedGroup 6 0x322a08ac11100de0dd484480c7022a0d6c3d49071114a24b46458e7319dd0d6e03780f500da185436a874d06b6075c66c85411d8a03721adc74d0daa01bc0368cef0c06153c33681f120fa03841ad8488822b044403783752112031c2188719008a07241918e7f022a21cc36a874d1a9e0b5c301905c8e33031c218811100de0dd40368823038a1c6419287a920e2353c45a840919de0a5c33680e68e331c640634823818e10c40888375022a1c6630a85410daa1d3439c85a91aba07da08ac3250f52045483845c19b4222ea2d2c11f0a6a3b520adc431033a1154519413d8db615043a6834120f901be09e89b909921694063882300de05c40768107033626bc2c781290aee07da037c8230aba04f44dc84c9018e3a440dc8cef0d621dcc03780ef03ee15d42d487991892287416790a304c61b2a037c55d19de06e47488039104612bc09e89b90992031c2e1815b1c6217942fd806f0a6a1c620adc13d1372157441185c3018e3a44718863b19de1dcc35884c90bf617043a3815b0eca312462686cb04b21d820adc5e102b63e1c365406f8ee61ac43cc8585189201bc0d38e96904704f406385a7139a15ac366c1f702e11a961a08d8720f9169609e816c8a471f34291422386723b4a09ec0c7044604f44758cab206e162c2d385a4827b088c09e86a502ed0f267e283c919751a960e3852d0c1a204c26480ef0c8b01ac7dd45c582260c9c0ab45a583ee05da112c5a703ed088e409813d04461914411802f00ce1b342f285ef0bd6031c2dd846508d6162c00b801b00320894352906f071e14942d284c5099e1714076883d029200bc08782110352217e0d082f91ed520f6193874705fa21bc81c88a50bb224b462d42258b1619140178067044617ac087813d1026031c2dd86db0dca1b8c3a3883d20de0e3c29285a50aa2131426785c501da161442f81d503520e0c0ca87750f2e0894517485f8f520a6c0fa89a11e4920f6322813d10261a92411c6a51955191611185e5027a204c3228e308b5712643a08caa872f064405542238abe04f4409822300ce00bc1cb8851104603b404284b30b561a960178067021e1a92412c4b31d81208e111802f00ce043c09e8813104a1a9622d86a510452096111827b0b550e5e1cb82229047183429684c900f10e5e0178067021e204c063883b0ba6116c2ee85ab04f6019c07684b30d620e5a2d5c6170c6a36842f98023003a38748374223827a031c2ae855303723a4467780391c62119c3a384b7121216ac2e182230452208c00f906f0a5a137c61e48238d6212c467787730e8e1b3c50a80391046027c13a86511202246438182ff025e09fc3ef8a768b57071c0fb85ab0b4e2b02411cf8319de285435886cf0e8e1dcc380891b1206208631886470c9212c413a82790366029a3a0c60d0a5a120a322c499018e16ec6558e910072116c264860d0d6232dc67f88c509623aa2320c5d700f10c1e1908323060d17266d086648b8b03ac0e3819b107a39ba107c2bf08b104f62ae80c7027a1ac430a88130b76083c48485c50966019c076851511a223544698da911fe3bac05b85c7039a1f340bc81130b9217fe3a68c848b9312cc35885f707921dcc01786470bba20ea2e2c20f1212031c09e86b10c2a33bc01c8e3108ce178c2e28fa1202e17043ef87cb1f0d171671885e5018e04f467787730372285410786150b4e07dc0bb810f0b8a1f340bc90a91af61b4417e87450642247a2e2c20f1c62169c06381b903ee04f467786b1039a157c0638773126642a43cc821d0d122b42107c13d018e14e429e820f0b8313243588615037233bc01c8e310ee6119c2f186050bf612dc26f90170d96096412d8f8705863bf43e3829b0f322d82107c53d0992149406386b10b7612cc076851511a2234c6da88ff00f217342ea86470ee2053e3b98bce827b04f40bb814f039a031c2dd80ef086215742a9820f1212220c6d48ec886f70084837414f827a18d440985bb029e03bc2e0806706f636a44688cb11b423f1423684b110e117064098635029e01ac1bd8da9110604f401a81c701de05e46a187cd018e16ec2e081b71be6171436885ff0abe17222ffc1c3036e009421a8c810212220403090368b9321142a9909e8b8b1d3436a8d928b8310cc107437b838e03bc77680b5098a3f320a7c177027b1854409810f027a170c0a787cd02f217041bd855b19563a4439e873908b600bc03383210daa0f9641f8da286f736841f28d01198d06a61bd81a887cb170c7c180ed00ce00bc2e089091b4218d4409845b1e4a0a5c65183e509bd17066d086351026153c29e8e1d1d22119422d84c9005a019c07684b51e4a137c7e641798f9a185422785510dc1053e0bc814e88a301ac4194211841236146684209839a388c1ba8cd11a62176c42d8d1915ed053e0e6810f10260824292885f029d08260e6810f102608243a686d520fa0c8474a4209839a043c6dd832308fa05320fec85d1a6104f640980c70b7603bc0e3813d0862083c4418de51cfe39bc19083230a4a361c83e855b12120fca09ec8130f9a04f40bcc4c5099232ac7d0413d9f16071c07785bb10ba36a46be88831cde39ec10485250642066c39e855b1f05031e2dd85c9018e04f40fe81790c6a1ad410884e51f3e07cc51f87b5098a01040e380ef00d6067480e8eec8423)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x169c27147418cca10dc3cb85fc8e330b0c364825305691bae3578c4b1d622d8a366c9cf1e511a962f286610cca1d9c3cb83c48ca3010c05c464180d60a7c2668043017d16367f7886b20cd157e089886f03360bf40178e748ab70f041d888c68aa71db43ec451b85ee0bfc17e8db887cb13141004179808a14b4822415b8aa233cc645408b8bfa07c2037c17907ca05dc037908902b6154428d808a8aa314b4022860d0e82122403c451b808a116c273c8c508ef01a41ad43e582b601bc84481790a5a0114306808b018e16ec078851b098a169c24281f7119a162c43d888d07ca335c732889515ce0abc27343e58aba3f6a1adc02f021e233a0bcc15b02f2022c03780c707ca11dc0b6817101e2066c1ad84db04010d6e21887a903ee15b42c781f514ca0d6c4da43e587ca146a291c6d30f520dd481943e582e2169c06381f70b1601bc844815b0c1a022c0b6855d033600bc22d84650bea368430186311091056e0bc808b018e056c2a0851b0b4e154407881f70ada15bc2c7816d0abe066c29186a506ea0e441f2455182b605c228dc06f0401115e22f85f287cb10c452e89a906b70b2c22c42db80c2042a112c02f0226011422d80691fde3f9445088c50c820b6a0adc5530c2a022c0379089018e056c1ad83e508ae0894203c11306ea1b441918550844b044c1ba86d106460b7c6a788b5039210c47ee84070f4a0a5c11286a71d7618d222bc11300de0dd4368832305be228c6a39089008a38bc2e343e58a360d6c089815b00de4224022808b018e0abc3e6806908ae169c2ad836d0b8607dc1f2858c8b87076c796458d8116044c03790890b8e162c2e1886b1fb60bf482a455b8b1a115c2d3808b00de01a43e6815b06b6044c8448045018e07dc2c583e50abe156a2e1cfef1fb5156e854846487cb162c045806f2112116c2ad90a90e7a32cc190802f07c9115e3e6806f055e01dc2ad84568b1b022c28d806f0f9a0abc0ad835b0da2044c84481db087e109c190855185be22847f781768a37056c1ad86d10226022c06382fb0eea09dc1b982dd0e8622a468283a688c7006406e435b82b60d6c0bb815b00de0d6c063855d00ee169c0fb858b1fb50d6e045806900de422422d80c7005e1f6c47e8dbb055b1ac413d82ac82b7031c3a6893306b61b5430a87390b521f340ad874d0daa36ec5e784710f3e0c220adc0c70ade171c2c6858f03de0724387909b02b60c321adc74d0c2a1b5439c87cd0b5241f40bc808b018e0d2c745825106b615bc2e381ef039210c422c80f1021626fa1adc06f02f21d3430a86d50e721f3483e834b049616a40459089018e07dc28d817706322512156c4b30bee1dcc328417982fe097c12c808b00de031c085855d00ee169c0fb858f0b1603c423384650e4e2aac6d041158f9a115a045c08b00de031c2ae80770b4e21c2045c55d02fe33bc748835b0c2a0ab4037817d01ea01b406386b1142a1dcc01c808b0baa04540b881db0f9a05e406e8113009a118c13c8ead0c91118e01c81b3013e09fc4404115811601bc03b835b0072031c358861502fa03d42e185c700da045440581b30c42027c142827f08c61b342a887528d9b361c72c833f1101118e6c38e230c2a134c3e3868f0152118c0268d74811701bc8448077098a0d6c50a8039018e1dcc358861502fa03d42e3806d0b761b3408a908b008a022c2ed87190366208404f88fd12060a1413f8db51286121429287530f4a1f1c34488070f321bac62a47539b0e1ce46bd875306611c6606387730d621c6457a883c8d9b01bc844835b142a00e406387730d621854036845b02e21f340bc86d102261b34756882086b701bc03b84c501ea01b4844845b018e18347488a15007233bc1ad86cf1eba1b342968079118a23fc4448de0855b01bc15382ad02fa22066ba8e30901f027c6ac86cb0511202e3b985d50b9a0dc413c8af51045022e0379089008a04541ad8d870c2a116c06385bb0116131401c88810d9a202c2178775107a1e9445488b31b6a251c24285251d221ce43588745101d22062d380c70aba21c60dc81f6901701bc844803908b6031c366883d085e1dd4405483d86e2031c38c88229017031c2dd88b3128e202c3588e909047335417f81768e3309e4748408b80de157404546cd836603d4036809f03861ac43b985f70c623e3c410435b80de4224063860d0f521b3c1ad80450a5a2aa41948cf509131264262807686b701bc845811580de42240638375022a1b441ad860d064a362c4918d4f20e22724581435b86b612240378375022a1b44191811305be228c6a39089008a153e7178176891301bc844811506ea1b44191811305be228401c8903008a01b406387831d221ac43b985f710410d6e01c811502da2724450890300de0dd40638e910d621dcc2fb835b19b2413431884879ac611b21adc5a70aba031c0dc86cc822b04540b680c700de42241ba811506b61d3436a861511d20114089854f0392122424385d7116e0b7c7ee88a30f4a351c80987388a9f04540bb4489822601bc8448045018e0dd408a835b0e9a1b5430a88e90392121c45b8fdd0f4a1ce4292854f02ae01dc43b84c51f25121e089806f211201146ff435b82da044c1ad4115822201bc1ba9089018e0454687804d06b61d3436a8cef0c06153c0f8848720f90d6e3d490711c1a) (ReplayFast.packedGroup 6 0x1141b58d95121a19d414b80230122039c04d80e31bb6231447f88ab09660f640ed87ad07de1eac1fd8bcf0ee212fc682827d0749039e356862f0932079c022836b118a23fc2fb80e7096637a2073c0e70c16131c24c81e7008a0dac6ca890d1bb61e9446288ff00de116c356862f0aaa1dec2588d8f097e41cc80840e78c16131c24c81e7008a039c1b5477b8bee1de461241e7812212640f3877b1106422c1ec8170910717dc26386d11276234a3bdc1e70bee024468784c70c16116c01184990d5a18bc57281e50da223d4486867502e20a5c1ec806d01b9079e04884c70046026c3bd888303ce07923bdc091004612641ec893e83cf048430180391aba3364441846d03c2079c25884b720863cfc0a4877b1e7524fe3178d0f03ae038c06f829700ca3c8c73148d38bee1b447ff40e78d5a18bc07343d981e22512073cd95121a3a72048c4c70d5a182c31784990121008e24c86ad0c5e008c2658cab0c16024665a8d95121a37ba025c1cd1df5008e01184b101d21264356804b12263a8c1ec404b80960a747318caa8097008c025809101d2234c07388d0897f1dc483a878a81cf3adc25884990d5a18bc65584bf06be398c01f908b03ca0a5c073866d0bee1b443e448d3804612c407484990d5a0f62408c44110610f66408851286bf131c022851319f60daa159c59107b1012e0748499128a32aa011c6ad004612cc46982c7059e251a011c04b004601b41af80391b5d012e0118d0f0aaa013a011c0f7127e01b407a86ad0072018c1598023018a03240258abf098e013a159c02b053a08bc1598978934300e4031802a91a724fc65586ad0966264407484990c5e182c263851318422344469866d019a033c6da8eb711fe17dc6ab8ab516aa120433881a30c96101402286d104fa41aa4a3c27b1629251625986ad0c16131c28988d111a636d4787848100020024777493f8c521b12430c4cb10c1248e13d806911e23fd240cc5fd06123b82273c04508b6139c2a8422181d201dc40c86ad0ac2088240cc0770932131c49f422180de01dc24c84c701ea1aa43578923103205dc1108171044e00bc022810f10620dac4a38cbc924701dc24c903d098e03d4074806f128a248c28986a90d5a05dc11081710ac2089c017810f008a20c41b58cbd0f0e251e46281a110ce3284538494580ee126426386af127f144c491c8d11b6a3ddc1b5491f97b201bc2848bf88e1f3bdc38748d58d623682467c8bf13fe28043fc8a02917f22fc40287fd145522fe51087fb1449223651388051459218615080bb10c219da441cd0f1f2921c630b8ed68097072c0e4804a90930124663483d8c2a1ad4799481585f6383a406c2970c62417a3e9c421043610a23b3c8771c063a8236ccd87118d19ce6ba8cca8713185431d87c71fd90e1e1c385830711173e1b68e1306f1171e08c86db061a231a2ddc77107a9163e3188d3c8b170db415783730b8515766708f828a1f12647e244ff9b4217ca245c66d1975118e6558f828403013c7ca41f7898a40a20a0c6090f5a0a8479540c780d63c9a03ac5eb0db6056c81e406f8ece08043b38075018e01bc0a08cee818f01d403780c70d5e16ec0fb8e910c5e17dc3b98673127e250c75b890308f6396c655888883ef15740fb43938c521b220fbc76712f601d403780c70d5e01dc2d384dd0afe15ac25281f701ea0e4c36387990ee628ac61784ff183101d62ae8075096212cc45f43e58c6611dc485867080eb1d9c2ae80770b4e0f9414b806f018e143c4bd804f00ea180c65d846b0b160064114858f01b901d603780c70ece143c4bd86090aba01dc23185250a62122c584807488c71d9c287897b018e01bc2ae80770b4e0f9468d85e11c92162c231858f853a076a231c0c700de1d9c2ae80770b4e143c4bd8d1b0bc239242c5804f07ca0a5c114846308d5162e3d381f7033615b42c7858b0fa629b2287c7670aba01dc2d3806f018e13742bf856b094a143c0cc407580de031c3b3897b0f4e1824027855d00ee169c26283e5052e1abc2dd8633053a3cc4486891311c63a8c81685150bfa03a407885c703b6037440a8074826b044409a450f917e1abc36384b30f321b621f2c76700de031c35785bb0c6601a41f2826f04f6173c263860b0cea244c751850f0932203403b450f8a1e01fc28b480d8b4e2a04037435b88b601141ad46738f4e1d1c40345cf80d201bc31983e504de09dc13d827504e61d9c06386af0b7625ec02786090f4e19cc48689131d6e238c7518dd1127e20f426285a7195613447e28da1005e20340cc87850962162c2e7875b08d614547658ebd00360064019803d01d2076c0d480dd02920aa41518ced0eb20992406c7a70c120db435785bb0d9e1d1c8168721100e2034292832107be1dc42158d1b07ae17a4309858f0cc61b240fb82a303b6107a41ec767195601da1f2c7671c5224541f2876700de031c3578f310cea182c4bd47678ece36842ae90790ece3a442ae80ed00de0a7c31984cb018e1abc2dd851511a23adc6d48f312156338401f8cc68ecf01ac037829f0c66132c3b380ed096609ec747880b800238da3b3c55d00de25d4035829f0c66031c3578cef142a1dcc7638275101603a407781b3014a3a1425884b70c8e1d9c47e8eb71f61202e03780c70aba28546778773099616ec44488e08ecf)) (q (ReplayFast.packedGroup 6 0x3263a284e50c1205043d683290d9e3d2448640c3808e008c4ba40a1821e3c0204dc0470542132c356862f1d6e37946d48e631cf219e405e853d0c3605c40bb810f15f2379a04cc1990c061d342528ebe808f008c0a48077098a1ab43178099002e007c01f8d0f008e013402780c908b6026c50a80c309621bec7738dd71b1202842f080f311fa36d475b81a3090a154433a8ddb0da2149414e87a50dc103ce13a806f0c5e19247f3877b0ee209fc1e18d750ebe20c2061c0230136285404c804f00ee03240238d0f002e01bc356862f0186192c323827504f21dc47428e67036606dc25284dd19de16cc6c784490301030e011809b142a0264027845b00ee035c687803f0042052426286ad0c5e23f46da8eb7034633bc24285510cea1b44292829d10aa414419d86c70ee61e6c5d6814b15a1026e04c804f08b6008c03b80d901ae343c01f8149098a1ab431784b304f601a406a81bf053a192c47e890701363adc6a081a31bb609c43d2836d08520cec3688847005e32ea04cc023029201dc26286ad0c5e049c07480cd019e22240f3829d013209ec03480c301e6192c83f81bf005a25ec177808481e701a413d802300ee1314356862f11fa241404d8eb71a823a8c6e88ddb04e2145404287a506da16f40178f6d0b85030e061809900d209ec0f3829d004601dc0938889019e03340748149098a1ab431780f3037e192c47e8905013636d475b8d41034611747518dd109ca07cc6ed82710a2a021c03c85290b361d8c3d881850b12159c49e41bf804617dc0cc84a5098615a420540f3813201a413d802300ee049c44480cf019a03a4262806f0d5a18bc4bd809b0c9619342fa85f720fe1dc43ab802d0ac61c3c676808509260bdc36d90311099030e04c806904f6008c03b81271112033c06684c50d5a18bc2e9845b0c96026c4bd409983ce0a740118077024e030c44480cd01d2131403786ad142a03dc07980f503d206fc67781f904e60264188896103f62562188c0230d8a094c130888084e71ab46c4899083f303a44c7895f11c202643bc8957088207e44c641e98046285403b84c50b7a23843b98cee837f09cc09380f7004628540f3829d00ee033c0668149098a18bc47e8eb70346376c3d281bf088207a4212881d0f1506fe093802300ee030c0f3829d01ea0c4401181b919de00e4368888b197e33342ba81be862323f43a18db500ee030c67780390d9e1b4444584e503e6382c6664273824e03dc0118a1503ce0a7403b888902921314356862f0c96191c13c8771088207a43d287bf1cd61bcc48541e980de20ac6db875d0d89079e0118077024e030c44480cf019a03a40a484c50d5a18bc0f380d5121a244c4858a1501ea21a475188ff0a2a191c2de81e904e623d2171c757213509ce677907309ca1b4437786ed0dd22a448458d8303f61d420f4c95b12e207ec04c8952824f008c0a48077098a1ab43178127052e034c44480d5142a079c486890b10d2346447f864b0c8e09d413c81e912f6135c1888cef0072363c6d99073013e004c008800704e60b8c84588c906ea3a1c48842e3832e2bec37f813283d321a40118a1511120524356862f08b623d450a864b04ea191c67780391b661b4437786ed013e422c0cb87508293182c0a441e7804601dc26286ad0c5e19d47318149995a25ea06ac62f04f601a41378d411c5223f448a80d4824f008c03b86ad0c5e052406e85b51112079c18884a509ba25ec0938a1520fe09ec261803d0b2607a40ed872701e226cc4d282c9052107a630487ad10a5049e0118077029203742da862f0d5a22240f38311094a13744bd84c50c96191c13a827b04f21dc467780391b66363c367809f036606b40938e4b03de004c44f908a824f00e467781b900ee16d425284dd03ca11040f4802b06c615ec3dc837d024e0f4c171842086c701dc25290430a3a147c2908d1a862306642fb864b04ea09ec101c0391ccd079e011814901ba2224188827b142a09e413a88fd1d6e01dc262862f03ce00e44bd809f0c1239ac7418203036d0c464828dd111fa3adc0118077098a079c4bd83111d0617d450a81db1c920816034802f0409079e75b845b1cc6079c14e802d196200e40f280690fb50c464828dd111fa3adc480802300ee16d4262862f12f618247008e6b1d06076c10188eb19761b3c3e188f5097a0044003820581e20212101c1db120a374447e8de504060004004800d1d96068c3678cee8407079408781c51b8a22520f4c5e708d5079e01180770b6a0d8a0a4c02300ee1314356862f00ca009400c8027095a034403684b304f641fc32588fd013635044bd826f08b6137414e85690ae215d41e4854901cf00bc3ed409b84f612cc31788fd120a3adc6a08dd11c0239ac74182710f4a0db421284411eb2111a011c0231955024603787571021008e04884c70c16008c24c86ad0c5e128424f81e7008a0dac46288cd1b6a365445588ff10f6234448686751bb60a5c3d280e70c06026c07181c507b201b401c8d5d01c211b402684b1096e356c67f855503d2076c0f18149040a080c2de8e070eae29cc6cf8471062e33b408982f7062209943b8814d088a0e8c190836d08411556301803908da12c431787ad07de1eac1fd874d0daa2f3c0f88771097e0bdc1d083a304ea1e821ecc4c70d5a182c317849903ce) (q (ReplayFast.packedGroup 6 0x4ee00680051eaa01542648051007e008409d81c503aa052c31881690a5a18340fd8079211a271c462416983f200340028f5503aa052c035843f0276077c02a805100421864127824b04a609441268efd0f9a414426f869f1af2108408986cb1a92081c0b484b301da041413d89d2840f1b441b6863104ea09c40bb88931bd6406a0fcc1d5029610fc09d81df038a00340028f5500aa1324028803f0042094c12685ef0c7a137c442909103f22e845c886cb0c3e09245d188bd0b3e07ec3d985650f5d07ee296860d066617120fcd091064e00343e690511b7a1a8c36584e48297075409d81c5001a00147aa80550992014401f802104a6094412681f3053634c4599814b10b507ce2da84df0b0202aa0eac13b038a00340028f5500aa1324028803f0c3208bc129824d03e607540fc86a70d4216dc36580ab0f7615f429683290a9a2e720fcc5e30bde09e484141d583e604ec00680051eaa01542648051007e1864125823b04a6093444281d500d60a3c13c8adb15d22c7414c86cb0d02111c353842100be18ec16985cf06ae224c21c8d95117a229c195852d116107ce09d800d000a3d5402a824b04a209342da84df094a0a3c0b480ed020a0a520b4c01f002e028c10980a682ab15a42b584de827700340028f5500aa1324028803f0042094c128824d0276073414d8d3102ba2a1442d827902970ca41918d19094e325a09dc14b001a00147aa805500a218641258253049a0ddc35886cb02761a7c213863d0c7610fc26f828f04f21ddc2b4879f165504ee264845b001a16cc3e684df0a5a18342bc84a500f215344628c2720e612cc09d414b801a00147aa805509920144129824d02aa0ddc44286cb17422afc0a580ad187608a4113855917d905560e6829b15150016002833d06920d0c121800d0c320a6c7858ea10222225c69c8155098a13240b1849682ab02f40bb4005808200142648155039a34c442e885b1b2a3464750833f0c1a40620aac005099201041908337068a044c306852d1b6201e2032cdc30b8900160028337068a1b4c0898243001a41bc0b48321049e0944032887710e6380c7af8d4f1bfa124416f82f706da07ec0aa81e9836606040db415582d20c84121800d20de001419b834500ca21dc7af8e031bfa21cc6a7849105ee044c36982df06da07ec2928631120621ec49681e9108201040aa80ef03f205da0aac36d00d618c419b83450da60c84129824d001a02d405b8267098a22140f986cb0d46104c2dd815483f7092c128824d096603b4082827b0522021c4e981970566130a0fcc2fd0f1107ce22083d50ee2081c3c54155801a1e940aa868083d3044c36982df06da124417b800d038a071c21f81b3084a05ec1ea87a50d0209d43b881558e521ac42e6864880cb044c292904a800b090c006906f0a4a010419081cd00ca0554318829b03d221dc0ab8005021e360c25980ed111d07a614d806b0c62380c4208839016a09d413c827b01d203bc0d981e78072027a0aac243001a41bc29287670919019603281cd04860034837852500820c840f3829b02aa321c05a4155839a055442e41e78082090c006906f0a4a0734190810f02ae21dc4208d31098a079a0b4c00d02d2133c0f3ccab1f6506fe14d8a8882d3003431e85790b0215cc30c8253049a13240b486a10d4e1b2c34087bb039a02ac2a6852d157505a626485790b0215cc0208243064208bc25284ad030a06fc292854d0e6e0d1419f81cd0156123455c8a8910ee0fec67881690bae12120dfc4ad094a16042b98243045e094412689a101da0414507852d068a073405589c2830b12cc4d0414186ea2e3a093c2f70e1d0396586850913b103561b2831c81931b542f940c3853e34ea04dc5b501561604271405380a6152a023c5b30fba15fc271402380aa14fc1c7400d80461ab431780470996030c006809b1e3a3e84150860b024e42aa04dc04709c2026c06a800d008e138429e861b01ca138c2d985ff0186331c010809b20a21b44029803f002e008c0c280c91c9205dc0db88290bca21141908d7a8193011c0c280c3001a1384663809b01ca138c2da8055109201bc01180c9087e06cc11580ff01e705fc44040c9808e0a7c258800d09c214f430d80e509c616cc2ff8cc700a6132c07781c701e602ec57c885b11fe363a04dc00d008e138429e861b01ca138c2d985ff198e014c265806f0046026c47e81410962363c06485628283050402384e1001a331c02981cd01ca138c2da801f00de008c3568d89155d050602384e1001a331c02981cd0542039427185b5007e132c01184b300ce03b40a08185005e25740878f2481cb011c270800d198e014c00f884900de008c35685730b02129406a81cd01562abc6c484b301da33f44e140d5808e030c0068cc7003e0a7c00b802308d21814475819900aa0084265806f0d5a414406a8d89037e03945b284fb169d039615a82c101c906fe17e8b5517060ad412c831c81ab1ab425980d4834716cc2da8424830b129476184e28283138447583c9094a3c6a006c1410c12030c02384cb00de008c356862f00d60a7c68b8913121634e468c8e0519de355c009800d000e02fc7c481c501d203bc21f81b304550506304804709961ab431782a10282049e4898d39017a05c42658041039a40d2079c4cb01de071c73d829f1d11) (ReplayFast.packedGroup 6 0x10bc03f87488497097435782ef0dd601bc252824b209e0a0c28482e085df01bc12584f705c3318c1618b6a85072d441618c1a84630a54072823105060e743ec87651b4219a214ac0e504ba096c12c824d1c720b1415e818a850708c407281ff0d5e0a742db85a90b660a5414182c1057a0aec6ec906d098e399c58e8a1900fe308214ac0e50d5e0a743d582e0846303940ff86af053a1eac11885b70b660a54170c2c3059e038c7978f7d039a12647d48052852b08c42d985b700de03940ff86af053a0a0c15f82bb1bb2131c55f8beb17da0fa43988ba085071abc5b28a8f16ba16f405684cb01f508c603780e50aa60e743ec876504620a0c15e82e085070394357829d16762d945b783710b7a1ff42258b42846303943ec87650ed615fc1ce806f03fe0a7412e88fb058619544b582310be6186c39784dd098e2d7c4018b5a84632d045a385f30fea1cbc5a2422980fe10c43a442078eca1e5c336418b86e210bc14e87ab16922ce47e4855281cb1adc11482a701ca0a0410382cb08960a0c03785bd0c6a0a3c118894f0316288a118c6b704520a9c0728281040e0b2c225828300de16f431a828f04ba0964078806d05de141428582310ec2337461542318c6a0a3c30a82950d3e198c21b85e50bce115c6098b4d16161cc41338b9504260eac1d78b81086a39dc118816c85df0b2c12e825916ca2c8c4ce8c5f04ce1d845e3861507560ebc34f8b89086a027c39587311cee00d2141c06f0b7a18d4147828301e20bbc5b28b2304ce2f1c1d883ab18c21bd45c442ef8c6a0a3c3a3829505c33684331429587620f1c10980a506ea196c7e842839442275c4f387f304ce28941d889f6840f18d407282810d6e0a3c11482a705060b4407d85bd0862017c0378bf51682262c1338bb703162fdc3a387f30c2a300c35083bb019a298c552819b11b5062e15386b70c6a097412c87610c2a1a7c350872b1b4202a2072c229054e1adc217829501ca0a0c13b805f058e197c03788cf03162fd45ff84f70a121dd45f581a78cda2f5a0c5c8cf0a1a142c27c8bd517f22fa43ba866c81cb0a5411482a70d6e0b14165806f01ca062c66e827713ae1ffc28389db0ac227420c5c37113b227e413b818a81cb0b2c162829504520a9c35b81a709ee1434072827719b9062e03682070322062c74280dc81cb0dc431a8b1d15e2039433682071b4212ec2c182e0834f08a4153806f058a1adc0d382771646142c27c837104520a9c35b8635034e09dc5858aef1636081c33685830ade3684170c7970cc50a5621782290d6e18d414a82c50b910a5615386b7050609dc02f82c7051228044fd850105c10a261448be10a0601bc5fa42898a1a14140378bde85070a0c07b82d084531adc31a8295085e0dc411482c1057e0af402f8277051233741698bb50a0a2ee2144c42f06220bba114c295085e0a6c12e825b04b209341148289058e0b1407689e284530a5414d86b7065608a413b80ed139508a61b8829b06ae2cec4f0850d00de08a21abc63519ba0b4a195c295085e0a6c1658ad704ee0d5a169c4370ed20e342b78740852b1adc14d828105a60a54195835781fe0b2c2de8431068b01bc5a0432b85a2112c2de80ef00de279a169c32b052a0a6c160863505021adc14782d301de0cde66e87488667204c66384c91a610cae14a863505021adc3d287a90c2a1a7c7c382c1057e01bc18580ef03663a141158cc703e605c214ac63505021adc147829b052a0b0415f80ed05a60c46037830b86161fb43f789fe861728843f88a0085a70afc16086b70c6a097412c82ef00de233c125869b0d2e0c2c5108a1912a2200c2748a2914261d8439582d28617097412c8801100a253c5118a170ec21cac27585f30cb62842177ca0514021a6c4fe84f505c301bc4ff42d38cb617ca159c30b05662ff43f68bf685671fa43f38bf485330dd46dd42958c6a0a0435b828f053603b414a82990c2a1a7c16982b30e5601bc170897709fd0b8631a86b70d3e16f422582e1100a25e427f42e192da2d0c46a80a885a701bc16982cb089616f44f342d385a62d043ff8b4285a7200c4008b64856727ac5b682cb168a20140378b668533097412c87a90ec21d1c4f58b6d16ea0b2c2d98b4503ea1fec3b28b72852b097412c86a10c2a185c3b0874709922d7a148c1cb02e10a3e2fe8edc84e72a8455e8805157d092e12582c1057e0b0c4468a0484972dac4f782cf05962dc44028b48849310dc1dd80a4847716dc2da86a2834f10bc0d3845516820b440fdc29b01ed069e1b880ff034e08a45b28bc7053a0ffc1038191158d069e07f81fb034e08a63578371042618d410385830ade33743a0421393ee141466e8bbe840f18d41c687690eda268c33141a786e22c8c5d28bc7070e0b845c4839b0732318453a8769034e0e320fdc6b104f22c8a0fcc4c90ca107b60208fd683bf077c5ff82cb1455077e16782cd1405075631d857f0aea1a8c34f84df0c2d052e14d8b6e827710bc3bb86b11456280c365826108a50016006824d04a200147aa8051027603bc0e38109029606f4710414b801a00147aa803f00a20154264813b01de071c0a587cd049a0944084802104a601ac776885b1a3205a46fe806f03aa11042ce8427084214e40c881ec83ab1ac436585bd144105a66c385cf05e9052e296860d0c89)))) (q (q (ReplayFast.packedGroup 6 0x15a42c881f5029e077a0d8c57305d102c60c581b100fd009e0c5807f0162009c0d8c56d0afe130a058c07d053603ea013c1b10402062c03e8297034e02b4069807f01620b44341861f052e0a6c071807703ae08c4070845f03ea009c2f98ccb1d761b52058c18b00fa0a5c0d380ad00fe112c3bb827d163e277405880e303a60dc41c68af28403062c03e8297034e02b403f81b104020b44225877704fa2c7c4ee80b101c6085452081a102ed08060d8818b00fa0a5c0d380d300fe187c14d80e300ee075c118845f03ea337c75d8bce836312c40c5807d052e02b4069807f0ee216443cc879f08960b44358863104f601a4341861f0c9a3d3475c88fc831701f414b81a7015a01fc14d806d01ee038c0708231002e343c74280a301b2061c2c981ef0366085c10a877704522c1203ec1a7015a034c03f828300fa06c410082e701fe1ac403782e104f2112c0c582d104561a0c30f85b703ea0bac1eb83db03220c441c8877306110c465b089ed09ee2da2175c5910f321b54175894913c6279c2f988030e1227aa175c6d505d625dc6b542eb89ee14244b9845716950b9e03f80ad034e01f4358806f04f60b8656d8adf15ba0b3c27b89ca84030b2c35884b304010b2e07f80a484032b645aa827b059e02920d8c07d050602b403f8631042e0804258859303621ddc57082298eca1e7a0d8c197036606c4034802f06b1085e13c8228840301f40d380ad15b62b641008ad7059613b44e5420180fe12cc06c407d850602b4069807f054e18c403582e1085e01f4100819701b206c413d802f04de225c6e88d770101080603e801b05c210bc06982a700d601fc31886970d220afc16080ad086a09ec13788971a8234e447e818b0402085c0c98391023e35dc0f64217885e0f5c6d587710c6201ac13d86b11d8d062e3b6818a840312c401486310402064c1c882eb05ce17cc1ed85f51991080625883d707a21dc42c8864f0f3217d4383407d85c210bc03f80d30c620a9c15f82c1015a01f47138e4d10720db413d80d9014a0f5c05ac765201901f6170828300fe225c69c807d04f6036406982c1057e02b474280b5054e16dc0e2833302e207467d181f480fb0b8406982a7057e0b04141807d112e3744217806b016a065c06c81b1005e03b404040b580de08aa03ec2e1085e0b0c15f8283015a16dc03e81f50eda1d941eb8217040220143fd8b2480fb16dc0e28d19116a0b8421780d3054e01ac03f86310d2e1a4416182bf05820a0c0d380ad0f8e01f41ba8fe1064607441c88af1100a01bc577407d838a350447e88971a72361c17780ab0682014c1e682f505e2010c2fb8773076e0ed43278a410962029403e80b485df15bc0c8818707ae0f443cc830885c30b0c15f82c1034e0b8403f4283834e01fc218828305820afc16182e180de0b82141c43105060a562de8344850701fc16681fa834f02b4069807f0d121a6c0d3828305a20a54163c1fb08950a5606981a70d3602b403f877704f20dc45708ad50eca1e7c2b7838c8507069c069869b0d1202b403f828304f601fc3588ade850703fc0fdc6b10b7a01bc5b241a7834e07ec0d382cb015a01fc13d829b00be10c407d41a781a61a24056807f0d62080c03781a68407259c14d8202834f01fc05680d30d361a2416882830d6209ec0d389d901e2112a141c07f0d6202b4069869b0d120b4414d806d034e112c2de8b2304ce2f1c1d781e6834f1ddc13c8295165502b603f82c705920b140568283034e09fc3bb86b114022ffc14482958eca215a141c0ad057a0b14164828300fd069e03780ad058a0b24163807f052a233c17786b117fe2fd43b98509034d0bbe163807f00de02b416282c905c10ba62bf863d03ea18543504295858e0a6c03f806f015a0b1416480d3052a0b863588a0117d613dc5fa429589a612cc3588e3b17c10a0e3588b42849704646cd88c6815b01bc13a807f085e18c413f8069015a0f841388d4111fa224c6ca8d7d07da0f9c14d8431057a0b1416482c701a6092c14a828303ae038c156866c852b18c403b84b3055a1ac4840864b0daa00742fa80a8850725ec0228177021e0532125c2310862087445f81f50c761db412581d70aa2185c26c86a084972a742868a9e846316dc2d980e2843b10bc2188765079e07d42db822a815b02b4358807e815b01fc217863104ea09fc034826f1a8223f415e82c9058e27a4118821d16de02b43fe81f50b522d9210ec2750ee20f3c326807d148d02b6069807f05920af44bc8431058e2dbc3b987fd0daa180c5b280a9015a08745474231885e0af416480d300fe0964126876d0ed61d943e38b3b16de0f7c1ba8773166a0c244638353023d08a613d81b2840310c45788b2b07c61ff454182171645062e3b283d681cb0a745b840d9886210bc0d940d3801a01fe12e824d01ca1eac14e86af046201fc12585750aee062c16082bf05860aec51684f1133e10c40ee8ad307d20f8c5d78bcd07220ba410085a701a60364631802b0a12118460d42018d5e0a743d586330dd6131c6ec8201193a39e20c5c0e50f560a74118807f0d5e09741268b7111f6195c2788b770ffa01bc5b5407f84620a5407286af053a1eac12e824d00fe2b8c5b88b5911f60b3c0c584f1045227ba03fc231052a039435787ab049a0b0415f82c3145a13c46188b2d0862) (ReplayFast.packedGroup 6 0xac202bc023094a009c3d586af0542138427185b30b6a2dc456982b9039a09044644023804e017c3d28023001a1abc26582a10cf207fc5ae8913057234e411f8cc71f52010c24c855c8047017c03780230d6218d402b86150f8e0a6c350807d01a6048c5e181610e62053c5cf83f5157905864cb8c9117da31043f98c430b221e5c32d83c10be6332c5c2873505aa2e7a0a7c615132e18d46488bc30e561cc42f98b9f0cba196c1ef8c4317d21dd41b4820f043e285c6bb837505e9048e35887a50b7a1ffc3fc850d100a141c4098f7501c202ec42e88411b2a246445c840f01ba0c3c36a874d1d6a103206ec0dd064636ea06ec053010e120436882d50b9a1c0a069c06f00be008c02b861505361ac431a86a100fa1f2c3d280d305220db4037805f0046015c30a829b0d6218d4350807d0f4a03844cb80dc81c314344028d530175037603780230d6218d402b861500be0a6c350807d0f4a1f2c0698c9101ba34fc55e40dd8d62332c6c383410cb610547a98c430ff61dd41d58be881a70db40e6804104120e5c6488abd015a1fe4665865b158501f6264807c815b0c8c08986d11356104203ec02700fd015e011805f00de015c03e84c9137101f605681f50b061d9403e81eb01a61fe42868805143a087c5f740d398861fec10d8be880fb01f44dc40ad8b6e16bc438807d8522010c55e850d0a0e3b246cb8e5080af0734194805700fa16dc2d78273152e2aec1ae852d06a6090c837407d839a07d42c1876501562b0c3fc8abc80af0ca40e686b10c6a132427a86170d4201f40fa85830156015a03ec329039a16dc02bced11531008e02f806f004630fc2de807d00ae05c40e6852d157e30ec2db87a303e9015e0378023187e16f402b8170810f361c1a0811f05e9015e02f802305362d743e5807d133201bc61f81cd157e02ac2b785810322063c0c68bc500ae00ac01c805b89860a6202bc23f00ae016402d8a190a12302a03ec02300be009c4dc829b039a2d7455f85b70156160c04340238992185c037805f00fa1a8401384a900460ac2043c1f500ff00b4663407d89920a6c3488b6509de32ac5a7405f80de009c02f86a300fa01fc26486170d3a17bc158823d0046158472c87a9175e0ca44dc407f987e312c3d487e30fd218546248c471f861a742c8874d0c761e6203ec0270d623f0c30a86170c1e1ea42648c450ffe1fe44028c4f18a22fc41b4876108a61e1202fc7ab0d5e132c625402d80aa0ac2013c07f01a6009c358802d00be021c13f80ad0862036407f807d1d0a0374070806f0fd603ec2648c3f0fe2312a07dc6170ac20e3a070c42b094a01bc11587eb0b6a137c2ac906e81bb00b4056843101fe021c13f80d91d0a01f421580d300be0a6c013807f0586037426286850cfa1294037822b0b6a137c8378161008202ac108858305dd037603780dd0992185c8378557071d03765b187f116b502b6016808704fe034c02f829b004e01fc05682cd05860b3c14a8b4913c606cc3d4807d1d0a18546bc80dd167e13dc1a240dd852a01bc11585b509be331a056c6b1015a2d0c60082c1140201bc5fa82b30a1215845eb40ad857e0b1a043c02d00be01ac14d807f0c621ac4217877704f20dc476388390bea17dc6a08d5d115223f41d287f719d6067425880ac80bf01fc04382cd05920374217827900bd0376043802d00da03dc12e825b04b2093406e81b30072203a06ec0d3005a03dc153806d0246038426d80dd01f6021c16482cd004e10c42de806f052a017c5fd8bf904ce1ea42008bb7172606443b481ef07220d02091c087059200b407b825b04b23a140f48d0e81f7021c164802d00da03dc06982a700fe1dc43b980fb00ee038424c8e85009e343c0d981b702462f3a07dc66d19dd021e06982a700fe1ac401386a309b6021c07d844b0b7a01bc0fd8c630f520fec2028615178e2b1c34f83b1032218ec63081ef07221dcc1e640fb810e0b1406982a7005a03dc03f86b10eee09e41b88b2b15be2bc444e85910405021e01680f701a60a9c03f86b105a209fc217877706e22ee45008bff1f1a0a22016c0d300fe03ec13d82a709661ac40138631005a03a40788087112635046ca88fd0fee0ab4326844b0c061dc40a782c90d461364336846b002e006406e81d70aa22f3a0a7c05f0ffa1f940378b26810f01a4318820b04e209bc22583e107f6017c1648c00805b00b4069807f01f609ec1538027010e053c35189a3031611aa016c06900fe18c413d84b3005a02144268ccf1a82241c13882ad05e5062e26284b30d621264336851314720ab20a7c2cd05920b3c02f83ef13bd021e034807f0c6209ec25986b104de106444b8d41005e37346e888fd0bee021c6b4819703161f5a07dc07f096603b40a78631053609ec07d88390002225c69c8ff902ed062e03f86b1004e096412687a9069a0c944fa82cf175d053e076807f096600bc07dc6310536223a058cc2b0fda30d2056c07f0eee10bc318829b04f20dc441c8d4111520e940cb82cb058a0af459c889d168d01f613f80a4804f009c0c5807d034e02b403f829b04f602c407d84b3161e274c27b806f162502c603f818b04f6009c056806f0b7a12cc5894027831601f414b81a7015a034c03f8027086216f403780b1098606c4166827b15fd02c603f818b004e03c435880b10862)) (q (ReplayFast.packedGroup 6 0xc4037801f0b7a008c01390a500ae016c61084cb09920a6c27b89b916aa284c0e68ab5043e01c4635405b8cda32ac6d0815500c619943cb81c301da016c5094057804e008c037801f00624294281805f0cda32ac6d084e102aa1994031879703860f1402d829b0616015a031c5750afe137a02fc06f003e13a428180310046009c50c8061020a017a018c0230d621abc31a90a5004601bc00f85010fda1ffc3fc88050a0e13d401880630d5e1ac431a8711011a261c5f18be717ba16cc34a81f511aa373a046c6b1004601bc00f85010fda1ffc3fc88050a0e13d401880630d5e18d41e285c880e300b407d4063804e018c2298369016230cc60382071845018e5f28bd117ce081c5ee40318d6201bc00f84f50a0e201428085bd0046018c0388bd100622f72038c02706ce114a031c793036a165a02ec0330209015e4f4869b145900c60aa8caa803f008c01380570536007c217803100b2114c12782b116b613ac5a9405997d213ac5ef4031885e0a6c0138b6517ea0ac41278452803f0a6c013802300ae02f405d801f03861ac461f8c2916ca13b4158805d0072018c11f808f0055007e02b8031003e01643588c3f099232ac03e40598062008c0138057017a10dc3c9871100b21abc31a85c880b3007c61f84cb099218d430b906f0d3a16bc03840318062009c0118057017a324a018c0270046015c05e81b301de01740848097011a009c12f80310146029c02c80fd00c2036422c807d17d102f6076805d020a0164030807d183e30fc27e8c0880fb132c264818880bb288450b84eb1421015e02b83710179015e03e805d00ae1ac401181c30e9210dc052843101de0f1c4ff40bd80fa017402b86af0d62008c10980bd0386092205ec06b053618d4262802305a609d413588971a8234e445480bd0246208c2d04123870e3f243b4838d0ade16043cb84df1fed01f602e80570d621abc31a84c5004603a402fcda11f061994655829b04ea070c02183710e7d017602b86b10046009c076805d1422368402d405d81da015c35886af0c6a009c05d802309fa3684852866500b6281c3368cab02aa01741e286a50f2e02a42f9869903a901764ff830b086210bc446821d02ee0f2c34d8dbb05fa0a6c59740578046009c6148057096603b46d08a2100b7041402e806108d1015e02b87a918c6011c0a04057804e015c15082b716c9015e0118c29004e02ec74d869b18c60ac4127823d047e2e9420183eb02462b1c5fa85730b0212b40f58453043e06143a44023804601bc02b805b00fa017c0a0c69b1d35017e03e805b00de318c74d807d004601bc02d84a50f52048c5d2802700bd048e20183f7158e2f1c2da839709be014a03ec05b00ae008c03780270d6201f43d481230d360ac41288cdd01da0414513412380fa015c3588027004601bc02d80bb0536034e3d48b6b0b6607d43b5876501522da42fe85f90ff61fcc5a08b6706d21d8205dc22f05360ac44bb407d80ae1ac431a805b004601bc25284c5004e185403e804309be16cc2da85ad0d3e02ec06e80d301c308bc15840dd9b0e3eba069c02300de016c35880570c6a185403e8155094a137c2ba85b30b6a161c06985ad0aee0374190840307ea0fa46bd8bcb17f617941c583b1136d037635880570c6a185427f8023094a01f426f85b300b601bc06e80e10fc21fcc5d4872d18cd03865d38c690e5a1f9c63240dd804601bc02d86b100ae18d430a807d02aa129426f85750b6616d42c380d30d3e009c3cb80dd00be2ea206ec7ef0fce0ff406e872d17ee0ec45e440dd971a0ec45c940d3959a1fbc3f387e1154a2b24565865b0f2e0ec42f98a9d0e5a0fdc54c40bb839a082456687e70fc22b24565865b0be6332c3968323153101f602b86150d6218d402d802300de131426a8cab00a60734020807d0176142c764885d1afa36ec1918113029902ee0e68c17155a30441cb8c15177a196c1ba8cca80fb32ac34d86b1004e212403e850b0536279c082846280fb0a6c5a6405b80ae008c25284c5102601f42d984df195626e40e6820900b61ac43fc850701a607d42c3829b0175034e0e685830eca02ac558405b80ae008c252807d0b66137c4dc81cd0d1e1a5434d802700b6034c0fa856d0b061d9426180ab15a21dcc3c440d3937207344248cc70042034c002839705362cec1ba8d8705ea39a4339405b80ae008c252807d0b66137c4dc869b01ba07d40708397015615bc14d8b3b00b6118a070c1cd0d36034a06ec1cd0b661a6c2c180ab01a70a6c547407d8536015c409802300fa1ac428380d301ba13146558cdd1ca2365c67040dd8a0e201428687ed0b7a282c5ed821f1eea2aca069c05700fa141c3ff87ed0b7a008c2628f75017619b43a68c1c8177141c402850d0ff21ffc3f686b11026038405d836d10ba21046ca891911720374207407d80ae01f40ea8b710f521f8c3f4861516de2db434f859103061d3203ec0570046129401386930d3201f43d480d30b6a137c4dc8849198e14f41cb906100aa048c69183230281048e6c38ccb0ea608dc46340d380fa1fa43f187f10f5216f40138171039a2a9c5688acf0eaa114c1d88a9f07ee017c54d407d804616f4252807d09be16d47ba8ad280fb015c01185bd004e135465589b9183607342848ad3145a0e5c10f8bcd18020f7c5d7805f847a) (q (ReplayFast.packedGroup 6 0x1fa42b08a1a80af009c00f80630d963a42018c027003e018c36586c9006200b4011903700ae3e0c02184c908b603b4033802f1b7604447f2805b1e4a216c1ff80b680af00c401184c900ad018e01880230992018c02bc7a90c1a1d1c367817900ad018e011806300de007c313862904c2094c1318031005a1324013808f011a0414440408f8046018c037801f0c52094c018802d099203b42848f83037200343b98c4307121e62046ca1714361fa427d87f5143e283450e80b50cad018e016801f0c5240dc31382610062008c2648027181a1d1c0378c090b7a1fd44018c0f17a6114c1d883c507822dfc17e8d87010e156c0e6821b044e35dc4e04031804e008c016829b003e023c36582630c52025c070800d0cfe13240468cef1e9a03b408280630061025e2648cef01da4082047c02d003e009c04783931e5d023e2fe829b005a008c02184c9003e18d4046808f0f4a1a2c4b985871be217cc30683250da61dac67a81f50a5a16a47a98b5a811f007c01184c9005a0a6c04680270d4e0384018802d004613243d48df1064a2e8c11e834f02ea0d32046c6150d0e1a0c3d48b6280c70c9477489f2805b0a6c01184e1003e00b435986270d1a1a240318155011a1dcc3cc8b7316ee1fa40378b68811b008c270801f005a1acc314868d0d12375c04687a916b23dc4677408d8daa01fe04c8cee80bb15dc834402d804e007c365802d00ad016e7c18fc500ce00bc4378111125d015e01184c902e210c42de83f2805b007c01184e10d1a1a240e681f3005a1ea414d8a92805b008c02184c90412007c270802700ae19f434280308047007c01380230fbe00b4029804100b61314104805d0d961b247e88fb90b0d017600f805b0046129403f802d00a6186c01387df04a60984313808d0cfa0172046c01f00b6008c252807f005a014c0e680270f560a8404d82b9152501fe723868880b70234013801f00b600b430d808f0bde01fc353408f804e007c02d802d0c36008c3ef808f091e20d431486cb0c69023e016853c811b009c00f805b005a014c02081cd0c36008c3ef87a50c3e332c191829b06ea104405688b70daa35f441a85251ac100b63d4801f004e008c3ef829b005a003436484cb00b6011c15d88990ca6184c3138df10e8e2dd2016c9b90536007c0e6808d00de1a2c344802d151a2a2c2778cab150d02361948041039a185c14d87a9003e009c01187df00de02342628cab09aa19f4346820916a22dac5498b370be614242de80ab072e0d3c4f785830ade061c59e8df105ca087c1b883d50f32195a046c61705361ea400f8027011a1a9c5b18b6b0c6a13bc365862916a1023619487a90046007c01382b11da2094c11f8ba90d9603ec32b8bb10fea2eca02fc8a31a8e379a011ccab004500b62db81d080471194013801f0046368425986cb0072127431284688047007c0138023005a1b2c31486250e7611a2016c027003e008c02d861700be0e3c2479037209200fc29281cd005a043c3d4832902ae21cc43d8d4f125a04d439187471fed017e013801f0046016c31a8617005a368402f8e231be217cc3a386e30ac21ea461a8c230d1607d45ab85b701662ada02fcda1005a1ea4013801f0046016c31a8617064a017c46481cd069e2e6c4bf8a950be616dc36b81f480bf185c3a38561064a1ea461a8993173217cc1a7876b1dae151c0fa402d998e009c00f802300b6185c31a805f0f4a00b4353405f80a60734013801f0046016c31a861700be1a9c4ca8297006202340478fd0811b009c00f802300b6185c31a805f00a6073455c86a70d661794300808d0b62125c854805500921d54132408d839a2ae41cb8bc105620dd411e8e5680bf014c0e686b30c2e009c34587cb011a179430085fd00be1cdc24b804905360cc4047c3750159017e0e6805f0646395c0df408d80a618d430b8fd10646023441a85f30e6e25fa046c73500bf0a6c598405b872634ba011c01f004e008c00686c90f560a8412985f90c260ae45ac896f0b6607fc1ce85f30dba1f62011c023003e185c344805b0f521d1c61a86270ec223241b083291735016e00f868d0cfa1a2430b8023098a009c029805b000a1b2c13086250c4e0176665834b0a7a1cf202dc05300af3ee46dd4023898a007c01380230c2e1a2433e868d00ae1ea402980310082082202bc29b16b100c636a85870be618943654023803e009c00686c90f560a842fe82530c260ae45ac896f0b6607fc1ce80c8803f008c018805b00de007c02b8c050a12284c013846700ba040a02dc06f003e008c02b84a3006216f428184fb1412302c02d805f02e207340f98aae80bf015c018806f003e008c2de89b9039a0864557405b80ae00c4037801f0046128c27d8c0b0a061eac2708861183607340ff805280af00c4037801f0b7a008c02b800d1026016c046805f012e1e6c0478503096613a40bb829b036629bc4cd8c37025604b44a6408f80ae008c037801f0062016c00685bd011d025e02d8057001a00c4037801f0b7a008c038808f9842132427b89b91426073410c8ab4811b1fd43b980710ac230b2038c4b31d3d017e62484e9185d016e02b800d006201bc00f85bd004619b4655877302aa018c3cc8c2f0a0628ac02d8c6d0d36052a02dc7f1044e2ffa02bc49900ae18b431a87ab09960a846b78caa80af) (ReplayFast.packedGroup 6 0x12cc2fb892281cf124c29d85350a4a01bc0b181710aae01dc073800d1501039e03b84c5211605b40cd802f023e134c03480e706da0e041bf85850f1e03f423285970bca0ed420a40fd896212ec07dc27b1f8d039e0cd802f19f20bd417b85e508ca12c4765884d10a236d44348ea50909039619c8379201e1df40f285e521162b940b881730a76124c03b846508d6129400c84dd1eba40046b640e1875215ac26e40d98f160b8a069c29f0c6609dc03380eb033e202c20d40d18f5a029a028c0510556091a045c6db061a1d5c04540cd8c6201ac08f8d19138e023c1a08168818f32d467280c681971b6c18681f0819309f457540c58aa2233443d896481830e7c1d282f70ee21c3205ec171033604da05dc7730bee1c0c3a2874700de04fa05ac45b00860052059c6d50e9a3ad2058c62f0f9102b624c84c5206d02ae08885a2812f00bc0888096815309dc05488a91a821d0c69e85db1a6502a60d08a42814f326443e8c8e813f346464c409b80d214bc6c04097804e01ac6d38e26812b0bc41d982f4811f18c413c883880b7389c750836d1b0e092a02cc27902b901360378562804f010c02080528047361c20a401f803e008c053808f01ea0cdc02d8023014e023c0d9801f01ea01b40bf817702fa0164013800d0d621dcc2fb8615012a00e4310809f10420a1447e87431392388c04b84b7097a332c31d8dc700560134132849f1c61025e2fd8d7506623c6202dc023014e023c00f80f500da05fc02d80590e9a028c04b85e3112233bc3a686d50cda155c83e834b047a409a04bc08f0146007c0538059004603d40d986150e9a1b540bf805b00de025c3018ccb0be60c8c1ba822f069641f44be8983129626042ab83ad0772200c3fa891e812f01b40f3408f814e016404b86d50e9a23bc02c80970e9a1b54053808f061211c204bc02302ee016c04b82ad013623f41918fe8812f029c011817700b6007c02c897b012e011422d8477121639c46dd40a780b6008c0bb810f003e01644bd80a7005e068452880a905fe401a054cd8702ee0684017810f12f61d34301858c814f016405380a30e9a2f3c6778e911aba1e7c2ab8932814f007c1b8802301ea01b40bb82ff014e065c01c8b87013e12c466e82750bee33547d38de0814f008c0bb82ff0eea0dc421783a3003e008c3ba80f5004e05fc229842f00de22bc4818e910bee1e6c09d8de10a062fe2051c00d1d21023e02d811306460dd442785d10bb6023a04dc01f055a23f46a0805b00b225ec22d8d8701363edc03480e70495026e1568907116609ec01183711045025e00f802300b2016c203897a812b01bc3e581dd09b64052031c00d008a143c1b54059804605c403180590c1a1ea4011801f02b615444668cf110f624a423a881f021e2592031c0590c1a116c03187a90046007c190805b008a14b40ad855106a623146788d95048a24a4486847517761ca42ed847b0db63d3453986030c6a18ec2388ced08ee0c246ae879e811f01a435884b304f6372c138408d8942127c6ba82651c7200f4182823880b7008c0b84059804605c400f804f00de009c194808d00b2003435888c309b232bc29b80fb198a016a02cc08d065201643d4806f004e1abc0ff8ba9175e1b241c98627172e2ec427d87f51736195c5d9408d80c61ea4013835304a608f402c86af0d9207fc0724063804605fa02dc7a9175e2e945d581f50fea1d945d64059803e00b66558cae804700b41b3802280af337433440318f0a36843ad402d804e1164011c0270046007c0168077198a01bc21885bd1d2203c416d89fe805b16f40378431131600b4011801f09b61a243468bfb052a10041fd840517262edc5528191019a07bc4ff816501e2051a016c0230b7a10c4037801f004e1eac1c986c900ee098422c8bfb03fe16cc145897a8047009c8478023039216f4218806f003e009c5fa898b154a1abc01684db01ae033406881ef13fe06340788f4e805b0724552898b17ea01dc02c8be909f227fc030810b012a031406580c1005608ec0c681ee804700b42de843100de007c0138d0f02ea11645fa898b0d5e00c45c9805706ea2edc02d82b317f61db46d0806300ee01645f484f913fe0184085809500da008c015406389b602a40fa873480b7009c0ba8459086201bc2de8031172600b45fa86af0c6a262c02d87330e5a13fa02dc7450b7a01bc013817508b210c45fa86af00ae00c44dc860d102e148a02bc02702ea1164218806f0b7a00c45c98bf50d5e262c016801f06821ea45fd815f154a015c2b080770d36034c26d83f903ea1db45db4057804e05d422c843100de16f40188b9306821ea45fd8bf5005a2fdc3f9874718061b6c3c0881903ea0dc47e48bb6806310c403785bd004e05d422c8bf50d5e007c01683210062047c6dd805700de1ea45fd8bf517ee1fcc38d874718062fcc3c0853b03e9015e687806f0ab215840b3807717aa033428589fe806318d4037898b11d20c941ba8587176e0bf45be831b063a0ecc1db86010cc500b62de843100de009c358908f17e9008e0c98a7e803f009c00f80630d963a4407680570062009c00f80630d9200b401184c90942041450f868b0536279202bc0310932009c00f80630d961b2431a802d0046010c26486a90f4a1ea430a86a7052e015c0768ce11b52128446881050a2e))))) (q (q (q (ReplayFast.packedGroup 6 0x1df457281750a4a156429d8077018e002c00480c30db6180c0cc8ff30e1612947a240c3808e05b417f813310ca21ac7af80c2804705b4023808721160684305842d019a034c068834100461504181803d0281034602380872116131406840d38cda021c023816d211608340cc40cd810e01dc0b68047033a422c25081bb01e2131c4d7900114c1031e24284890905030e043804701861794845846504ee3f62061cd410672011c0b6811f1fe60bc42e7831f1b4208d423540b982da011c0ce86db1fe60db42e790650ee21e1c21983a2810f03340438e90812b07140ec80ef016d014630c8050810f011c0b6802f04ee04fc04a80870db6011c13b816d03420ce408f82f105ee3fcc1b680cd0bfa3d7c4578a7b073e1dc46768f5b0ead021e05c8087008e26e426580d2817303347484087819a021c748408d893232da043c0cd011a18d4043816d008e0bfc08f809504460ce471181a104ee02e4176841507061b9406180c7149604040378a55028e05542c287d10a76296438e8a5282ab293425a84fb149d051e25080ed1a4e269a080c4bb149e01bc2cb8a550cb2140452b40c7808e3fc40b640c38342368451b81c10976165433440b9808e09dc0b68365063e095412b823302e2068407581bb02022692046c4cd010e010c06680950672011c0358633053e13840018499018e32d46b7827504ee231446687a50f4e00e466e8d1910c63ca405c864106da378c0e288c0810f010c06680871b760db430584cd1e52030c319829f112638a46ca8915011a32d2069c0d302e104fe1498170819b04fc0a385f7008e1de40b682ff08b6025403580cd118a05540438ff3196e183436785e509323b9c7d64155808e09e40b6836d0b9e35044548c5d074d051e0068095008e1b6c3018ff300d6173c44988971b2a374409e8cb7093232e4718413f801a26e204ac04702da3e6c04a412381921ad42e04095812a011c0918147137233bc7488499027e32da0a3ce91012a26e42648813024602f4367816d008e0bfc3bc85f7028e0554443804702da05c40e580ef088505560378d95123212147e98702829f183c35c85fb0c55052e3e085b8828f011c04a89b90246126465b80cd118905060ba831e827f231468c808e8247025400f8d87068218543dd80dd89ca396204ac04706e23ca47148915012a132c7414095808e0dc47948e29122a224c6ca86330542014c013860b099a32d469d808d8a1619d2023c08d001a011c835801f010e0d0401183ab076e361c08f809506fe01bc2a084e5105639542f085e90cd2169425a84bb0c390236023861520d6007c3dd854101b9011e0a08339024605b408f8deb06f204fc48b808d008e00344dc84c908b6204c2fb86cf017a17b40358631126a126405d84410d0205c421080ef052e02e20a0c123008e023400689b90992116c2fb86cf017a23cc42d8ece827f011c00689b908b6048c2fb86cf017a23c209dc085010609d40cb83d0825703ac4724123823e0c24846801f0eae1e2c38740e58f4a36da06dccbd1b420414852866909961824319829f0d5209d40e7867480af0c843904047817a015c02340bd8c0e183446440579b4202340728cbd017a1eb480780db0bde070c02b40bd997a26e405e810481b705b4017808d01da039465e87a51b4201bc19c8379201e11042f585ef084636dc46481d90d6a036c0cd8d4b0cd103963d2806f011a05b408f801f0f4e0ce41bc900f137233e42f583050602014407280e703b23252073c5bd00b9039631a8da103863e0c66e86650942127c35b8264808f01bc046816d008e007c80785eb119205c42de8e9100bb03bc264819b020e285c4d8805d02aa04a2023c08d02da039480780e719ba12d425d80db137232ac69784e3008e15dc2da81710396066c0948a3481cf403c65e810509960a8464789131a723bca072ccbd1b42023403585eb0bde232406d81050cd2429413a86a9053e202206dc08d00d605b42588cdd005e02f42708f2f02e212647658d09196902f60b68cdd005e03b425884c9008632f403590a104ea02144268da903f202dc14b829b038a1c12046c16d01ca007c046800d0c121eb465e80e7211600bc03481231226374405e85ef1a3e12c47658170817b0394046908b00d2048c4858d1902560db4486886901b605b408f88c705ee02f2091c7ad0c12323c7828cab03ed03f636d83090eae1c32073c00d0bea17842fe88c90d9e3f7a046c0e5003e03644dc860d01ca007c0b6908b162203f465e90a105020a1c07384a1093e11bc78c81750119039e0b689b90c1a422c58880fd01ce048a09bc6b5197a390c3308275038612c45888069010904d60f08194825b32f435a8826825718cc6fa40db81ca007c06c816d2116326c0738b1101fa048c06d8caa81fb003407e89b881b7039c64d908b01ca047c6d081230942127c0958b1101b504ae6d086cf01ca007c190833d065e38e472187ad1e0a3f7c48686f71e91036e00f8cbd0d9e343c0b3817102ea15840958e391c86131c7ef829d0dfa1bdc5b980db189904ae367824d1e32042c7ef86fd0dee28ba091d08b00d23684072801f197a05b4017806f00ee11942358563098a05c40b98175096200f43ae8ecb109a3adc74190a1050238e42378f1881cf326c072801f01cd041631a86b5214903f622d802f0d9e) (ReplayFast.packedGroup 6 0x38c50b85bd03b5009e011801f0f9a131c357804b0f4a009c0768666814f008c00f87cd098e1abc00184990c161e940378c3f0b7a05c4022809386d636544868092813f132c333404b80963a4204dc6df2009012e011801f001a1f32011c7bb01461eec3df80230136012c150802700ce073426580bf013e216a025c0230f7625ec30587a500961efa04dc0230f761efc3d280530c16012e26380a680471efc01187a50f7601bc272816d060e00fc580804b0226053443b8cf100fe40dc2b184c50a4a250429e407f80c632aa025c1191b361b6404d829d06da37da011c7bb02b601fc022804b0c16008c063836b00de139406040238f4a1efc3dd815b098e182c0114047808e040a03fc7bf02b61eec3d2800100fe0bf408886d10c160dd416e88a111da131c64741559a1e01b4023849a80971eec0ad87bf0096000475380011142272403f404b8f7e1eec0ad87a5021e012c0aa902282b7139429e815980de32ac2b1405f8646017c437404b86421efc19187bd1b0e395c3dd84cd0542073403787a502b223346ca8863121a012c33b84e10a1a2af20acc4cd09ca01bc3058cb5018201e20aac4cd054233c44768841196a19dc285804a829701bc2728826828f24c4381414185fa0cec28d410d821a044c828413f80de1dc43b987bf202104f60358e36826b113c30a87cd0ab21b82093c06b053e1b32090cd951232121408fc5d70e05037681b84c5004e044c06e832102ee37b46bf8eea81bb392465884671f8a40dc06e80d91ee214f206ed0371962119c72480dd09623f1426280270f9a363c47e81771b523baa06ec5e50bc21efc06e4101893204040b680b180020bf41a385410b3a1b440298f830bee02ec48b80b10f9a03647184101868e15042ce817100de014c073816c81b3178446e40c3812e007c06c40b9801a32ba04bc0c300fe014c30d801f0a7a331c43f80551a4501fe00f80c300fe021c0068d5e80ff025c06186d5010e02e403f807681a3007c51e40b986ea19b424c80c30a8200fc05c8525012e007c0438a3d0646044431f88a11146380c6788d47090639fc0ab85d7038a09e44278e4f01ea038a05cc525012e007c061874b0a823be41b78557022623a403b84c51fc621dc4398cf11a9e3acc03c4097810e025c4628d191d41025e05c8096819b00bc033883a812f030c22d808706ea3a844498e1901a2025c06640d1803e357c29286d50e96002c1908027015a175c2cc8470815b120c0568484819b044400f80c30daa1d2c00583211abe149401380871e12175c241849919dd030e04380c302223c2c05c80c30222021c1ba9071114233c47af80cd1956021c061811106ea41c44508cf1064a1b4c2a880d10222213a068c0d10a76021c06180b902220dd483888a119e2007c3ab8d0f1ebe033433686030e8622a401c8d5d095e336474c810081a3021c06180b902220dd483888a119e2007c3ab8d0f1ebe033433686030e8622a40b88f5700da0344080cced0f1609e484e40d19aba00e40378f150c2205640a540cd995e15446778f5702e1030e0b68113003e180c68a8cbb0ac23be41b790711142380c19280870c6234f437340b9801a021e00f8787010e228406880c3020202e43698325019904061ba80c281a717f43ce403f807e011466340d1803e1d5a066c12705b102a63ab809d99da1c3c24a86da810f007c3c385fd0eae1e7470180871c4a3a42043c375003e1d5c0378e030f0e17f468886b50c6a363413a88310f4a1eec716842b0da60c9404389b90c2e136466986a11a9e0a5c45a8408810f380c1ba801f0f0e17f468882751c5a01bc3ab8d8d0f6e1f043dd86b510623abc31a8cf10aa2021c1de870e810f048400f806f0eae1e1c4188c75070e02a403684c1013a12e40438584815310ac054816a8183126476d40b9803e3642043c11d026901c60cd8080808f003466e40239b2a2434647400b8c2a1eec72c400182da0004038804704ee0684011800b06e20bfc0438171085a03c43ea408780d201c6043908a8047021c0b6802f2115002e0438ae502da011c0b8819d0efa150465680230a4a000417f89b900e22314063800b0012422c099827701e21074435407182da011c0438171033a000417f8f0f10ce04cc845800f04ee03c40404001810e011c0b6811f0db601c419c877d05e205c42ac82f7033a00044628d1910ce22ac05c4001810e01c43be852502e2008c09e80bd1372033400080c680e3011c00f83710eae030c13c80d100e2034c21680c081a7034c023808704f205b45338cd881a7021c02385cb02d903060b68047033a1b6c043908b0c0608147e080c080e312c403840d1803e1d5c037866d0ac6011c0b680c30cda05c4216819d111209e41b886db023e058c17882f7073e22bc7af820519dd030e00f89388047008c24980870efa014c05e8cab01a201da011c02302da011c06982ff018623144338f0f1a32021c5728171033a422c0178133001e04042f2846504ee12c41024101808e3fcc1b68cf681a7030c46288ab10ce3464043804702da047c36d802306721df417881710ab20bdc0ce80b98172003c7304023804605c2066c16d008e067436d8087023e0ce43be82f10a4a156417b80c700160024099886510d2350445680b88187182c043804702da047c84585a5005e06840b880230446)) (q (ReplayFast.packedGroup 6 0x11aa001c025000218cc369811d197a000c6d08069005e0384049801b05fa04440b8819b040a11b443584b11ebe06d2049c0010126131c17e80271a1e00240f2813710de0c8406f855702cd04de01780010222024c30588a1114633c44368c9f20a634d2070c009088201bc049860b00021264070832120ae037a070c6d30222116c43788a1114a20fc49684790e521c943d28e1a81bf009c03b80931a1e00240f2816702e214ec0704003800218cc369811d004a2c4465e80090882024c263802f022201a4037860b08b6009c0f285fd0eae024441586a90d7a1e943e28671121a244c70c88f51ba200c420584170e1e000c2588313094204dc23640258126131c0178001022201a4319860b08b61e9c23d890d1226238c41d8ea3004a40b423c8c7f02e10096049845b0c66000430586d308f6243447a85f5122637447518069022200bc41d88e31b2a131c0138d0f001207940b2801b004a11ac23684990cda12c423f80df036a08820b2c7a70126131c3058165193e31fc69a416580021b4c049860b004e343c00481e5093211e403b872908160c842d6816682ab01cc79b413783ea1b0a049c16d004e055400686330002014c36980271a1e00240f2811d1192124c2f085e90c2632ac0498cbd08d6006c01e803302ce31c4140903a8127000400688c91956024c17e81f7005e044431980531e6224340b8886920a5024e000809302e1048e0da8f110a21047608882f9020b34f4023c3731e8d009e051806b053e009c24c80ed008e237c65a40479956009e013804681b71d340ae402782da019c0048003098a000400684e100a618cc14f86d30c12041403788c90a7e009c65e844101b6138c3e28db70d521afc33a82b512163f540d1402789c2232430985e90bc2000402986d3020a182414f8633005e044403384c500121e9c79886af004e2434404886904ea047417e905302e104760068785051e19a438c88fb094a068c27140db894a12ac06d40e581ca19ea082c11105f20dcc7a3882c80234284082818704ea337414b806904d500260b6800106ea01bc04b801f137a22847018cf10022008c029854109ca05741a4811d0012061c35a8f0702450026712852f0c16131c7c1800909321202091c023012e0bf41ba801f030e1ad47cf812d019e3e641c3820913e104760088541003e13940ae83210002008c04b8375137a2284701811100de07c44278ea1001a01b401c8d0f1e2e24cc2f886df1e2a268408e81652086136c2dc40118002044404b80bd0022116c0b78e91000201bc04b8375137a228400882070c6a007c35a8f5f05fa00bc0348da1026e06847cc8387024608265bc850d16f5081e4768f04802302f4000809706ea26f445088ed1c0607c44dc8e250a5e0a74319892b002209b42ef864308c50816099802f1d21080e31a86b51dc508060358842800f36d46548ca70402001c01782030bee23c2101c041197612646908cab1975080602080670402043c08986310c9e17dc53942019f7e193c2ee8832812717ac2f48f8300d232ec01785fd033603c4100886b1ebe06d404084b104ea09dc0494201822217f453e85bf0f0907fe08887710f0a06841b982f904ee35520fdc60d06b61b020fac2a9054609920f9c19703420de41ea41f18da2025a021c043016907be02184c9090907ae79e872083bf03b40f640b5822200bc033845b016a033479288a310ba0a5c4de886f016e0db40ef41e98a7a186c6c3816902c2007c27241e7898a132c7cf41e1803e0a5c150818680f3182c03c84e50a4a05720efc1c5064210a20dfc87b037d015600f805309ca331c29e80551a4605720ebc1890646044c4518d4703ad077629281be813319b404c41d986e625a20ebc54f02d9025604a81e483ab010449341d38da626220d7c1af036d07460218fba80b7023c02d40e780de039a0e7c4bf1979072e17f8f848393116c3ed41c183422e1a0dfcfe302d906ee0208eec836b00bc76540fd8f1603f20acc80d055d02463c58090802718243d68c8f0c66243447a8013113e000447188f706521c843a2852508b605620d8c3750b15069e75d809680eb01d436a419381da0e520c8c60d2011063e8058096831b1e0c04b418b864e36f20c4cd2d012d052e011814a829f127c0a7407d898a01f20c3c6351079061626589088307008c2ff417f98f60c1a0bcc3731a8905ae6c38c7282d3008c3704163804639620b0c0230e71036601180d880a30d0c028415f804642a2092c1251da90576011873c82b722b41d0409f813e056c1b2827700023e642fe81a1005e0c6401e863300d2407c40d409f813e056e30a80231b763e6436a858720f60cd43a78e58813f027c0d0802f01da106a04fc2f700d225ec025c10f034200bc8318ddc804f24dc14f8da48047009c029804b0046007c3e687a512f600fc04f41039b4212ec659409f8d5e03b404f40c1862a11c2053cd870676046417840938f0a19a2013c023003e1f34025802701e21abc3d280c1012605c2013c0270046007c3e687cf09ba15ac26386af0c16116c02587a5014e16f40b88045012612641f283c881270114263860b0125029e05380c18932008c00f87cd001a368401387cf07e1029e011801f0f9a131c357860b0f4a255428b40278046007c3e684c70096000c053839305860b3c0378027072a) (q (ReplayFast.packedGroup 6 0x1400681b3087e05f4042808301e610fc13f82a501fe1aec16840838002007400186310bee1b3c020810f0e8e1ac4041864711fa240471889190bf61c0c098812f039611444ac827f0d9502160be843f00de1dc43b986811b6e20ac35d875f1101001600682ab0009020e2fb86cf0e8e1ac4686870080e7222400e40719cde39ec38e880680af18346ce40318002007400485f70d9e0034020810f05fe1de413c88891bbe23f44808de51a8224640ac8dfd0b9e1c0c3a28747009a1a0429281531cde0c843e940098002007400180410c62015c24c866d0f12180c01c85ab0a5a132423688c51b6a15840ea84b11a9e346447f88d1013a1dc4004827504f200c40d9843f0a2605ec6bb908c801300340044057800633ba018c6a90d62024200ece91000701bc01780ed000600c400e8053896601462fb80670c6209ec0428ccf000e241c327864b0ee21dcc35486811c65001e0008ccf120e21343bc827d000d007600e8cab00a100760008067003901466d080310c2e01440008c790082019c07680030062185c0298da10d9e00bc26289d5087e015c4268917010a020c13a81971c86072c3a380710ba61c0c3b8846b07ae0f6c01e80d506f101c6000804100ce03b4001803100a613144ea843f005e015c426808504ea020c0cb81cb1b4218d423b81d310b6388c1bc80b70be604ec0e282e51ad9015e00084c50082019c07680030062014c367802f021e3d0c3a18da908a2338405b85d9052e0714101874700ae01761b689bd06f1015e2128d6d0f4a015a029c0010d9e00bc08782ff034209dc6e980810ba6177442688511a82246413782971dfe080a018c00101da019c017804100de043c30484cb001a0a7c3198ce11f1204f443186a90d5e09dc48a8cbd08820392001c0010006019c00e8caa8007000407680670082000c00084b3005e043c318827b1ff602142e9884d199e180c3a189070c9e192c3b886b10151000e00080670006007626481fa8007000c2fe80310c2e0074028cd01071d007600086170c6a17f426284d5099e066423584b10976006c00c801d13aa06a476f4031800203b4033802f0082043c265800d00060a7c3198f890d521abc04840278a620492012c30903e60efc1e9400982b23854326400381da000c3698026800700040178041021e06846e9841b08b63fda000c0090006009400083470c2a15040b6815d03061584058400182da01440018009004a01b468e84d90c1a0004369845b098a3d7407a80e903ca00c402984990cda17dc35582fd0ee61d1c2de86b10e06145c751891c80a701440018009004a01b468e84d90c1a0004369845b098a3d7407a80e903ca00c44448cef0d560bf405d85bd0d6228c448d405182da014400480030c2a15040c18101006217dc00086d1068e05743a287150ee605c402981410e06246c26480ef0b7a1ac446b851680a305b400086d3004a00c40018009137202f422d803900d613240b880ef00a2126404688c5119a36d443188d103f20a5c47990730bea19b42368e151ab5014600086d3017a01440b880ef000626e4264800900d6116c4098111004a00c450a8cef0bda0bf404a81f9052e18c44788201122e323405d83210d021104213405180021b4c0188ce3028900960b6800900ba0094018802f017a12cc0b880f1000626e422d80010da601740048071124617dc2fa806900a23d5c4268d410c6237ec667890710a221a40cd8111055e05cc09982f700e619b42b08e15106e3c7a039c0310bee0174001800900ee41fc0cc84d30032130c7ae87950b26042c21e83d480e30004088803105f206841b98f69019101760b68003102601444dc845b00020444066885102e200bc03380eb00e1014613d80319d2205b40188009068e15040ae871502e216f4037805300ba2bf400d85611c7d00de13b8e16806305b474880030012000403789b90062024c02886810d6a00dc223878d1b6e1dc405a4051800600240188093055e07946d0863500a203e406f8d1d00ee038c03984a1093e03840b881751ee6042a070c0f900020bf4037879302e2066c2de810b0252095412c831d14a9037e018809301f2000c00482af03ca01a426280e101be1264250849f024612c40b885bd01cd048e6d080030c6a00240288669214a0b24143866b1c7231c421d842681f31dd405a40e1898a00c40498da1000626e4034802f0c6a00243b880b501be1264250849f01c205c4078819b0b7a039c45d84b1109a19942368db505020a1c00d847f1195039e078812281c3000c0048da10d6e195c236801902e2042c7ae40df8062024c3a38003001236846b88f5d08d600cc06f81710216096412e876081bf3684235803d00020bf40378009000601447d580f902ea16f418e8b8a816b000417e8373034209dc4de889b074d024e00189b9000200240768813099202d434080e702e100c600086d3000618d400480510bfa07fc04981e5055e038433684a1093e064c3618027006238e4331909301bd038600081ff0bfa000c31a800900a2066423584b1007a00cc7b1803101be198c71c87591f55037e004800300a21adc35982648127000c4dc845b017a000408888131d5603344628851011a07bc0cc84b1025634d2013c02f0222217a001c00d1d2205b40048027000600961a38541210a057406c801b0ac2) (ReplayFast.packedGroup 6 0x21ec462845b003241cc71e8d64800f00c401680030042009447c8007000200643698ffc804b00040108007039a006400180ed0966009408c8d9b007a041c0de89c3196232ac77883c8804b00040768007039a0ca41a7803d020e06f44dd40218002001c0e68041003200f4077806b053640fc04740078062001c016401382261b4c71a40078006001c00988f9000e000c012801d000200643bc806b0bee000c01a84c519563ef46ef88fd1b52009a009c001004a1b3c00380410062000c1938033002640dc0bb81c70036155c837401b800206dc01a80211089004e0008031006601ac0018007036e0c9c01286cf006a131400985250035004e0018012806700041938113004a205400c4025800629cc0008003194a001c01a803100321b4c0129037006606dc18a81430aae0dea01ec00302ed00ce00081130065009600081130062000c2628cab00d60094009c01302ed00ce1b98ce305bd004e00081c701de00ca003ccab0032000c07684b3002639242f2803d0e2e05dc003819f019100f60008003006240dc26280131fb60f242c98cb10d9e03b4033832700361494644803280370004020906f0042006c0bb4033800201040324031801a006200dc1c710890066000800300320ca400d80450a5a183405681bf11990076655903680330004001801d0032006c2a888c51e1e00c415786b50d02268c0378cb11c923a442368ce90ac212c413b8f591e4100c60518001007a126400180310d9e00cc00e801b0aa2231422d8cc3196217d43198cf1125236d44688d190a5a01a4263846d096212d4024804f0e4a31ec13b826f1b320db402b404f8de21bdc629804f1871015e14b87250e3e0c843d2866f0852144c07881da8093000401886cf0066007400d8551118a116c66185f5000632c423684b5007a14b42b084c700d218cc67889291a32006465e86570cbe09dc13780490dee2c64590804f8b5a413a024c71f0cde2ca201ec001000600c43678033003a006c2a888c508b63ed2019c019003a181c30482af040500c6001852b00320074001803109163e02018c0190002000c04587571d1a3be200cc001000600640188747195614b42b0806f02ee16f42ab8c588063000400c85fd093200740018cab0aa2158446280cb1a9e06441aa809c803b00747484027837605da012c001000640dc2628ca50a4a41bc0bb81bb1afe0f7200ec00100d6000c076801b0a5a18342648c8903a1006e655801980063f12009ccbb0007000408780030026031400c40138002006c001801908b618342a888c520e6000400e80190a5a011400d80390006003415780130ac21544466887b112a36d446888c511fe353c24c866d0c06038c70a809d08da03a407a8771096214642de8e3d0c6203f413c864c803b000400184e70031006e00080030032116c0228551118a11dc74840199956004e0008003021e006400980c50171004e7c180010032021c3678329000601dc2628cad021e00bc03481fb195e1eb47418013121a238c43487210dee1be409c40198002000c656801900360034657845b0aa21bcc462401b9f0600660008003003200342738cae803300040018077098a32b403481fb195e134426b801d004a00c42208cbd003218dc6d08d71007a0cb400d846b0066060200dcda108d6119400d84bb0352009c2c2403d800236841bc8633005e01dc087803d0336012442888690266415c6f54049833603c4034802f036a0204258882504ea006c4928668807b00041bc84c500de043c0ed8423083e1e9414b80cf0cf608ac79c890d032e371c4348deb026500660008031004a0074367800300ee131403481fb064e0bf42af886f114a24b46d080010006076c1938cbd088232b403b810f08d6119400d8019007a00cc25d81a900921d143af875d18b607ac0fa85250f4a40f4213853f06a10126037804d105614c43dc8a4880630004012801d0d9e000c03b84c500d207ec6578633195a1d1c79887a7121a238c81687210a4a0c84193903d0bc217ac82b9090804b000400e800300ee131403481fb195e18cc027802f021e068417f8ee504ee0684034802f10a2224c040826f01d203c414b8da11ae2397200ec001000601dc262806903f632bc3198cad00de17f401287570f0e0124220809101fa007441586a90f4a19c44868e1911c600c2024c0010f0e1d5c74680d2804b000413485fd000601dc262806903f632bc319802f195a3cc43d3890d122638644718dd1036a00243c2843f003a00c41bc80248063000436984910e521c8417b85250e8a01d4386401d80020c8419386db1a0d0026034802f034209dc044400380d60004001810f001212644878caa8013000400181cd06520104037829b001221dc42080bf03da13cc27b8b951da22d32004c0010142000a002cde70001000e0358001003a01040048003195616ac22d860d1e69000e000801d001217dc36780410c62000c22d852d0992015a001c001003a00243188073006217dc006808300fa01240018005088201c43af818080e30034340806f009a20bc29286a911b23842002c001003a17dc3a386b10b7a191c47e89031bca250c0384003803a0034041807d009200240018031000a01bc3b887730d02053c2208e311b6e20ac30286bb204901f6000906f00fa14940ea40838006007400480730062)))) (q (q (ReplayFast.packedGroup 6 0xc8476c40058002005c0e68013021e0104266800503f900660008019002e043c02f40198012000c06880178002002400180130082005c0a084c900323a442fb813f001a185431880331e06113c0b488890e8a139429286b102423d2a019c0010082004c00b84c900323a443188039006615840018009000e12640068615027e17dc037803711fa00b42f2846d0962191c35486b1160d00de0018db50e8611fc437832102b900ce0048003002e1b4400c8e910c6204fc2fb814100661d1427287030d62246c48188890c8d00ce00080030082005c00c8e91001a1854018c03908d617940164019802e01bc01780ed0032003402940198002001c00180130992005c0768043005e116c087804110b236ea00bc0090006000400989210daa1d3400b847105ee132400686150166060c29282250aae33ba00bc009061200c2009c00303d2015400480030032331c00b81e900261b4417e853d19563e0c2fb813f08d6013406c8745064235cc381401980320004001802f198e005c29e801300de03b46558825030a275401980511c7d00ce0008007001203b4017806700de043c020800d053e18cc7c486a90d5e1e32018c009000640aa016c0010006043c0b18025064211f2007c0070002108421283211c550026001800f006e09e41b8802d196200c408c8a730ef217dc6e48177085a002443988ab035e34dc1d040098006003c0168031003e13940048d8700160c840ee8f168063000c000802d001e00fc0eb402d801e00b41b8803704f200f43bc85f705fe00c40368039006621dc43989031156377c1d384b1038100ce00180010076003c00f84e50012361c087803f006500f600180070076003c00f84e50012361c005833f029e00b4238803119de19b42508cdb054e1aec351403b80060004087800f007e01bc0168371006e09e40c4809706460bec0c688a30e861de46a388a9029a0e9c1d081c5032e068421580f5045500c60078371006e06840179002805b000401b800f008207340168030806f000400380030012003c00f80870d6a36ec1b8818905f622843a18e03115200443b8806f09ca20bc2158e9104ee0e82018c0030002003c0f4811303120c8c6a6402d8992016200cc00300aa07a2004c00d00123a42002c0010006133400f8d7d1b2a01e419080048013003400180010032003c64c88931b2a002403181e88047077c00040098002000c0078c99112e37444498d950032002463e803f06d607a200cc00f0046025a007c003001e0064018802d0c2a09e40bc803b0676113c053816903d23c0c40f874509ca0bdc0bb8525142a1de401b843302b500ee000800700de006413c8631022600ec2fb877905f61b4468981d911421d0c2158903122e192438186a90e8a02bc417403b800600b430a8183007600c42ab9036807700c42454037800201146ca8919023e02b2019c615004900c60018007005a18540198169089e361c62b8031001e00e400c8f0309ca14e429984671c621e6c82185e3070a1dba019c0010006006401887790282043c00783731a261d0c03788a9006609e40ec83a70856065c0ce80f503b608aa019c0010062043c68988a11c0637f400c4031800600b40078603006200cc22740318006000401686d5021e0dcc17c803f0e9a00c2019c5611c6100c600180010c2a062c0128d5105ad00b60068018804b000c000816302c20c8443a40199d22003e0018019026a0004001803f003207a400780a7061a09dc08c8d870676360430588931a82365445480ad0a4a21543ba8d0314f5006601282fb0da2006400081130c62041200cc0010006009436882fb0032044c007806904ee0dcc16e88a10e86380c4548037052e061c3ba8d03074d009600180190c2a003c36a80250e9a058c19a8cbb0c0600ec238866d0942127c3858317098618f477e40258002000c00c86150226003c2fe8373007e02cc0098183130a149417b82d71142380c6788f6d0baa02b200cc01900470bec36880010226011c7494019801a0062010c0070c9e192c3b88f6e8033000c00086d5001e3a4c4498d950e9a41943c0807f1981003e0018001005e003c13e8023004205043bc8025089e00643a28069039212cc7044021801e06840128021005a21aa010c001005e043c09982f7004100b67af84b30011009600780ab10ca35042c74023801a003a010c00306761b540b582f106da03ec25886228027000c30d853d0305003e001800f002636ec001800100d200bc08783730da226f408e88a10bba00fc41f40138006003c6a186d5061e004c19d809f05e1004e00182f904ee161c116828d0a4e258a007c003000201a400780130282012c00cc00303d1004e0008003001e0cec034802f021e004c22d804506b6182c73688c5018e149406d4013800617f436a800f18ae186c0b48ccb0a8a150c31c809f0f221c4a007c0010342043c74982f9112621a410240078046000e00080030032001c22d80450a5a183405688c520e6004c00780c2802700040018021001f00040018007008a14b430680ad001e0ca4466887b1fc5003e0008003000e0114296860d015a231422d801920e600040018007008a14b430680ad119a21ec4628d190032329400780010006001c022852d0c1a02b44628d4f0025003e2e385cf001e054a010c007008a14b430680ad119a) (ReplayFast.packedGroup 5 0x3c00b861519de155c0c1400f80120014003800312f6116c008801b10f2005c13d86310966004c09f85f70da2193c47e89051a8223c47518df9036203c400784e50b7a1ac428c84730a29003e00080090006001400e8011002e18c4034827b003612cc00985f7027e193c47e8d411bf637941578615007e04340078025087a11042f78cc5147d007600080030012004400b8631003612cc13d80130bee04fc32788fd1bca185401f810d1c921794012401380061d34009401b800600040048007000a25ec22d803f002204340178017055e09ec3188069002a072444b884d1bf63d5c2e14017801a00467488009000a000c00880191be632c46d0810308da12d400d8fcb09b6046c00b401b800600140008009000e004400d80f11962368423684b11f8a12644bd835f0d521abc674401b802205da00cc0050012045c0d581e302a900467488003000a0024003800100320abc4bd810d1fde21ac450801d0282004400d401d8012000c49040199d22000c0028009000e00044bd84c70c1618cc22d803f021a3fbc23b886b1142231448580c7124214940a08011003216743578675052e006e2e1819b04090066001832110de0cea008c00900b90016000801b0536008c077800500d607b2002c0030022001400c801a8023000400480030036073400f8005002206dc02081c31f0632f40f38cdd2142029421b812700c21afc0848c768037001c0048003000a004401a806b00de00cc00e844109ca1ed4417882b0c621aa400d802710ba216c6ca88ff039e12c47de88eb08da126423f815e8037001c00180010012001443c801d088201bc272882b0f161b440198615002201042648cc70a7a05dc57c81c700350076002803b098a132400e403b800a004474886b1190e01ac01a80271b52234401185bd0a2a145c24c8fbc806700440514023800a05da008c0030076019c00280110536016c69280228023002400180330076007c03381e1197a008c42d8d190532004201dc0010012000c03380410066185401d84b304f600f424c8cab0992009c42e885b1b2a23fc240847f195204fc0c1403d80020024001803b000a21e481b80dd0daa026201dc007000600cc30a80ed00ce001431a803b206e3f0c65184990d520a5c6588da1195611b426481f9096236a4817403b800e002400280ed00ce13140138da911a232c47e28da108da126425885110a261aa47b38ce8806700040028041001a132c14f8ce110ba3f146ca807e804f000400280268033349402d401781361612009c00300121b54060400580060004020810f0026005c00f81cd09ca132400280191b0e3c5c0058d310a4a)) (q (ReplayFast.packedGroup 4 0x239a00dc11300f500660028001001e00240018011007e25ec2728149003205fc580804d0a4a05446d680c680330014004800f0002000c008897b08b6052401f8077098a003465e8f83053a18cc23b814b1216239a00bc003000a0004087897b08b600fc01790868027003c00480c28023007c007c0110ac2002400280010006004400d887900261b4400781b7006a006400b8615007e007425b845f0046136c6b38eb502c21494299884b00520692011c0050006003c00e84bd096e006c00c8017055e328c08a863b1a51007600180110036003c01a846d0aae057a008c00700060024002801b10f2004c36880110bee04fc00b82af001e06dc01a86311c923ef42fd89a30d52191c4808919003a1d1427281470d9609fc07b8434803b0004003800300120014008800f0c62005c157801b006a3ef4009813f0bee39244d186a90c8e23f46f285e50c2a00fc08680248037006c2b08001001200140018013002e006c7818499002217dc09f800f00720abc30a863112f600fc01685ef0bca28fc65186a9098a00dc47e84868037000400480050006004400985f7027e050400b86150c6225ec01f8077098a006c3a284e50d62007432389011232048438185250da205a200ec8890021006e0008003002e004c0078615007e00c422740138006) (q (ReplayFast.packedGroup 3 0x1c6c38f170a6614e43bf8e2300ee06e426985851b8e06b41bf802b01ae0652005c0110006007c006801d0046006c000800f004a001c6c3800b06423c5c2928631021e00bc00b8fef00d221dc00a8157112e0fe46fc4007801e000400e8007003e01bc008800900260014012802706ea0c8c0c7886f089a2284417882b1c06240c35487711bf201b401c8820804f00942fb8012804b007c004806f000e0044006812c8047116c00e401f80060044272401d800600144bd401b8002000c01f40198002003c00d8012801b00040028009001e000c008897b0c1600fc00c8499001a131c1b58cbd1b2a0a74319814b121a) (ReplayFast.packedGroup 2 0x40018009000a23e2000c00b0002001c00d81131a9a0062001c00f0002000c004801f00220034013806f004a001413d81a71b0e092c7db8d4111fa12cc010400d8c620092005c00500022c040074007800a0004004817f001d0016001800d0022001c6c38f170aae0044001800d00120014005803900da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok530008 : (runProg 6 (evenMask 217) (s530008,get4 s530008 0) p530008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [18, 17] (by decide))
  have Z1008 := (m.upC 19 1 [18, 23] (by decide))
  have Z1009 := (m.upC 19 1 [18, 27] (by decide))
  have Z1010 := (m.upC 19 1 [18, 3] (by decide))
  have Z1011 := (m.upC 19 1 [18, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 23] (by decide))
  have Z1014 := (m.upC 19 1 [17, 3] (by decide))
  have Z1016 := (m.upC 19 1 [23, 27] (by decide))
  have Z1017 := (m.upC 19 1 [23, 3] (by decide))
  have Z1018 := (m.upC 19 1 [23, 51] (by decide))
  have Z1019 := (m.upC 19 1 [27, 3] (by decide))
  have Z1020 := (m.upC 19 1 [27, 51] (by decide))
  have Z1021 := (m.upC 19 1 [3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [18, 17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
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
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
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
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5876 := (m.poolC false [10] [] 0 0 (by decide))
  have Z5877 := (m.poolC false [15] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [24] [] 0 0 (by decide))
  have Z5880 := (m.poolC false [29] [] 0 0 (by decide))
  have Z5881 := (m.poolC false [30] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [33] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [34] [] 0 0 (by decide))
  have Z5885 := (m.poolC false [43] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [53] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [54] [] 0 0 (by decide))
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h21 h34 h40 h44 h76 h106
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := Z989
  have u84 := Z990
  have u85 := (R u21 Z1023 21)
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u98 := (R Z5882 u34 34)
  have u108 := (R Z5885 u44 44)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s530008 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3282,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z791,Z4855,Z791,Z791⟩,⟨Z1571,Z5749,Z1571,Z1571⟩,(R u113 Z2555 113)⟩,⟨⟨Z268,Z3467,Z268,Z268⟩,⟨Z1117,Z5199,Z1117,Z1117⟩,⟨Z1788,Z5886,Z1788,Z1788⟩,Z2817⟩,⟨⟨Z400,Z3813,Z400,Z400⟩,⟨Z1315,Z5369,Z1315,Z1315⟩,(R u40 Z2044 40),Z2967⟩,⟨⟨(R u76 Z612 76),Z4450,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1480,Z5546,Z1480,Z1480⟩,(R u109 Z2326 109),Z3189⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3306,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z814 76),Z4894,(R u76 Z814 76),(R u76 Z814 76)⟩,⟨Z1601,Z5792,Z1601,Z1601⟩,Z2626⟩,⟨⟨Z295,Z3559,Z295,Z295⟩,⟨Z1149,Z5260,Z1149,Z1149⟩,(R u108 (R u98 Z1859 98) 108),Z2836⟩,⟨⟨(R u65 Z447 65),Z3850,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,(R Z5397 u106 106),Z1341,Z1341⟩,(R (R Z2133 u97 97) u106 106),Z3021⟩,⟨⟨Z688,Z4727,Z688,Z688⟩,⟨Z1522,Z5628,Z1522,Z1522⟩,(R u45 Z2394 45),Z3209⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3324,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z969 84),Z5086,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1636,Z5829,Z1636,Z1636⟩,Z2736⟩,⟨⟨Z328,Z3620,Z328,Z328⟩,⟨(R u84 Z1214 84),Z5289,(R u84 Z1214 84),(R u84 Z1214 84)⟩,Z1970,(R Z2887 u104 104)⟩,⟨⟨(R u76 Z497 76),Z3888,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1383,Z5459,Z1383,Z1383⟩,(R u108 Z2225 108),Z3050⟩,⟨⟨Z722,Z4774,Z722,Z722⟩,⟨Z1539,Z5679,Z1539,Z1539⟩,(R u108 Z2467 108),Z3245⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3388,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1020 84),Z5140,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u98 Z1751 98),Z5864,(R u98 Z1751 98),(R u98 Z1751 98)⟩,Z2781⟩,⟨⟨Z349,Z3716,Z349,Z349⟩,⟨Z1262,Z5325,Z1262,Z1262⟩,(R Z2026 u104 104),(R u113 Z2934 113)⟩,⟨⟨(R u76 Z545 76),Z4239,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u84 Z1429 84),Z5486,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u108 (R u76 Z2288 76) 108),Z3100⟩,⟨⟨Z761,Z4801,Z761,Z761⟩,⟨Z1555,Z5721,Z1555,Z1555⟩,(R u113 Z2506 113),Z3266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3286,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z799 u12 12),Z4864,(R Z799 u12 12),(R Z799 u12 12)⟩,⟨Z1575,Z5763,Z1575,Z1575⟩,(R u49 Z2586 49)⟩,⟨⟨Z272,Z3472,Z272,Z272⟩,⟨Z1121,Z5213,Z1121,Z1121⟩,⟨Z1798,Z5890,Z1798,Z1798⟩,Z2821⟩,⟨⟨(R Z404 u104 104),Z3818,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1321,Z5374,Z1321,Z1321⟩,(R u40 Z2048 40),Z2983⟩,⟨⟨(R u109 Z651 109),Z4523,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨(R Z1495 u85 85),Z5577,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u45 Z2333 45),Z3196⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3312,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z821 76),Z4898,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1605,Z5807,Z1605,Z1605⟩,(R u84 Z2673 84)⟩,⟨⟨Z299,Z3598,Z299,Z299⟩,⟨Z1172,Z5265,Z1172,Z1172⟩,(R u109 Z1906 109),Z2840⟩,⟨⟨Z459,Z3855,Z459,Z459⟩,⟨Z1360,Z5412,Z1360,Z1360⟩,Z2204,Z3025⟩,⟨⟨Z700,Z4756,Z700,Z700⟩,⟨Z1526,Z5646,Z1526,Z1526⟩,(R u109 Z2411 109),Z3218⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3328,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1000 20),Z5101,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1645,Z5833,Z1645,Z1645⟩,Z2756⟩,⟨⟨Z333,Z3647,Z333,Z333⟩,⟨(R u84 Z1221 84),Z5304,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u40 Z1984 40),(R Z2891 u104 104)⟩,⟨⟨Z530,Z3990,Z530,Z530⟩,⟨Z1387,Z5463,Z1387,Z1387⟩,Z2234,(R Z3077 u44 44)⟩,⟨⟨Z730,Z4782,Z730,Z730⟩,⟨Z1543,Z5699,Z1543,Z1543⟩,(R u108 Z2480 108),Z3250⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3415,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u21 Z1037 21),Z5161,(R u21 Z1037 21),(R u21 Z1037 21)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5868,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,Z2785⟩,⟨⟨Z353,Z3759,Z353,Z353⟩,⟨Z1273,Z5344,Z1273,Z1273⟩,(R u40 Z2032 40),Z2947⟩,⟨⟨(R u76 Z592 76),Z4271,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u84 Z1438 84),Z5501,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u109 Z2313 109),(R u109 Z3141 109)⟩,⟨⟨Z770,Z4809,Z770,Z770⟩,⟨Z1559,Z5727,Z1559,Z1559⟩,(R u113 Z2511 113),Z3270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3292,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z803 u12 12),Z4871,(R Z803 u12 12),(R Z803 u12 12)⟩,⟨Z1579,Z5779,Z1579,Z1579⟩,(R u113 Z2603 113)⟩,⟨⟨Z277,Z3519,Z277,Z277⟩,⟨(R Z1125 u85 85),Z5219,(R Z1125 u85 85),(R Z1125 u85 85)⟩,(R Z1813 u97 97),Z2828⟩,⟨⟨(R u1 Z414 1),Z3823,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1330,Z5384,Z1330,Z1330⟩,(R u40 Z2052 40),(R Z2996 u106 106)⟩,⟨⟨(R u109 Z660 109),Z4607,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1499 u85 85),Z5600,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u109 Z2363 109),Z3201⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3316,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5058,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1616,Z5813,Z1616,Z1616⟩,(R u49 (R u21 Z2688 21) 49)⟩,⟨⟨Z310,Z3603,Z310,Z310⟩,⟨(R Z1176 u85 85),Z5275,(R Z1176 u85 85),(R Z1176 u85 85)⟩,Z1924,(R u40 Z2854 40)⟩,⟨⟨Z479,Z3861,Z479,Z479⟩,⟨Z1371,Z5434,Z1371,Z1371⟩,(R u108 Z2217 108),Z3032⟩,⟨⟨Z709,Z4763,Z709,Z709⟩,⟨Z1530,Z5651,Z1530,Z1530⟩,(R u109 Z2421 109),Z3234⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3375,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1010 84),Z5107,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1653,Z5837,Z1653,Z1653⟩,Z2760⟩,⟨⟨Z341,Z3689,Z341,Z341⟩,⟨Z1232,Z5308,Z1232,Z1232⟩,Z2016,(R u49 Z2902 49)⟩,⟨⟨(R Z535 u12 12),Z4034,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1391,Z5472,Z1391,Z1391⟩,(R u108 Z2274 108),(R u108 Z3084 108)⟩,⟨⟨Z751,Z4789,Z751,Z751⟩,⟨Z1547,Z5708,Z1547,Z1547⟩,(R u49 Z2492 49),Z3257⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3422,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u21 (R Z1048 u17 17) 21),Z5169,(R u21 (R Z1048 u17 17) 21),(R u21 (R Z1048 u17 17) 21)⟩,⟨Z1770,Z5874,Z1770,Z1770⟩,Z2808⟩,⟨⟨(R u40 Z368 40),Z3765,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1285,Z5359,Z1285,Z1285⟩,(R u40 Z2036 40),Z2957⟩,⟨⟨(R u108 (R u76 Z598 76) 108),Z4335,(R u108 (R u76 Z598 76) 108),(R u108 (R u76 Z598 76) 108)⟩,⟨(R u21 Z1449 21),Z5505,(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R u109 Z2318 109),Z3158⟩,⟨⟨Z774,Z4814,Z774,Z774⟩,⟨Z1563,Z5731,Z1563,Z1563⟩,(R u113 Z2519 113),Z3274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3300,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z808 76),Z4879,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1596,Z5784,Z1596,Z1596⟩,(R u113 Z2614 113)⟩,⟨⟨Z288,Z3525,Z288,Z288⟩,⟨(R u21 Z1132 21),Z5242,(R u21 Z1132 21),(R u21 Z1132 21)⟩,Z1818,Z2832⟩,⟨⟨(R u65 Z440 65),Z3845,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1335,(R Z5390 u106 106),Z1335,Z1335⟩,(R u40 Z2056 40),Z3005⟩,⟨⟨Z676,Z4634,Z676,Z676⟩,⟨Z1517,Z5622,Z1517,Z1517⟩,(R u45 Z2383 45),Z3205⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3320,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z934,Z5077,Z934,Z934⟩,⟨Z1631,(R Z5821 u106 106),Z1631,Z1631⟩,(R u113 Z2713 113)⟩,⟨⟨Z323,Z3610,Z323,Z323⟩,⟨Z1180,Z5284,Z1180,Z1180⟩,Z1960,Z2871⟩,⟨⟨(R Z483 u12 12),Z3880,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1379,Z5443,Z1379,Z1379⟩,(R u108 Z2221 108),Z3046⟩,⟨⟨Z717,Z4770,Z717,Z717⟩,⟨Z1535,Z5659,Z1535,Z1535⟩,Z2433,Z3241⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3382,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1016 84),Z5114,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1657,Z5854,Z1657,Z1657⟩,Z2775⟩,⟨⟨Z345,Z3694,Z345,Z345⟩,⟨(R Z1257 u17 17),Z5318,(R Z1257 u17 17),(R Z1257 u17 17)⟩,Z2022,(R u113 Z2927 113)⟩,⟨⟨(R u76 Z539 76),Z4175,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u20 Z1403 20),Z5480,(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R u108 (R u76 Z2278 76) 108),(R u108 Z3092 108)⟩,⟨⟨Z756,Z4795,Z756,Z756⟩,⟨Z1551,Z5715,Z1551,Z1551⟩,(R u49 Z2497 49),Z3261⟩⟩,⟨⟨⟨Z249,Z3428,Z249,Z249⟩,⟨(R u21 Z1085 21),Z5188,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1774,Z5879,Z1774,Z1774⟩,Z2812⟩,⟨⟨Z384,Z3773,Z384,Z384⟩,⟨Z1294,Z5365,Z1294,Z1294⟩,(R u40 Z2040 40),Z2961⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4354,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1474,Z5527,Z1474,Z1474⟩,(R u109 Z2322 109),Z3176⟩,⟨⟨Z780,Z4845,Z780,Z780⟩,⟨Z1567,Z5745,Z1567,Z1567⟩,(R u113 Z2549 113),Z3278⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3283,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z792,Z4857,Z792,Z792⟩,⟨Z1572,Z5750,Z1572,Z1572⟩,(R u113 (R u98 Z2556 98) 113)⟩,⟨⟨Z269,Z3469,Z269,Z269⟩,⟨Z1118,Z5204,Z1118,Z1118⟩,⟨Z1789,Z5887,Z1789,Z1789⟩,Z2818⟩,⟨⟨(R Z401 u104 104),Z3814,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1318,Z5370,Z1318,Z1318⟩,(R u40 Z2045 40),Z2968⟩,⟨⟨(R u45 Z622 45),Z4458,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1485,Z5555,Z1485,Z1485⟩,(R u109 Z2327 109),Z3191⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3307,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z816 76),Z4895,(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1602,Z5793,Z1602,Z1602⟩,(R u20 Z2648 20)⟩,⟨⟨Z296,Z3560,Z296,Z296⟩,⟨Z1163,(R Z5261 u106 106),Z1163,Z1163⟩,Z1894,Z2837⟩,⟨⟨(R u65 Z449 65),Z3852,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1353,Z5408,Z1353,Z1353⟩,(R (R Z2157 u34 34) u44 44),Z3022⟩,⟨⟨Z689,Z4751,Z689,Z689⟩,⟨Z1523,Z5631,Z1523,Z1523⟩,(R u45 Z2395 45),Z3210⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3325,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z970 84),Z5091,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1639,Z5830,Z1639,Z1639⟩,Z2747⟩,⟨⟨Z330,Z3642,Z330,Z330⟩,⟨(R u84 Z1215 84),Z5290,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R Z1974 u104 104),Z2888⟩,⟨⟨(R Z510 u106 106),Z3890,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1384,Z5460,Z1384,Z1384⟩,Z2229,Z3051⟩,⟨⟨Z723,Z4775,Z723,Z723⟩,⟨Z1540,Z5682,Z1540,Z1540⟩,(R u108 Z2468 108),Z3246⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3390,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z1021 84),Z5143,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u98 Z1757 98),Z5865,(R u98 Z1757 98),(R u98 Z1757 98)⟩,Z2782⟩,⟨⟨Z350,Z3739,Z350,Z350⟩,⟨Z1264,Z5326,Z1264,Z1264⟩,(R Z2027 u104 104),(R u113 Z2937 113)⟩,⟨⟨(R u76 Z548 76),Z4258,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u84 Z1431 84),Z5487,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u108 (R Z2289 u106 106) 108),(R u45 Z3117 45)⟩,⟨⟨Z764,Z4802,Z764,Z764⟩,⟨Z1556,Z5722,Z1556,Z1556⟩,(R u113 Z2507 113),Z3267⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3288,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z800 u12 12),Z4867,(R Z800 u12 12),(R Z800 u12 12)⟩,⟨Z1576,Z5764,Z1576,Z1576⟩,(R u49 Z2587 49)⟩,⟨⟨Z273,Z3473,Z273,Z273⟩,⟨Z1122,Z5214,Z1122,Z1122⟩,Z1808,Z2822⟩,⟨⟨(R Z405 u104 104),Z3820,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1323,Z5377,Z1323,Z1323⟩,(R u40 Z2049 40),(R Z2993 u106 106)⟩,⟨⟨(R u109 Z654 109),Z4534,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1496,Z5578,Z1496,Z1496⟩,(R u109 Z2357 109),Z3197⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3313,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z827,Z4899,Z827,Z827⟩,⟨Z1606,Z5808,Z1606,Z1606⟩,Z2675⟩,⟨⟨Z300,Z3599,Z300,Z300⟩,⟨Z1173,Z5266,Z1173,Z1173⟩,(R u109 Z1911 109),Z2842⟩,⟨⟨Z466,Z3856,Z466,Z466⟩,⟨Z1363,Z5413,Z1363,Z1363⟩,Z2206,Z3026⟩,⟨⟨Z703,Z4758,Z703,Z703⟩,⟨Z1527,Z5647,Z1527,Z1527⟩,(R u109 Z2412 109),Z3220⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3337,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1007 84),Z5102,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1646,Z5834,Z1646,Z1646⟩,Z2757⟩,⟨⟨Z334,Z3649,Z334,Z334⟩,⟨(R u84 Z1225 84),Z5305,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u40 Z1987 40),(R Z2892 u104 104)⟩,⟨⟨Z531,Z3998,Z531,Z531⟩,⟨Z1388,Z5465,Z1388,Z1388⟩,Z2235,Z3079⟩,⟨⟨Z732,Z4784,Z732,Z732⟩,⟨Z1544,Z5701,Z1544,Z1544⟩,(R Z2485 u104 104),Z3254⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3417,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u21 (R Z1044 u17 17) 21),Z5163,(R u21 (R Z1044 u17 17) 21),(R u21 (R Z1044 u17 17) 21)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),Z5870,(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,Z2786⟩,⟨⟨Z355,Z3760,Z355,Z355⟩,⟨Z1280,Z5352,Z1280,Z1280⟩,(R u40 Z2033 40),Z2949⟩,⟨⟨(R u76 Z594 76),Z4322,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5502,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R u109 Z2315 109),(R u109 Z3143 109)⟩,⟨⟨Z771,Z4810,Z771,Z771⟩,⟨Z1560,Z5728,Z1560,Z1560⟩,(R u113 Z2512 113),Z3271⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3293,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z805,Z4872,Z805,Z805⟩,⟨Z1586,Z5780,Z1586,Z1586⟩,(R u113 Z2604 113)⟩,⟨⟨Z284,Z3521,Z284,Z284⟩,⟨(R Z1127 u85 85),Z5221,(R Z1127 u85 85),(R Z1127 u85 85)⟩,(R Z1814 u97 97),Z2829⟩,⟨⟨(R u1 Z420 1),Z3824,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1332,Z5385,Z1332,Z1332⟩,(R u40 Z2053 40),(R Z2997 u106 106)⟩,⟨⟨(R u109 Z663 109),Z4610,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1500,Z5603,Z1500,Z1500⟩,(R u109 Z2364 109),Z3202⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3317,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u84 Z920 84),Z5062,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1622,Z5814,Z1622,Z1622⟩,(R u49 (R u21 Z2694 21) 49)⟩,⟨⟨Z320,Z3604,Z320,Z320⟩,⟨(R Z1177 u85 85),Z5276,(R Z1177 u85 85),(R Z1177 u85 85)⟩,(R u40 Z1940 40),Z2867⟩,⟨⟨(R Z480 u12 12),Z3866,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1373,Z5435,Z1373,Z1373⟩,(R u108 Z2218 108),Z3034⟩,⟨⟨Z711,Z4764,Z711,Z711⟩,⟨Z1531,Z5652,Z1531,Z1531⟩,(R u109 Z2422 109),Z3236⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3376,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1011 84),Z5109,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1654,(R Z5841 u106 106),Z1654,Z1654⟩,Z2763⟩,⟨⟨Z342,Z3690,Z342,Z342⟩,⟨Z1235,Z5309,Z1235,Z1235⟩,Z2019,(R u49 Z2908 49)⟩,⟨⟨(R Z536 u12 12),Z4131,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1392,Z5476,Z1392,Z1392⟩,(R u108 (R u76 Z2275 76) 108),(R u108 Z3086 108)⟩,⟨⟨Z752,Z4790,Z752,Z752⟩,⟨Z1548,Z5709,Z1548,Z1548⟩,(R u49 Z2493 49),Z3258⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3424,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u21 (R Z1049 u17 17) 21),Z5179,(R u21 (R Z1049 u17 17) 21),(R u21 (R Z1049 u17 17) 21)⟩,⟨Z1771,Z5875,Z1771,Z1771⟩,Z2809⟩,⟨⟨Z380,Z3767,Z380,Z380⟩,⟨Z1286,Z5361,Z1286,Z1286⟩,(R u40 Z2037 40),Z2958⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4338,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u21 Z1452 21),Z5506,(R u21 Z1452 21),(R u21 Z1452 21)⟩,(R u109 Z2319 109),Z3169⟩,⟨⟨Z775,Z4830,Z775,Z775⟩,⟨Z1564,Z5738,Z1564,Z1564⟩,(R u113 (R Z2521 u97 97) 113),Z3275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3301,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z809 76),Z4880,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1597,Z5785,Z1597,Z1597⟩,(R u113 Z2615 113)⟩,⟨⟨Z289,Z3553,Z289,Z289⟩,⟨(R u21 Z1143 21),Z5243,(R u21 Z1143 21),(R u21 Z1143 21)⟩,(R u108 (R u98 Z1846 98) 108),Z2833⟩,⟨⟨(R u65 Z441 65),Z3847,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1337,Z5392,Z1337,Z1337⟩,(R u45 Z2084 45),Z3009⟩,⟨⟨Z682,Z4635,Z682,Z682⟩,⟨Z1518,Z5624,Z1518,Z1518⟩,(R u45 Z2385 45),Z3206⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3321,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z936,Z5079,Z936,Z936⟩,⟨Z1633,Z5824,Z1633,Z1633⟩,(R u113 Z2718 113)⟩,⟨⟨Z324,Z3613,Z324,Z324⟩,⟨(R Z1181 u85 85),Z5286,(R Z1181 u85 85),(R Z1181 u85 85)⟩,(R u98 Z1967 98),Z2875⟩,⟨⟨(R Z485 u12 12),Z3881,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1380,Z5450,Z1380,Z1380⟩,(R u108 Z2222 108),Z3047⟩,⟨⟨Z718,Z4771,Z718,Z718⟩,⟨Z1536,Z5662,Z1536,Z1536⟩,Z2435,Z3242⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3384,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1017 84),Z5116,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5856,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2777⟩,⟨⟨Z346,Z3696,Z346,Z346⟩,⟨(R Z1259 u17 17),Z5319,(R Z1259 u17 17),(R Z1259 u17 17)⟩,Z2023,(R u113 Z2928 113)⟩,⟨⟨(R u76 Z541 76),Z4195,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u84 Z1422 84),Z5483,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u108 Z2285 108),(R u108 Z3094 108)⟩,⟨⟨Z758,Z4796,Z758,Z758⟩,⟨Z1552,Z5716,Z1552,Z1552⟩,(R u49 Z2499 49),Z3262⟩⟩,⟨⟨⟨Z258,Z3430,Z258,Z258⟩,⟨(R u21 Z1086 21),Z5189,(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨Z1783,Z5880,Z1783,Z1783⟩,Z2813⟩,⟨⟨Z387,Z3774,Z387,Z387⟩,⟨Z1295,(R Z5366 u106 106),Z1295,Z1295⟩,(R u40 Z2041 40),Z2962⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4366,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1476,Z5528,Z1476,Z1476⟩,(R u109 Z2323 109),Z3185⟩,⟨⟨Z781,Z4850,Z781,Z781⟩,⟨Z1568,Z5746,Z1568,Z1568⟩,(R u113 (R u98 Z2551 98) 113),Z3279⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3284,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z797,Z4858,Z797,Z797⟩,⟨Z1573,Z5757,Z1573,Z1573⟩,(R u113 (R u98 Z2558 98) 113)⟩,⟨⟨Z270,Z3470,Z270,Z270⟩,⟨Z1119,Z5209,Z1119,Z1119⟩,⟨Z1791,Z5888,Z1791,Z1791⟩,Z2819⟩,⟨⟨(R Z402 u104 104),Z3816,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1319,Z5371,Z1319,Z1319⟩,(R u40 Z2046 40),Z2976⟩,⟨⟨(R u45 Z628 45),Z4498,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1486,Z5561,Z1486,Z1486⟩,(R u109 Z2328 109),Z3193⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3310,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z818,Z4896,Z818,Z818⟩,⟨Z1603,(R Z5798 u106 106),Z1603,Z1603⟩,(R u84 Z2667 84)⟩,⟨⟨Z297,Z3561,Z297,Z297⟩,⟨Z1164,Z5263,Z1164,Z1164⟩,(R u109 Z1899 109),Z2838⟩,⟨⟨(R u65 Z452 65),Z3853,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1354,Z5410,Z1354,Z1354⟩,Z2189,Z3023⟩,⟨⟨Z692,Z4752,Z692,Z692⟩,⟨Z1524,Z5643,Z1524,Z1524⟩,(R u109 Z2409 109),Z3211⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3326,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z971 84),Z5093,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1641,Z5831,Z1641,Z1641⟩,Z2749⟩,⟨⟨Z331,Z3644,Z331,Z331⟩,⟨(R u84 Z1219 84),Z5299,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z1977,(R Z2889 u104 104)⟩,⟨⟨Z512,Z3891,Z512,Z512⟩,⟨Z1385,Z5461,Z1385,Z1385⟩,Z2232,Z3052⟩,⟨⟨Z724,Z4776,Z724,Z724⟩,⟨Z1541,Z5683,Z1541,Z1541⟩,(R u108 Z2473 108),Z3247⟩⟩,⟨⟨⟨Z194,Z3412,Z194,Z194⟩,⟨(R u84 Z1022 84),Z5147,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),Z5866,(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,Z2783⟩,⟨⟨Z351,Z3756,Z351,Z351⟩,⟨Z1265,Z5329,Z1265,Z1265⟩,(R Z2028 u104 104),(R u113 Z2939 113)⟩,⟨⟨Z550,Z4266,Z550,Z550⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5499,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R u45 Z2304 45),(R u109 Z3134 109)⟩,⟨⟨Z767,Z4805,Z767,Z767⟩,⟨Z1557,Z5723,Z1557,Z1557⟩,(R u113 Z2508 113),Z3268⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3289,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z801,Z4868,Z801,Z801⟩,⟨Z1577,Z5765,Z1577,Z1577⟩,(R u49 Z2589 49)⟩,⟨⟨Z275,Z3475,Z275,Z275⟩,⟨(R Z1123 u85 85),Z5217,(R Z1123 u85 85),(R Z1123 u85 85)⟩,Z1809,Z2823⟩,⟨⟨Z406,Z3821,Z406,Z406⟩,⟨Z1324,Z5378,Z1324,Z1324⟩,(R u40 Z2050 40),Z2994⟩,⟨⟨(R u109 Z657 109),Z4535,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1497 u85 85),Z5593,(R Z1497 u85 85),(R Z1497 u85 85)⟩,(R u109 Z2358 109),Z3199⟩⟩,⟨⟨⟨Z35,Z3314,Z35,Z35⟩,⟨(R u113 (R u65 Z866 65) 113),Z4900,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1609,Z5811,Z1609,Z1609⟩,Z2681⟩,⟨⟨Z308,Z3601,Z308,Z308⟩,⟨Z1174,Z5272,Z1174,Z1174⟩,(R u109 Z1912 109),(R u40 Z2843 40)⟩,⟨⟨Z477,Z3857,Z477,Z477⟩,⟨Z1368,Z5414,Z1368,Z1368⟩,Z2209,Z3029⟩,⟨⟨Z705,Z4759,Z705,Z705⟩,⟨Z1528,Z5648,Z1528,Z1528⟩,(R u109 Z2419 109),Z3229⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3372,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1008 84),Z5105,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1648,Z5835,Z1648,Z1648⟩,Z2758⟩,⟨⟨Z335,Z3651,Z335,Z335⟩,⟨(R u84 Z1226 84),Z5306,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z1996,Z2893⟩,⟨⟨(R Z533 u12 12),Z4019,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1389,Z5468,Z1389,Z1389⟩,Z2241,(R u108 Z3081 108)⟩,⟨⟨Z741,Z4787,Z741,Z741⟩,⟨Z1545,Z5704,Z1545,Z1545⟩,(R u49 Z2490 49),Z3255⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3418,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u21 (R Z1045 u17 17) 21),Z5164,(R u21 (R Z1045 u17 17) 21),(R u21 (R Z1045 u17 17) 21)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),Z5871,(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,Z2787⟩,⟨⟨(R u40 Z357 40),Z3763,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1282,Z5354,Z1282,Z1282⟩,(R u40 Z2034 40),Z2952⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4326,(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1447,Z5503,Z1447,Z1447⟩,(R u109 Z2316 109),(R u109 Z3147 109)⟩,⟨⟨Z772,Z4811,Z772,Z772⟩,⟨Z1561,Z5729,Z1561,Z1561⟩,(R u113 Z2514 113),Z3272⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3295,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z806,Z4875,Z806,Z806⟩,⟨Z1591,Z5781,Z1591,Z1591⟩,(R u113 Z2612 113)⟩,⟨⟨Z286,Z3522,Z286,Z286⟩,⟨Z1128,Z5238,Z1128,Z1128⟩,(R Z1815 u97 97),Z2830⟩,⟨⟨(R u65 Z434 65),Z3825,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1333,Z5386,Z1333,Z1333⟩,(R u40 Z2054 40),(R Z2998 u106 106)⟩,⟨⟨Z665,Z4618,Z665,Z665⟩,⟨Z1507,Z5612,Z1507,Z1507⟩,(R u109 Z2365 109),Z3203⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3318,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z923 84),Z5072,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1629,Z5815,Z1629,Z1629⟩,(R u113 Z2708 113)⟩,⟨⟨Z321,Z3608,Z321,Z321⟩,⟨(R Z1178 u85 85),Z5281,(R Z1178 u85 85),(R Z1178 u85 85)⟩,(R u98 Z1956 98),Z2868⟩,⟨⟨(R Z481 u12 12),Z3868,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1374,Z5439,Z1374,Z1374⟩,(R u108 Z2219 108),Z3038⟩,⟨⟨Z713,Z4767,Z713,Z713⟩,⟨Z1532,Z5654,Z1532,Z1532⟩,(R u109 Z2423 109),Z3238⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3378,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1012 84),Z5110,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1655,(R Z5848 u106 106),Z1655,Z1655⟩,Z2772⟩,⟨⟨Z343,Z3691,Z343,Z343⟩,⟨Z1236,Z5315,Z1236,Z1236⟩,Z2020,(R u113 Z2921 113)⟩,⟨⟨(R Z537 u12 12),Z4159,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1393,Z5477,Z1393,Z1393⟩,(R u108 Z2276 108),(R u108 Z3088 108)⟩,⟨⟨Z753,Z4791,Z753,Z753⟩,⟨Z1549,Z5712,Z1549,Z1549⟩,(R u49 Z2495 49),Z3259⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3425,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1076,Z5183,Z1076,Z1076⟩,⟨Z1772,Z5876,Z1772,Z1772⟩,Z2810⟩,⟨⟨Z381,Z3769,Z381,Z381⟩,⟨Z1287,Z5363,Z1287,Z1287⟩,(R u40 Z2038 40),Z2959⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4339,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u21 Z1458 21),Z5507,(R u21 Z1458 21),(R u21 Z1458 21)⟩,(R u109 Z2320 109),Z3171⟩,⟨⟨Z776,Z4837,Z776,Z776⟩,⟨Z1565,Z5743,Z1565,Z1565⟩,Z2522,Z3276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3302,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z810 76),Z4881,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1599,Z5787,Z1599,Z1599⟩,(R u113 Z2616 113)⟩,⟨⟨Z293,Z3555,Z293,Z293⟩,⟨(R u21 Z1144 21),Z5253,(R u21 Z1144 21),(R u21 Z1144 21)⟩,(R u108 Z1852 108),Z2834⟩,⟨⟨(R u65 Z443 65),Z3848,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1338,Z5393,Z1338,Z1338⟩,(R u109 Z2122 109),Z3018⟩,⟨⟨Z683,Z4694,Z683,Z683⟩,⟨Z1519,Z5626,Z1519,Z1519⟩,(R u45 Z2386 45),Z3207⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3322,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u84 Z967 84),Z5080,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1634,Z5825,Z1634,Z1634⟩,(R u113 Z2719 113)⟩,⟨⟨Z325,Z3614,Z325,Z325⟩,⟨(R u84 Z1209 84),Z5287,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u98 Z1968 98),Z2877⟩,⟨⟨(R u76 Z486 76),Z3885,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1381,Z5453,Z1381,Z1381⟩,(R u108 Z2223 108),Z3048⟩,⟨⟨Z719,Z4772,Z719,Z719⟩,⟨Z1537,Z5667,Z1537,Z1537⟩,(R u40 Z2455 40),Z3243⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3385,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1018 84),Z5127,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5859,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2779⟩,⟨⟨Z347,Z3708,Z347,Z347⟩,⟨(R Z1260 u17 17),Z5322,(R Z1260 u17 17),(R Z1260 u17 17)⟩,(R Z2024 u104 104),(R u113 Z2930 113)⟩,⟨⟨(R u76 Z542 76),Z4219,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u84 Z1425 84),Z5484,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u108 (R u76 Z2286 76) 108),(R u108 Z3095 108)⟩,⟨⟨Z759,Z4797,Z759,Z759⟩,⟨Z1553,Z5717,Z1553,Z1553⟩,(R u49 Z2500 49),Z3263⟩⟩,⟨⟨⟨Z262,Z3456,Z262,Z262⟩,⟨Z1096,Z5191,Z1096,Z1096⟩,⟨Z1786,Z5881,Z1786,Z1786⟩,Z2815⟩,⟨⟨Z390,Z3810,Z390,Z390⟩,⟨Z1298,Z5367,Z1298,Z1298⟩,(R u40 Z2042 40),Z2963⟩,⟨⟨(R u108 (R u76 Z609 76) 108),Z4422,(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1477,Z5537,Z1477,Z1477⟩,(R u109 Z2324 109),Z3186⟩,⟨⟨Z786,Z4851,Z786,Z786⟩,⟨Z1569,Z5747,Z1569,Z1569⟩,(R u113 Z2553 113),Z3280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3285,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z798 u12 12),Z4863,(R Z798 u12 12),(R Z798 u12 12)⟩,⟨Z1574,Z5758,Z1574,Z1574⟩,Z2575⟩,⟨⟨Z271,Z3471,Z271,Z271⟩,⟨Z1120,Z5212,Z1120,Z1120⟩,⟨Z1797,Z5889,Z1797,Z1797⟩,Z2820⟩,⟨⟨(R Z403 u104 104),Z3817,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1320,Z5372,Z1320,Z1320⟩,(R u40 Z2047 40),Z2979⟩,⟨⟨(R u109 Z648 109),Z4518,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨(R Z1494 u85 85),Z5562,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u45 Z2330 45),Z3195⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3311,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z820 76),Z4897,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1604,Z5803,Z1604,Z1604⟩,(R u84 Z2672 84)⟩,⟨⟨Z298,Z3572,Z298,Z298⟩,⟨Z1165,Z5264,Z1165,Z1165⟩,(R u109 Z1905 109),Z2839⟩,⟨⟨Z455,Z3854,Z455,Z455⟩,⟨Z1357,Z5411,Z1357,Z1357⟩,Z2203,Z3024⟩,⟨⟨Z699,Z4754,Z699,Z699⟩,⟨Z1525,Z5645,Z1525,Z1525⟩,(R u109 Z2410 109),Z3216⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3327,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z988,Z5098,Z988,Z988⟩,⟨Z1642,Z5832,Z1642,Z1642⟩,Z2755⟩,⟨⟨Z332,Z3645,Z332,Z332⟩,⟨(R u84 Z1220 84),Z5303,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u40 Z1983 40),(R Z2890 u104 104)⟩,⟨⟨Z525,Z3892,Z525,Z525⟩,⟨Z1386,Z5462,Z1386,Z1386⟩,Z2233,Z3053⟩,⟨⟨Z729,(R Z4777 u106 106),Z729,Z729⟩,⟨Z1542,Z5698,Z1542,Z1542⟩,(R u108 Z2474 108),Z3248⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3413,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u21 Z1025 21),Z5149,(R u21 Z1025 21),(R u21 Z1025 21)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),Z5867,(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,Z2784⟩,⟨⟨Z352,Z3758,Z352,Z352⟩,⟨Z1267,Z5341,Z1267,Z1267⟩,(R u40 Z2031 40),Z2946⟩,⟨⟨Z564,Z4270,Z564,Z564⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5500,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R u45 Z2312 45),(R u109 Z3137 109)⟩,⟨⟨Z768,Z4808,Z768,Z768⟩,⟨Z1558,Z5724,Z1558,Z1558⟩,(R u113 Z2510 113),Z3269⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3290,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z802 u12 12),Z4870,(R Z802 u12 12),(R Z802 u12 12)⟩,⟨Z1578,Z5766,Z1578,Z1578⟩,(R u113 Z2602 113)⟩,⟨⟨Z276,Z3517,Z276,Z276⟩,⟨(R Z1124 u85 85),Z5218,(R Z1124 u85 85),(R Z1124 u85 85)⟩,(R Z1812 u97 97),Z2827⟩,⟨⟨(R u1 Z408 1),Z3822,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1327,Z5382,Z1327,Z1327⟩,(R u40 Z2051 40),(R Z2995 u106 106)⟩,⟨⟨(R u109 Z659 109),Z4603,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1498 u85 85),Z5594,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u109 Z2359 109),Z3200⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3315,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4901,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1610,Z5812,Z1610,Z1610⟩,(R u49 Z2682 49)⟩,⟨⟨Z309,Z3602,Z309,Z309⟩,⟨Z1175,Z5273,Z1175,Z1175⟩,(R Z1920 u97 97),(R u40 Z2848 40)⟩,⟨⟨Z478,Z3858,Z478,Z478⟩,⟨Z1370,Z5426,Z1370,Z1370⟩,(R Z2212 u44 44),Z3030⟩,⟨⟨Z708,Z4760,Z708,Z708⟩,⟨Z1529,Z5649,Z1529,Z1529⟩,(R u109 Z2420 109),Z3233⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3373,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1009 84),Z5106,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1652,Z5836,Z1652,Z1652⟩,Z2759⟩,⟨⟨Z336,Z3661,Z336,Z336⟩,⟨(R u84 Z1227 84),Z5307,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2015,(R u49 Z2895 49)⟩,⟨⟨(R Z534 u12 12),Z4030,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1390,Z5469,Z1390,Z1390⟩,(R u108 Z2273 108),Z3082⟩,⟨⟨Z748,Z4788,Z748,Z748⟩,⟨Z1546,Z5707,Z1546,Z1546⟩,(R u49 Z2491 49),Z3256⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3420,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u21 (R Z1046 u17 17) 21),Z5168,(R u21 (R Z1046 u17 17) 21),(R u21 (R Z1046 u17 17) 21)⟩,⟨Z1765,Z5873,Z1765,Z1765⟩,Z2796⟩,⟨⟨(R u40 Z362 40),Z3764,(R u40 Z362 40),(R u40 Z362 40)⟩,⟨Z1283,Z5358,Z1283,Z1283⟩,(R u40 Z2035 40),Z2953⟩,⟨⟨(R u76 Z597 76),Z4334,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1448,Z5504,Z1448,Z1448⟩,(R u109 Z2317 109),Z3153⟩,⟨⟨Z773,Z4812,Z773,Z773⟩,⟨Z1562,Z5730,Z1562,Z1562⟩,(R u113 Z2515 113),Z3273⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3298,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z807,Z4878,Z807,Z807⟩,⟨Z1593,Z5782,Z1593,Z1593⟩,(R u113 Z2613 113)⟩,⟨⟨Z287,Z3524,Z287,Z287⟩,⟨Z1129,Z5239,Z1129,Z1129⟩,(R Z1817 u97 97),Z2831⟩,⟨⟨(R u65 Z437 65),Z3842,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1334,Z5389,Z1334,Z1334⟩,(R u40 Z2055 40),Z2999⟩,⟨⟨Z671,Z4630,Z671,Z671⟩,⟨Z1512,Z5616,Z1512,Z1512⟩,(R Z2381 u106 106),Z3204⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3319,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z924 84),Z5074,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1630,(R Z5819 u106 106),Z1630,Z1630⟩,(R u113 Z2712 113)⟩,⟨⟨Z322,Z3609,Z322,Z322⟩,⟨(R Z1179 u85 85),Z5282,(R Z1179 u85 85),(R Z1179 u85 85)⟩,(R u98 Z1957 98),Z2870⟩,⟨⟨(R Z482 u12 12),Z3875,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1378,Z5442,Z1378,Z1378⟩,(R u108 Z2220 108),Z3044⟩,⟨⟨Z714,Z4769,Z714,Z714⟩,⟨Z1533,Z5658,Z1533,Z1533⟩,(R u109 Z2424 109),Z3239⟩⟩,⟨⟨⟨Z139,Z3380,Z139,Z139⟩,⟨(R u84 Z1014 84),Z5111,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1656,Z5853,Z1656,Z1656⟩,Z2774⟩,⟨⟨Z344,Z3692,Z344,Z344⟩,⟨(R Z1256 u17 17),Z5316,(R Z1256 u17 17),(R Z1256 u17 17)⟩,Z2021,(R u113 Z2924 113)⟩,⟨⟨Z538,Z4171,Z538,Z538⟩,⟨(R u20 Z1399 20),Z5478,(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R u108 (R u76 Z2277 76) 108),(R u108 Z3090 108)⟩,⟨⟨Z755,Z4794,Z755,Z755⟩,⟨Z1550,Z5713,Z1550,Z1550⟩,(R u49 Z2496 49),Z3260⟩⟩,⟨⟨⟨Z247,Z3427,Z247,Z247⟩,⟨(R u21 Z1084 21),Z5187,(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨Z1773,Z5877,Z1773,Z1773⟩,Z2811⟩,⟨⟨Z382,Z3771,Z382,Z382⟩,⟨Z1288,Z5364,Z1288,Z1288⟩,(R u40 Z2039 40),Z2960⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4350,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R u21 Z1464 21),Z5508,(R u21 Z1464 21),(R u21 Z1464 21)⟩,(R u109 Z2321 109),Z3173⟩,⟨⟨Z777,Z4844,Z777,Z777⟩,⟨Z1566,Z5744,Z1566,Z1566⟩,(R u49 Z2527 49),Z3277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3304,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z811,Z4882,Z811,Z811⟩,⟨Z1600,Z5791,Z1600,Z1600⟩,(R u113 Z2617 113)⟩,⟨⟨Z294,Z3557,Z294,Z294⟩,⟨(R u21 Z1145 21),Z5254,(R u21 Z1145 21),(R u21 Z1145 21)⟩,(R u108 (R u98 Z1858 98) 108),Z2835⟩,⟨⟨(R u65 Z446 65),Z3849,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1340,Z5395,Z1340,Z1340⟩,(R u109 Z2128 109),Z3020⟩,⟨⟨Z685,Z4718,Z685,Z685⟩,⟨Z1521,Z5627,Z1521,Z1521⟩,(R u45 Z2393 45),Z3208⟩⟩,⟨⟨⟨Z88,Z3323,Z88,Z88⟩,⟨(R u84 Z968 84),Z5082,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1635,Z5828,Z1635,Z1635⟩,Z2734⟩,⟨⟨Z326,Z3618,Z326,Z326⟩,⟨(R u84 Z1213 84),Z5288,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u98 Z1969 98),Z2881⟩,⟨⟨(R u76 Z488 76),Z3887,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1382,Z5456,Z1382,Z1382⟩,(R u108 Z2224 108),Z3049⟩,⟨⟨Z720,Z4773,Z720,Z720⟩,⟨Z1538,Z5675,Z1538,Z1538⟩,(R Z2458 u44 44),Z3244⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3386,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1019 84),Z5139,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u98 Z1750 98),Z5863,(R u98 Z1750 98),(R u98 Z1750 98)⟩,Z2780⟩,⟨⟨Z348,Z3710,Z348,Z348⟩,⟨(R Z1261 u17 17),Z5323,(R Z1261 u17 17),(R Z1261 u17 17)⟩,(R Z2025 u104 104),(R u113 Z2933 113)⟩,⟨⟨(R u76 Z544 76),Z4235,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5485,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R u108 (R u76 Z2287 76) 108),(R u108 Z3097 108)⟩,⟨⟨Z760,Z4798,Z760,Z760⟩,⟨Z1554,Z5720,Z1554,Z1554⟩,(R u49 (R Z2505 u17 17) 49),Z3264⟩⟩,⟨⟨⟨Z263,Z3460,Z263,Z263⟩,⟨Z1116,Z5197,Z1116,Z1116⟩,⟨Z1787,Z5883,Z1787,Z1787⟩,Z2816⟩,⟨⟨Z393,Z3811,Z393,Z393⟩,⟨Z1307,Z5368,Z1307,Z1307⟩,(R u40 Z2043 40),Z2965⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4434,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1479,Z5543,Z1479,Z1479⟩,(R u109 Z2325 109),Z3188⟩,⟨⟨Z787,Z4854,Z787,Z787⟩,⟨Z1570,Z5748,Z1570,Z1570⟩,(R u113 (R u98 Z2554 98) 113),Z3281⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p530008 ok530008)
