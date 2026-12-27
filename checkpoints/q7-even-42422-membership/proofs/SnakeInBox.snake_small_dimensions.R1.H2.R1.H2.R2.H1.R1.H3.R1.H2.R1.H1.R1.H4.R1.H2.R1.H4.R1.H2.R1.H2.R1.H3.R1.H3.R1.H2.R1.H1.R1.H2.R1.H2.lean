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
private def s529658 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303956283625) (lf 57349) (lf 57349)) (node (lf 18144022421519) (lf 3342711) (lf 18144022421519) (lf 18144022421519)) (node (lf 1548349) (lf 8265042151815214858270) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 8265069198701746569292) (lf 1810635) (lf 1810635))) (node (node (lf 9597722763) (lf 17114783935) (lf 9597722763) (lf 9597722763)) (node (lf 12282355879) (lf 1144024267454660680) (lf 12282355879) (lf 12282355879)) (node (lf 69823216672815) (lf 8855355984270085161004) (lf 69823216672815) (lf 69823216672815)) (lf 1876131)) (node (node (lf 7600842271574581174410) (lf 3375365) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12819226767) (lf 9297942718657935556624) (lf 12819226767) (lf 12819226767)) (node (lf 15302459524) (lf 9298239972726016966702) (lf 15302459524) (lf 15302459524)) (lf 139104396091597)) (node (node (lf 14429708439) (lf 3195197) (lf 14429708439) (lf 14429708439)) (node (lf 9002857885867424645268) (lf 8264852999531353325596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7584096335) (lf 9298059835337991585850) (lf 7584096335) (lf 7584096335)) (lf 68727329415221))) (node (node (node (lf 1335431) (lf 16846250171) (lf 1335431) (lf 1335431)) (node (lf 105014032031887) (lf 783715955024183312) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570810925) (lf 8855446048566051340318) (lf 68723570810925) (lf 68723570810925)) (node (lf 16980386013) (lf 9298122896727891165262) (lf 16980386013) (lf 16980386013))) (node (node (lf 81000834017453136398098442) (lf 70926889590849) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1368201) (lf 1144050655733727352) (lf 1368201) (lf 1368201)) (node (lf 140200551866543) (lf 9298276000423524368428) (lf 140200551866543) (lf 140200551866543)) (lf 2007269)) (node (node (lf 720655664502898824) (lf 3211535) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11289668611578937106450) (lf 9371765723749927010320) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 118211393151111) (lf 9150548929844295155764) (lf 118211393151111) (lf 118211393151111)) (lf 16175128783)) (node (node (lf 87970997764232) (lf 3227975) (lf 87970997764232) (lf 87970997764232)) (node (lf 105015642841239) (lf 9297996768450533867548) (lf 105015642841239) (lf 105015642841239)) (node (lf 12396716473472877428752) (lf 8265042170506912530496) (lf 12396716473472877428752) (lf 12396716473472877428752)) (lf 1135043461982863588))) (node (node (node (lf 11074183301) (lf 141304224719069) (lf 11074183301) (lf 11074183301)) (node (lf 10625756967207516225552) (lf 864785697394393132) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115557138605) (lf 7084360466799689891884) (lf 106115557138605) (lf 106115557138605)) (node (lf 14966972575) (lf 1144050653250650196) (lf 14966972575) (lf 14966972575))) (node (node (lf 7527046280383705464964) (lf 141304359002305) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1342130966965370924) (lf 7379409277394614468624) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 96716463925156082222497824) (lf 9371783754641110941742) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 15503777959)) (node (node (lf 12013756563) (lf 3326231) (lf 12013756563) (lf 12013756563)) (node (lf 8929043885775664726162) (lf 9150485859658302554128) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15772246155) (lf 9371864823832450269238) (lf 15772246155) (lf 15772246155)) (lf 1144046262184165550)) (node (node (lf 12550627475) (lf 3293529) (lf 12550627475) (lf 12550627475)) (node (lf 4362543157) (lf 9372062967922403770396) (lf 4362543157) (lf 4362543157)) (node (lf 135804653068487) (lf 8855446067257749012544) (lf 135804653068487) (lf 135804653068487)) (lf 113039213253971786519461942))) (node (node (node (lf 1122313) (lf 14093889002893577470014) (lf 1122313) (lf 1122313)) (node (lf 15101075617) (lf 100061195821110) (lf 15101075617) (lf 15101075617)) (node (lf 35738356244527) (lf 7379562415175108132908) (lf 35738356244527) (lf 35738356244527)) (node (lf 140752589668512) (lf 1146892) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 81605370723245044522893318) (lf 9482770506747171700928) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 130304812884109) (lf 7895981161854204739600) (lf 130304812884109) (lf 130304812884109)) (node (lf 141300197695649) (lf 9371864819434403758126) (lf 141300197695649) (lf 141300197695649)) (lf 1925323)) (node (node (lf 12147990677) (lf 3195179) (lf 12147990677) (lf 12147990677)) (node (lf 103915996995733) (lf 1008885487811330064) (lf 103915996995733) (lf 103915996995733)) (node (lf 12322848423038629232654) (lf 9150593966940080570422) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 7852679219)) (node (node (lf 86322065875085) (lf 3342701) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341811) (lf 7084360459103108497438) (lf 4228341811) (lf 4228341811)) (node (lf 8120967253) (lf 9298086864632337252424) (lf 8120967253) (lf 8120967253)) (lf 9372063017957968363702)))) (node (node (node (node (lf 90119) (lf 1121531563521933496) (lf 90119) (lf 90119)) (node (lf 34636696838159) (lf 3416479) (lf 34636696838159) (lf 34636696838159)) (node (lf 33539064504365) (lf 9150503881753393463326) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827019) (lf 9150548943038434689100) (lf 1827019) (lf 1827019))) (node (node (lf 13624270987) (lf 70927023841401) (lf 13624270987) (lf 13624270987)) (node (lf 466983) (lf 1008919577168183374) (lf 466983) (lf 466983)) (node (lf 96114251527134608856825886) (lf 7896134299634698403884) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 1990891)) (node (node (lf 18143082831885) (lf 3449251) (lf 18143082831885) (lf 18143082831885)) (node (lf 12953460911) (lf 810727103401459728) (lf 12953460911) (lf 12953460911)) (node (lf 56630687948871) (lf 7600878312461798129716) (lf 56630687948871) (lf 56630687948871)) (lf 130307497500845)) (node (node (lf 118208171532435) (lf 3326269) (lf 118208171532435) (lf 118208171532435)) (node (lf 65425170161715) (lf 7084324429206577840156) (lf 65425170161715) (lf 65425170161715)) (node (lf 7583932489) (lf 8265069188806141919290) (lf 7583932489) (lf 7583932489)) (lf 68727329169461))) (node (node (node (lf 729663413244969092) (lf 70926889558125) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 7010483411371519295630) (lf 900809545336029200) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 95509714830349899919687724) (lf 9298239963929923944478) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1135030266232406172) (lf 9298167932724164952142) (lf 1135030266232406172) (lf 1135030266232406172))) (node (node (lf 95117487743115) (lf 70926621089889) (lf 95117487743115) (lf 95117487743115)) (node (lf 1351817) (lf 6715317483540607893520) (lf 1351817) (lf 1351817)) (node (lf 140200551768223) (lf 7600878309163263246382) (lf 140200551768223) (lf 140200551768223)) (lf 7047274567)) (node (node (lf 792721505079361672) (lf 3326223) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11289920815357227327506) (lf 9150422809263519252496) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 1035945575462789254) (lf 9298167918430513791028) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16174932143)) (node (node (lf 101165808386184) (lf 3539279) (lf 101165808386184) (lf 101165808386184)) (node (lf 135801968418967) (lf 9371810766343270563868) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309215443) (lf 8855355995265201438784) (lf 16309215443) (lf 16309215443)) (lf 1135041812513980596))) (node (node (node (lf 1543626759) (lf 139104664527069) (lf 1543626759) (lf 1543626759)) (node (lf 106113677910173) (lf 837765199141748782) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472861) (lf 7600878308063751618604) (lf 139101174472861) (lf 139101174472861)) (node (lf 794719) (lf 9371954913417183887446) (lf 794719) (lf 794719))) (node (node (lf 1171471) (lf 141304358904033) (lf 1171471) (lf 1171471)) (node (lf 1417261) (lf 8855148803294062952464) (lf 1417261) (lf 1417261)) (node (lf 96718788228420168508112928) (lf 8855301942174068244526) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 16712016101)) (node (node (lf 29139004465157) (lf 3440925) (lf 29139004465157) (lf 29139004465157)) (node (lf 64325255864371) (lf 7896125277042280857616) (lf 64325255864371) (lf 64325255864371)) (node (lf 15906480331) (lf 9150512902146787754038) (lf 15906480331) (lf 15906480331)) (lf 8657969261)) (node (node (lf 18143888236557) (lf 3162467) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515703) (lf 8855211861385427648542) (lf 1515703) (lf 1515703)) (node (lf 1108007568553951430) (lf 9150666030031676768320) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 140204444672243))) (node (node (node (lf 1122439) (lf 14093884496544902398014) (lf 1122439) (lf 1122439)) (node (lf 1368227) (lf 1008906378532118582) (lf 1368227) (lf 1368227)) (node (lf 35738356211743) (lf 7896071249239915102252) (lf 35738356211743) (lf 35738356211743)) (node (lf 942181) (lf 1310752) (lf 942181) (lf 942181))) (node (node (lf 113809185431687) (lf 9482761497348356702400) (lf 113809185431687) (lf 113809185431687)) (node (lf 1062952877965025420) (lf 9297933711458680799248) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 9445602264933595480224) (lf 9298086850338686091310) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 62129722466349)) (node (node (lf 47830836371475) (lf 3326251) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702322573461) (lf 9150548910053085855760) (lf 134702322573461) (lf 134702322573461)) (node (lf 14966972615) (lf 9372026953419035902006) (lf 14966972615) (lf 14966972615)) (lf 16443662547)) (node (node (lf 121506840682645) (lf 3178869) (lf 121506840682645) (lf 121506840682645)) (node (lf 105016045559963) (lf 7527091324072197799966) (lf 105016045559963) (lf 105016045559963)) (node (lf 1549304248956272724) (lf 8265105225299742343240) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 9372058511608756486326)))) (node (node (node (node (lf 548883) (lf 17114833147) (lf 548883) (lf 548883)) (node (lf 88521357615247) (lf 3506559) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570860061) (lf 8265069173412979130398) (lf 68723570860061) (lf 68723570860061)) (node (lf 2056403) (lf 9371954907919625748556) (lf 2056403) (lf 2056403))) (node (node (lf 24740957921293) (lf 70927023808625) (lf 24740957921293) (lf 24740957921293)) (node (lf 401417) (lf 1008923975214694486) (lf 401417) (lf 401417)) (node (lf 106115691372719) (lf 1116987273641623596) (lf 106115691372719) (lf 106115691372719)) (lf 1876069)) (node (node (lf 79724190736521) (lf 3383707) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879686289) (lf 6863008529720864587792) (lf 11879686289) (lf 11879686289)) (node (lf 98531217785703672605851654) (lf 9150404814656219037748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8855504637150434525356)) (node (node (lf 10805764245) (lf 3350935) (lf 10805764245) (lf 10805764245)) (node (lf 93696104730989123407855654) (lf 9371720694350722990108) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7583932433) (lf 9150548933142830039098) (lf 7583932433) (lf 7583932433)) (lf 112434528969722038816768052))) (node (node (node (lf 1409392645) (lf 68727329366077) (lf 1409392645) (lf 1409392645)) (node (lf 8191210140627843072142) (lf 1008895936393117712) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557187765) (lf 6862972516317008347180) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101321431) (lf 9372026966613175435342) (lf 15101321431) (lf 15101321431))) (node (node (lf 112709673787525) (lf 116061638510497148659695712) (lf 112709673787525) (lf 112709673787525)) (node (lf 1908913) (lf 8855139796094808195088) (lf 1908913) (lf 1908913)) (node (lf 9371810785588751483038) (lf 9371765740242601426990) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 13208400238713586106406)) (node (node (lf 3422740499) (lf 3277077) (lf 3422740499) (lf 3422740499)) (node (lf 102816485367955) (lf 7600923328666862616592) (lf 102816485367955) (lf 102816485367955)) (node (lf 15638012103) (lf 7600923349557583544374) (lf 15638012103) (lf 15638012103)) (lf 17114652879)) (node (node (lf 85231410240267290920763402) (lf 3260753) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135801968320663) (lf 8265069172313467502620) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 9150512907644345892928) (lf 1761367) (lf 1761367)) (lf 69827109511223))) (node (node (node (lf 13355786375) (lf 9445872513900345131228) (lf 13355786375) (lf 13355786375)) (node (lf 15100813471) (lf 1080959579020197934) (lf 15100813471) (lf 15100813471)) (node (lf 7084401006900703232156) (lf 9297978762848117375020) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8657838113) (lf 9150666047623862812768) (lf 8657838113) (lf 8657838113))) (node (node (lf 43433863553039) (lf 141304224751809) (lf 43433863553039) (lf 43433863553039)) (node (lf 7315234829) (lf 6420241635954756255760) (lf 7315234829) (lf 7315234829)) (node (lf 141300197744829) (lf 7600959373956556062766) (lf 141300197744829) (lf 141300197744829)) (lf 16712016073)) (node (node (lf 10182836931262867980292) (lf 3211553) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 64324987412501) (lf 9298077826646756917264) (lf 64324987412501) (lf 64324987412501)) (node (lf 14832738445) (lf 1116992771199762486) (lf 14832738445) (lf 14832738445)) (lf 17248952557)) (node (node (lf 33537319477261) (lf 3309923) (lf 33537319477261) (lf 33537319477261)) (node (lf 1581241) (lf 7527055295275178770462) (lf 1581241) (lf 1581241)) (node (lf 1108007568553853078) (lf 7896125307828606435400) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 140204444672183))) (node (node (node (lf 13490004101) (lf 17249067255) (lf 13490004101) (lf 13490004101)) (node (lf 12148121765) (lf 1008908582051905594) (lf 12148121765) (lf 12148121765)) (node (lf 69823350956063) (lf 9298023798844391161900) (lf 69823350956063) (lf 69823350956063)) (node (lf 843843) (lf 1622086) (lf 843843) (lf 843843))) (node (node (lf 113810124955787) (lf 3219847) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288719375) (lf 6862972500923845558288) (lf 3288719375) (lf 3288719375)) (node (lf 680003) (lf 8855401021365870575662) (lf 680003) (lf 680003)) (lf 110016824881924623630630956)) (node (node (lf 10256777044239291965458) (lf 3277107) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 103915996881045) (lf 9298167898639304491024) (lf 103915996881045) (lf 103915996881045)) (node (lf 999912930287337614) (lf 7527136375461634375738) (lf 999912930287337614) (lf 999912930287337614)) (lf 16577880243)) (node (node (lf 121508719730837) (lf 3309941) (lf 121508719730837) (lf 121508719730837)) (node (lf 105015911276699) (lf 9150404802561591132190) (lf 105015911276699) (lf 105015911276699)) (node (lf 778333) (lf 8855446071655795523656) (lf 778333) (lf 778333)) (lf 8658034807)))) (node (node (node (node (lf 1204357) (lf 17114816755) (lf 1204357) (lf 1204357)) (node (lf 105014166282383) (lf 3309953) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738221912093) (lf 8265105202209998159902) (lf 35738221912093) (lf 35738221912093)) (node (lf 2056347) (lf 963883575726997582) (lf 2056347) (lf 2056347))) (node (node (lf 42334217805837) (lf 70927023743041) (lf 42334217805837) (lf 42334217805837)) (node (lf 89464347826477860477239304) (lf 1117015863829921888) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 105015911309487) (lf 9150593961442522431532) (lf 105015911309487) (lf 105015911309487)) (lf 1908965)) (node (node (lf 97317584773263) (lf 3260685) (lf 97317584773263) (lf 97317584773263)) (node (lf 16174686353) (lf 7896026197850478526480) (lf 16174686353) (lf 16174686353)) (node (lf 127007486189767) (lf 7896134304032744914996) (lf 127007486189767) (lf 127007486189767)) (lf 17114734827)) (node (node (lf 12416458903) (lf 3522881) (lf 12416458903) (lf 12416458903)) (node (lf 105015777091735) (lf 7600878299267658596380) (lf 105015777091735) (lf 105015777091735)) (node (lf 7584096273) (lf 9371954898024021098554) (lf 7584096273) (lf 7584096273)) (lf 136905641320629))) (node (node (node (lf 1122437) (lf 139105067245805) (lf 1122437) (lf 1122437)) (node (lf 35736342749213) (lf 1008895937332641822) (lf 35736342749213) (lf 35736342749213)) (node (lf 103916399665325) (lf 8264925065921484406828) (lf 103916399665325) (lf 103916399665325)) (node (lf 14967038159) (lf 1080987063388209236) (lf 14967038159) (lf 14967038159))) (node (node (lf 112711552835717) (lf 116061638510494949099438144) (lf 112711552835717) (lf 112711552835717)) (node (lf 8560118009300832780424) (lf 6420178585559972954128) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 35738356260897) (lf 8264979110216524578862) (lf 35738356260897) (lf 35738356260897)) (lf 2023655)) (node (node (lf 14161191059) (lf 3211543) (lf 14161191059) (lf 14161191059)) (node (lf 133602945163411) (lf 9298023783451228373008) (lf 133602945163411) (lf 133602945163411)) (node (lf 13893214411) (lf 7896107283534492270646) (lf 13893214411) (lf 13893214411)) (lf 1144046262452797646)) (node (node (lf 12550643867) (lf 3178841) (lf 12550643867) (lf 12550643867)) (node (lf 9076626847213796245654) (lf 9298122869240100470812) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 1144019866924777536) (lf 65426780905495) (lf 65426780905495)) (lf 69826975031351))) (node (node (node (lf 11208417415) (lf 9335178535360133824700) (lf 11208417415) (lf 11208417415)) (node (lf 10805813393) (lf 1008905283517022260) (lf 10805813393) (lf 10805813393)) (node (lf 9298010295745849426076) (lf 8264979109117012951084) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 140752589668572) (lf 9372063005305799114848) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 81605370651179753903570950) (lf 141303956250817) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130304007577741) (lf 7379472327789397770256) (lf 130304007577741) (lf 130304007577741)) (node (lf 141300197744801) (lf 9371846805035894243374) (lf 141300197744801) (lf 141300197744801)) (lf 1941739)) (node (node (lf 83418980840616371454885892) (lf 3375401) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103916265447603) (lf 8855364976076177129488) (lf 103916265447603) (lf 103916265447603)) (node (lf 1695823) (lf 9150548930943806783542) (lf 1695823) (lf 1695823)) (lf 141303419347177)) (node (node (lf 85837127663781805736230924) (lf 3195245) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 34638710399027) (lf 8264925058224903012382) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120885333) (lf 7896134315027861192776) (lf 8120885333) (lf 8120885333)) (lf 140204310421687))) (node (node (node (lf 1138699) (lf 17114816759) (lf 1138699) (lf 1138699)) (node (lf 8412526040113556504708) (lf 1008911880586788928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 34638576082975) (lf 8855337969871575646252) (lf 34638576082975) (lf 34638576082975)) (node (lf 13060808272824844976194) (lf 2097280) (lf 13060808272824844976194) (lf 13060808272824844976194))) (node (node (lf 113811198828687) (lf 3285391) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702671) (lf 7600842263873569800208) (lf 11879702671) (lf 11879702671)) (node (lf 15369609349) (lf 9150593962542034059310) (lf 15369609349) (lf 15369609349)) (lf 110016824881924623227781164)) (node (node (lf 10671546515) (lf 3424565) (lf 10671546515) (lf 10671546515)) (node (lf 6936804533563976614036) (lf 9372026932528314974224) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5302231057) (lf 8855301948771138011194) (lf 5302231057) (lf 5302231057)) (lf 2007157)) (node (node (lf 8117414157133615939724) (lf 3228023) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9224227824150620029082) (lf 864777995511398430) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1007643) (lf 9298239987019668127816) (lf 1007643) (lf 1007643)) (lf 136905775554793))))) (node (node (node (node (node (lf 90117) (lf 1153058410315284712) (lf 90117) (lf 90117)) (node (lf 34636831121431) (lf 3449251) (lf 34636831121431) (lf 34636831121431)) (node (lf 35738222026805) (lf 9150485867354883948574) (lf 35738222026805) (lf 35738222026805)) (node (lf 2056413) (lf 9150512914241415659596) (lf 2056413) (lf 2056413))) (node (node (lf 10403029131) (lf 17114587327) (lf 10403029131) (lf 10403029131)) (node (lf 11745419399) (lf 1008918477656555596) (lf 11745419399) (lf 11745419399)) (node (lf 69823216672799) (lf 9150503889449974857772) (lf 69823216672799) (lf 69823216672799)) (lf 1925351)) (node (node (lf 7600842271574581174406) (lf 3391749) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 855780697969049742) (lf 9371729694952907980816) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 15302492292) (lf 9372026949020989390894) (lf 15302492292) (lf 15302492292)) (lf 139104396091565)) (node (node (lf 12282159239) (lf 3244349) (lf 12282159239) (lf 12282159239)) (node (lf 1499191) (lf 9297870667660967264284) (lf 1499191) (lf 1499191)) (node (lf 6510206993) (lf 9371846811632964010042) (lf 6510206993) (lf 6510206993)) (lf 68727597867093))) (node (node (node (lf 1204363) (lf 9372081034555501134010) (lf 1204363) (lf 1204363)) (node (lf 105014031999119) (lf 810727102260609040) (lf 105014031999119) (lf 105014031999119)) (node (lf 68723570810909) (lf 9150593953745941037086) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101304989) (lf 9371909873022863589454) (lf 15101304989) (lf 15101304989))) (node (node (lf 81000834017453136196747268) (lf 70926889525345) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1908903) (lf 6346382602065745772560) (lf 1908903) (lf 1908903)) (node (lf 140200551866527) (lf 9372062976718496792620) (lf 140200551866527) (lf 140200551866527)) (lf 1876133)) (node (node (lf 792713258540826760) (lf 3244303) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11289920815357227335731) (lf 7084387473004291375120) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 1035945575865450695) (lf 9298122882434240004148) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 16175128751)) (node (node (lf 101165808402580) (lf 3260743) (lf 101165808402580) (lf 101165808402580)) (node (lf 135802505322675) (lf 7600923335263932383260) (lf 135802505322675) (lf 135802505322675)) (node (lf 12396716473472877395984) (lf 8855337980866691924032) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 9298276040563618513076))) (node (node (node (lf 1220741) (lf 141304224719037) (lf 1220741) (lf 1220741)) (node (lf 10625756967207516209168) (lf 900814494413422636) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 139101174472885) (lf 7527082324569524437036) (lf 139101174472885) (lf 139101174472885)) (node (lf 17114587295) (lf 8855446079352376918102) (lf 17114587295) (lf 17114587295))) (node (node (lf 7527046286980976582794) (lf 141304358969585) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1342130966160048138) (lf 7526983229984559317008) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 96718788228421268288241696) (lf 7527136368864564609070) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16712016103)) (node (node (lf 14161436819) (lf 3195163) (lf 14161436819) (lf 14161436819)) (node (lf 8929061900174174208146) (lf 9298059812248247402512) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1053955576194228362) (lf 7896134305132256542774) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1144042963649282222)) (node (node (lf 12550627467) (lf 3342681) (lf 12550627467) (lf 12550627467)) (node (lf 8120705081) (lf 6420241643651337650206) (lf 8120705081) (lf 8120705081)) (node (lf 122609976533143) (lf 9150593972437638709312) (lf 122609976533143) (lf 122609976533143)) (lf 113038991888536552793096246))) (node (node (node (lf 1140924421) (lf 115457138711704186634616894) (lf 1140924421) (lf 1140924421)) (node (lf 123708011454609) (lf 963870386754863158) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738356244511) (lf 7527136367765052981292) (lf 35738356244511) (lf 35738356244511)) (node (lf 140752589652128) (lf 1163278) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 96216999387275) (lf 9482770506747171569856) (lf 96216999387275) (lf 96216999387275)) (node (lf 846773498580074636) (lf 8264916043329066860560) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 141300197630113) (lf 8265069182209072152622) (lf 141300197630113) (lf 141300197630113)) (lf 1941613)) (node (node (lf 12147925125) (lf 3244331) (lf 12147925125) (lf 12147925125)) (node (lf 134702859460787) (lf 1116971880478834704) (lf 134702859460787) (lf 134702859460787)) (node (lf 13893198023) (lf 9298167919530025418806) (lf 13893198023) (lf 13893198023)) (lf 7986896947)) (node (node (lf 103914386186389) (lf 3285391) (lf 103914386186389) (lf 103914386186389)) (node (lf 3959840795) (lf 8264952079822667284510) (lf 3959840795) (lf 3959840795)) (node (lf 8120868937) (lf 9371873840927309676616) (lf 8120868937) (lf 8120868937)) (lf 9372063017957968232630)))) (node (node (node (node (lf 155655) (lf 1153058410315186360) (lf 155655) (lf 155655)) (node (lf 52228882882575) (lf 3539325) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723570860085) (lf 9371864810638310735902) (lf 68723570860085) (lf 68723570860085)) (node (lf 2056415) (lf 9298122895628379537484) (lf 2056415) (lf 2056415))) (node (node (lf 909811796654784651) (lf 70927023841393) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 319497) (lf 1117005968225271886) (lf 319497) (lf 319497)) (node (lf 96114251522628260181950494) (lf 8265069181109560524844) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 1925283)) (node (node (lf 1140973581) (lf 3457285) (lf 1140973581) (lf 1140973581)) (node (lf 11879702673) (lf 7896017190651223769104) (lf 11879702673) (lf 11879702673)) (node (lf 47834057990151) (lf 819754093865517108) (lf 47834057990151) (lf 47834057990151)) (lf 139104127393965)) (node (node (lf 118209782145171) (lf 3211583) (lf 118209782145171) (lf 118209782145171)) (node (lf 30239992635415) (lf 8264916049926136627228) (lf 30239992635415) (lf 30239992635415)) (node (lf 5167980561) (lf 8855364999165921312826) (lf 5167980561) (lf 5167980561)) (lf 112434676557187077582389332))) (node (node (node (lf 1089541) (lf 70926889558077) (lf 1089541) (lf 1089541)) (node (lf 8191075032088930599054) (lf 918813493921603600) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 95509714830349899919622172) (lf 9372062969021915398174) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1826911) (lf 9371954909019137376334) (lf 1826911) (lf 1826911))) (node (node (lf 112709673787531) (lf 70926621089857) (lf 112709673787531) (lf 112709673787531)) (node (lf 1908901) (lf 7379400270195359711248) (lf 1908901) (lf 1908901)) (node (lf 7084410014100092207262) (lf 7896026214343152943150) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 7986798663)) (node (node (lf 1204243) (lf 3178773) (lf 1204243) (lf 1204243)) (node (lf 102816619602099) (lf 9297996761853464100880) (lf 102816619602099) (lf 102816619602099)) (node (lf 1035945575865442438) (lf 9298276004821570879540) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 17114685647)) (node (node (lf 1269787) (lf 3178833) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 7600959364060951412764) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430134419) (lf 7896134310629814681664) (lf 14430134419) (lf 14430134419)) (lf 1135043461982748852))) (node (node (node (lf 4764852231) (lf 139104664527037) (lf 4764852231) (lf 4764852231)) (node (lf 123705863954589) (lf 900815593925050414) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100905971885) (lf 7896026213243641315372) (lf 139100905971885) (lf 139100905971885)) (node (lf 794717) (lf 9298239994716249522262) (lf 794717) (lf 794717))) (node (node (lf 17043571204107) (lf 141304358772929) (lf 17043571204107) (lf 17043571204107)) (node (lf 7315267629) (lf 9150296708473952649232) (lf 7315267629) (lf 7315267629)) (node (lf 106115691421881) (lf 9150449847353957941294) (lf 106115691421881) (lf 106115691421881)) (lf 15638241481)) (node (node (lf 46731190509573) (lf 3490077) (lf 46731190509573) (lf 46731190509573)) (node (lf 33538661834773) (lf 8265060158517142978576) (lf 33538661834773) (lf 33538661834773)) (node (lf 13758980237) (lf 9371873831031705026614) (lf 13758980237) (lf 13758980237)) (lf 7584194609)) (node (node (lf 33537319477275) (lf 3195235) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622839) (lf 9297933719155262193694) (lf 16711622839) (lf 16711622839)) (node (lf 999917328870719638) (lf 9298239982621621616704) (lf 999917328870719638) (lf 999917328870719638)) (lf 136905775538391))) (node (node (node (lf 13490004103) (lf 141304358985975) (lf 13490004103) (lf 13490004103)) (node (lf 1466531) (lf 1116992774085738550) (lf 1466531) (lf 1466531)) (node (lf 69823350956087) (lf 8265006130714777223212) (lf 69823350956087) (lf 69823350956087)) (node (lf 827459) (lf 1458226) (lf 827459) (lf 827459))) (node (node (lf 96217938927759) (lf 3162371) (lf 96217938927759) (lf 96217938927759)) (node (lf 1062952877763625100) (lf 9371720687753653223440) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9445602264933327044768) (lf 9371873826633658515502) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 59930162339885)) (node (node (lf 47832447049751) (lf 3162419) (lf 47832447049751) (lf 47832447049751)) (node (lf 103916265447573) (lf 9298122862643030704144) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609439662223) (lf 9298276005921082507318) (lf 122609439662223) (lf 122609439662223)) (lf 16443662515)) (node (node (lf 103914654638221) (lf 3195253) (lf 103914654638221) (lf 103914654638221)) (node (lf 138001528627387) (lf 7600878300367170224158) (lf 138001528627387) (lf 138001528627387)) (node (lf 1549304248285167688) (lf 9150548940839411433544) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 2039929)))) (node (node (node (node (lf 9518817189505810874372) (lf 16980599027) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 105014166282395) (lf 3178881) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738221977645) (lf 8855364983772758523934) (lf 35738221977645) (lf 35738221977645)) (node (lf 1728667) (lf 9150666036628746534988) (lf 1728667) (lf 1728667))) (node (node (lf 42333143965709) (lf 70927023808609) (lf 42333143965709) (lf 42333143965709)) (node (lf 466953) (lf 1117010363385823299) (lf 466953) (lf 466953)) (node (lf 140200686117047) (lf 9150548925446248644652) (lf 140200686117047) (lf 140200686117047)) (lf 7852630117)) (node (node (lf 88520417992845) (lf 3178765) (lf 88520417992845) (lf 88520417992845)) (node (lf 16174686381) (lf 7379517363785671557136) (lf 16174686381) (lf 16174686381)) (node (lf 98531217821732469624815622) (lf 9297978767246163886132) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9298240007368015970476)) (node (node (lf 10134659209) (lf 3375425) (lf 10134659209) (lf 10134659209)) (node (lf 105015777091763) (lf 7084333436405832597532) (lf 105015777091763) (lf 105015777091763)) (node (lf 7584096329) (lf 8855446063959214129210) (lf 7584096329) (lf 7584096329)) (lf 112434676543674628493180980))) (node (node (node (lf 9592469058911473827845) (lf 114852675792889672658288700) (lf 9592469058911473827845) (lf 9592469058911473827845)) (node (lf 8191210140077751713934) (lf 1080953530431176720) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557187757) (lf 7084333445201925619756) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101321423) (lf 9298276019115222040654) (lf 15101321423) (lf 15101321423))) (node (node (lf 95118293082253) (lf 116061638510497148659695680) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515657) (lf 9150287701274697891856) (lf 1515657) (lf 1515657)) (node (lf 9371810785588483047582) (lf 7084387489496965791790) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1908967)) (node (node (lf 10134659219) (lf 3293461) (lf 10134659219) (lf 10134659219)) (node (lf 133603213615283) (lf 8265006115321614434320) (lf 133603213615283) (lf 133603213615283)) (node (lf 13490512009) (lf 7896071254737473241142) (lf 13490512009) (lf 13490512009)) (lf 17114652847)) (node (node (lf 10671595675) (lf 3293521) (lf 10671595675) (lf 10671595675)) (node (lf 7010591510958326464662) (lf 9371873816738053865500) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7986667591) (lf 9298086860234290741312) (lf 7986667591) (lf 7986667591)) (lf 66528440279095))) (node (node (node (lf 10134610055) (lf 9445872513900345131196) (lf 10134610055) (lf 10134610055)) (node (lf 106113677910161) (lf 1116988376039227438) (lf 106113677910161) (lf 106113677910161)) (node (lf 9298023808194401697964) (lf 7084387488397454164012) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8657838113) (lf 9298240000213807661152) (lf 8657838113) (lf 8657838113))) (node (node (lf 25840603750407) (lf 141304224686305) (lf 25840603750407) (lf 25840603750407)) (node (lf 59927477723149) (lf 6641602564839673528336) (lf 59927477723149) (lf 59927477723149)) (node (lf 106115691389089) (lf 900815588623450158) (lf 106115691389089) (lf 106115691389089)) (lf 9150666052579048063176)) (node (node (lf 10182981046450943836164) (lf 3244321) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 64325524299797) (lf 927820693713305616) (lf 64325524299797) (lf 64325524299797)) (node (lf 15906480269) (lf 1135007169977679926) (lf 15906480269) (lf 15906480269)) (lf 16175177905)) (node (node (lf 33537050976269) (lf 3342691) (lf 33537050976269) (lf 33537050976269)) (node (lf 16711688377) (lf 7600842271570151194654) (lf 16711688377) (lf 16711688377)) (node (lf 9076798001593970114710) (lf 8265060189303468556360) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 136905775440087))) (node (node (node (lf 1187977) (lf 141304358953151) (lf 1187977) (lf 1187977)) (node (lf 15369347237) (lf 1080966176089964602) (lf 15369347237) (lf 15369347237)) (node (lf 34638576148527) (lf 9371810775139363586092) (lf 34638576148527) (lf 34638576148527)) (node (lf 942187) (lf 1933420) (lf 942187) (lf 942187))) (node (node (lf 113811198697611) (lf 3227907) (lf 113811198697611) (lf 113811198697611)) (node (lf 4228243471) (lf 7084333429808762830864) (lf 4228243471) (lf 4228243471)) (node (lf 15369609417) (lf 9150548926545760272430) (lf 15369609417) (lf 15369609417)) (lf 110016382146554406048989228)) (node (node (lf 10256777044238822162438) (lf 3309875) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 134702859460773) (lf 9371954874934276915216) (lf 134702859460773) (lf 134702859460773)) (node (lf 5302231113) (lf 7600923351756606799930) (lf 5302231113) (lf 5302231113)) (lf 16846315699)) (node (node (lf 121508719730829) (lf 3342709) (lf 121508719730829) (lf 121508719730829)) (node (lf 138001528610995) (lf 8264979101420431556638) (lf 138001528610995) (lf 138001528610995)) (node (lf 761883) (lf 9150593976835685220424) (lf 761883) (lf 761883)) (lf 8658034805)))) (node (node (node (node (lf 1335429) (lf 17114816747) (lf 1335429) (lf 1335429)) (node (lf 122608365609119) (lf 89619861889040) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723839311917) (lf 8855401012569777553438) (lf 68723839311917) (lf 68723839311917)) (node (lf 9224371956932425629850) (lf 1117005965339295822) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 80999653353768227677749252) (lf 70927023611969) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1368229) (lf 1117015860944044099) (lf 1368229) (lf 1368229)) (node (lf 105015911309471) (lf 9298167914032467279916) (lf 105015911309471) (lf 105015911309471)) (lf 16443613413)) (node (node (lf 88520417976457) (lf 3293453) (lf 88520417976457) (lf 88520417976457)) (node (lf 8855301943827497320592) (lf 8264961079325340647440) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 113812943986823) (lf 8265069185507607035956) (lf 113812943986823) (lf 113812943986823)) (lf 16175161551)) (node (node (lf 10805747849) (lf 3547567) (lf 10805747849) (lf 10805747849)) (node (lf 135802505339063) (lf 7896026204447548293148) (lf 135802505339063) (lf 135802505339063)) (node (lf 12396716473472877428808) (lf 7527172407557188288576) (lf 12396716473472877428808) (lf 12396716473472877428808)) (lf 139104664576181))) (node (node (node (lf 10000375941) (lf 139105067245757) (lf 10000375941) (lf 10000375941)) (node (lf 10625612834976808796176) (lf 783720897659125804) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 103916399665309) (lf 8855220876281263800364) (lf 103916399665309) (lf 103916399665309)) (node (lf 17114587351) (lf 1117015860944044116) (lf 17114587351) (lf 17114587351))) (node (node (lf 112711552966797) (lf 116061638501487749844697152) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959808045) (lf 6641539514444890226704) (lf 3959808045) (lf 3959808045)) (node (lf 70922862583869) (lf 8855274920576303972398) (lf 70922862583869) (lf 70922862583869)) (lf 1892551)) (node (node (lf 10403111059) (lf 3227927) (lf 10403111059) (lf 10403111059)) (node (lf 133603213598867) (lf 9371810759746200797200) (lf 133603213598867) (lf 133603213598867)) (node (lf 15772262603) (lf 8265042165009354391606) (lf 15772262603) (lf 15772262603)) (lf 1144046262452797614)) (node (node (lf 10671579283) (lf 3211609) (lf 10671579283) (lf 10671579283)) (node (lf 9076653869361651826838) (lf 8855446047466539712540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 8855401031261475225664) (lf 135804116164807) (lf 135804116164807)) (lf 65427854778423))) (node (node (node (lf 13355901063) (lf 9445872510601273245884) (lf 13355901063) (lf 13355901063)) (node (lf 15100813469) (lf 837769597188259894) (lf 15100813469) (lf 15100813469)) (node (lf 9298023808193998979228) (lf 8855274919476792344620) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 123709958095008) (lf 9372081019704308629600) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 81605370723237347941498886) (lf 141303956119745) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915460010125) (lf 7527046280379342618640) (lf 103915460010125) (lf 103915460010125)) (node (lf 141300197728441) (lf 8265060175009817395246) (lf 141300197728441) (lf 141300197728441)) (lf 16846266603)) (node (node (lf 10182981059645553156100) (lf 3408169) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 101716973740181) (lf 9150512881256066826256) (lf 101716973740181) (lf 101716973740181)) (node (lf 5302214727) (lf 9298122883533751631926) (lf 5302214727) (lf 5302214727)) (lf 1153054011597586608)) (node (node (lf 88521223397525) (lf 3244397) (lf 88521223397525) (lf 88521223397525)) (node (lf 4228358203) (lf 8855220868584682405918) (lf 4228358203) (lf 4228358203)) (node (lf 8120967255) (lf 8265069196502723313736) (lf 8120967255) (lf 8120967255)) (lf 135805995245751))) (node (node (node (lf 1006739467) (lf 140204578889919) (lf 1006739467) (lf 1006739467)) (node (lf 1368103) (lf 1008916278633300040) (lf 1368103) (lf 1368103)) (node (lf 69823216705583) (lf 7600977387255553949740) (lf 69823216705583) (lf 69823216705583)) (lf 1892581)) (node (node (lf 6420178585566483398790) (lf 3293443) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015105872015) (lf 8264925050528321617936) (lf 105015105872015) (lf 105015105872015)) (node (lf 15302492360) (lf 9298167915131978907694) (lf 15302492360) (lf 15302492360)) (lf 139104127639757)) (node (node (lf 12282159251) (lf 3473717) (lf 12282159251) (lf 12282159251)) (node (lf 9002857885867424759972) (lf 9298275985030361579536) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510207049) (lf 9298023806540972556346) (lf 6510207049) (lf 6510207049)) (lf 68727597867123)) (node (node (lf 8117414155484147122316) (lf 3252619) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1126004373065261210) (lf 8265006123018195828766) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 104576584825608356753915930) (lf 9298276015816687157320) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 136905775554745))))) (node (node (node (node (node (lf 155653) (lf 9445854497302812360888) (lf 155653) (lf 155653)) (node (lf 34636831121423) (lf 3187075) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738222026797) (lf 9298059819944828796958) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810587) (lf 1117004865827668044) (lf 1810587) (lf 1810587))) (node (node (lf 13624254603) (lf 9445881521099733975230) (lf 13624254603) (lf 13624254603)) (node (lf 12282290311) (lf 1117004868713644108) (lf 12282290311) (lf 12282290311)) (node (lf 69823216607263) (lf 9298077842039919706156) (lf 69823216607263) (lf 69823216607263)) (lf 1990887)) (node (node (lf 7600842271574514024582) (lf 3416479) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7583834161) (lf 6715425569931664982032) (lf 7583834161) (lf 7583834161)) (node (lf 1630279) (lf 9298276001523035996206) (lf 1630279) (lf 1630279)) (lf 132507057627309)) (node (node (lf 14429642887) (lf 3277117) (lf 14429642887) (lf 14429642887)) (node (lf 31339772796951) (lf 6420241642551826022428) (lf 31339772796951) (lf 31339772796951)) (node (lf 7583948817) (lf 8265060181606887161914) (lf 7583948817) (lf 7583948817)) (lf 68727597867061))) (node (node (node (lf 1335435) (lf 2072701) (lf 1335435) (lf 1335435)) (node (lf 122608365592727) (lf 819744752043212816) (lf 122608365592727) (lf 122608365592727)) (node (lf 68723570745373) (lf 9298167906335885885470) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980353229) (lf 8855446074954330406990) (lf 16980353229) (lf 16980353229))) (node (node (lf 81000834017453136398098436) (lf 70926889525313) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1450149) (lf 6420169578360718196752) (lf 1450149) (lf 1450149)) (node (lf 140200551833775) (lf 8264952088618760306734) (lf 140200551833775) (lf 140200551833775)) (lf 1892455)) (node (node (lf 792721505079378060) (lf 3260687) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11289920813158069854226) (lf 7600896307069098344464) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 963883583378350214) (lf 8855446060660679245876) (lf 963883583378350214) (lf 963883583378350214)) (lf 17114734799)) (node (node (lf 101165137297544) (lf 3293511) (lf 101165137297544) (lf 101165137297544)) (node (lf 100617327796375) (lf 8855301932278463594524) (lf 100617327796375) (lf 100617327796375)) (node (lf 12396716473472743178256) (lf 7600977398250670227520) (lf 12396716473472743178256) (lf 12396716473472743178256)) (lf 1135043461982863540))) (node (node (node (lf 1351813) (lf 141304224653501) (lf 1351813) (lf 1351813)) (node (lf 10805829789) (lf 1008900885470511148) (lf 10805829789) (lf 10805829789)) (node (lf 106115557073053) (lf 9150395803058917769260) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918370892693662) (lf 9150593984532266614870) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 7527046286980775231620) (lf 141304358969569) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1342130966965354506) (lf 7895918111459421437968) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 96718788228421268288176160) (lf 7600923345159537033262) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 15638257865)) (node (node (lf 7748434236364146507923) (lf 3375389) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929061901273685835922) (lf 7600977371862391160848) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1679437) (lf 8265069186607118663734) (lf 1679437) (lf 1679437)) (lf 1974385)) (node (node (lf 6862900449933387776138) (lf 3473755) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416639157) (lf 7084324430306089467934) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068439) (lf 9298167925027583557696) (lf 135804653068439) (lf 135804653068439)) (lf 113039213253971785714155574))) (node (node (node (lf 4899020805) (lf 14093889002893577273406) (lf 4899020805) (lf 4899020805)) (node (lf 8265006124671624773776) (lf 963870381587324982) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 69823350956091) (lf 7600923344060025405484) (lf 69823350956091) (lf 69823350956091)) (node (lf 843877) (lf 1212436) (lf 843877) (lf 843877))) (node (node (lf 113809185431691) (lf 9482770506746634698944) (lf 113809185431691) (lf 113809185431691)) (node (lf 1062952877965025444) (lf 8855211853688846254096) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 9445602264933595545776) (lf 8855364992568851546158) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 68727060930637)) (node (node (lf 810733704834072708) (lf 3260715) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 99517816152213) (lf 8265105194513416765456) (lf 99517816152213) (lf 99517816152213)) (node (lf 113813078204559) (lf 9371954895824997842998) (lf 113813078204559) (lf 113813078204559)) (lf 16577896691)) (node (node (lf 88521223348365) (lf 3375473) (lf 88521223348365) (lf 88521223348365)) (node (lf 8254873651) (lf 9297969747952281223198) (lf 8254873651) (lf 8254873651)) (node (lf 12691900407449786155080) (lf 1080973869248577608) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 9150697582724241866934)))) (node (node (node (node (lf 548871) (lf 1153058410180968632) (lf 548871) (lf 548871)) (node (lf 86441664234464075638292494) (lf 3359103) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 33539064438813) (lf 927828390294700062) (lf 33539064438813) (lf 33539064438813)) (node (lf 1826971) (lf 8855446073854818779212) (lf 1826971) (lf 1826971))) (node (node (lf 1155085) (lf 70927023841377) (lf 1155085) (lf 1155085)) (node (lf 303113) (lf 123156241842260) (lf 303113) (lf 303113)) (node (lf 106115691405495) (lf 8855364991469339918380) (lf 106115691405495) (lf 106115691405495)) (lf 1990819)) (node (node (lf 2214731791) (lf 3482023) (lf 2214731791) (lf 2214731791)) (node (lf 16174686383) (lf 8264952072126085890064) (lf 16174686383) (lf 16174686383)) (node (lf 98531217821735768226848834) (lf 7896026217641687826484) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 9298240007368016167116)) (node (node (lf 118209782210711) (lf 3244351) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424633258007) (lf 9150359765465805717532) (lf 65424633258007) (lf 65424633258007)) (node (lf 7584096333) (lf 1008908577555513402) (lf 7584096333) (lf 7584096333)) (lf 112434676557187077582389300))) (node (node (node (lf 872488965) (lf 70926889492541) (lf 872488965) (lf 872488965)) (node (lf 8191210140627843104918) (lf 79170474893328) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 95509714816837451367415836) (lf 6641611587432091074604) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 6376054815) (lf 9150666037728258162766) (lf 6376054815) (lf 6376054815))) (node (node (lf 112710479093899) (lf 70926620958785) (lf 112710479093899) (lf 112710479093899)) (node (lf 1515697) (lf 7600761199080276983824) (lf 1515697) (lf 1515697)) (node (lf 9371810785588751548590) (lf 8264961095818015064110) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 7986798631)) (node (node (lf 1543675923) (lf 3195157) (lf 1543675923) (lf 1543675923)) (node (lf 100617462112403) (lf 7379562399781945344016) (lf 100617462112403) (lf 100617462112403)) (node (lf 1646665) (lf 7896044233139708969014) (lf 1646665) (lf 1646665)) (lf 17114685615)) (node (node (lf 2080612379) (lf 3211601) (lf 2080612379) (lf 2080612379)) (node (lf 135802505322663) (lf 7896107269240841109532) (lf 135802505322663) (lf 135802505322663)) (node (lf 133055269986450) (lf 8265069192104676802624) (lf 133055269986450) (lf 133055269986450)) (lf 2023543))) (node (node (node (lf 4764917767) (lf 139104664395965) (lf 4764917767) (lf 4764917767)) (node (lf 10805829777) (lf 927837191689322542) (lf 10805829777) (lf 10805829777)) (node (lf 139100905971869) (lf 8264961094718503436332) (lf 139100905971869) (lf 139100905971869)) (node (lf 1056865) (lf 9298276023513268551766) (lf 1056865) (lf 1056865))) (node (node (lf 25840603766799) (lf 141304224751857) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094009357) (lf 9297870661063897497616) (lf 4094009357) (lf 4094009357)) (node (lf 106115691421873) (lf 9298023799943902789678) (lf 106115691421873) (lf 106115691421873)) (lf 16712081641)) (node (node (lf 46732801187861) (lf 3522847) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325524299827) (lf 8855355968876922372112) (lf 64325524299827) (lf 64325524299827)) (node (lf 130305886871693) (lf 963870381587464246) (lf 130305886871693) (lf 130305886871693)) (lf 13577380161132188991536)) (node (node (lf 18143888187405) (lf 3228003) (lf 18143888187405) (lf 18143888187405)) (node (lf 1515701) (lf 6715398556030482104350) (lf 1515701) (lf 1515701)) (node (lf 1108007568553951382) (lf 9372026958916594040896) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 136905775538359))) (node (node (node (lf 9731907717) (lf 17249067259) (lf 9731907717) (lf 9731907717)) (node (lf 3020201989) (lf 1116992771199623222) (lf 3020201989) (lf 3020201989)) (node (lf 35738356146207) (lf 8855301941074556616748) (lf 35738356146207) (lf 35738356146207)) (node (lf 876647) (lf 1540156) (lf 876647) (lf 876647))) (node (node (lf 113810124972175) (lf 3187075) (lf 113810124972175) (lf 113810124972175)) (node (lf 8707709976289488437388) (lf 6641611572038928285712) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9445602263833815416992) (lf 1116988373153251374) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 68726792233005)) (node (node (lf 10256632915856606773254) (lf 3195187) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 134702859493557) (lf 8855446040869469945872) (lf 134702859493557) (lf 134702859493557)) (node (lf 13893165199) (lf 9372062982216054931510) (lf 13893165199) (lf 13893165199)) (lf 16846348531)) (node (node (lf 103914386137229) (lf 3228021) (lf 103914386137229) (lf 103914386137229)) (node (lf 103916399648923) (lf 7896026205547059920926) (lf 103916399648923) (lf 103916399648923)) (node (lf 1549304248956272712) (lf 9298122893429356281928) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 70926621139061)))) (node (node (node (node (lf 1106053) (lf 16980599019) (lf 1106053) (lf 1106053)) (node (lf 88521357582479) (lf 3211649) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738221977629) (lf 9298086841542593069086) (lf 35738221977629) (lf 35738221977629)) (node (lf 2056395) (lf 9298239989218691383372) (lf 2056395) (lf 2056395))) (node (node (lf 24740957888517) (lf 70927023808577) (lf 24740957888517) (lf 24740957888517)) (node (lf 860217) (lf 1080987066810892384) (lf 860217) (lf 860217)) (node (lf 106115691307167) (lf 9298122878036193493036) (lf 106115691307167) (lf 106115691307167)) (lf 15906709733)) (node (node (lf 97316511015053) (lf 3195149) (lf 97316511015053) (lf 97316511015053)) (node (lf 12953460881) (lf 7600878292670588829712) (lf 12953460881) (lf 12953460881)) (node (lf 98531217821735768159698950) (lf 837768492375031860) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9298226494919463764140)) (node (node (lf 12416376981) (lf 3408193) (lf 12416376981) (lf 12416376981)) (node (lf 101717107957911) (lf 8855220867485170778140) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510157841) (lf 9150593969139103825978) (lf 6510157841) (lf 6510157841)) (lf 112434676557187076642734132))) (node (node (node (lf 9463472261) (lf 141304224768245) (lf 9463472261) (lf 9463472261)) (node (lf 1318945) (lf 1008895937198424092) (lf 1318945) (lf 1318945)) (node (lf 106115557187741) (lf 7527055302971760164908) (lf 106115557187741) (lf 106115557187741)) (node (lf 17114603743) (lf 9372062995410194464846) (lf 17114603743) (lf 17114603743))) (node (node (lf 112710479126669) (lf 116061638510497148659564608) (lf 112710479126669) (lf 112710479126669)) (node (lf 1908921) (lf 9297861653864642740240) (lf 1908921) (lf 1908921)) (node (lf 9371806279240076607646) (lf 7527109347266800336942) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 16577798375)) (node (node (lf 10403094675) (lf 3326229) (lf 10403094675) (lf 10403094675)) (node (lf 102816619585683) (lf 8855301925681393827856) (lf 102816619585683) (lf 102816619585683)) (node (lf 127556839325832) (lf 8265006136212335362102) (lf 127556839325832) (lf 127556839325832)) (lf 15503843503)) (node (node (lf 10537361555) (lf 3342673) (lf 10537361555) (lf 10537361555)) (node (lf 9076653869361651925158) (lf 1116978477548601372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839052823) (lf 9371873836529263165504) (lf 5839052823) (lf 5839052823)) (lf 65428660084791))) (node (node (node (lf 11208351879) (lf 9445872513900345000124) (lf 11208351879) (lf 11208351879)) (node (lf 123705863954577) (lf 1116988373153112110) (lf 123705863954577) (lf 123705863954577)) (node (lf 9298023808194401697948) (lf 837764094328520748) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 141302345490593) (lf 9372026976508780085344) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 43433863667727) (lf 141304224555201) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915728511117) (lf 6715389541134645952528) (lf 103915728511117) (lf 103915728511117)) (node (lf 141300197744825) (lf 8265042160611307880494) (lf 141300197744825) (lf 141300197744825)) (lf 1925227)) (node (node (lf 10182981059645553156114) (lf 3277089) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 93089501971846011145191444) (lf 7896134284241535614992) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130306960629901) (lf 8265105215404137693238) (lf 130306960629901) (lf 130306960629901)) (lf 17248952553)) (node (node (lf 85835946946058649289785356) (lf 3359079) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 2039993) (lf 783713202218582046) (lf 2039993) (lf 2039993)) (node (lf 6510272597) (lf 8855355999663247949896) (lf 6510272597) (lf 6510272597)) (lf 136905775308983))) (node (node (node (lf 13490069641) (lf 17249067231) (lf 13490069641) (lf 13490069641)) (node (lf 12148056197) (lf 900825489529700416) (lf 12148056197) (lf 12148056197)) (node (lf 34638576148511) (lf 7600959372857044434988) (lf 34638576148511) (lf 34638576148511)) (node (lf 876611) (lf 1998964) (lf 876611) (lf 876611))) (node (node (lf 96217938911367) (lf 3252619) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015240155279) (lf 7379481334988652527632) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758963845) (lf 9298122879135705120814) (lf 13758963845) (lf 13758963845)) (lf 110016824881924623630434348)) (node (node (lf 10256777044239291965446) (lf 3326259) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 134702859460757) (lf 9150666003643397701648) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510207053) (lf 864793388674187322) (lf 6510207053) (lf 6510207053)) (lf 16309182643)) (node (node (lf 6936696433977169445004) (lf 3162487) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 855787295844221082) (lf 8855274911780210950174) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1007711) (lf 9298167929425630068808) (lf 1007711) (lf 1007711)) (lf 8121131113)))) (node (node (node (node (lf 1138823) (lf 17114816699) (lf 1138823) (lf 1138823)) (node (lf 87421577519247) (lf 774708755769425936) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723839311901) (lf 9150548917749667250206) (lf 68723839311901) (lf 68723839311901)) (node (lf 8389369885) (lf 8265105228598277226574) (lf 8389369885) (lf 8389369885))) (node (node (lf 81000833945388945089052676) (lf 70926889590897) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450151) (lf 1135030262339436640) (lf 1450151) (lf 1450151)) (node (lf 140200551866551) (lf 9371954890327439704108) (lf 140200551866551) (lf 140200551866551)) (lf 1941733)) (node (node (lf 97317584773261) (lf 3326221) (lf 97317584773261) (lf 97317584773261)) (node (lf 1466419) (lf 9150404794865009737744) (lf 1466419) (lf 1466419)) (node (lf 127008023060679) (lf 1080962874132299828) (lf 127008023060679) (lf 127008023060679)) (lf 16175161519)) (node (node (lf 12416458901) (lf 3162439) (lf 12416458901) (lf 12416458901)) (node (lf 135802102669463) (lf 8264961085922410414108) (lf 135802102669463) (lf 135802102669463)) (node (lf 12396644405983100600336) (lf 7600959383852160712768) (lf 12396644405983100600336) (lf 12396644405983100600336)) (lf 139104933028069))) (node (node (node (lf 11074117765) (lf 139105067180221) (lf 11074117765) (lf 11074117765)) (node (lf 10625756950164884652048) (lf 810742501865848876) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 139100906021045) (lf 9297942734051098345516) (lf 139100906021045) (lf 139100906021045)) (node (lf 14967038111) (lf 1117024657037197396) (lf 14967038111) (lf 14967038111))) (node (node (lf 6346382602072256233604) (lf 141304359002361) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7181131823) (lf 6715326490739862650896) (lf 7181131823) (lf 7181131823)) (node (lf 70922862583841) (lf 9150422825756193669166) (lf 70922862583841) (lf 70922862583841)) (lf 1892519)) (node (node (lf 12013723795) (lf 3277079) (lf 12013723795) (lf 12013723795)) (node (lf 6863008549520194945170) (lf 7896107262643771342864) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 13758980235) (lf 7896125297933001785398) (lf 13758980235) (lf 13758980235)) (lf 1080992568866095278)) (node (node (lf 10671579275) (lf 3227993) (lf 10671579275) (lf 10671579275)) (node (lf 9076653868811560468630) (lf 9150593952646429409308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 9150548936441364922432) (lf 118211661586583) (lf 118211661586583)) (lf 113039213253971786519593046))) (node (node (node (lf 13356032135) (lf 2089087) (lf 13356032135) (lf 13356032135)) (node (lf 12953329809) (lf 900819991971561526) (lf 12953329809) (lf 12953329809)) (node (lf 1564735) (lf 9150422824656682041388) (lf 1564735) (lf 1564735)) (node (lf 1153045214564941984) (lf 9298276037806919712880) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 81605370723245044590043146) (lf 141303419248833) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 130304812884133) (lf 7600833256674315042832) (lf 130304812884133) (lf 130304812884133)) (node (lf 106115557105825) (lf 8855355985369596788782) (lf 106115557105825) (lf 106115557105825)) (lf 15906726091)) (node (node (lf 10537312403) (lf 3457321) (lf 10537312403) (lf 10537312403)) (node (lf 134702591025331) (lf 9298086833846011674640) (lf 134702591025331) (lf 134702591025331)) (node (lf 6375989319) (lf 9371909859828724056118) (lf 6375989319) (lf 6375989319)) (lf 1990771)) (node (node (lf 88521223397517) (lf 3260781) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094124083) (lf 9150368773764572102686) (lf 4094124083) (lf 4094124083)) (node (lf 8120885321) (lf 8855365006862502707272) (lf 8120885321) (lf 8120885321)) (lf 140204310192311))) (node (node (node (lf 106507) (lf 17114816703) (lf 106507) (lf 106507)) (node (lf 6912598055) (lf 1080973872671359048) (lf 6912598055) (lf 6912598055)) (node (lf 69823216705567) (lf 7896125292435443646508) (lf 69823216705567) (lf 69823216705567)) (lf 1925349)) (node (node (lf 7600770206283894702214) (lf 3318163) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819226791) (lf 8855220860888101011472) (lf 12819226791) (lf 12819226791)) (node (lf 13691846788) (lf 9371954891426951331886) (lf 13691846788) (lf 13691846788)) (lf 130307900154029)) (node (node (lf 14429642899) (lf 3359031) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424759956) (lf 9372062961325334003728) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7583948873) (lf 7896107285733515526202) (lf 7583948873) (lf 7583948873)) (lf 66528306159701)) (node (node (lf 8117414157133615890572) (lf 3277175) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1126003273486450842) (lf 8855301933377975222302) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1827037) (lf 9372081006510169096264) (lf 1827037) (lf 1827037)) (lf 141303956300009))))) (node (node (node (node (node (lf 548869) (lf 1153058410315284664) (lf 548869) (lf 548869)) (node (lf 17044242358287) (lf 3219847) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738222026781) (lf 918821191039942686) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827027) (lf 8855401037858544992332) (lf 1827027) (lf 1827027))) (node (node (lf 10403045515) (lf 2105473) (lf 10403045515) (lf 10403045515)) (node (lf 8486322024707295297670) (lf 1144026466477916236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 96114251527134608856891422) (lf 9371864818334892130348) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 1892515)) (node (node (lf 1187857) (lf 3424517) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 7527082309176361648144) (lf 11879702701) (lf 11879702701)) (node (lf 43435608825863) (lf 9372062977818008420398) (lf 43435608825863) (lf 43435608825863)) (lf 139104127590605)) (node (node (lf 14429905047) (lf 3309885) (lf 14429905047) (lf 14429905047)) (node (lf 34638307680279) (lf 6715389547731715719196) (lf 34638307680279) (lf 34638307680279)) (node (lf 6510190665) (lf 9371864826031473524794) (lf 6510190665) (lf 6510190665)) (lf 66528305913909))) (node (node (node (lf 1335443) (lf 68727732084845) (lf 1335443) (lf 1335443)) (node (lf 122608365592719) (lf 837759150552727568) (lf 122608365592719) (lf 122608365592719)) (node (lf 95507501207548606221221916) (lf 9371954882630858309662) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 14832738461) (lf 9150593980134220103758) (lf 14832738461) (lf 14832738461))) (node (node (lf 86321394720907) (lf 70926889394241) (lf 86321394720907) (lf 86321394720907)) (node (lf 1515685) (lf 6641530507245635469328) (lf 1515685) (lf 1515685)) (node (lf 140200551833759) (lf 7527091332868290822190) (lf 140200551833759) (lf 140200551833759)) (lf 7986815079)) (node (node (lf 792721505079378056) (lf 3293455) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 11289920815357093109778) (lf 8264979093723850162192) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1035941177416278150) (lf 9150593965840568942644) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 17114734767)) (node (node (lf 101165808402568) (lf 3342663) (lf 101165808402568) (lf 101165808402568)) (node (lf 135801968418983) (lf 9150449837458353291292) (lf 135801968418983) (lf 135801968418983)) (node (lf 102158438002440724053245970) (lf 8265060184905422045248) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1117027414004498612))) (node (node (node (lf 1105927) (lf 141304224522429) (lf 1105927) (lf 1105927)) (node (lf 88521357631633) (lf 819750800632234030) (lf 88521357631633) (lf 88521357631633)) (node (lf 139101174472877) (lf 7084369473998944649260) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843297) (lf 9298167937122211463254) (lf 1843297) (lf 1843297))) (node (node (lf 7527046286980976582788) (lf 141304358969537) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1342130966965370890) (lf 8264852992934283558928) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 96718788228421268019740704) (lf 8265006131814288850990) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16175145189)) (node (node (lf 1220629) (lf 3391773) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 918813494458548240) (lf 1482805) (lf 1482805)) (node (lf 7315496973) (lf 8855364996966898057270) (lf 7315496973) (lf 7315496973)) (lf 7584194665)) (node (node (lf 1286173) (lf 3318163) (lf 1286173) (lf 1286173)) (node (lf 12953526455) (lf 8264916051025648255006) (lf 12953526455) (lf 12953526455)) (node (lf 135804116066455) (lf 9371954901322555981888) (lf 135804116066455) (lf 135804116066455)) (lf 113039213249465437307715638))) (node (node (node (lf 9731907719) (lf 14093889002893308837950) (lf 9731907719) (lf 9731907719)) (node (lf 1351843) (lf 1008906383028650038) (lf 1351843) (lf 1351843)) (node (lf 35738356211759) (lf 864785692092792876) (lf 35738356211759) (lf 35738356211759)) (node (lf 876645) (lf 1228822) (lf 876645) (lf 876645))) (node (node (lf 96216999387271) (lf 9482770504547611443392) (lf 96216999387271) (lf 96216999387271)) (node (lf 1062946280693858444) (lf 9150359758868735950864) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9445602264933595545760) (lf 9150512897748741242926) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 68727060930605)) (node (node (lf 1237015) (lf 3309867) (lf 1237015) (lf 1237015)) (node (lf 134702322573477) (lf 8855401004873196158992) (lf 134702322573477) (lf 134702322573477)) (node (lf 13893197967) (lf 9298239977124063477814) (lf 13893197967) (lf 13893197967)) (lf 16846332147)) (node (node (lf 103914654638229) (lf 3482023) (lf 103914654638229) (lf 103914654638229)) (node (lf 105016045559987) (lf 7084369466302363254814) (lf 105016045559987) (lf 105016045559987)) (node (lf 1549291054145634376) (lf 1117002666804412488) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 9372063017957162926262)))) (node (node (node (node (lf 155659) (lf 8523849851) (lf 155659) (lf 155659)) (node (lf 88521357615255) (lf 3383707) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570860077) (lf 7896134291938117009438) (lf 68723570860077) (lf 68723570860077)) (node (lf 1728715) (lf 9150593979034708475980) (lf 1728715) (lf 1728715))) (node (node (lf 24740152582149) (lf 70927023841345) (lf 24740152582149) (lf 24740152582149)) (node (lf 466993) (lf 136347495596099) (lf 466993) (lf 466993)) (node (lf 106115691405487) (lf 9298086849239174463532) (lf 106115691405487) (lf 106115691405487)) (lf 1089999768121016482)) (node (node (lf 2214731789) (lf 3514795) (lf 2214731789) (lf 2214731789)) (node (lf 12953460909) (lf 9150395787665754980368) (lf 12953460909) (lf 12953460909)) (node (lf 98530627489893313900199942) (lf 8264961099116549947444) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9298240007368016167084)) (node (node (lf 7896026205551422750854) (lf 3277119) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65425170161687) (lf 9297933718055750565916) (lf 65425170161687) (lf 65425170161687)) (node (lf 6510190609) (lf 1116994970223018042) (lf 6510190609) (lf 6510190609)) (lf 112434676557187077582258228))) (node (node (node (lf 1409359877) (lf 68727329366109) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140627843104910) (lf 963849490866397200) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 95509714830349899516968988) (lf 6715398563727063498796) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6375989279) (lf 9298239990318203011150) (lf 6375989279) (lf 6375989279))) (node (node (lf 112711552835723) (lf 70926084087873) (lf 112711552835723) (lf 112711552835723)) (node (lf 1450121) (lf 8264843985735028801552) (lf 1450121) (lf 1450121)) (node (lf 9371810785588751548574) (lf 8855256906177794457646) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 6912794663)) (node (node (lf 3422724115) (lf 3227925) (lf 3422724115) (lf 3422724115)) (node (lf 133602945179827) (lf 7527136352371890192400) (lf 133602945179827) (lf 133602945179827)) (node (lf 598087) (lf 8264979114614571089974) (lf 598087) (lf 598087)) (lf 15772278959)) (node (node (lf 3959660571) (lf 3244369) (lf 3959660571) (lf 3959660571)) (node (lf 135802505322647) (lf 7896134290838605381660) (lf 135802505322647) (lf 135802505322647)) (node (lf 7852433429) (lf 8855365002464456196160) (lf 7852433429) (lf 7852433429)) (lf 69827109511255))) (node (node (node (lf 9597689991) (lf 139104127525053) (lf 9597689991) (lf 9597689991)) (node (lf 12953329823) (lf 1008901984982138926) (lf 12953329823) (lf 12953329823)) (node (lf 139100905906333) (lf 9150404810258172526636) (lf 139100905906333) (lf 139100905906333)) (node (lf 794657) (lf 9372062999808240975958) (lf 794657) (lf 794657))) (node (node (lf 43432789811215) (lf 141304224751841) (lf 43432789811215) (lf 43432789811215)) (node (lf 7315365933) (lf 9371657637358869921808) (lf 7315365933) (lf 7315365933)) (node (lf 106115691421857) (lf 9371810776238875213870) (lf 106115691421857) (lf 106115691421857)) (lf 16175145161)) (node (node (lf 46732801122309) (lf 3178785) (lf 46732801122309) (lf 46732801122309)) (node (lf 64324987412517) (lf 9150503874056812068880) (lf 64324987412517) (lf 64324987412517)) (node (lf 15906611405) (lf 1008906378532257846) (lf 15906611405) (lf 15906611405)) (lf 16175177961)) (node (node (lf 33537319477269) (lf 3260771) (lf 33537319477269) (lf 33537319477269)) (node (lf 16711622837) (lf 7084333437505344225310) (lf 16711622837) (lf 16711622837)) (node (lf 1108003719927611542) (lf 918844280784126024) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 140204444672215))) (node (node (node (lf 1122437) (lf 141304358985919) (lf 1122437) (lf 1122437)) (node (lf 3557072901) (lf 900822190994817082) (lf 3557072901) (lf 3557072901)) (node (lf 69823350956079) (lf 9150449846254446313516) (lf 69823350956079) (lf 69823350956079)) (node (lf 942183) (lf 1556542) (lf 942183) (lf 942183))) (node (node (lf 113811198713999) (lf 3195139) (lf 113811198713999) (lf 113811198713999)) (node (lf 1433647) (lf 6715398548333900709904) (lf 1433647) (lf 1433647)) (node (lf 581699) (lf 8265105211006091182126) (lf 581699) (lf 581699)) (lf 110016824881924623630630988)) (node (node (lf 10256777031044682629126) (lf 3227955) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 134702591025301) (lf 9150593946049359642640) (lf 134702591025301) (lf 134702591025301)) (node (lf 14966972559) (lf 9372080996614564446262) (lf 14966972559) (lf 14966972559)) (lf 16577880275)) (node (node (lf 121506572181645) (lf 3277173) (lf 121506572181645) (lf 121506572181645)) (node (lf 138001394393267) (lf 8264961087021922041886) (lf 138001394393267) (lf 138001394393267)) (node (lf 1549304248956256328) (lf 9371909869724328706120) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 8121147509)))) (node (node (node (node (lf 1138821) (lf 16980598971) (lf 1138821) (lf 1138821)) (node (lf 105014166282391) (lf 3244417) (lf 105014166282391) (lf 105014166282391)) (node (lf 68723839311925) (lf 1116979577060229150) (lf 68723839311925) (lf 68723839311925)) (node (lf 1663131) (lf 9372062994310682837068) (lf 1663131) (lf 1663131))) (node (node (lf 42333143932933) (lf 70927023743073) (lf 42333143932933) (lf 42333143932933)) (node (lf 860169) (lf 1080987063388209219) (lf 860169) (lf 860169)) (node (lf 140200686117023) (lf 8855446056262632734764) (lf 140200686117023) (lf 140200686117023)) (lf 16443580645)) (node (node (lf 88520417992841) (lf 3244301) (lf 88520417992841) (lf 88520417992841)) (node (lf 16174817457) (lf 819734302656217104) (lf 16174817457) (lf 16174817457)) (node (lf 118211393167559) (lf 864790090139303988) (lf 118211393167559) (lf 118211393167559)) (lf 9298240007367613317292)) (node (node (lf 10805764233) (lf 3506497) (lf 10805764233) (lf 10805764233)) (node (lf 135802102669491) (lf 810733700471226396) (lf 135802102669491) (lf 135802102669491)) (node (lf 7583899665) (lf 9298167921729048674362) (lf 7583899665) (lf 7583899665)) (lf 139104933028083))) (node (node (node (lf 10000343173) (lf 141304224768189) (lf 10000343173) (lf 10000343173)) (node (lf 18144022470673) (lf 783715955963707422) (lf 18144022470673) (lf 18144022470673)) (node (lf 139101174472891) (lf 7600842279266732589100) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101321375) (lf 9372081009808703979598) (lf 15101321375) (lf 15101321375))) (node (node (lf 112711552868493) (lf 116061638510497148122693696) (lf 112711552868493) (lf 112711552868493)) (node (lf 1908873) (lf 6346391609265000529936) (lf 1908873) (lf 1908873)) (node (lf 1581121) (lf 7600896323561772761134) (lf 1581121) (lf 1581121)) (lf 15638257863)) (node (node (lf 12013707411) (lf 3162391) (lf 12013707411) (lf 12013707411)) (node (lf 133603213631667) (lf 9150449830861283524624) (lf 133603213631667) (lf 133603213631667)) (node (lf 5302231115) (lf 900819986669961270) (lf 5302231115) (lf 5302231115)) (lf 17114456239)) (node (node (lf 10537361547) (lf 3227987) (lf 10537361547) (lf 10537361547)) (node (lf 9076653869361651925142) (lf 9150548916650155622428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7986667543) (lf 1116998268757901376) (lf 7986667543) (lf 7986667543)) (lf 69826975162455))) (node (node (node (lf 13355835527) (lf 9445872513899808129212) (lf 13355835527) (lf 13355835527)) (node (lf 123708011454623) (lf 900818892459933748) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298023808194401632412) (lf 7896044227642150830124) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 141302345474209) (lf 9298276029010826690656) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 81604190059559036492267526) (lf 141303956250849) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130304812916909) (lf 7084324422609508073488) (lf 130304812916909) (lf 130304812916909)) (node (lf 106115691323553) (lf 9150485876150976970798) (lf 106115691323553) (lf 106115691323553)) (lf 893035)) (node (node (lf 10182981059645083369476) (lf 3293473) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93091568025198314593222676) (lf 8265069165716397735952) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1062970472097464460) (lf 8855401025763917086774) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 17248952497)) (node (node (lf 85837127663780156267462668) (lf 3178861) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1531963) (lf 7895990176750040891422) (lf 1531963) (lf 1531963)) (node (lf 5839167561) (lf 927851480038883400) (lf 5839167561) (lf 5839167561)) (lf 140204310421719))) (node (node (node (lf 1646729) (lf 17249067199) (lf 1646729) (lf 1646729)) (node (lf 15369412773) (lf 105558753960000) (lf 15369412773) (lf 15369412773)) (node (lf 69823216705591) (lf 8265042159511796252716) (lf 69823216705591) (lf 69823216705591)) (node (lf 942147) (lf 2015350) (lf 942147) (lf 942147))) (node (node (lf 113810124955783) (lf 3260675) (lf 113810124955783) (lf 113810124955783)) (node (lf 12819243183) (lf 7527055287578597376016) (lf 12819243183) (lf 12819243183)) (node (lf 15369576581) (lf 8855446057362144362542) (lf 15369576581) (lf 15369576581)) (lf 110016824868412175078228012)) (node (node (lf 84023517546408279781031942) (lf 3391797) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 134702322458773) (lf 9298239956233342550032) (lf 134702322458773) (lf 134702322458773)) (node (lf 7583948877) (lf 8265006138411358617658) (lf 7583948877) (lf 7583948877)) (lf 9224480056519836713138)) (node (node (lf 8117288054694580748428) (lf 3211639) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1126004373065261234) (lf 7600923336363444011038) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 778267) (lf 9371954905720602493000) (lf 778267) (lf 778267)) (lf 141303956300021)))) (node (node (node (node (lf 1204359) (lf 16846315707) (lf 1204359) (lf 1204359)) (node (lf 105014032031895) (lf 774698305241579536) (lf 105014032031895) (lf 105014032031895)) (node (lf 33538661785629) (lf 9371909846634584522782) (lf 33538661785629) (lf 33538661785629)) (node (lf 15101305037) (lf 8855401038958056620110) (lf 15101305037) (lf 15101305037))) (node (node (lf 81000834017446539126980612) (lf 70926889590881) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1515687) (lf 1144037461594194016) (lf 1515687) (lf 1515687)) (node (lf 105015911243935) (lf 9298239971626505338924) (lf 105015911243935) (lf 105015911243935)) (lf 15906676901)) (node (node (lf 6493974569610265067656) (lf 3162383) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 32439284441139) (lf 9297978747454954586128) (lf 32439284441139) (lf 32439284441139)) (node (lf 118210990497927) (lf 1116991671688134708) (lf 118210990497927) (lf 118210990497927)) (lf 17114734823)) (node (node (lf 828750302433935496) (lf 3211591) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015642841255) (lf 837755298235498524) (lf 105015642841255) (lf 105015642841255)) (node (lf 12396716463577138528272) (lf 900825484228100160) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 139104933028021))) (node (node (node (lf 1155205) (lf 141304224719085) (lf 1155205) (lf 1155205)) (node (lf 87046201075363972919820304) (lf 837764099630121004) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 139100906021021) (lf 9371729710346070769708) (lf 139100906021021) (lf 139100906021021)) (node (lf 17114587343) (lf 1135043453861691476) (lf 17114587343) (lf 17114587343))) (node (node (lf 7526974222789667537028) (lf 141304359002337) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1342104577880981514) (lf 7084261372214724771856) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 70922862567457) (lf 9297996778346138517550) (lf 70922862567457) (lf 70922862567457)) (lf 16577781959)) (node (node (lf 14161207443) (lf 3293463) (lf 14161207443) (lf 14161207443)) (node (lf 8929061901273753084066) (lf 8265042144118633463824) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 13893197963) (lf 9150503894947532996662) (lf 13893197963) (lf 13893197963)) (lf 1144046262452601006)) (node (node (lf 12550660251) (lf 3277145) (lf 12550660251) (lf 12550660251)) (node (lf 4362543159) (lf 9372026939125384740892) (lf 4362543159) (lf 4362543159)) (node (lf 135804116164759) (lf 9298122889031309770816) (lf 135804116164759) (lf 135804116164759)) (lf 113039213253971786519593014))) (node (node (node (lf 7305658333200028598407) (lf 70927023792191) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15100813457) (lf 918834390481076278) (lf 15100813457) (lf 15100813457)) (node (lf 35738356244535) (lf 9297996777246626889772) (lf 35738356244535) (lf 35738356244535)) (node (lf 1153045214564941984) (lf 9372063014101892137072) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 81605370723245044590043142) (lf 9482770506747171700960) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 130303739076749) (lf 774698306382430224) (lf 130303739076749) (lf 130303739076749)) (node (lf 141300197728417) (lf 9150503890549486485550) (lf 141300197728417) (lf 141300197728417)) (lf 2056427)) (node (node (lf 12147925139) (lf 3162411) (lf 12147925139) (lf 12147925139)) (node (lf 103915996995749) (lf 963849490866536464) (lf 103915996995749) (lf 103915996995749)) (node (lf 5302181903) (lf 8855446061760190873654) (lf 5302181903) (lf 5302181903)) (lf 7986913395)) (node (node (lf 103914654638235) (lf 3309933) (lf 103914654638235) (lf 103914654638235)) (node (lf 4094124059) (lf 9371729702649489375262) (lf 4094124059) (lf 4094124059)) (node (lf 6510256201) (lf 9150512912042392404040) (lf 6510256201) (lf 6510256201)) (lf 9372063017957968363734))) (node (node (node (lf 122891) (lf 17114783967) (lf 122891) (lf 122891)) (node (lf 6912663591) (lf 1117002669690388552) (lf 6912663591) (lf 6912663591)) (node (lf 34638307647519) (lf 8265060173910305767468) (lf 34638307647519) (lf 34638307647519)) (lf 1990885)) (node (node (lf 7600842263877932630150) (lf 3350935) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11745419407) (lf 9150368766067990708240) (lf 11745419407) (lf 11745419407)) (node (lf 125358017413252) (lf 9150666020136072118318) (lf 125358017413252) (lf 125358017413252)) (lf 132507057823949)) (node (node (lf 12282224791) (lf 3178813) (lf 12282224791) (lf 12282224791)) (node (lf 9002839869819446395028) (lf 6346391615862070296604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5302198289) (lf 8265042167208377647162) (lf 5302198289) (lf 5302198289)) (lf 68727329415253)) (node (node (lf 1302559) (lf 3309943) (lf 1302559) (lf 1302559)) (node (lf 1126004372998078618) (lf 900806792530427934) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810643) (lf 7896134317226884448332) (lf 1810643) (lf 1810643)) (lf 141303956299961))))))
set_option maxRecDepth 524288 in
private def p529658 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40e5838d0ec605b47b4c3291ecf24e43daca0712d9072e17982ef035606bc103802f005a39840318293052200ac00280030002072c7368f5f1ce61b5c16782c50f6a3d964b385f702d921a60d78207005a3984015800500060004164886907063d92434c2c9035e081c0168e6100560014001800110d23d960b6893911e225841628f638dae3d867398f5f8d3a3b5a434c2c905e639bc17781ab035e081c0178e6500c6001400180010f6a39ac135813710d23a4473a875f1eb639b43d98f5f06820d1c2db87ef02de24dc49c893b127e23b447888f511fa27a44b0892313fe0b1406c86670cda1b5c2ac878d0f7a39cc415885d1dce39e27afc75f05e639bc1778063000a000c00086851ebe03642ac874310ba21dc73c87ed0b6e05bc49c893f11e223f44b089ff058a19b43de4f5f800a00047aec92311ea24ec2db816e8f671d7c135800700061a2436a86d906820b14739834712be258c349883111da23d44f489cd0f1a1ecc33c4f5b826e09ac1b083e7067921a60178e65026e09ac1648e6f035e018c0168293052239dc0e587710d7222041a085f906ca1cec34783130d3a0b923dac2f31cde0bbc0d581af040e018c017802d05260a44002800300020e3473b86b91102072c73685f90e86156406c8921124623c447a896112da24ec162816f0ce616c419387e9069a1d9473a45f9800a000c00086890daa1fa416285b112ce05bc2fbc8fd127d072e7378e77110239a42fc85f70be6100426781d9096625144a38911120a28344ca88690982093459d41ab839639b40d78207005e39940168e6100c6001c0028003000206ac16482e11ce61b5c162896112c623c447a89211272273406c80d702da05bc2ac82ef05e60e0c2d88e6f099a39dc3dd8e910f6a19e43498e74835708d40d781c7040e03240168e6100c601840158003000206ac06b892111e2258416386d50dae39cc34e85530e22031c3a981268357072c73681c7005e399401582ef05e639bc0d58f599cd63d4e09b8f4f86c205920d5c1cb1cda06bc103802f1cca018c0028003000206ac1a383751cea1d84193896d11e2248449c80d902da05bc2ac8383071a16c473b84cd8d7222047a741ab839639b411a81af040e059c0308005000206ac0b6893911e225b4194875d0ec21d8c73a8e770d421e9c3fd81a6835708d410381ab02ce0324031800300020e0c1c68e7711023d4425984b709a2133473c8f531eaf156406c891f1eab23b44a7865304813d4e35c87410e861a2436c87e10d9a1d6a7a8c6b9045618f43208f4f8fd21a243a14f4d8a6214027a5c77106893d264898f47940a257a7a0cf4112cd3bc61ee8ef09e8b09c41bd4f4389b239e27a0c0db124f23f44934f3f91021d0a79ec6fb0d1d3cee32687f10bd93ce61798f369d0704b47414ed19cde016c7338387071e39ac7688e769e6f01fc0704f3587b20c8a78ac665008e3c547908e629e6704b42da81729e6316cc3e34f259e4a1a4433486650f861fac3f78e7506d21e9a792c6690cca1dac3b88f249e5f0e3c0bb4f2d869a0c9a795c31102453ca64b08f27940e2482792ce751cee3c8e3f787c29e4314bc78fc55f0a213c7616482c29e370bcc78cc04701b6035c2af82091e2f39c402d8e669e2b19ac332804700a6015c7338e710b6a14bc2894f019e02399a789c64d0fe21792788c6890f413c3e50389609e1b1dc41a04f0b803a00542a980c49e1319a4783c3dd064d056e33382f307b60b1a0aac15b000a0552782c4d91cd13c0e36c87510e1d3c060298e629dff1fb43e14ed18db23b4277ec35102ad3bee50289129df300542804ef59dea267277bc31902453bd650289aa9b633bd46d88e27115636b26d8c8a9115e36c277ace2d1c4a22b46d74ef3867a39aa778c2cd05893bbe3e38eed93fa3bae4f189a29dd312cc7374ee78db21d4439f4ee58f4239d2771c0591ccd3b86185806701ce048a76fc5450a053b060988ec09dbb0e1c1944edb92c23b66503899e9daf154c2814ed59cc63b4e08580da9da3008435c8eb89d9f154c7304ecd86ba0d9c15c4ecb8fda1ef2764c52d0a013b1e01880129d8b199c16482e1058a01f47304ec3897620ac2144ec1870e3afe1f08328923b23fc48e4ebd809a13bc49b899d02de143c0ff855902093aee09b80289d731dc43474eb7904a1bda75ac7650d361a3a759c009001e05da758c34b02a13abe1eb83289d5b122c4c6817591ea24ec0b8c171001605d23e0c7c10cde1f12755c4fd0a02189434e88589d5320942d7878b0f1e1a4c1a98ea79ce621147364ea58d42010c2804ea385a61a8403d810b0a8e027c01585009d431aac2af804b0a213a7e2d78e9d8a063a6e0218e649d33015c2b686bb0a4d3a5e35286ab1ce215b402b85269d2b199433686f69d2719a433986f69d230e0c1c68e6b04d61dac747c369026e0d02746c4ef0a193a2e1d0813d031d3a263af812b027a04cc7358e6506a20e241924e878f161e342d783471cca010c0b24e858ebe1fbc2db87c09d031dc41358345074e3a02741c5b502dd3a063b8834506860e5c1af82b89cff398401f80c4806f0d1c1a683531cd6399409b8341072e0ae401b804f005139f61a683531cd639941358137007600a273dc7610cf114462778510814b0b4c0e980a18142000c05240df840a037606e800901bd) (q (ReplayFast.packedGroup 6 0x39b442c82cf10622e0c1628ba1093625845038f7e835f018c002800300023ddc2fc88f102da25b44ec893b035e19a215ec1d705de00bc732802d1cc20f5c17982bd057639bc7c78f9907062ad40f68e6d07ba39ac135813702c20cf255acf99070600b473083d7019200bc732806300c200ac002800300023d54735826b026e3e2c7ad83451cea39b433f86850ee21dcc7c28e770b6e05bc49d88f5124603642ac874310ee39e442a882b17062ad45c78311049a049a7ccc063000a000c000816d127624f449f88f511f223f449189a313fe03642ac8f989f1f00b473083d7005e3994344868b1f1e07b473683dd1cd604dc0b083429f1f1a2c34483d7005e39947cf83831eaa3e3a7cfc6d91ce61a2c344867d07ae00bc732806300560014001800102da24dc49c893b11da23c447a89d712da248c06c85591f263e347ab8e6b026e3e2c1a18e7506c220c47364f5787ae0f747ab8e6c9f271b6473986830e8a1d0443b861c9eaf00bc7328005104a3e7473a876105160a5e1a3832483af0bbc0d5802f1cca018c0158005000600040e38f5702da24dc49c893b127a24fc47688f111ea23e447e89d712da272c49189a313fe03642ac8f9307ae0bcc15e82bb1cde3e6433e86890d161b6473981d71cd604dc7c583431cea0d843498e6d08223b7c37b41d78db239cc344867d07ae071c015800507ba39b40eb8763064a0d1c14b8e750f5220944218f8d0c3b1d2473c42978d260a2c37b85771f190a2e412882908aa134473c41d79cda1b6473986830cfa15640178e65005a0a5c145802b000e39dc44087410e8a3e34412861d03ae251448889d51f3a39d473d855f0d613e76344867d1f370dd43d44e7b8d2639ea7ccc0651e7e39dc7c885b70e86217443b87c10fe239e27c9c02f1cca071c00280011eae05b449b88ed13ae018c001893b11ea248c06c8559127e23f44ff893d11f2268c49c88f112da258417782f31cde3e4c33e86830d121a2c36a86d9058a39cc1678e6d0cd23e5e7358f95826e0d841f383428cd300ac0028f7106420ca473b83470cd21d844408e750e821ea43a28503104a15143774f93805e3994032802b1e7e39dc7b88e6b1f1639d47c887430b6e217443b87c10fda39e27c8c00700021a9435d8e710b72144a7c5c13706d2059279fc6b91e7d3d5e177802f1cca018c002800300020e0c7c583d708e639bc7bf88f113d63d54735826b026e3d6c19e83451cda0da434286890ee239d473b85b702de24dc49d893f11da23d447e8a13124627fc06c85591f113d561eb838300c60014000838d07ba39dc73686b9110212b425b84d1099e39e47348f570d121fa42d8816f1eaa24da7abc063000600047ab87429f1f39ac09b83449f1b3b7c37a4f8b9f020e0c0e382ef005e39940318065000e001400180011efe23c44f585f91cd604dc7ad8e6d1ed639dc7488e750b6e05bc49b893b127a24fc47688f511f223f45098923134627fc06c85590f663e2435286bb0a2639c23d9c3830db21ecc1678e729f131d7c3a1873d10ba21dc3a28e790fda20ac3de88b30cca10543c64f839ce63df636b86788bf30e0c7bf88f112da25840168e6100c601840158005000600041c68e770d7222047be85b102de24ec47a892301b215643a187410cfa1b6436f86e10bf239cc16482cf1cda3e0c0418f850abe39c47c3c5bb0b82186a7c2c5510a053e0e06480c5017a154418c81270abe133c73884ad0b7617041f4861a9efb220435c80c9005e39940168e6100c60194030802b000a000c00084cd0fd21f9c2ac867f0d121a343ae876501b21cec1938e75123e1d143668347069a23b473689ab07be09e44a180c5018e007418c8287024e3de60ce82b8928715142cf43df80060b2417082c503631b5c73941ab805e399403180050006000410381ab1ef239ac135813707be035c490892311e223d44a1893b036205b40b783d707060d143b88f7c87bf0f7c7c0c2f31cdd0f7e0178e651ef239ac09b81ab040e00b4730802b000a000c0008f81070605b449c88f1128606c41ef8e6d1e9f07b47a74f8185de00bc7328f791cd606ac103800500063d6c7368f7f11e2250c1ef81b09eff018c00280030002248449c80d902de15642d884cd1efb16dc73b4f7b8ebe1a4c47889cb0cf13de60d58207000a000c7bb88f112860f8c0d84f7780c600140018001124224e406c80d702da05bc2ac82ef07060e341c385b11eeb39dc2668e6e9ee71a9435f85111ce13dbe0158a038cfe140a0d7c55911ea248c06c41ab835e081c0168e6100c600ac00180010356035c434c9210be723c44b081cb9ec60b1a0d5c1ab1cd206bc0e382070be600bc732802d1cc2018c01580050006000417782f31cde21a40e5838302da24e449d88f111ea25844b6892301b215645018e771ee239ac7b98f6f1cd93dce267836107ce11427b8c0050ec60ca2501c383005e00b4149828d000a000c35c888107461d0c73586d506420ca41628761083e0d5c0ec8979140625220e5c2f31cde06bc103802f1cca00b4730802b000a000c00081cb1cd63d6c7368f6b1cee16dc0b7893911e225847b7cf6d058a0b3c7b04f6d805a39840158f629ed700bc7328f5b1cda00b4730802b000a000c00087710d7222043f48f5f0b6239cc0b786d7059e24fc16288fd12cd072e0d78207000a) (ReplayFast.packedGroup 6 0x39b473c882b0e861cec7a88f5f10a53d466fd8e4d0d9e145c29a4f2d870600bc732802d1cc20194030802b071a39dc35c888117661cec25a84b31ae60f5c26784d709b23cb434c869d0eb53cb673687450d7200b4730806300ca00ac002868f0eba1d9473a834d064e25ac47689ab128613fc7af86cf0eb52e0e7348e6f05de2e0c735861d1e4b00ac0178e65005a39840f281371f1639d403280050002362c73b875f0fde16dc0b98937127a24fc47688f911fa26e44f489a313fe17b47c887c11e4a1cec7438165111a0d8473c8e6d0ea220c47394d8b84d61dc41d186b917661a3c3f084b30d3213644064b839cd239bc177802f1cca00b4730806500c200ac00280010c3a29bc1eb89471cee1ae479f8b430e7639b43a28bb31ae62e0c33f86910d3a1a847398e7510621d841a6832912d625b447688f113d224e43c681730fd616c43ef4d7383ca00941338269176229fc15c4bb38736134c2594a7f8d9e1b343aa8ea514fe39e43f98e749763047418980bc97070f5c18e802d1cc2018c032802b000a1a3c3ae876d06520ff44b5860d0c2e020c0e088ed005226ac2b889430a3613fa4a3c0050002251a5a1c61d099e12cc53783e907d60f5c0178e65005a39840f2806300ca018401586b91e7e0eb41cd873b0e8a2e0c34c869d0d421a8c15c8e731cea0b5408e8757018e39e42a884f3105221445a14b838d7200bc732802d1cc207940318065005600140008f8517061a3c0128b9902e624dc49c88ed11e226ac4b0894307be03125ccc5b11ae616d45d0861b0ac7158c7384b83805e39940168e6103ca018c032802b000a00043ae876f065225ac4b6896f11da23c447a89ab1272258c4a1817307be35cc06280850c3529be0168e6100c60194030802b000a000425a84b1099e39b41ee8a6f1cee251e4a38f70965724e42db817294df136426b84cf078e1ae41d6873b14de25e455ac6990d460ae24bccf8512f21a3a537c26714de1b3c15c49799cf239b43b2876d1cea2154415825d1655187642e8877110239e473b85b7000a00040b9893f11fa27fc149c7f10f810a460178e650d121a2c0d782091cde0a447358f951cda00ac0168e61040239a40f28f8b1cea04dc36a81ff05de000c36c8e73059e20c4149838306820d141a383d7058a1ecc4af8e7711da22044bf84b3096e10a2149c02f1cca1a2434581af041239bc1488e6b1f2a39b4015802d1cc2080473481e51f1639d436c8e7310621a4c16786e10dbe04dc33e8f850daa0bbc0028003000218741eb83f1058a257c4b088ed11e2275c49c8f8d02e60a4c7c949778ad2186a30ec00500020d0c1a28347074639dc3af85b70fde05cc3c68937098328144f442918daa19f40d782011cd2082473780d503fe0bbc03180650056000c36c8e7305220f7416782c512be23b44d5835707060e3473b88810966140c26c861d12850d5e00186d507ba1b6473982cf058a258c47a896f12c223c449c895f11da275c20086df005600b4730867d1f0a1a243418005000205cc1908f710cd216c41a3834d1cee1cac73a87df0f521fdc42b4291835e080473482091cde035410581ff05de06ac73684cf156a0a341c1838d0966220473b428d9cde39b40318e69099e2e0c1f486e10dbe00ac0168e61005e399433e8f850d120014000835703aa0a3438d872b09660a44478893902e60a4e2d88d731742186a148c4cf0d161a2433e802d1cc20184015800512c225b41ef832106523dc41a387611cee09e473a83ad07361e9c3fc82b9023a0c6a146ce691cde39b4267802f1cca00b473081e500c60a4c148800500022e645568ba3093a097c2608bb31762264c4ca889b12222414506897710ce0a344a3c5b7128b25cc2fb817286af39bc73680631cd2133c5c183e90dc21b7c36c802b005a39840178e650cfa3e14344868300ca0a4c1488005000225144a38949122224144848a0d132a25e4260828d12da23c449c81730b622e8430d8d7311060d5a6b9c5690b6a39c25d0c1390b590d5e6da8d9d16621d042db886706321b3c443875a851b00bc149828d000a0c84194876106ad2e0e25888770e561c6473c8d73164a362c12f88af1b112ad636c8e730daa19f40178e65005a39840d782011cd207941048e6f03fe0bbc015800500020f5c15d84ab09620e0c440872b1cee16dc0b98937127223b447889d712da3d5c7c98f8c857b1d84796423b8176140a0ebc82d1cd906be0eb82ef005e39940168e61035e0af40f681e503c239b47c08e6902ce018c0328005000600047cc8383156a39dc2db816f126e24ec49e88ed11ea23e44a78923134608ec06c8f91097e15643a188771cf12ad673480c900c6000c00088811e7e3d442ac84b301b212dc492823b11f2255215ec1af057a0bbc2fc8f8091671a8434745f9805e399403180650056001400180011f320e0c2fc8f7f1cd623c47c58f5b1ed625844f58e751cda39dc2db875f02de24dc49d893d127e23b447a88f911fa284c49189a313fe03647c885590e861cf442e88770e8a39e441587ed0f7a22cc332866d0f1a104c16241af857a075c177802f1cca00b473080050006000433e86830d121a2c36a86d90dbe39cc1798e6f035e07b473682cf058a258447889391efe0e0c0b641af9ce600ac0168e61005e39947c28003035e39ac7c58e751f2a))) (q (ReplayFast.packedGroup 6 0x25844b6893b02de16c43f38f2d1cda07b47ab805f07ae0b1c36b8ed71ce5017e35c802d1cc201840158b2b095e1ce402f8f629eaf12dc2688f5704813d8e320822b010606ec014405f80be146c2804b2b805e39940168e6100c200ac30e8b2a9e5b0f7415e4b2b87aa3d8a30ec6cd07a6236427682b905b60dc413c45f38c3a3ddc0168e611e4a080473481ff035606bc01580031e5a39dc7c08f91095e0f5c2f9800500022caa7c8c1ab1e4a08047348f771e5a3e0473b82fd05ee00bc732802d1cc207940d7806300ca018401580050006000426784d309b239b455a8e791f0a16dc0b98939127624f447888f511f2258449189a301b63e442ac87391ae61a3c7cf8e6b1f161dcc73a880710aa20ac3f68d6a9f3f0f747cc4f819cee0bf417b802f1cca00b473081e502ce0194030802b000a00041e483b9156a09ac09b85b702e624f447c89a31f221a3c19781649e5b06ac17e82f71eee3c941008e6903fe06bc0178e65005a3984031806100561ae47968f8107ae3e7c735826b026e1dc434787e106820f3c55a4f9f8d7206bc00280011f3225844b188f111ea24e44b78173065216c43ae87e89f3300b4730802b0006072a7c0c4af099e134c26c8e6d156a3e041ee8e6b1e9709ac09b8f4a9f03296c4bc4f2d8d720bf417b802f1cca00b473081e500c60194030802b000a000c000849109320e8c1cd8e6b156a3cb44af896112c623b447888f513ae24844b780db0ab21ce43a28d731efe0ca419283dd068e39b422a8451104a0b241708e730dae3e32796c6b9005e39940168e6103ca018c015800300023e0439c855901b63cb449083dd11e239b44b681b10ec23dfc73a80271f1f0dd40b24f8180c22ad40178e65005a39840f28065005635cc7b1c6b9005a39840158f850d1e1d943b68f63005e3994030800305860b1c16483dd1cda114422b837105721d3c3aa88509eff1d743b08356836300140018329064a0f741a38e6d08a20b2417081b105853dde79282011cd207fc0d581af0daa1a2c344802f1cca00b473081e502ce0014001800105fa1b647398f771cee16dc0b9893911e2258416182c705920b3c1eb8e6d099e3e5422884af078a0ee27bbc6d91ce61b543448683000a000c0008f770fd216c40b9893911e2258416182c7059e0f5c73684cf095d3dde36c8e730dc21b7c39782fd05ee00ac0168e61005e399433e8f850daa1a2434181e500c200140018001092212641d1839b1cd63dbc0b9893911e225844b682c305920b3c7368451068e0dd419287611ce93dbe2d88ba10fbe16d473885230a561b4400e801f0572071430d86450caa20341bb81649ebb0f5c1634f578ca639e27aac3a30fd13cb603180050006000406d892111e225844b683290ce60b1a792c1af00c60014001800101ae33d60b685f992460a364fd893a835706bc0b3802f1cca00b4730802b03560a341c185f910ee220443e88831cf239dc1c68e911cd639d47ad8e6d10563c94100816b1cd23cb47c28f5710aa1aec2e88cf49e5b39e473a8e6d105639dc3f686990d3a200c4298d049e4b17e44408e771b1706bc0318005000600047ae80d68bf30a341c181ab005e39940168e6100ca01840158f2503ca3cb47358f5507ae17e40ff816b1b153d56256824f09693cb60178e65005a39840f2828d03560e3473b8f3f0ab23cb40ff8f550bf13c961468383035606bc064806300ca0184015800500060004734820101ae247c49188ed11ea26ac49d89a102de16c45a18e770f723e44581873b17670c640934b438d723cfc39d87e90ab21d1433f8a6f9286140a4a3c64f0bdd22ce50081730cd323fc4a0428d8c3a06ac7cc82011cd207fc0d7802f1cca00b4730806300ca0184015800300023c947358a6f07ae251c73b86b91e7e2ecc146873b0ab235cc736874501b6247c49088ed11e226ac4b68943057a3dbc1abc8b31ce90a3679f8559168506ae0178e650d121a2c0d588811cee0a341c1838d1d2239ac73a81371eb60d1473683d70f650a3630e81ab8db239cc015802d1cc219f47c286df0d121a0c0d78063170607fc1008e6903560e0c25984cf09b239b473c8857105a097458041ab805e39940168e610d061a245c182011cd2079410581ff0db239cc36a867d035e06ac031802b000600041468e6d059e0d5c1618e6b12be25847c588ed11e239d44eb89211062036c7c685591f250a3673486d91ce61b5434586890d0619f422e802f1cca000c2008f95099e39ac25883d7051a0b1c2ac895f12c623b447a89d712de19a25c1c1af00c60014001800101ae248c47a893b02da05bc1c185b10b6e0a463f48e76835f03240d78209040203541488b82857b001415e4f6b850e0ae25c1c02f1cca00b47308e6903ca39bc0ff82ef02ce0194030802b17060e0c0b58f2d1cd63e2c7ad8e751cda362c43b888110fa220c73c8e770fe220ac7af8f851eae21543598731100638ca7afce751cda39e44158e770fe21a6434e880310a638cc6fd8e4d0a2e17427abc1e51f1639d47368e79105639dc3f8826b1f0a1a3c42a87750b9a39340ce88069ea339d47368e79105639dc3f8813704d60d1419e867f0eea0d6c7c285cd100e21547264d8b83ca04dc7c58e751eb609ac25a84b31b160fcc26984d709b239dc40387ef1ea21a1435e86b306820d9415c4f519cea) (q (ReplayFast.packedGroup 6 0x3ddc17780d7123e1874476894f13722cac09986bb0a5616c43278241047a17b40e384070fde39b47c78e749eef15642af8e710d7614ac3a185c30b7a12827abcf0b0e8506c673480591cee017c733802f1cca00b473080630006000413586870d1639ac3a1876305de035c48f89211246187447688f111ea0f5c1ee894f12c225b44d08e6d03da3d5c0d88383095e3ddc73881810a553dde02c8e7700ca3a8202cc02f1cca017c733819100b1362e73683611cd5016602c8e6f1cd208146c54f6d832a0ae26c5c0591cde017c733802f1cca018c001800105e6035c30e83d707c239ac1d48f4a80b300bc732805f1cce064402c48698d42140a112c5c71ce1016602c805f1cce0ebc0178e6500c6000c000822507ae187406b80db03fe362c4344f0b8cfa140a434c133031e1ece02d8b2a8c3b00b4730802b000621a2112c8810d72016402f8e67075e00bc7328133005a3984031806500c200ac00180011e9639ac3d982f705fa08940ff84af0c3a036c48f8921124623b447888f513d225844b689a11ec61fa43f3818f0eba1d943f5805b1cea39c479685111cda199433681ed09a23a1c1618e79059220a47858e728c3b15646c5861c9e4b020c0f081c48c3b1ae43f4861d144f1a2439c42258f660bdc0178e6500be399c1d78f4b1cd6220435c80591cd203240168e6100c60194030802b0006000406b891f1242248c47688f111ea253c4b689a1144e3d8c3f487651e4a39d42578f2d043e089473681af03da152c0428127017d3d8e00380010b62171c2878e709e4b018c3b28f571cea3cb47364a2791021ae402f8e67075e00b4730802b0ab2289c257821f044a3c947a881af1b161fa20d7c67f0eda1dbc0d74f518a9602142a14f258d721a2425085bf0fd1289e2ac80630006016400080d7124223c44b0891f11da253c3d982fd05ee00bc732805f1cce0ebc7a58e6b11021ae4734802d1cc201840158a270e7218746c5c5c71657157c738461d8fd21f9c33f868d0c39289e03180030daa3d5c51382c68f67220402f8e67075e1ecc0ff84b480b3017c73383af005e39940168e6100c60194030802b000e000417786b911021ecc0ff80d5096a12cc02c85b10b8e17142df8e710a1e26744cf88ed11e226ac4b08b2b0e761d144a184fd16871b3c29a4b2b87ae00b4730802b00061b5436c84a1058a39cc1f48979859e39b23d9c05f1cce018c0328007000600044bc85b10b8e39c42af87b292f3220435c805f1cce0ebc03180650056000c00084cd0fd2156434480d9123e23b44d58b428f67036428785f39246134e4fd89a0894319f436f86e1035f3e1430d40598d721fa43f3867f0d121a3439d83170c3a0164143405f805e39940318003000206bc02f8e6f0412035c792892507060e1c1c788f91cd639dc4c7826b026e1dc47a5834107ae0d8473684a110ba122425d88711cf1128602f8e6f041200140008063000606bc06b892311ea24ec0b785b11e4a0e3c73b83871cd61dc41c186b90fd10cce25781cb83fe05ba0d5c831069a1e3202fc5f3070606ac0b3802f1cca00b4730802b00be128443b888110fa220c73b85b7071a3a447358f5b1ea1017e0d582fd05ee17cc1c18167005e3994030805f1cee0e347488e6b04d604dc6c581ff040205ac73481cb0cfe2ad41ad8340839739dc73a802b005e39940168e6103ca04dc1c18f5b1cda09ac03280611f0a072c1eb87b302ca06741b2833305721acc34741cb9cee39d43f78f5b1cda04dc135833d068a12bc1ad83650eea1dcc26c8807057239e442a882b1bf6393429885ce80bf06ac17e82f7005e3994030805f0396067455a41cb89a60f5c595805f039625e476bc7711cd525e602f8b2b09a60f5c0e587651cea06bc00189791cda3cb44b788f512c63db416349798356017c59584d307ae123c0e587651cea1dbc3b6875d0d1a00ac0168e61005e39940f286b905fa0bdc0d7806300c20014001800107d225e44af896112c623b447888f513ae24844b780db064e15641a387390e8a3b7c76b8e730dae35ca76bc2e10e9e09e47bc4d738d262e0e37986ef0592209422d4979805600b4730802f1cca3e140f286b900c2000c163897907be1b5c00e80851ce6186c2a984ff0e221ca43a785350b8214aa0e5c02d1cc21ae40d7802b00061a3c0e5802f1cca00b4730806300ca0184015800300022584478892101b6156439c819d1ae525e60168e610056000c16383df0dae03142a98e7289a7017c35c81ab05fa0bdc2f9838300c225e433f8ab51706134c0ff84ae92f300bc73285f307063d2c7358b2b00be1ae40168e6100c600ac76b84af099e13644bc8a2787ba39b24bcc97904ba289a76bc02b005a39847c2805f0d7207fc10d821317061db43b7861b0a96140a595c02f1cca00b4730805f03ca1ae40d582fd05ee17cc1c181af00ca018401580030cfa1a2434586d50e3a1b6436f8f8517061f8473981ff02d61fac59584af07ae0b1c4af88ed1372140c2f6864704ca1404326819d016e1b4473c82b911ca1fdc13c843d10b12cae0158003099e13647368e79059e20b4161895f11da275c3a48f8c80bf1ae40d582fd05ee17cc1c181af02ce03240178e65005a3984031802b000a000c0008e690402035c5c1891f1242248c33f86890d1a1dc43b288ed11e223d47358e75129e) (ReplayFast.packedGroup 6 0x1a2c3468a290a6a29fc36887390ab23eaa75dc26b1d753e4e42e800500023e8c73b888110e239bc73c8203070e0f8425e816d090e24ec4fd898c9ecb39a47338e7100b2398c0178e65005a3984030802b1eca3e940138137026a39ac7d18e770d723e4c2b78567035e3c2c34786991f4d3eae0328007000a00043ef87e10b620e0c2878fa99f4205ca7d3c53509f93e967388e691eca00b473080591cc602040158f8380521a042814f659cce0164731802f1cca00b4730802b0a8a154c7398f83027204dc09a8e6b1f4639dc7c985590ade128475e86d71ec93af635c802d1cc20164731808100c601940028ebd0e753e8e0328007000a000435585b9071a05cc2898fa19dd624f27c9c02f1cca04dc73580591cc600b473080650056001c00280011f1e39bc101838702da24e449e88f111f225b44d183e1065219bc2da85129f1f04d409c808106023cfc082822709413e0e0168e610aa639cc2a28e6700b2398c040806300ca00ac002802904d61a1c34586d71cd63d943a1873b0ab23af63a2859f135623b42da8ebc9ecb016473180050006000417783011cde0f8410183871eca0b1a7bcc961140e24e27a7c6910a052ece06d8a6f9356017e502891e80b300bc732805f1cce064402c44a985de035a0d8c5eb133a016e50289b880b312a40d88e6900b239dc0178e6500be399c099806300ca00ac001800114de21a473a875f0c9e1fbc02d8bb31cde081406c891f11da253c4d589b913d208f42ce85a30bde071c74f86910d3a3a1c3728e7297671c9431f8e690c9e21a443b86610a0639e473b8e750fde1a6434e88031ce61d24728405b80b239dc0158a6f10d239d402f8e67176639c402d86bb0fde39a432781b100c6019400180010a5616c42f689b9137a23b447a891f135e036c06c85a305de08143a28e6f1f261cf25d9c02b14de21a473a8e6900b239dc0328ea1133a23b44dc8f7694df12a40d88e6900b239dc0178e6500be399c099802d1cc2018c032802b000600042a285530aa239cc5d98ea11ce2016c327859d135623b448f80d9040a39bc43b88831cf2197c7a787490e4a2a545378b6c976700b473085531ce612a40d88e6900c601940018001133a268447688f51356248c4a180d90e920814595ce790c3b21dc73744a9836239a402c8e7700be399c032802b000e12a402d8e710d563a844cf88f1139618744348e750ebe140c348869d1f05187602c8e7700ca017c733805b1ce23a844ce88ed1356018c50b44a9836239a40178e6500be399c099802d1cc2018c015800300021874737820505e612a406c461d9cd206c430e8f790ad22cac0158bb31f1e13f25d9c0591cee00ac4348e750fde39a432781b10192018c03280610006000417782f701b6049c48f892111da23c44dc89610bde2ecc7cfce9f1f231a747394f8f9cd206c430e8f790a2e016473b805f1cce1aec015802f1cca15a459588691cea1fbc3af864f026600b4730806300ca001400180011f1e23b448f896b01b207fc745818f1cd60e0c79683251cda0d1c0f681649f1f26ac4dc85a30bde1d1474f8f818cfa1cea595c02d1cc2154c73986d70aa215147348f7900b239dc0178e6500be399c099806300ca00ac00280030002196c327859d135626bc47688f5123e25ac4e489bd01b6036417981ff1cde3e047c78e751d4a145c745818f1cd60e0c3b183251ee20d1c1ee8b2b02c93e3e03280070ebe1a4c3f786790f6e17b27c0ca9f14de2dca7bcc0591cee018c032802b1ce23a844ce88ed135626e450b88691cea3dde2d9864f0fde17b250bc5450c9e167230ec1b11cd2016473b802f1cca017c7338133005a398403180650056000c000861d1d4239c435d852b0b62170c3278f4f10d239d43f785ed137226f447688f5123e26bc06d82ef142d3d3e734864f0aa2196c5448b5714df02ac014461d8362018c032802b000600044ce89a111da23d44d5892301b60bbc50b867b0d06187439f4a178e861d0433e861d8e8a29ba0d8ce6900b200bc732805f1cce018c03081b1040a0354737861d10ee220c73c85591cd239dc064855f0ca639c402d86bb0a4e14c433087f1032a202c67c8b6f05ee049a4d2c9a50cf223f44e8461d9cd206c41028e6f01aa156402c8e77005e399402f8e67026603240168e6100c60194030802b0abe39c402d86bb0a56149c2d885c30b7a14c4327861d05fa0bdc09387b30052020c2508739142e21a473a87ef0bda26e4476895f176639cc34e87511f0a200c3318b6e976700bc732802d1cc200ac00186d705860b2416780c7165707b47364a179cd2193c2a98551015a02bc739875b0cb62abc5718239059e2ccc2688e6c8f67099c7b6461d8d76016c2ac81330e863ddc3458083005106c60178e6500be399c099802d1cc2018c0158003000206c473782f301ae12a630e83db07c239b47a78e6a8363156473480591cee017c73380c9005e39940168e6100c60194030802b0362217443b887d1106157c73887b309520bdc33081270c9e2b1a3d9ce791cd204cc02d86bb0a5616c42de86610c9e1fc42f689bd11ea254c50b823d038e1ecc01480850106186c25085510c521cf4412874511611ece3458a3117661cf20d8c05f1cce1ecc2ac8e6900b239dc0178e6500be399c099802d1cc2018c032802b000600040d880290106)))) (q (q (ReplayFast.packedGroup 6 0x19602c8e63006e015c0168e61010200bc732806300c200ac2a880651cce04cc0148f6d832239a4327868704d2099c02b8e990ada14c429585c30cb628c408a8f6c80cb01940168e610aa2152c015802f1cca0164731803700c601842e34f6382e61f1c7b0c93f138e27fa2e3c85d0102015c75d8e6b0ada1aec29585b10b8e044c53f80ff01fa0bbc18081ff1cde0e1c75645c78c76059c75d8e6b1cd2196c32785c71cee17341c685ab0052299c1e481a68b8f18ec7b188790b763d940144065805a3984015802f1cca01647318081006e015c03080651cce04cc014868b0d0e09a41338e990ada14c43a182f91ed901962e38e77005600bc732802d1cc201647318081006e015c75d8e6b071a15140318065000a00042db8173126e24e447688f1135625b47b88f610c9e39a40898a7e9f1f39d43f587aa94ff015c040856d07c229fc07f4f618b4a16743a285590d760f843a08a7f860239ba2e3c0591cc600dc02b86bf14fe399c2e38f578ada14aa77ac8e51cf129fe01b86bf005a39842a88545005600bc73280591cc6020402b8ebb1cd6018c0328005000215b429585b10b823bd4737838707c205cc49b893911da23c44a789ab137225b419083471eae044c0f280bd02ca0b2453f4f579cd2196c3278203048216942f684b7097a1d143f58f4391ce39e277ac08106023e3c3a1868b00512afe040811303ca02fa50bced91395197e502899c806f39c40168e6100b2398c040802f1cca018c03280610056197c0298e67142e39dc01b888110e221fc42e8e6f1cf22afc734811303ca02fc2a985510c9a39cc32c8b3f0e922d0c5b64abf805a398403180650056080c25e8abf10d239d4281869d1ce620a432982410e9222dc4ab89c714312afe2a285531ce6194c3a482410b4a255455dc9e3136100de73880591cc6197c0298e67142e39dc35c802d1cc2018c03280610056001c0028001006e044c2da8abb1cde3bd455f85590a1e268c47c893d02e605bc241847f16053bd6015802f1cca00b473081e500b2398c0298e670b6a2aec7378113010202fc2a98e73017a0b242a2806300ca001c002800300020bbc36b82c312be258447688f113ae24e44cf817302de3c54287846909061bcc59d858104c22dca55fc7430e8219f45a18500957700b473080591cc6044c040802b005e39940f280bf0a8a018c032800700020c0410c81010ab2143c4ce88ed13561674323864d1e86099250bc02f1cca00b473080650056001c00280010d5616e4289899f134623c447c89cb127a05cc7488e750ebe3d8407ac0070d263df201bce6900b2398c32f80531cce0154738802d1cc202040178e6500c6018401586b91f2639bc1018a17006e3d5c2ac80e901ee15bc2b380bf01822ae456781e1090211bc0d78abd157e140c7d583cb061e2ad201bc8691cea0154010808101ce03d417c80bf03da05847368abb0a0619fc34c86a3006d285e02c8e630cbe014c7338e691ce2151477a80591cc6197c0298e671cd23e4c73782031ce2018c0328061142e039c07a8ac10a6a0ad40d34f938d720164731865f00a6399c02a80211ce200b47308081005e3994030802b06023e4c7ab855901d215bc2b380bf018207840d78f0b1f561a3c39d86cd0d3a1a8c18982b90ffe1d6a7c9c0591cc60c0473480531cce151450b8ef58ab2018c0328007000216d4327850f14533bd42ce4a178d72016473180531cce1d0c3a086890e8a15140318065000a00042da864f0b4a26ac4d788ed11ea24dc4de81730bda0e0c3f587e08cbf39c40168e6100b2398c040802f1cca018c03280610056001c00280011d7639ac514813300521a047c28191142e3d8c73b86ab0ec6197c73783e107120ca44b688f1133e16cc289465f9cd221dc4418e790cbe194c53d85350fe21b4454c4f63910221c443f8e691cde39e425e865f0ca629e4518831507a213aa50bc02d1cc201647318081005600bc7328a29026600a43408ebb1ce2018c03280011cd23d8c73b86ab1f2615642888a1713393e4e34586871cd60164731874305de0c0473783e107123dc44b788f512c63e627b1ce69005600b4730802f1cca01647318081145204cc01486810d1a1a2c343826904ce3aec7358e7100c601940308f930ab23e8c73783e11ec6285e47689ab0a06156450b4f63800a00044b5899d0a223d8c33787e91f4f0e0c1944fa3875e0c0411187e109661cec3668195062e0ae27c9c02d1cc201647318081005600bc7328a29026600a434586870d023aec73587430e720bbc18087451cde0f84281802d1cc2018c03280030a8a154c73986d7058e257c47689ab1d7b193c2d24a29805600bc732802d1cc2016473180811d7639ac73880631cce3e8c73b8a291f26220443c887f1cd2044c0f280bf0a96154475e80291f4b04e47b2c1350c353af67358e671cde0e1c1348a25033a0eca514ce711cce00ac0178e65005a398402c8e6301023aec7358fa31cee1ae40308f650226079405f80bd0a8a152c1648a29004e04e409a8a7f0ab215bc0d784a10d1e1a643518ebd033a0be417f82b894ff00ac0178e65005a398402c8e6301023aec7358005000600047c780ff01fa39bc17781ff070e0f840b68f79057d28a6015802d1cc200bc73280591cc602040898e711d7639ac7d18e770d72018c03280610052) (q (ReplayFast.packedGroup 6 0x1dc41b08340a02b1a4c37788311cda1bcc1648825000e00141c387611cf639bc4e784d111f235cc22b8971068e0f5c1934fed8eca1fdc3f040378aa639cc2a8854b0056001400085451cea00dc2d885c10b763fb4476893713923fa47358ffb2006398c809ce6f201708240b74fed806e0e0c35f802b137227a48058e6903ca401c73587710fc21fac7f650078b7617041c186bf00560e1c73790070ec200ac3f087eb202604d47d284a101ea273c47c89711e5a39b441b9010a02707943498e87104a20c4736900f0c361284808c3eb1045403e109900d87d23c92805c5c10b621afc32785ed0fd61f84803c67f0d1a1db40d785011f4a020c28f8028806f0e0c35f8f570fd21f9c73186890eba1dc43b687eb1cd60e1c7378fff006e400647689c901e900de3498383135627a47f78e6903ca136436b80f5139a273c47a88f912c625c401b4fff803e3e942b4852a806f3cb4736802b000a000c7438165104a0d1c19383d708ae12b416480369fdf193c08685a50b3a1d142ac873880c71afc002800100c61d9435087f70f4e1f7c1a3837506d216c47368e6b07ba251419041ab800a00047f881731cc616c402b852880c706ac2968e750aa639cc35f800500023a64731806311da24dc7a28e6b02e61dc400280010b623fba7f8c00500021df6100816c80c706ac2a98e731cea1a4c00280010a8a253c4eb900100c605cc0f28e75035627a47ff8e6b0ee204dc4eb852d1d32398c2a98e730d2615442a580030002151449d8ff111ea17042dd8923200639bc8028e6d1062401c1a3900b0ce61df42cb857d04120362805ce872013178c3c95007826e00ac0b25005826e09ac1b0834307da0fbc30d500387463d2c1f883f30c35018e2968e991cc61afc015800500060004734864f040204340b98063047a24ec2ac857d038e23d42938923003a014406b82ef0e86040c36a87570de6049c16480bca00339d40d589e91ffe39ac3b8852d1d32398c35f80050002059c2d885290fd201441d183971cde08240b68ff1034d3ffe2a98e730aa2152c00280011fd623c449c817317331d842968e991cc61a4c35f802b000a00042d885dd0bae148c3c8816d0f1615a41a3834d041239b473781ed05160fac1f481af17313ff6066816c9ff702047fcc0571d751df63498007000a1bbc379882510620b2473684df08b6115c1a3836107ae39ac1908e7b12e2278c4e741ab9cea001400081ab0efa3f9e4768979926e05ca3bec77d1f95044e040811300ae15b407e477d8a8a154c7398fe71cd224e447889cb1fd639ac4eb89b903ca1a4c0158fed0fd603d4339877d0ef61bbc2f38e930e8a191c47384df12f13fde10480629fe71d5c15c4fed826e27a44eb8fec8357154c7398e750d7e001400085b11eae398c0d588ed126e3d1473587711fdf1fa41d18e6f1edf08240b64f4593923fa20d5c6bf0b6215142a98e731cea3f9c734802b1fde39d42a285531ce63f9c73485b11fe227a40f285510a9639ac3b08ff31cd626ac35f85b11eae398c73a8fe71cd207940158005000205b40ff82091cde13647b78265033a19540d587eb0fbe1db40d78fa501063c940b280bd07d23d120d5c76113d2275c4dc86930bde3fd40d58e6c9feb1b5c3b08693000e001433c89cf11f225c41928329068e1e241eb86f7059211427b7c5b103ca1afc083811b023a16942ce87450ab21ce429581030d121b7c02e87e9073612647b74ff38d26001400086470bb617543c5816d0f22209441881ff068e39b426f8265016e116a7f8c6bf0aa639cc0158545127223c47f58e6b1fdf1dc43ef87eb026e27a44eb81e51fdb1a4c0b2834706c239b4418878d059e3a4a7f5c9cb1fd3001c36b8e7a9fcf0014000864f095216c40b98937127223b447889b91396179c2f6877d01e93f9602b8e6289531afc00280011eae398c10084a902da26ac7f1ca05126d3d5e02b8f56895300140018001040204340b6859d0b4a24ec2ac874511ea040c49184a89fc3044c7314fdf8c3e19627eec82d1fb70b3c37b4fd98ca217b27ebc75f0fde1ef27eac69313ae3f4e36b86f69fa31d7c7e7cf2313ee23c44e580f49df70014000820103a205bc0508efb126d3f363d087a90fd60da43e187631cd53c8e3af8f229f97001400081729f93071c0f380a105a639b27cdc6f30dea1a443498825105a39d473687651f353b760028edc82071ae43a04101820200740814fc78d2620c416981d10dee02844ef8fc5938e246a7e1c2d11f713f0600280011f7f080c0b74fbd87b20af27ddc84509be23927dcc6d700060b0c3798fb792be28144eb4fb58a7614e43a14fb3800a00040b74fb18a5e19342ce4f6d800a000c000816f00cb17e40704063800a000c000816f00c317e406c405980061ce43a086d5006f0bbc161402f8c9a1d242cd402d805600b473080591cc600dc02b802f1cca0194733813300c2018c04080290d023e147b64faf9f4639ca4e0c8fd13813eb67398fab8d3a140a7d1c6db0d1d171e0d3839b07aa1f82032c16700ca0164731803700ae00b47308081005e39940318061005615b435d852b1f4639bc1808105044e3c2c79f85cd1ea21d0c2ff85c69f4700dc35d80591cc6015c2b6852b0b6200ac0178e65005a39840408ebb1cd601944348e750ec200140008f99870e0f847c9cf6902e5) (ReplayFast.packedGroup 6 0xd0c1eb86d7059e4076162901d12c1413e2db8fd0a09b151473980f51cda0e34824504b91e224e47e5504980061b5c16783dd1ee2411e82182c4a06f3c8c7f48fcf8f6a27da07ac5b7000a000426880f51cc23f3c735826b1eb60f9c7ca83830ed639d479189f713fe23c447e8961127e05dc0ff903709613f3e07a8e6109a216dc3b1838d1f9e39d41ba88430d421eac3f587c313ea27dc47688f1122625b48154fcf871a1d8c2db8fce81eb16dc002800101ea39ac1358f5b1f2a0e0c3b58e75208b05cc7b08f2281eb07b426885b700060e3407a8e7506ea210c22a845b07ae0b247b889710dae40ee162810391f2259207acf231fd6281c4fb403780561afc01b810307063fb473a80f51cda40ec34e90411cde3b441c38e6b1e963ae475d86db03860fea820ce610a9e152435f8fed1cea3e1c8208e6aa08725bc4fd8962a0833b5449088f112da3cb281dce6d0706398435f85451ce60b4c418903b1cde0e1c735826b026e1dc47a583410fc20d1c3f5903f11da247c73786bf0056402473180571d323aec27980871d721b7c1fd503f8d26275c4f48e930f1940ee2a28e730d26398416988311fa6276c47a89ed13ae23b44b5895f126e3fdc81b85570c4e40ec73581370ee23fcc3f08673207b1fac743503b90621a4c00280010ec20d3415e878d0f260f5c2ec81cb096903d60818383006e398435f8545202e39ac1c38e6f01ea153c80a88ed123e3b5600180010ea21b6439d873905de0c042ac8ed4a02b1afc80a50398eda1b6c4115025a062398a811c64f047940564d5884509a21d4436c873b11ca1ce418085590ad2398c32d810b204903d61c190171cd60e1c7378fed1cea1d8473980f52002275a07ac3831fda39d47398e610a8a408c73587611ce6398480a903701ea25a280ac4d11ce615147da85570c3e189c31288e50dae1d1480a503780060bbc36b82d10585040e01b8e610a8a040c8138e72a06b12dc26c8e690c9e074412150338ee24012818c0570d7e17042b5852aa05f1dbc2dd8ba0a05b3e940b2502b800a0ca419283d7068e3fd422a810f2053079c7345027a00639d434e86bf000600043a886d90e761ce475c82ef0ab215b47358e630216036c48f8921124623b447888f5135625b449d90271fe239a2813d0251fd239b275cc26b1d7140963a8869d00563eec3238ec99d921672810c3dd05893fce00183a31e9631461eb82c48483137c12082031cd11dfe4f1897082071b8c35f81031cea3a943b286a10fee3fb429885330f421e9c3ef83c50c4a0ddc28b85570a763ed439c82811fe5040e73086bf00061a4c08188ed123e257c4b589c90efe39b416988311fd239ac135877118a239bc8048e631d3213cc34786d507b60b12628c1371cc239b416986e300563fdc2ab86270c4a0e8c0b28c5106ca0baa7f4c0050ec20d34192477f9cc21afc001877f1cde3fa4735826b026e1dc41b0834307ae407e36b8fef85a20b127f4c0070006000473d8fef0daa398c085820901b2035c2ac878185de1d0a3bfcfe90ef739ac2eec3a31eb5040e3498e610d7e15144eb81031cde177473590210ee204dc13586930d7e001c001854506c20d041a183d70dae0b4416286f712c2258c47888f51242273433c877f0ef61e048048e631eae1f5468f5009800600040858209200f0bcc06b45dd8ec239840028fef1cc6042c10485dd1d7d3fd68038454848312dc26f8e690c9e09027f7c0050002407c7ab45dd800e000c000896d12e223c447c8921139e036406b8e7b0ab20bbc36a8742820727a44eb86931cc215140818e630216408c73587611fde17747368831069a40243c645dd89a23fd42ee5013927e0c9447e89728bbb406c3b089e912261a4c0028001204a0d1c8098fe90f1617744e550258ec2001400083250f2225b42eec5dd2039408e34983a31eb6408673682d310623f4a7f7c9e913ae1a4c3718e610d7e15143b08fef1cda0b4c418834d1fee1be43c685570e8a1fac30f862511bd3fbe73085450d26275c0818e63021613447f78ff593ae244c7f489cb11e224e47f88e691f923fd27f7d01b09a21d8473085450d26275c0818e63021626ac48986e30d7e408c1a3902120261a247f48fef139a39a447a8fc912c6115422886250592155c37c85390e8a0162811c9e913561e443c987eb104a238447187450c8e1692081c6bf0ada0c0408182d10e861d1436a86f2a043406c268876113d2244c3498e610d7e001400085450216404c3c587eb0fbe407e2d88fe913964076478893902e5406e3b0800507ae0ca44ba80f581ea23fc4e95013904a0a2c803c453038e0b2405050038eca1fdc34d883f0f413e1e3b886bf07463d2c3f483f107e63e1a7fbc5450a7614e47da873905de1d141678fb880c70dd442187a4806f1afc00280010a8a154c2a585511ce6018c1c18fed1cea00dc2968e991cc63fdc476893713923fa473587710fd216c42e085bb2006404a7fbc52d1d32398c35f83831fda39d434989d713d2401c735826b026e1dc41a087e10fd20d1c1b087eb0b6217042dd8e6d200620c4737878d0ce6406c2cb857d1fed401e4f48e991cc61afc1c18fed1cea0014000901d0b62401c7f48e6913960804478893902dd407635f838300561fa433f8500a0371a4c1c186ef106239b40f69015203339ac80bc26b026e))) (q (q (ReplayFast.packedGroup 6 0x19647a2c6330a4614c47a250839ca61b347a2c3d5101903d601b8e7901ea39bc7a28e770b6e1fc442f906d0f8941d609b8e6a9e8b03d473780371cf239cc3a4802b000a15147a28feb1cc21a8480d834706ea0da47368e6b105a0b4c1ec9075064241ee83889d6a0371d9435f8e790c9a1ea43d386250aae182429d85391fbe1a3c83b901a9fd739bc73c8feb1cda12ec73687650d7e39cc73c864d0a8a154435090870b823f7c841907b06d239aa843c82d0d7e1d2432687df0fd622ec50a88f113b20b3c83a50778eca1e7483b506b826e05927f5c1ed06ea1d9435f854b0aa23f940b2860b1eb317047ff4f458d7e03d473780371cf239cc3a4864d1cea20a47f58f451cda1544835885b1cd63d643b886590c66198c2e085230fbe0674815c53110193fae73c8e731cea20a43a4864d20f23d647e8c61f0cb218242ab4f599cf239d43f98e571ca6358c1e5902a9e8b1fcc73987490c9a00ac0f68f59105200140008f451fd623b44788a13127222c445d847102d903d601b80f51cf219347398e770b6e3f4473a87f11c9541f673c8e770fe237a46aa8e431c8a1b3c1e5880a9e9b09ac3b58f949c9700140008ea50a5a05cc2f6805b80b624da07ace73006e39e432686bf1e9a03d472587651d4a1a8429890850aae187c31287a906ea39b4416907d1c8d421629d853920fd392e73c8e730e92193473a87f3105241e472585c11fbe358c3ea8e56a0f318942ab861510a1392e73c8e750fe6356c7268e4b073640ae366880c81eb39cc01b8e7901ea39b483c8e750eca40ac13583a31d1d40ae01b8e791ce603d473690791cea1afc3268e6b205617047ef90838eca39e47398e6d105a1544350907d10ae205440b868f21030f74538507f8e723cfc17b875aa0fb1d946b187d50f4141ee3b287a90f4e215c40a9076a0f341ac735854b0aa23e1a07ac0371cf239cc3a4864d005615140f685dd1cd640ac07a85c11cea1d947f250778d1e1f545334fe586ea07b42a585510d421ea40b2883b1f493d3635f80371cf239cc3a4864d005615142d88f551cd640ac7308f4d1cda20b483582d31cea3a94350852d20ea276447889ad005e16942ac810b1fca14aa83ac6f90cce3e327a6c5b10d7e3d548158f4d0eca0dd435087a90c4a155c29d8539206b1a3c80dc0210a553d362d886bf1eaa39ac01b8e731cea406c35f85b11eaa39ac73a87611cf239cc41487f30d26193401585451e9a1db481a8e6903ce133c83a862510a141d63b0800508ae11541648347207e41ce192907191da25aa81ac6bf0b623d5c73184a91fe2175c4a090350f153d3635f87df0fd20f2c40686991e993d563b88f54a05700dc735902b1cf239cc7358e6d20d639d475285330a5a1a842a886bf0eca1fa41d687df0ff21fec416864d005615142548e6903ca41c41bb879f0572047417b84d720e6126c13286590c1618341fe50739cf21934258821b07ba3f7c6cb50718f52059442b8815004e1a3a835c82d0d263fa41a687f30ec240de4ba878d206b23fc4f9502b806e39e473987490c9a00ac2a281ed01ea39d47fac3750eca07b435f854b0aa21a840b287a910763ffa07ac69320363d143f988290ec223b44eb89e914261be43c688bb05920d1c25b8450806f00dc73b85b701ea3fd4737838f0aa6398434e902b1cd641ac002800113fe23f449f81770412398c35d87510db215b439c502b8d3a0e3c2db8005000240ac73683d9206e3dc473a896d107e23c449c89f702ee3f3410486850d12398c2b687510e7140ae1c785b70a8a40ac82784df1cea39a47918f611f813fd62a280371cee16dc07a8ff507060e347358f5b1cda154c73085490a9e3bee34e826b0d761d4436c87391daa1a3c2b4856d123e1dd43b98e6311da186c08582cd129e0fc481a8efb095e084e1098e68a0df23c44dd85ea9feb16dc7fa8e6b0d3a41b4835cf2320d639d2836c005000222ca76ac6bb1da941ae41f906986d21dac3d450678d761d4436c873aa0cb27ec4b7505d87ba0afa7fac5b71fea39b4002800107ba25147b84ff58a8a1344422902b1cd609ac1b083e71f2a11543b581e703da39d47348e611e46043c500891d1fe940ae42285450ec640ac79187c31cea1fac34d83750f55415e0f68e60a0571d8c00289f513ee23b4478891312da40ac1928f711cc20d1c1eb81ed08a903d673b8e7301ea39bc1c790571cda416c735905d20aa39d24c7c92513c6263a82ac76b04d639cc01586bb20aa0da409b826b0ed60d0c1eb8e771cde0e3c2db802b000a00047fd8e6320c708240bb893911e22584830c00320bf1b5c16782c4a0bb16dc822c0050002411282dc38f2091415e73b8e6f071e16dc015800320ae39ac135813706c23f2c49c893f11e223f44b089ff1e4639d43b5834307ae1b5c82cc2c5058e0b441798e611ff6398a82bce771cde41362db904ca09f210c1ba8763071e16dc35087ab0fd61f0c4fa89f713fe23b447888fd122625b449f902b1f82137c734504d8ec60e3c002800300021b5c1f08f7112da25bc47888f5127227dc4b181770f8e121416340f59ce6151407a8e6d209a39ac8278e911cea1d7c800d0011fab20c41678fd4a09f413c73950558d423e2c34786270dc2155a4eec8f913b9413e2db9051209e39d2829c9d70ddd414609b826b000a000c00083690ed6) (ReplayFast.packedGroup 6 0x109673c86d91d6a099c1348a9f1116223c54a8a79062e0ae40cd84ec83c3078473044138d7e344c73c8413084a18cc29580210b8f1b6475a44258c1a182c35f8e6d0d361934212870b0df61e7c75a8eb914b2291420483fd14e1109635f864d0d361d9420284251cd9104e3b286bf0fd21fe43fd8d131cda1a6c73c864d02ce3f7c725870b0df61e7c75a8eb914b200841338269148a0ecc294841300ee171c53c4e4b9fbe344c7368e790c9a1afc34d8765080a10963d481610db23ad454f8a351116109454a87051489171e1d682b909ae171a689cd131cf2193473b8e911cf21fc42db8e4a9e7b0f544054e498ed21ea2723ce791c923554723888b0796390c366880a9a270dd4425869b0eca1ea2403c0371cf219340b38e750fe6344c73b85b71006201c76485fd0bfe187c2e68e449d9339d473c8e6d1056200c3f9864d1d923cf4305863110aa395a79ece751cf239b441588030fe619347ef85cd1cae184442a4ec99cea39e4736882b0fe619347228e4d0cb2182c42a48079a2639dc4038d9787060e3c1c68d239cde3d6c73548079a2639dc2db90451ce9200e40182b5100d344e01b8e791cea1fcc07a864d0d7e344c1c1854f17ca40bc34e85c11fbe0254736882b1a461f8472b876d10a9348e73a8e791cda20ac32687cb080a1bec75c868f1cd63b241a68a58812b3f7c73c864d1cea1fcc34e85531cc2153c2a48383202e39ac1c38e6f107a186c84681e307d21f2c6918d970e161bec3478a35012a29126cbce790c9a101654e84049a4739e432688251e7a1b643478a9511162a7a5f2ce790c9a39d42a783830d7e1fa43f387710eda39ac6cb8e6d10aa20ac1a68ec91a52348c32c863702d62f92764c3cf06f60aac4064d9787061afc3f487711cd61dbc3b686890cfe1f9c6cb83d5101a1b442b485229b2f0e1c73785451cf219342a98e610a9e1524015800300023f7c30d81e307d23e8c6cb87011eae1ce439d8e630ab20bbc08580db123e23b44d58ec89b2f39e48418e5b1b2e3cf444c831f0e1e37142208d289f470e1c7378e790c9a209479e870f1f46222c4528e491b8e1cec0b58495184d3e8e72a8d93111e0c7c6e084411a493cf638286cd21161162689c6bf006e39e473a87f301ea19347d18e6d1056344c2e08fdf0d3a34ac6b08d6314ce1f2c79e4d2b8fb61f5454c8f3d1cad344e73a80371cf23e8c736882b0d7e03d432685530d3a153c69587e90fce1dc43b68e6b10aa0d346b18d130cb218cc1e7902b0a4534ae7308e751cf239b441586bf0fe6193484287df0ee21db47358855069a395c6958659078a0dec81882a50552398c091810b16f53e8e35f80371cf239d43f980f50c9a154c730902f0d3a3d142e08b9d9fbe40e46b08b9d14ce1f2c7d150399fbe1a7473c864d0fb61f548468a991f453d1681c8e6f1cc21a7481786bf1cf239d43f9864d212242143f486890eda2e748188f451cc6425c104874517de190439c50919cc2153c81786bf0fbe1a243ae87710eda424c735508587961f3484250399cc240bc73c8e750fe642442e0883d173a1f54846483d87d620f481c50919cc240bc35f90950fd21f9c344876d173a40c47a29091212f3984731810b1cf2193458d8d5f0d9a3bdc159880c973b153c2a48e790c9a3f7c30d8d6503c62e7404a8c4d0e161c146b1888b1abd425673a85dd1cd61d84730854f0d3a40bc35f8e790fe60e6c84286890eda1f34849d08d2062423c848c7450ad21ce2847ce611cc6042c73c864d005600142a2908f0c66198c291852b03ce14b400f85a502ca41ce4d5834720e5423e7308e6302162dbc7288ef700a201d4294508d8a9e152473c864d1fbe186c72c81e3177a025464c870b0e0a395c4458e50a10b1afc3ef880d0da214a401084058db21a3a07ac0371cf21934739874901ea0e0c2028e911cee1afc3b287e90fc217043fc8fdf211239b4416907f1cd60e1c73784b31cc20b4c84285570c4a394c64d83130eb541fe1358e8e896739e435f87650fd217047ef864d005639e47398e6d105a1afc3b287e10ff21fa42dd85c11d4a1a842a885170966215c40a907e896739e473987491ca62a743ad868f05ee0c5c25084b3037e12b2844ce911cee0e0c3b287e10ff20dd480b8e6b070e39bc84486a1210a1ea43128556a1131d940158fe4a0031d24326802b000a00040b2801f004617b44dc89bd11da23d449b89af02de00bc2d281ff0ab2041c06780fd81fa398a202c0f5070600dc73c8e730e921934015816720f21014737838f070e39dc73586bf0ee23fec7a587e90fc2398c2e0908904123f7c61081bf0465101601b8e751ce603d41c18545080a39dc1c6875f1cd63d6c8008e6c880b39e47398e7510521fcc1c187490c9a151435f908d1cda101473587711eaa3d2c3f085c107e642247ef88531ca5101641486930ec20d343c689e913d627b447688f111ea25ac50a89db057a22ec2028fd2a11b41e42ee90871cd541e673c8e731cea20a43f987490c9a41e47e88e572112394a843c6bf1cf239cc73a88290fe619342a890870b823f7c846876d0f96214472b508d9cf239cc73a882907061d2432687e121122a547298851102e20546c9868f063e1b24692908b86d62032844c6cd0eb60ab440650878d7e39e47398e7510520e0c3a4864d0fd21f9c3b688512106)) (q (ReplayFast.packedGroup 6 0xca44b582d111da39844f4854b1d0e3d6430d49058cde19b43328005126e24e447688f113ae25b437b832905920f5c22848b7800a000437789d713b2276c47688f111ea24dc4d689ed0f163a1c00f81730b62175c29585590b3513262688e73006e23943a284c90c4e07b4431ce610aae18ae35286650a8a3ed41778fc28993134447287450bba39ac22e8401110e1eb4337866d0cca051c01680050a8a40641a3832512d625b447688f113ae24e437786f3104e0b24136902f08ae0fac1f482d10596398401985510a962404481861b122224143159031141a265473188631fe213146e342898f5a39cc33686651ce2001400089771cde0a2473688310992275c45b88ed0bb625e2264c8310a8a3f6a144c64f1cd2191c73986a50cde19b433281471ce2000c000854503ce137c4a08969051240644128625106e22dc37787450b321ce439d85390ad215b41778fa51cc63a1c10480d700be27a2144c5451ce6193c73484df128210043258647110e19b4332802d0a7640644128625116e155c37786f7011a1d1c3a5858104da00cc4808903120e2444482890913aa26544a486b103b20a2413e84c917261cbc5d14969868e0d844b48e6a92ef193c7348e730cda19942a284d9128225dc7368831116e3f6a4bbc5451ce6193c73484d91282191c3d686a50cda19940a381e70bba39ac4b48ba9068e40644128625106e40bc45b86ef0dee1d1416484510e720fa429c8976916f19bc33280050002275c4ed88ed11ea24dc4f688b69283191c3368665000a00043f585db11ce238c0b98745104a2504377903991fe27825d4c969068e0d3c1a48ba8916f22dc3c54ba98a7610043278e6909b2117432586490c8e221c739802d0a8a40643128557011a00cc4808903120e24444828909141a26544a48867098607645d4501991ca1d1445a49698cde19940028001064a25ac4b688ed11e227a449c8791116f17540b948b58cda1994001845b08aa2e0c16483d713c21f16162840591fe25a201bc005000200dc42e87c51cf2101445b8405116a00dc3e2904d1cf219340b386bf0eca171e2e3838320fe39ac1c38ff9910239ba2e3c7650d3639e42e3894b1cda3fe473784bb0db23ad475c826914ce29e41e383b29ff31d942e3894b1cda40e47358ff91d6a299c24e90809ff31a6c37d87a092971a6c42583750f45171e3f590450b8d22d620280370f8a39e442e8005000222d445bce770b6e1fc474888b391661f0245ac405006e1f143b28807910239bc7fc8e791ce61d24826864d10ba15144a58e6d105a12ec45b8a13142a23b4478896b13b23ef445a8691100d3ef6002834706d239ac1ec8320929739e4826864d06ea1a8445ac7650d7e22d43f587a6916b39e47398749208a1a3c38c90591abd101601b87c5209a39e432681671cea1fcc4a588b1080a39dc40185b71c8a18ec2e686111109101673787f30c9a217435f90191cda20ac25d88b5142623b44b58fbd1cd609ac3b8869d0d1e1bec20250199cde413c1c183872031413e35f87f30c9a3d8c822904ea0b31f44728504595321f4453348b19cf239d43f9864d10ba22c24a5c7c51cf239d43f98037209a193442e81671296411473b88030b6e2a64722863b0b9a16a435d904f8db21a74347504d8c6a3f7a822c881006d3d8e3e487d91ac1252e73c8e750fe61934458c5451ce61d2434988291162285447889d9100f1b5c37747c5806e21742a2894b100e1a6c41f8f631cde21c473b85b71d221f14736904520d239aa822c76307b21f1c7e78edc8f8b3a442db883f0d360dd48228e6b0ed63f2c3d1893f0fd623f44ff87c4a08b0dd474885b7107e1d8c82787c71cc227dc17081ed11e211644b683d71ee13d8e42e8005000221cc81c8e771cd616dc74887631ec5201e4a580371ce6201c73b88771cde41143b5904d1cd541167398e7710ee39bc8228e6d20b6415473550459d2216dc015800306ea4134735826b026e0d0c7e583d7127223c436b896120b140e63b58369026e09ac747902b893a0d0a7fcc383070e41fc7354fcd9cde39ac73683d907ee296a7d1c7f70eca018a79ec6250f413b463fb876506ea210c3d1494b806e201c73b894b0c3b0e3c30e494b9cea201c73b875f006e21742db87ef20da1ef2487c90f1295392e1358e6a9c8f19f476883fb03863aea403c871006d10967fd8e6a881f3fe473140f591da257c830403782ce00dc73c80f5100e344c73684131cee16dc3f88e91084a391c31986310db2392c6ac8e4f10be39bc35d87390e861c143808499192639342078d909c971aec29186d11e79391e73c8e770fe21a6c32686d91c9634ae73c8e770fe2391c2478d2a9c971d743b587c31cd627dc478896d09db0f747b8448f84d209ac53383cb0771109673c8e770fe21a6c3268fdf084a17343b4848f0df613b4723ca991a571aec34744ed87aa202c3688ea4891f1da40028e491f9a0d1c1b489f71cd623c43b1896d0649109673c8e770fe21a6c7228d551522391c1e586fb0f2e202c35b868e88271a6c73c864d0d7e1d9420987e10fbe17047ef8425104a1bec3808d2b1d6a2a544488a9e884b1d9434d87a088271d9435f8d130d3639e432687fb0ff2104c2e087d51fbe41fc7358425080a1bec380879f1d6a41dc54a8a59153e0e1c44c831f1cde29e4538848f0e75) (ReplayFast.packedGroup 6 0x103c3138551203239841a383710511023e3a2808e881f134447287451ce619942a2855703da103c1f583e90c3617042b484cd093e1912207c457095a0b241778fb88513103c22b83130511103e337866d000a000c1eb8327081b25c4168903a85130b9c22b408f9ce6152c3158e6080cb1db436f901080b339d47398e71006e1a94015854505120164736883100ca187c254808f0e8a40dc2ab840f1cd61dc47fd8e63081a3e1c46788591cde1f7c40a82090b621ce439d855905de3db2206c02b1062103c7358ffb1cc6187c00280010a8a10347378209099223b449b816c899320c4336866513ae3f6a207c66f0cca0014000834d1fd225e44b5896d11da23c44f489390f2617640b9440d9f0e136473584c911c1023e73988310d4a19b4332802b000a00042a286ef13ae23b449b895f12d63fa473581ab1cde023c2ab853b0a7214f475c8ebb09e6015c2918e630b6208240bb408f8ee204dc33686650dde276c47a89ed13ae23b449b86a50cde079404741ab9f0e3fcc2a582d31cc1019673a8e731cda20c401b86a50cda1994001800102ce151403281ab0c4a216430586150c32205440b855703ca103c3a287390e7615642b682ef1cc61384737823304122fcc5c080e1081a24a481c86f689c33e1c26c8e6b11ce13261a687eb12f1103e0f288310d4a19b433286ef13ae23b449b896b20623fa40838e6b17523d2c75c84e309c20e9c0cd8ab4835739cc41886a51ac606ac3a288df11ca1f5426c8f571cde398c104824f184906ae73988310cda199401585450dde275c4ef88ed11fa25ac48d8fe91cd604dc3b881ab038e189c0f28e610aae0b4c050810b0a7a103a0d5c66d0cca1bbc4ed88f513da275c47689370d4a19bc047ce870fd61f7c2d88fca80cb39d47398e6d106200dc352800300021514734808f0c4a216430a88150aae06ac3a287390e7615642b682ef1cc63fc4100806484fb23e449241ab906219b4332802b132a1bbc08689d71cc623b47fd896b1fd239aa047ce690d4a19b433281671ac60f240d3807700e606ac6fa8b71126e165c476905280b339c401b82891ce61a94337866d0cca00ac2a284c90c3e12a40f3865500b239bc0478825106e234c81b8557205e186c041825f04fa02f44b582c911da275c37b427da06639ac1f08edc811f39c414480591cde137c32a81e70c3e1eb473986a50cde19b4001808f0e8a23843f590370aae40bc13e83d7206639ac76e896f11ea258c1ef82c508b61b9c1a3897884fb001422a8457068e0d84735832507c225c408183de811f137c0f38235080219bc3368665028e00142a288b5068e0d84735832512d625b44b788ed11e223d44d589d71242258c37786f3105e0b2422b83d704da19b4738802d0006023c019827d120e235c484894903b22e948358bbe811f023c80485a51cc614b474c427d84da19b40168003006624044838911121227544a481d9174e1fd4358827d058d2e9e0018ba7178241ae23782c680b3195430f86a500b220dc4699069a06e2e668178b98a06f14ec29c87389733155c7d2900f0c3501662ee8e6b09a2079c73986a50cde19b400290370e8a23843f5905b068e0c944bc896b12da25bc37388ed11e223d44d589e91272258c02c85590a7215b42ab8e63000a000c00085451f962e641618ffd0b39416e337866d000a000c22d845505920f5c82cd047065140de2ee8e6b0cde19b433280050a8a22d41a3832512d623b44eb86f3059240bc22b83eb07d2186c1688f598a963982254ce690cb6170431985230a5a12a2264ce73006e00ac2a284c91cde3f0c7b2903709be111c7348f59126e23b44a78241020e043c0868e611cc6020405e50378a8a39cc7378fc31eca20dc31288250d4a19bc3368665120a3d647348ba9020e40c43a288e70fd640dc1a3836112f239aa81bc7eb005640dc827d06b1cd540de2a28e73000a0c7481b88ed12be25ac19483d708a20b2405b80590a72155a81bc9d713d21bdc74382c9026a0ffc22850318d4a19b4332800500021bbc4ec88f1135a16942d0852d0ab2148c7e9c5b102e52416337866d0cca24dc47689d713d21bbc3a288e70fd61e347438347026e24147354fc3838e079c0f68e691cc2080c7ac810f127608f447a89529ecb19bc01580051eca137c7348f59126e24e447688f1129e25b4120810f021a39847318ffb1d7e39aa7b2c66f0cca001400088e511c640643a287eb068e0d84735832512d625b447688f1135627a449c87911eb239a45d481070b4a175c0b94f59800a00044a0c20302d9132673980370cde19b433280050a8a13442ee8e6b099220943128837172625043f588e70e8a1bbc4eb88ed12d60c94194834707ae218e2288e730cda151433286ef13ae23b449b8a7f1cd22ea405b8862975300140008265174707fc0b64a7f8cde001433686650dde275c476896b065224dc4ca8ff1020e043c7318a7f1cc125062ee8e6b0d4a19bc336866512f20d1c4a04b938c4a209473986a50a8a079c0f68e691cc2155c087853b0a7226543a28738932b1a9433686650dde275c4ec88ed11e224dc4d681ab0a5a16924a0c545205e22dc3a2894112ed25e63378665000a40dc19244c1898225aa4bbc5451fa6275c4ed88ed11ea257c4f680591d0e14e42b48f64928340bc2ee8e6b000a0b2422883d707d2))))) (q (q (q (ReplayFast.packedGroup 6 0x141378e6105a63fcc3508e6b052e406a137c5451ce639e43a4866d0cca39b441686ef13ae23b44b5866f000a12cc1d18e6b04830f7419441eda0aa41247354137826e39dc0f38e6d1ce63a442db904920a239aa09bc1e71cda39cc01b86a502ce1d947f687f703da04dc35087a71e7a0dbc1b48557076614ec134868e826f07b47378765006e1a943fb87df0b623fb41c1866f0056001400082411cd609ac09b83691ff60d0c73183d720c509062d8800500020f647c941ed8002001401b86a51fda0e0c3b287f70fbe16c42a283a31cd605cc3378005126e24e447688f113ae25b4199832508160ca20f3c0370d4a079c1c18e911cee1d947f687e90b8242220f3c375057a39cc0b3854504de39dc2db82411cf219343a487f104fe079c31381ed0cc6155c83e86090c1e173213fc2bd200109b650389ba848300dc1378375005609fc737806504da0904827426d90860dd473980370d4a00ac0b3854504da187c75290190a66137c26d81a684db155c304860f0a7217340b2801f0a5509067378e770b6e09047b3826c84ff210c1ba8e7309a209fc7a68e6b20b6189c0f6855684df0dd40158fa304de3fac1aac6a1203509be3b2837504de18940d5426f8bba39ac7d18e790c9a0dd401b802b06aa20945c9826f0cb217047fa8fd084df09bc73c43558eca0dd40d542bd8a5a3a92137c66f000a39cc3a4866d0a8a199437789d711da25ac19483d70c9a29fc73484cf10c506ae35087a881eb134473740599ce639c401b85451cea016445881ab1cda03d4438861d1ced03d6418866d0cca21c473b85b701e906ae42e8e75035639dc2db87ef1b2e41b43e041ab90e222c2032c1e71f86193c73440599cea39cc73880370cde19942a280591cee16dc3f780651cda20c40d58383071a39ac199826b026e275c4ed88ed11ea257c4f6878d068e0cf41eb906083571994418866d01eb3f6c00280011fce275a032ce751cee1fbc73980370d4a19bc33686650a8a365c0328e7920f219343a4882903da22da032ce751cee1fbc73980370a8a019473781ab0c3e189c31280f4835739bc01b8e770fde16dc73986a502ce15140d586471f8609bc304860f0a7240dc2e6874511ba235c469852b116a356402e8361077909be7378fc31cee16dc0158557048224e4478896d1ea639ac136ce6f1cee0f847b842419f823ecc73481ff0412044e0898e62835700dc73b87ef0b6e39cc35281670a8a3f2c49d88f5124606ac7308557201218243078e630b9a3d5a0d5c93711da27a44a7866f0cca00ac0f680f5104a241474384470482008c08380bc81eb3d9432789691cd2137c80c40659ce600dc2a2827f01ea187c313806481eb134401b8e771cea1fbc73986a50cde19942a28557011a07b40328647035603d441b88d304da39ac13583611f2a0f9c3ba8451059225da136c6a70d5a1fbc352866f0cda19940a3802d12f222dc13783490e9600ce0198299120628244ad40f589a203d4735836107ce11520d5c82501ea39ac1b083e7051503d62688e770b6e19bc002800120b6023e1a38945064901962688e770b6e39d47e58905104a406447288e306d61d5440440599cea39cc73880370cde19b4332854500b239e483c864d0e921fcc41486ef13b2276c47888f50a96154450a89ed11761e340328e6d09760d347378f871cd5019601685451cea39cc73c8829006e19bc33287f320f202340a3866d0e921bbc4ed88f513da1e341378033121624344bd864d13b223c450a88bb07821a9420081ed06aa421c45b40599cea39cc73880370d4a00ac0b38059070601947368831011e187c07a86090c2a185c29c853d0cb621640d58e6f070e39ac3b88ebb0fc21fa402b851f11ae398c1198209180a30542be8c28835720c43368545066613644eb82bd11da39ac4af81aa81eb187c7398831070600dc352866f0cca151407a88310d4a3e1c7358333057a136413643338cda19947ed42bd869a19bc33280050002275c4ed88ed11ea24dc4b589ed057a1e4c3c683d70bb20cca136c16704d9023e7398037011e39b435286651fed023e73a8e731cda20c41c180370d4a19bc332808f01eb39bc1c38e6b04d604dc3b88341068a1f841a383d70fd61e3407a89e8811f39b473a8e73006e15142648625011e09ac09b8771068a0f5c07a8fd4899339d47398e6d106200dc352866f0cca15147c38e6b069a023c42c876d0fc21fac254c78d13d223b44b58f2c811f39d47368e6b069a20c4337866d0cca023c26c88e511c61d143f586ef0f1a276c207c9fb13d9023e73a8e6d1cd60d340b38e690c9e34a41e681a705520dea032c059070639c401b86a5202e39ac1c38e6f011e187c0328837119e234c3f385c120d2196a032c0370706405c73583871cde39cc352816704fe0192144c8ff1251019630f82890caa01945cc42898c3e09b632d85c10c661f9c29587ff00a2069a047ce71006e39d402c8e73011e09b413fc54b1cc21a9481b87450c5509b641b8625104a39cc2a285570706405c73583871cde0e1413f87ad0d4a19bc33686651ce200b414486ef0dee1d1c3a5826d0d620a644ea8a0f12b10a260f6902f13ae276c47688f5126e27b414487e71ffe40f2144c005000216c42e0816f1f4a186c0ff900c811f00dc1c190171cd60e1c73784d11ce61514472902f011e) (q (ReplayFast.packedGroup 6 0xe8e73b8e6f074639aa1f3ce6d1cd60f9c737490d9b163992485d0751cc90cd619a8e6a921339bc7338e8b1cd51c363868e728d631ac473947118e2239ca37ec6fd1ce51bee37d8e728aa31544730454f8a9e39ca2a4c5491ce502be0578e608dff1bfc73945559cc2155473940bb81763982384c7091ce51c1e3838e728aaf02343718556817302e473040b1816239822a6ce730a9a3982483cecf1ce50bb6371808d08020bb2175c6e3011a100417542e9811a1b8c20082e8920b3a8c73a46a18d4239d21a1c76b003600641eb83db06860d8c7364903825a250235bc0150d6e149a295c0150d7614aa480c39f07260ae207dc0fb1cc50e5e1cb83a7057123fe260879291fb04bc3b08351064923e647f893491eb0d1c1a883408753399c1d48e6a91e3129c4428619045d063e0c78e6691bf237c73c48ed80fe0b1a473c83110892396838892a87e739ac1f98e6e91bb04b40a981731fc624aa1a0c3411cd522de024812d116b08040b748b3872e39aa458c6ff0eb52236096804d0b723efa440cfed1ced116e22d8e6c90f705fc13248778dae3f72434c38304d5218e1d58399057121163b0812f06a21e4c40ac4c1064d1f863f08e768fbf1f7c73b47e58fca39da403c34b064d1fd635585108fd31b5c16047e7868639aa3f1c52b1ce11e863b18678893f127c737477d872a0e9415c445988b239b23b8ce7710f639ba3a3c04900251c5e31f863b0a451a7601f869d09fd1c4e01f8faa8d7f107404982e19cda0b8473041fd8d8a1b3c39d4125824a0abc09041f583fa18140fa46b18e2e19f438944c38032008c05e428f89860a3c26246ad87060e1c83a826a8c5716d43158e7080a7014c0408028867b0e8419e46a78d061a243ef46458fc61a143f3462b8b6216dc295861d8d7e39da135c387071e39ac73b826b1e19177629c863f0c35171e30185fd0d7222122a9c76b0f45100e2018b9f082a3452201c40708062e5a2a5c3a3067d13b615582b105c9138615482af05c9136e0c384d987920692268c03f04751336135814103720d0a264ce6b20560d02259c4b31cbe226c72844b3915a225472a44a983fe040473184a915fa03545ac44a9819e0334672445383fe0404731845316b6035457f4453819a033c67340c5818a3982209c96b140a25fa205c0490ef90d86446888b1be10cce333826f80fa0b12021c04310d10256788870c80b305040a1861a806f39c401b805880cb1e843d483cf101500de01b86a5012a1a6c1b08e770db20f0473580651cda0ccc73c87f11d2216dc13784ec878309ac3b5868e84df193415e826f12d50d8601b809500ca39b41998e790c9a1a940b38765082641342e343338d3619b441f90031cee16dc7488f03066621dc73782c90b6e0014001800107b64072199c2c90006419c17782c320962582032c095006e0194689426f91da07b64dc85ec80cb0dd4425869b0d4a19b40158ed11cee3a4478182c905c239840f6887710ea21b473785490a9e01948164095806e059c73a80951cee16dc3f7826f1cf2200c32683331cda3b24415861f0c4a395a199c0371cea02541378e790c9a200c73b86d90fde16dc352866f02ce365c2a9869d066641347228a990c7617341aac5a90d1d0cce2a7869d1cf2193440186d91cea39dc3f783330ad21ce4382870106aa39bc42f8e590c62393a1aac5690e721d143a1830106aa39ac1b08f5b07ce124422943558c16181c73c864d100639d473b87ef063a423c3bb86311a550cce73c864d1fbe34ac72285a90b9909be73b87ef0b6e1a94336854504de39b42a98e610a92153c1998383071e0e347378e6b10ee3bea199ce770b6e0014000833310ba22ca199c2cd03d909be3f785b70d4a19b40028003000221146cb85531cc21a7478182c903da217443b87c11cde27dc4ff88f111fa258449f82c3058a11e40bb41ed8ea21b64001800120ce1ce417785590ada398c08581e781b6075e49088f112c20b0a04ace75006e1a94337866503ae39e43f980951cda20ac34e86d91d7239ac1a684a8812b079c1c190171cd60e1c737888103ae079c81780370d4a2f942e0809483cf39d40eb8e790fe6193401b86a50d3a079c8268f630db2411434741e7806e39d40eb8e790c9a154c730869d0fe61a947a285c10b762e720ebc871006e1a9401581d70706079c73681ed1cde0e1c7358f4b0d3a3ae436d8e4683db154c82041e783ae0e0c2a290171cd60e1c73785531cc2153c80a88ed123e3b520ebc5450aa6409c730413791fe25d202cce71006e19b4332802b02ce15147398059057a04dc42e81e71cee16dc74881ed1cf2413432687490fe241f43e0863b0b9a27d42ff860f0ed223b42ab89d71fca075c37741ed83ce39dc74881371ce621dc13781ed1cd909be0f38e77026e3a4442183750b6e21747e586a1127e1eac47e87eb13fe1f020f3c1370eca201c43881379ce600dc3368665000a00042a281e71cda04dc73c8749105a1bbc4eb88ed126e09bc73b85b71d2205ca137ce73026e39e43a482bd0a8a193401b866d0cca079c736882d0dde276447889bb0d4a1d9413783830fd21f8414bc5b104ff1fac2f6426f9ce639e43a4866d0a8a1994736882d0dde275c476896b005609bc7378feb1f7a0d52137ce731cf21d2433685450cca39b441686ef13ae23b44b5895f0cde) (ReplayFast.packedGroup 6 0x39f4730403b9cca00ec730403f807e3982040ce63010239823abc7571cf11d4e3a98e728a3b1474738451f8a3e39c2360c6c11ce114ce2998e7080bb0174738405180a239c2293c5271ce10ff618e840107f90fde18e840108ba0fda045c08d0192022a5c9ce971cc50bee73782fb1cc52e067328e911ce905160b3831d028e0512173c08d0dc60b9a428c8870dc61de44284853910e10043bc86e310a51b7636e8e728db71b6c73946d98db239ca53fce6d1d8a39ca222c4451cd9111e2238e6c886710cc73644eb910e08d422e84ea91b3236473c48db91b639e2221c4431cd910c62188e6c892f125c73744e5910e117420084e484930924734424f849e39a212bc2571cd1124e2498e6e89ab39bc26a8e78899739b42658e6e9197232c73c48c7918e39e221bc4371cd9139e443823508ba100427344e9910e1174200823509d111262248e6c84c3098473444cf9cda39a42678e6e84c7098c7344435886a39b224ac4951cdd23064608e7891ab235473c48d191a239e2132c2651cd123a64748e7890e339e44388e76908f39e44238e6c8eab1d5473c48c3918639e2466c8cd1cf1137e73c8e6909be39b23acce790eb239ca3fbce791cee1fdc73a483f9cf239cc41f8e74908339e44208e748ffb39e43fe8e7690e739bc73c88731ced1d4673c87511ce5285673c8f051cdd03d673c80f51cd928267538e78895712ac7374105820a398a32ace790caa39a22e0ce710b8239da43ac8751cf121fe43f8e768b8739c42e18e668b8b399c2e28e769107220c73742279cde089c73145cf82ce1eb428285ce90b7221c3bc84010dc6216a42bc8870dc6100442b48598dc610043bc885881d703ac73140e781ce398a129c2531cd109361268e6884bb0974734425f84be39a208fc0c9011a08d408f4127846a03240934129811a08d40944125846a023406481248243032404682350241048e064808d02452756064808d1ded26560468ee0823739a408d8e60822f39a408b8e62816f02dc73040a981523982055c0ab1cc103960728e62895f12bc73744b5896a39ba0fcc08d080208d40fc43fb880211741fd43ff88ba0c741ff43f5863a117420083f483f7051c046840103f51dde3d6831d0ef21dda1fcc45d08020c741fc45678ace398a2b7c56f1cc5146628c8e7081f303e473145698ad239c22b8c0c90a0a15c207bc0f71cc503b60768e6281d303a473140f181e2398a077c0ef1cc514862908e708a2f145c738451b8a3639c22b6ce710ada398a2b5ce710ad6398a07fc0ff1cc50d161a28e6a867f0cfc73544b1896239ba4bdce791dce39ca080c1011cc519163228e768a5314a473847dd8fba39da3edc7db1ced1f363e68e768fa31f4473b47d98fb239da1cece77073a399a1dbc7ad02ce0c7422e83b6894f129c73748b3916639da1dac7ad08ba0c741da43b98f5a059c18e83b8877b059c22e87ad063a0ef2195c32b1cd512362468e6e893b12747374337866e39aa1c9ce6f072639aa1cdce77073639ba1ccce6f0732399a1d0ce6f1cce0e84735449b893639ba1cfce6f073e39aa1d3ce77074e39aa1d6ce77075a39ba24cc4991cdd12962528e6e82f705ec733418b8316399a248c4911cdd23864708e7892f33aa473c49779ce23a6473141119cc6044473042199cde39a410c8e628acb39c42b28e62860339bc1808e6280ab0154731404f809e398a02bce6300ae39c2292c5251ce10eee22e87ad02ce0eea0d3c167046a069a1d9c16708ba0c741d94379863a10040a3837886ff051c3bc831d06fd067e11a8167028e067a0d4c235028e06a20d1c167046a051c0d141a582ce051c0d2437d863a10043bc814706f90b8e046840105c5138e73c84e31cd1135e73484d71cdd137673684dd1cd10be617c8e62823339a408c8e6285ef0bdc737411d9cd2047473041159cc2045473142f59cde0bd473148e391c639e23d1c7a31ce91ea63d48e748f571eac73a47a58f4a39d24b7ce791e0639ca22bc4571cd9115622a8e6c8e1f1c3c73947158e2a39ca381c7031ce51c2e3858e728e0b1c1473949698192023479540b38166398216ace6d05aa398216ece6d05ba39ca16bce7305ae39b216cce7305b2398216dce6d05b6398216fce6105be39ca170c2e11ce50b96371840105c91e6e3cd8e7486bf39ac1af8e6c86cb39ac1b28e6486d339ac73283691ce90d8e7368e7506c639aa4adce751d9a39aa197c32f1cd50d6e732835b1cd50dee18e877908020dea21ec43d1cd9112e2258e6c889b113473643818802051c3bc8380887710ec73643759cea39b41ba8e6486d739941b58e6c86e339b41b88e64888311047364439887239b20b0c1611cc90cb61968e6a82bf057c7324331866239aa0cece65033a39a2122c2451cd1096e12d8e68843739bc10d8e688427084c73741e59cd239940f28e608323399c73281911cd125667348fe11cc1091e1238e6884b3096473441eb9cda39840f58e68929339b48148e6490131de43d68808928339dc7368e811cd514d628285348a47148c738493f9cca3a9473a493b88021de475546b58d6a39da35cc6b91ced187630e8e708d771aec73847659cea1d9473b43a9875239da49aced71ced24467fc8e76844b399c1128e76875f399c73783af1ced0fb673683ed1cd50d6673683591cd50e5673383951cd5))) (q (q (ReplayFast.packedGroup 6 0x39aa11ace6b0efa399a064c887046a1eb406488f0899b1334735433d9cde399c19e8e6a8d3b1ab473244c9899239ba2a5ce771cde152c73545c78d4e39da268c4d11cc1010e73a80431cc91176443845d0b8d025673a80951ce5136638b8e7082cf39cc3898e60828f059c0a384d889db398434e8e7288031b8c20084ec89c3100437184e090c739bc4318e669163221c45846bf8d7e39ca029ce671cc6014c73045539cea154c73544c38986398226dc14709b53c0e73b8f9b1cc90f0673583c11ce93ae67358eb91ced3bee7328fff1ce13bde7d28e649cf340d47384e6d910e1eb483e48819cea220473c4d979cda365c7324ee79cca39b48028e6a9dc339ac7378e711cee3e1c7324ed79cd6399483f8e748ef739b47328e6f0ef639da76ace651cd639dc80b8e6c9da339947368e6b1cea3d347374ecf9ce239cc8338e78884b398c7328e61084a39c2766ce711eae398a089ce611ce2044c7344ec99cee409473841ab835639d2032c7ad110e019473a408d811a1b8c4438fd0907b39bc7398e6d107a39da762c8872099016602c8e6a9d77221c7ef4eb59e7a39d2755ce691cda39bc730900f1cc939267248e749d533d8c73b4ea79cee39bc7aa8e6a9d4b3994738902f1ced3a8e8228e76891f1eb40b3848e80c739947368e7900c639d274cce6d1cea39947f28e60929739947368e75129639ca74bce771cea39e48018e729d2339b473a8e771cca3b4473c431d88ba100418e8fcc97532ea47344e8f9cca3f247344037806e399215ece65057a39d2745ce651e4a39825d0cba11cc92d0e7b98e768a0b14145a14e899cea39b47ce8e649d033d447304e7d9f0a3982723ce651cd63d2c73b4d8b9cf239b47398fbb1cd106be73b81af1cc112862508e609ae7399475d8e6a976339a45d88e60957f39a47328e61157e398a695cf891cdd34a67378f3f1ced1ece73387b31cc91de60b3877908021eb44438f5e97072e0c7364d239ae639b2145ce6f051639b2689ce751cd63e2c7324ce59cda39947cb8e6e97cb39b46918e64847708ec73043df9cc20f7c7364663846a221c331425184a239a2125c24b1cd1095612a8e68842f39a473782171ccd088e7338e6f0446398a10ace691cce08547314659910e196232ec887046a1972330c235110e1982442c8870f5a1174442422d846a059c22e822c8cb708d432d423382ce11740648232845708d40b380c9045508c611a816708ba032411846579cf2195c73448c9919239e245fc8bf1cf1128e2518e6e843b399c10e8e62843f39bc10f8e66844339bc1108e62841f39a41078e66842339a41088e6290df39e44378e6e90d739dc4358e7890db21b473c487990f239da43ec87d1cdd020e0418e60811302247314087810e398a042c0851cc10fbe73683ef1cd50fc673783f11cd50fa673783e91cd90fae73783eb1cd903ce0798e6281c7038c73145bf9cee16fc733418d831a399a3ebc7d71ced1f3e3e78e768ba714143d681670ba516f673385bd1ce106060c08e668b9314143d685c88b9b1eb40b385cc8b97059c28285ca8ba314140b387ad0ba116ee73885bb1ced12b62568e6e901b1de4443880c900b221c3d687791009202e44387ad101523164628e78919f233c73c48d791ae39e23e9c7d31ced1f563ea8e7690071de43d6888710051f2e3e58e768f931f2473b4bbf9cd639947478e748ecf1d9c73a47698ed239d23cfc79f1ce91e663cc8e748fff39dc3ff8e7886df39941b78e7486db39b41b68e7486bb39d41ae8e6a8ff739dc3fd8e7486e739d41b98e6c86ef39d41bb8e6486cf39ac1b38e7480830104732403d807a3982181c45d01920c0a0f4ce6503d239a20eece6903ba39820edce6903b639920f0c1e11cc9078e73281e31cd907be73281ef1cc1077e73681df1cd107ce73681f31cc107c673281f11cd902b60568e60814f029c73048bd917a39e2469c8d31cf120de73688371cf1215644387790802215241dce6d107639d241ace79106a39d241cce75107239ca424ce73109239d23cbc7971ce910fe21f8e6c908739b473c88431ce9213673a884d1cd9213e736884f1ce5113e2278e6c909739b4739884b1ce9031e0638e608187030c73040bd817a3982060c0c11cc1050e0a18e6a828305047354135826a399209cc1391cc905f60be8e6682f305e473341898312399a5d3ce891ccd04fe09f8e66827704ec73341339cce04cc732413d9cce04f4735445188a239b23d3c7a71ce905960b28e64845f08d4064845d045d08a611a81670192117411441f7828e023411a81f683eb051c0468401046a07d20bfc17f1ccd061e0c38e668333399c0cc8e68832b39940ca8e668307060c7334185830a399a0b1c1631cc905760ae8e648343059c0a3823503410e9673383a51cd50eae73783ab1ccd0ec673b83b11ccd0bfe17f8e6285fb0bf473748019cf2200473a47f99cea1fe473b419b9cca066c73441979cd2065c7334035806a39820c9ce650326399a298c5311ce12e967398e751d6a39da3b7c76f1ced1db63b68e768ee71dcc73547758eea39aa3b5ce750ed639aa19cc3391cd50cee19d8e6a8e9f1d3c73947018e0239ca3adc8870dc61d6a3cec79d1ce91a5e34b8e748d3739d434d8e728d2b1a54739469f8d3e39ca05fc0bf1cc12e7673290571cd902d605a8e609733) (ReplayFast.packedGroup 6 0x15a448886451d4e0a446ae86d10eca31b43ff82951aaa19243278867142a28346998a0f13260a3c1a68d0d06f60df41388c4b083205845cd42958eca24446ae864511b6233c46b8d331ab6355c407830510c22834507899313ca1b9430f865b098a131c41882950e991b966ab8d5b0cfe1a243728d3c98db19344068d5507a619646998621111e356a634c123120d319e5078a0c8dcb1b943864c6580ee0f540d34c63942a3ba2630c4ef0b6a01342874c53834a16bc1ea83cd188f1d94620c6a10f4d2f161e586d110192e260518a419e920b0a4e9c6070ba1240650289c90cf123c635084fa91930f5440648878d76149a398c67b0cfa1ce2395c7310e561a3a061c0c3002e031a3d6c9d30cf1178e026851482f7178c630817b110e310463245e38bc605ec63185870b161eb2443c5e302f6318c2ba85790f5b31ac12f8ad68bc705ec631864f18d639ac2f185fd0c6631942b9857918c22b5c03b86cf06321eb429a81271d91178e0bd8c631cd6178c630858b15ae01cc18c812910f700fc27e45e382f639ac2f186cf10f5178e0bd8c630bc631942ba85770ae615e46358c6d18c22b5c318807704be0c6432d8129024e188c01f8081018918b614083b28baf181c306814482f7221c2eb801f119231a431680730c3e097c32d86330c6a18ac639813302f606a462383d50f7219122ebc8c918d2175c7308c6e8d07090c48a8a0712a103a6312855681cb03a407280288baf18b42eb86250d06221e63588c912011a0e12f8663119d175e4648c690d0631842eb8c668d072324634862d00e6290436888f10a6a31ac27a84f3110e187c12f80290cb6198c055853d0c66235c2ab87e30d061c3a464c62d00e629042f18c65189e31ac2bd858118c231b436785350c9a193c27a8887049a09646338bc50bc231bc1ea88cd118631cc4648b89005202ac62989d50bfa17fc0718c33090a3ba40c385cd0fa92e260be81a502bd232663888c91711314e2f18c650c5a313c635858118da01cc05589d50c5a313c63585e318ca15ec630864f12b21604636864d00e61b3c63385e118de230c29a853d01c6155c7674c4f8c3e18c432d825e8c5b2b5c31685e318ca160c2bf858518d63184636861f0c6201dc36785350cb63aec279888704a2313c46988d718ce03f46388c6f0a7a021c3c18ee50b5239ca316c62d120231aa3bec62511c518b66348ad70c3e18b40858c530efa31b42cb8c6118ce399c2b64c5398a62b5a316cad70c5a314e632857f0b0a318463680770d9e14d444386bb0fc518b630f8c6915ae290431985390cb63aec128825b178a2e2426181ad0c5a3c947968191007605ac2db80bd188e02040668209186621c4770849918e6314c43383dd1423284448781d49e5b2b5c30f86330efa31b42cb8c6100ee196c1288bc518d23cb40a3816b188d3cb601f8ad70c3e14e4319877d18da165c6308a4118d2196c12d84c31e4a14641288bc5017a014c04180cd18661cbc52084f318ce1a3c2d78f2b8ed239ca792c5b50ae23c4601f80528efb18cc3be4f05802a007405e4e778d0a3b92731ce9b0a0131066318c4118da16342c88c6b15ae39ac12f4c418bc631a473186331881398e36785e318d221ec620c8f118d523264648c4090f7318c634877d0c46319c5c485d918de0f5446b8661101a097c3508ad70a06024c01f477d8cb2235c3be45e38c7221ec56b8f050bc6318c2c8858f0126151c6368c6b1712188c32c87508bc7178c28b8f050c7221ec7318a410a7213cc6338f111cee187c75d855712de1b64467883f18de1fbc2d786b90d1e06442d485ca9e23178c28b80770a09178e2f1887b15ae3c140858c610b2a14bc2c58c6b0aca318c30f85571e1b3e4428045e390f62b5c31c8f0d18c216542cb858b18d631b46318ebb11ae319c2f18c6e9e1b00e443d8ad70a2e13d42828c630b2231b2782c03f10f62b5c31c8f0518c603042c580810a7e31842b885169e0b3c347828c609e1b18e443d8e6315ae16542cb8c6b18da094412d8bc5017a0204066872918653c1629c863910f6398c28b8571010202f403b850504b639da731cad7021a043c040864f18d6196c30f8623018521ee31c887b00e6193c635865b0c42187c3118e630632049c09480e51cfd3b663cd868e90f73b64630825f10f631aa76cc0750a2e097c2828e769ccf01dc29a85d91ccd39de6368c6b0b2616646308ad700ea319c73b85350baa145c6344e778da217846374e75907e2382458c6c7116139ce3b3861a9ce304cc01d80529cdf1e0c49f4e6b98da318c73185770c423194734c6330cb5399e3688c6e9ccb23bc009474180263b64477473f8e821a0c39f4e6398da318c63886e50d61328e43a822f1655221e4438c6f194631a4730c5d918cd328e28f8c610bc6319a627c25104be2f140678ad6910f221c02b8f1700a2007400a83d5034e097c12d8ad7021602f2443cc6b110e240663488f18baa319a464c42308b5221e635851f18c221ee2ef8c668f5b196c33186330c623194634857718da232446b8c730f5e31ba3becc6f18d2319c46988c918e231cc3c187af0eca1f7c33d8ee48e2f14b42a28f9109f51c4e0c0817f1926313c3dc8b2b19451b8e4878996868739d41a18e6a872f39dc1cb8e6a8d6f1adc738452b8a5639c2356ce6910f6399a353ce6f1202)) (q (ReplayFast.packedGroup 6 0x280c29c840301ea145c28c8d1714c23c947748f2d108e3bea796c7291de93c9628b85191a2e280c5308133026a04ac29c8545080603d474d87650eba3b542ac852d0c823bdc0f886251dea1d1479282190ea21ca425683d70dae3cb42cf810b035d3cb64d589ad140a281c4b589d9064e0d1c6914f258c8208ac2b64ee185a2151c6404a039d36280a6c6c0f51b1a14fc00b84af07d2022c0d74d8d81e203cc7744d75973a059268bc76d0ee20a4262ac37506d6203224bc84b0f51100e28c851b0a2e100c7258935177e242c72382910fca0d0440e86d1079e2034439886b02c635ca201c51702d2125c1c3840311b7244432244038806146428b8c7302d2125c262c3871221128e2a28042892f100c28c851b0a2e04cc0c78191032a190432884bf098a232c25184970cc20f746bb48cb8c8a0a44368880d0ec9131625f864107b2139c262822f0ad913163288605037e19746bb44038a2e146414a877f02d2131446587eb0ffe236c1c3887305221a2433f868d0ede100a5cfc67f12de0bbc1eb82c90581100e098834d0ec2146c2968077034e285420183d7064e25b44ba8a07132226ec4f985ef0f221e3c3238693104a1d4477a4403869a1d842ac84af095a07fc32082450432084c17780490806057c0b1837b04e200a403c853f01c2186c49189fb13da1e443c78693104a153c38a44038806345a46dc8cb098a145c28c82950efe146c099818f1b1a0f7410f81910ffe0ff41a688db1aea34540b0837b04e22e7c20c8c549b1b145c28d81330322063c46584c50a321dfc1ec8c6d097235d446dc8db0c9e3632465c4c50a2e14643bf81690a361914439838707b204cc0c78191097231b43278d8d119635d2636c1bf07f1131628b8519052a05a428d8533098a3b843f286450cfe21cc74f83870c3e06546364ee18c0218142fe82951d360d343b087eb0ffe3b846368131070e21cc148867f035e3a7c2a2854f10620b4c81f8a0512d63c1a770c61f118a140c6a8c67f052131b609981910c9e063c30086050bfa0a5474d8a59005203c40868871052219fc0d78e9f024207443138aae94b30d34133837b14b1131614a877f098a3b843ff8e9b1d4a19fc34687c91d3e14e46a8802918da063c32081bd0c3531b61c38c6d0c3606f40e181a71aa728542574c6d8c1a19040d38a1518d9354677b81330c820e1c6a881a71429354609a8c6d87fa12ba0b4c5190a2e31b40b4829494c318cc29c861f1ded21ae0e183fa882323fc19242958eca1fdc3f2416990d631b428b851914c205a414a85d50bb621c42084d4d86a223f40188d0b92e62e6e0ab8b17938e24ca208c2910d1219fc3ae893506a204bc47e897112e625d44f189c71322259449989f302aa055c4bc878f0f22000c01886670d26154438a82c905c210441624a6190d6180430285fd02d2191c03b8c6d052a146428b864f0baa2984148867f1d36140c0d786250a9e354c41884df1dea3b3408589d5162d2986636887090d70a54636816910d619fc3ae89351aa2145c28c8b9b0a36175432781911d361dbc49a875d0cfe1dfc53085030a7200dc6a68d0b069a252477d81649a9b04c41a3815f064a00a44b880791a9a278c0248e6b91ee004a6a8c351025e23f44b989750baa176c4e389911aa2342c49989f30ffe0dfc0ab879104ea00c46a7c693120e140a0b4cc6d0a32145c0b48e6b05221f9446285af1a9d39ae735816900ee146c28b893506a204bc47e89730b5e271c6a78d0b126618cc32d825f04a20f341bf815704b6069413880310986063a735c16910d619fc49a8351025e23f44b985af138e24cc0ab802b006239f2435cc6d0a32145c770416998da146428b8e9b02d2057c4358e6b0a0619fc770c871052121ae74d877f10e20a4433f85030a723bea3bfc86b0efd39ae312861f1ac6353c3c48d0e82d33a6c03b8c6d17360a5428c851b0a2e14b401481690ad929a629f88710c361dfe3b6829082d301e474d8ea51cd618cc320863f098a29a40c78bef05221ffc0d38049041205a433f875d126a285428184af006e0f5c00983290efe23da735c53f1d36156443882910d1219fc3ae876d126a140c2a28e6b035e186c085861f1636048c4ea830b0e7539ae0de8083036e063c0858165026241cc2ce4e67a0ca0c92730c3d7095d353629f856b1a67021c30d4c6d9736146428b8c6d05221f9436883d50dcb20343724c6d8c9a31b43b287f31ac21b444644c6d8a32145c6368d2d8c8a31ce14886d111921d92636c63318da19fc3b287c918e534360f580c299570b8438a4c739d761fcc74f8d5098db18cc28c851b0a2e1f9436886611d7631b403b83d504a20694406818f18df1a8400c850298db1b441ea880d00852e6e28c85170d021a3400d82910c7e21c43268a67141b3aec281474d8d361c3214ac2950a2e298c28c864d1aaa18cc75d86590c42356c6a6874d13cb20a47cf474d8eca0a44372c6a10e550a5628b8295098b21c4322429590e21ffc3fb85190a2e0a446ae86890cfe1db449a876f052a131431988db119e235c69986e508ca11c429c861f1a5a2fb40df861a898b35746aa864f098a1d3446c8d3308de1ca4655474d9ab63bd426f834d10623434387864984e20dea262c8d1119a34cc6ab846508e216346968bed1a7a19040df85390c4a186a14ac5190a2e) (ReplayFast.packedGroup 6 0x5a23b8c77110793cfe1e481a69e7b012403d806108153cb641286ee9e4f15642ce810d0ad93bee04080c09a9f0b5415c4d2d941225ba5f0c107021607ac26142dd85ae0b7415c4b9f85e60afa5cdc7530e2124ce36b8d1691ff1a4c3b083d9106223fc191439d82d20ea41d783830a32145c2ac839d126606442b6810d040a0f8436b82f31a2e3ca406e4b098c3e196a499c8fd12e2278c4b283e10dae345c766439d82d20ea41d783830a32145c2ac839d032216bc09788fd06a225b44b88973140e278c4e3892112ca24cc0aa8157038e0004001802b0062241c1f08ecd05e6036c15f81070592031a1cec16902fe0ebc299864f073a241c2a7810f0ada08140908e69158d0e760b4839d0a6606a4534ce9b1f5929261798ab8902b3a6c63980288fcb00ec6b947478592151406246e5837e100a27bc3c907651316104804902620f8403f82f306520384793896c86ff0dc416d827885bf0dc416d845083e30b6416f82b882f301ec3a3416983e2146428b84f70fca24d40bc801900361d942b2864502d2146c2d7837f098a0ab40388199079a00fc087812916110dfe2d7801900361594322807106fe1fcc4398387031e06a41268215007e011440a437f808a0dfc68f44f782f2006c28c851709ee1d943fd86e49333088c0c7476f838e054a372c6e5052113de28b85190ede0a440bc801b09ee1caa3b7c1f102f2006400d85650fd600ac28d85170a5a24d4097803f008a16bc68e876f031e08541ea824d102b042c1bf8b088edf07c40bc87c900e21dba2b2c351126a23d2135c76106a21e420bcc17903e2146428b853304d61d943f287fb034909ae0bc81690a32145c13587eb0fe61f943228873070e24d2135c1f10b5e05e428c851704d60d1c1a883531c9624d447a8291067e05041f3863f0a32145c7668737041208cc1798bd484d714c40f885190a2e09ac3ae876105221f94725856514d21ffa2b2c53302f206940f8426b83e214cc0bc81690a32145c2b28815070e09ac49a87e5079e069240ac1f102f214cc28b89110c8a1dbe40a876e9197266c4cc48158a2e1464696456583e205e40b485190a2e15642b285170a320a443f2802703e205e4298853314d21dbe3ff81a48acb16bc096852d0cfe24d43b78387028a06ec0e085030a8a159448380311a3a244432284af07a6232c50a45658d261e444f58a07135a26ec01785ef10e6193c6a9417983e205a428c8517149204ac09e81790c8a0a4433f875d0eda1d945cd8001000600c42b28db905221d942d783510eba19143f5821707aa232c50a84af1dd20f5c193897112ea278c4c8896513e61e444bc86670d262e7a2b2c7eb027a0d442d7813b027e008c09585591b7220542b2856b1df63c9430d48159a9e2f843c8847510293bee2b2856b12b23bec30d4be19a9e1e444f48a0512d6247c193847301c12e6e28b851902f20a443b281f10a5a19143f5875d149204f41a885af02562e6c3c8878f0cce1a4c4128d1d1e5a0f845f04f2d85221d942d78645042e0f540ab88cb1256285450284af1dd2257c5cf4d1d8c9e055c2f7826d84da24b268bc07f05e60b1a5cdcb9b13e12f8e2a7850294d316bc40683cf0e561c947c887491a3905e652480270a32145c68b819902f229a25f0c1570bbb239419341799a2e0664524817900ee04f409d813f004e008c09581f102d2146428d867f0eba1db43b283510b5e14c42ee8f2517c20dfc1388be30062055c4958a0512d60c9c1f0891097c715440624be18b5e0d445f0826104ba24445f1832712e6271c499815700623bee2a880be97c711d41ec8be30c9a137a5f0c5af06a23bec0ab892b140a25ac1938be112213c9631385028bbb17742814efb80623c9477d48e78d26239a792c5af06a20f741fe8d149df73bec16a82db05721cdc1434d17949205e403b813d027604fc011812b03e205a428c85171b721f943ae876d0eca0d4468b81a90b5e0f441e68be1064e25c44b989e3138e2594499815702aa00c40e381cf07be3bee062845b0c4a17725f0c47508be2f8268bc76506a218fc43986531b7201dc0d486610fe60f346934a4983e2146c28b818f149200a468b8c7311b636e603b83d50351345e28d8517031e03c452481ff03e205a428c821704a206641278d1705221d743b2893506a216bc09780790ab20bcc77d832708ee117c6dc4efb92da25cc50389c7124224cc0708d8d8002055a68bc1691a2e1d943e488710e6e19343f98cf908ce370a68bc5190a2e29a63f286e58da21b944384a498a2e146c03b818f03e21464725868d05221f941ea81a9042a085c10782f307c2100c39b8a48880720741ff41f182d2146428d851708063b540f883870266063c0c8864f14d21dfc74d8c7300521a341f082910fca231453881bf07fd31ce32080f1037a08ba534c5170a3605a42018ed503e20e1c09981910c9e063c32081950a32198425e88cb14d21f943b287f31d9a370c08684eb062a2dba534c6d10f923a6c62a8a6883e3100c28c851703e20a443f2863f10e61b4474d8c5507aa29a640680431d32298602181ab0a7218942ab884a83e324440f84a0393b2281c4d641f18a2e191428c8c730a2e19143688e9b0ede1a3428c84030a361ffc07a8a0314c200a42b48d8d037a29a40f886250c3e059477a837100ee1ca43ab8f6a94c3)))) (q (q (ReplayFast.packedGroup 6 0x1ec08580970fde14c429985690a3615641c485f91f0e3db40c8810b040a04840bf8aca8bf30e240988049041216dc06c85f902ed3e1e099818f1f0a0644302822e92eb0e241f088fd12e225d44f1899112ca27cc68b866704d53e163f78191032a193c32d88091ac13dce725834706a60f9c7794f71965612c27b7d06f13d50fce72583f30ee60d127b6c6d1079620225ebc209010608cc1798bd71ed70a0418182ad07753d9627188e89ec7073404e4f5785e603727aac28106060ab41da4a9785863edc37841698d420cb43d340978a322a5c04b86a11d7205a41d183a91c96145c7668569107a399c397871b041219343a482f317b633dc7a9c2330c0a1962733c6d917492a5e54b856c968f3ad42ab4a97952e025c0b485190a2e156403d810b1cce0eb41cd8b470eca14b448887df0da214cc7a985470e9200bc4d682d10dae281c48a89d9013e00c47814f5392221b645d2826705721d4c7a6c2f70e75399e04b8a97021601ec28c85170ab214b441e8e670a8e00bc4d58a0512be0b4436b8f1d87c20b12733c5170a32025c41e864d0ad21a8436c8ba505e609a400d8a0d149e28c46c5c30b06052a5e54b856c98870fdc5394b9b907e3b925a3c7650fee21cc3ef4a9782d2310c1d7813100920e6c04b87650706146428b85590a5a15a4488883d0fbe1b443268b9b0e9214cc3508b470a8a3aec01789ab140a24dc4758d8b152e01fc0d280370025362e32680490e361ca43ad868f149e0c647fe8a309a9f1a842814b9b812e145c3b28519188624443ef86d102d20e6c1d6869b0db22e94133807703e20ae44838b9a9a9b18cc75d49b3938e26ca621c0970eca146428b85590a5a15a441e864d168e151475d85310d42241c3a4802f135628144af8ba9152a1a3c36a83e11a2d2ea6392871b0e521d6c18b868f14f2293c2378a9e96930f844994b47812e2a9e3508a2b807e140a511c2f319ed20f63b287f710e21f7a324c84b0d6105e6098817888231d841a68f34873b1fcc3c5409782d21464299839d107a025c1d18411144615b40e385590092082403d810b01b2247c50289130c92151c74780310139288e0a381e4924b01247b7441182d2025c1d1883d073a146428b852d082224942b649299d36242c4868164924b24d42ac8049041201ec08580d9124624a448f89fb132228144f689b513c2244c32486930a8e00bc2ce859f0c8e1d142b4856310e21f7c3f5892510620b4c0528e9312163a1a492c8710d26137c77a8825108e20dc02c8e8705a23a4a324cf910bb71b6475c4411812e0e7429981690a36156401f81670822051c2124411874624d41c1804904121044096816d127a278c4928f388823392c4858d7300f20bcc36b80e11242281c4b08d1707ae0f6c48687e6812f025c2b640cba0f61bc2063c64704c9025e1ce81310ec220f429981690706176c0a380c70216151c04b89491d1e0d347338916812f176c296855902d214cc1ce883d1e9a01240a380c70a8e042c03d81310706025c29c80370aae187c3128911019625b45118a0713aa048c4d684d7005e3bd2065c761064a0ca41a3834d07ae133c22a40978bb614b42ac81690a660e7441e8f4d028e031c2a38e9b073604c428c809713aa25a409182a509ae0c2c065834d05a60dec62140cb8a8e032a206c3d706521b5c20640cb8ec20e0c281867d01960d1c192896d140e26b401788730e75032e228849d0e75025e2ed81690a660e747a68147018e151c085839b0ec20e0c065834d05a6025c3248ada819714b42ac81690a660e7441e8f4d0bb6051c063810b0a8e28ac28b8b49073604c43b085310706133c065832907ae0c945a383470f0e175422a8b4f1ea62d2a065c10b026225b44b88a0713c624e44d688f70b3a05e43238ba8818f00fc2ed81691e9a0e6c1d6839d026220f429885330706146428d852d1d4a031c2a2853909e600dc06580ab023a02dc15c826704f2057c01440cb83ca00fc349804902621d842ac8411064a25b44b88975140e278c4c88939135a23dc4b289f302e605b401781ff142a099432386330b3a032c06680130cea2a9c4188793160f17643c64aa79e3a079401f84c3017a3aac0128f5494ef12843474411868e0d340b28027145a130a063c1e5007e1a4c3b080c7023a2ad415c8e9f04ce0dfc1a68831082128b61bf8d4e818f00fc05f8023018e140c0b28ab50c920b522edc39d026205a41c181670bb616bc6a645db82ce042c03d8f91073a04c43b0883d02d20e0c74d85db038e25241a6832512e2278c48c8f570a05176e2988e9b02ce042c03d839d009205a47a6839b075a04c43b0883d0a660e0c2ac852d1f5a151401b8a2d12da25c44ba8a23140e278c4c889d504be097449c89ad11ee24644f981730b3a004c04e864d0baa176c3358a7710e6362c20e878a945b1d841928329068e0d341eb84cf05ba1142511c96d12e2281c4f18939135a23dc0b9859d00261754516409782620c945538b07144625c404b89e311ee05e20b3c90702cd3d7e08e82b89de301f47784c7d84ce0ae25a4c54702162d244b482d118f93d6e2ce8a6f01b13d5e2a2803701393d5625081af0d1d3d362ac816907060e747a6856c9ea720344674f5192c641941944f4d8ec213127a5c29d055a0eca7a2cf9117c6009c77b876d1f5d20f61ce85331e7e) (q (ReplayFast.packedGroup 6 0x3a6c24ac1ff15511236766875f0fde3a6c0998495032204cc1c18ecd00fe156474d85690c9e043437483d7091a12743db85a30e8a1d243d947b78dae26ac502895f12d60b1419182cf068e35d2374cecd021a193c2ac8e9b0ad21ba479385a30a8a1d143a48b2b1e161cec24887b391c23d0c310865a8dd30eac1cc8133070626ac4d78a0513f625ac4f6817f0dd20d34389c3dd06451ba674d8693173a3a1c0b2882906e22cac07a82b905ee12c224ac6d705e60f847aa8a5314aa24cc6798cbd0052258c04189fb0806273468387b71cf5003629685170a32048404b87ef0a6214cc28d8fa50ab23b343f78e9b0ad204cc0c88195031e193c086880903fe3eec10f8d6b001a3c9c2d185450e8a1d243748f0b19461c4c39d82fd05ee127c24a8ab5024e0ae45948b3704761ecc559840706fd003603f86d70fde26ac4d78a0513f6247c4e489bd01b217b400687bb1cf535ae0ca88090322193c099818f1d361fbc7c28a6b163a35842a880290cc2188469f80a91ad61bb43894fbb87123e1a7cbc76b1c961b5c68b83d707b60d8c3f34cf5846605040df834497db0b3c810406386ea210c0318bbf8cfe1eaa5dece4b0ed62efa115c6d7068e0dd419282cf07ba411a0f0c1e503c208aa554c13102ca0d1c809816c81bf043406f4a6599ea03623bbc2d1013d05e6086820101b1048628b85191d9a025c36c87770d360f047cb812f02ce00c40908049071a16dc0b9893d0a66278c47b8179028e2992090c5330a2e146c28c85690ac61b643bb8f9702ce3b340908aa90706025c34d83c10ab214b45f68399075614c45de884912a6153c022874d0ea6218a5dec1a9006201ec085812f0ec61a6c36c8bbd1f761c3c3a682dd0a8a0d2c7de83249f77042c3a889d51f812ef641f884b0fe2193432c880b1f82074c12c8bbc97db145c28d85190ad2158c36c87771f2e059c766810b00f6048455483830d360f0404b855917da1a3c5f183c9076a0a740918fbb1092153c3a687250ea21fc442f880b16f93eee018812f0ec61a6c36c852d1f763f043a8874d0a8a3ef475f4fc18fe2193432c880b16dd3eee41f884b0f36193432c834b16192f8e15182b507692aa634d818f003239cc4a9c69b17c5048628c86d90eee1a6c1e0852d0ab2145c7668f9702ce254c0bf812092a707fc018807b021604bc36c82171f76193c0e68545047a254c4aa89fb13c624bc4d8891902a2168c04d834b0e8a0b24324412180ee025c3bb86d90a321a6c1e083890a2e3b340b3810b1f2e158c2b48121041e1a6c36c8245049a09445548a251636074c347864d10963cac3a8854f0e993efe3f88fd89f7b25b44b88a0713c626b448c859f013e1d14164870e97db042c13482f31eaa0ed45f68a209f7701ec08581ff042e073404e8913122a2814503891f135a03742cf859d05de1d1432983bd96561cea090c10b0242073411781b315510ede1db829f07793ece15681269ce7009c09d813f1ce61a3a5cfc07f173d3e6e42587a29f2f1ddc36c85190d360f042b185690a2e3b3404b851b0ab214cc0218545120e042c7cb838d0b6e00dc7c48a651f3628ba7cbc043120e042c2a78e9b0d3604cc0c8864f0242196c5188b6116ca1a3c01485d90ece1da47cb861b0f3206dc0b24faf9e561a3a7d6c84b0e1d3e2603d8763026201241c6817911de23ac47b8a07140a278c490891312e2036c04f82bb065125d61a3845083df07840f7861a8eef145c28c8ecd012e146c2ac85330a6225d47c4877702ce3eb40a383a09f5b00c403d810b0b5e1fbc2968d1d009204b42db85eb137226ec5028a07126e247c49688b702de036c0ab81ff05de0d4c1f384cf095534760858909027a085c7b98121035236e41e68b0e8eef16bc3f78f910db214b4097835102ce042c0188d1d0eee0e0c68588fc8eef1fbc3bb8fa5871a16dc6ac8f9d87aa20223bbc5af0fde085c0c78027027e066434788090eee21f440f84af04ba2d8a7c4c975012e1fbc7c885310a661b642b185690a2e1464766851b1d363e74725890b1ae61a3c3b987751f46042c7d283a11eda0cdc19785b71f122da46c88d2112d2324c2048fab929205927d2cf911d3635cc7d1810b0fde2f943dc85b71f4a2da44b482cd19253e960858809055a0a9c09182e3059a2b827d1ce9b1cfa020c30d4f9d92ea025c3f785310a6615a428b85191d9a146c0b3810b1a3e3db47cb85b716d23e6e091829d055a0ee27cbce9b03223e26085864f02422dbc7cb865a9a3f042c3f787b9071a16dc6ac8b1910122fb615681228f73042c3f78133031e085c0ca864f024220245b48b6f163a1ee43308b2b16f925d604b87ef1f2214c429986d90ac615a428b85191d9a146c2ac81671f1216bc4ba8e4b0d1e1dcc3ba8bed1eda0cdc19781470b5e042c1ca81a91a3e305c6c78b6308c609746db4d1f8216083c30d8d1f16c60d4c4b4824704a6213c22d4f978a9e3eb25f6c10b1f2e08241c7812d0b6e3cf45f6824d16313e5e3f785af12ea042c09e818f1f2b3e540cc824d10122d8a7cac10b024236e40e6822f03662aca7c4c167012e1fbc29985690a2e1464766851b1d363e24725890b1ae63e2c7b68f97032208242db8f9518393e5e0858205024220545654f8b9f1608241c785b717da3e560de82329f17063c63981909f13145c28c8ecd02ce) (ReplayFast.packedGroup 6 0x135e350803f07ca247a10fc13d0ed6392c1a28341031e06fc1ae836303520fec10b40c7801a048428b85191d9a025c2ac852d0ec604bc10f838310ca031c085807b0062123410b85470dae0b4404f8913122a2814503895f135a3bc4161802f081a133c1778f70818f146c2b4856302fe145c28c8121001a025c10f803f07ca1a843db88f70a66219447683990b5a247c13380c703d61344167834b06f228f2063c5170a36146404b8121001a05fc10f853310ca15a401f85630d4223b4298826710c6135c17b80250d16156409780c7020e1ab45d88a0d0779031e01f83e50d421edc47b852d018d247e014868f01061eca063c217007e0e6435083830a0615144a180c703d602b426882cf143a00a2063c91f12da281c4d6802f0b3a28540634943823a02ac43182670051247e3b18329064a0f5c1ee8347099e11543d3880b108523de3468f2b010600a2476c399035121963bc8ecc8f2f1e5c420864d1c1d08ae03d809c843f05fc00681210ac615a428b85191d9a025c28d85590a5a14cc10f8547021601ec3bc848d0eee244c48a8a05140e257c4d6802f04551dde0188776902b1fac3f88b2b142a238a246c0310a8e0734246809d0f7726b43dcca0712291de60978712843f1a8409783e50e261edc0c78217043e06a46dc864f021a196c79582ad079a1e8c3bc8127161a1fc41a588428f6f04ec09f8e730f671b7c30d4779821a193c0d48db9055a049c5b747138ec60e24371c3e11ea224ca1f2c03f0d4239f2115c2171656285410584af05de0f5c36b88ec82ff003409085170a323b3404b852d0ebe1a4c3f785af045605fc02485b7025a17ac4dc89bb140a281c49b89eb02e605bc45b87910f160e0c1c781ff06a620a41f384cf04772cac257417f8a5a145c28c8121001a025c3f7823b1eda1a4c11583a5074216bc766817f07c917e6502895f05850f961798ced182e1cdc1818e41061211c46db423b8a5a145c28d8097001a0484349822b027a16bc3f785690a323b340c780770476042c68e85311f2908ee28b852d0a36025c00681210d2608ac09e818f1c9616bc3f785191d9a14c401f80290476085c127819904a20bcc4048e3b19da193439b87291e8508ee03b810d18e636e40d48f73055a0f340938b0e845716bc3f7875f025e0d4413589e913d62814503896b13760c9c47e83d707060e341c48947042e07542f7864d142907562558737095d003609085630a3600340ea822b1d36010c68986270aad08ae01d87e5008602b468941d5801a04842b185170a323b3404b855903aa08ac2a3810b0a663a6c02185570c4e187c11d80370b6e0f241dc829d024628bc7c4408f8262023c0b2423b821604cc0b2819106ea193c09281d1155d08ae0ea8383012e1d8c00681210ac615a428b85191d9a146c296803b047604c429986a11cfa3cfc0f2822b004e0f9211dc7630322010c2a2803b0d4239f409983830c9e123432d89ab140a25ac24e8165173a02b411d82cf148a00a224ec3470e260dd2246c64f1e4d075600681210ac6145c28c8ecd012e146c29681d50a8e042c24685b7170234f458c855700ea27544b486251aae312c3738d5a891b042c09981910c9e049474d80430aae101e313861f155e05941f1c1d106e907563b185630ad23b3401d81d50b6e2e040988a630d4239f41f181e504560f9609a81391e5629da115c03b02ca01fc11543e38c9e196c6aa41d580761564099818f032207fc327810d00fe010c2a28f27135626c450289e312d6247c4aa80d9047a002c0e38165068e3c1c1ba400d8242158c2b485170a323b3404b852d0fde14cc0068547021607541c18f6d03de06442db87b31c122da42ab861f13aa048c3128f6483ab146c29685590a2e14647668121012e1fbc74d81d51ae6242c006807b0216151c29885330ad23e2c5f287b907e63f5402485b7140a247c06d80d905de07fc100820b0c9a200c3bc8a0d1c89082e5958c6283ab048400685470a5a156428b85191d9a025c3f785310a66158c2b4851b03aa0e0c7b681ef041616dc1db87b31c122cac50a85570c3e1df2105c5170a323b342b480970fde003409085470ab2146c299853103aa3db40c881ef8216193c0928b6f16122d3a0eac07b0216347c1c485f91f0d003629685170a323b3409080970fde14cc2b185690a36003472587e503de0e0c7b6820b0b6e2f5c3d98f3f142a07946de8bb703aa339420384151b220cac69041d58ee60752105c0970a2e146c28c8ecd0ad2158c09087ef001a1f9448581ef1eda392c1d083a503220bcc0868815040a2f746c58aca83df1b5c03c890b1c961fbc349875f1f162f941f98831059e07545d0834503de0f5c74382c5040f3d1c4f441d58cfe1dd47d1400d8a5a156428b85191d9a048404b875f0fde3a6c29885330ad2146c03f800d07063db424680490b6e04c41db8a930f662cac1038023026a04e479f84a103ca28545db8dbd03aa3644194849b093225b44b88c1d19e61cec50389e3019a1d144d688f712ca250c00980c520920f7a0eac3dd07c60754371828e840f025c29685170a3614640908ecd0ebe1fbc2998531001a3db424685b7076e15a41c187b31656393c09880491e7e07945db849d183a082c1038f9307ca0f7450888648f671fbc3a4864d105239b472686e98c42196224ec1e50706))) (q (q (ReplayFast.packedGroup 6 0x215a286c6b9004e399a266c00d09de156429686ab0a2e392c3b584cd10ca0d8c2e8813d0fce0f5c36b85b30a1a267c50389611e2209be168826e8ba3145c3b58e4b0d421cac4328363001a1aac2b785670ab214b402685111346278c49e85d114c23ccc1c1838f07ce0cfa2e8c5b9009a02042e84865899a145c00686ab0ace13bc2ac852d059e21942a385b30a1a26745028913135600bc508876b06d206ac02188410aad284601881d300fa028a432c5171c9600fc432813d00a5219604085170ed6392c350872b001a1aac2b785670ab214b402685b90a22268c4f1893d0ba3174452a8f33071e01340408a551e660e0c1f283010396219429a8a110dbe07f252ac03f0ed63b5c3f28d1300d63cfc0f24a29905a25963a486f4899b145c3b584cd092f0d8c24b44cd8d361b6428b876b1c960034355856f0ace13bc2ac852d099a059c0e98aa90e561b14390873512ca28a409e8f0114aa16cc29a850d055e0aa4038899f0052254c503807901e20b341ed82e303f6258415f8b7f090a2e4241cc8391092186a52acf01027a392c043821d005203ec27a80450e220c441714a298a5a156400686ab099a059c018807d145125960e980310d361dac725896500fa15143a687111072212402c8a290742088c1a08ee906ce0c3c1714a2989de013409687410a212596277807d059a028c4898a05133a14442868047009a16c452a486580d601d407d41cb825a072a266c69b0db2145c3b583690a363a6c55481ab12a6344c3d386c5107e13340fc819d1015146e48380428a2f003435585590a5a1d8c514851b025e00c428b82d112ca21941c48f658dae01f41f0905890cb3df42a387630d5613bc11183010b6614344ce899f140a281c4d5896d005e2cac07a84b11dd20f5c7d345178a3604bc3b1800d0d5613bc2ac852d1eca2194425852d0ab20034514851b1f1215bc2b38f93176e153c27a8f010db21a8436886b31dca145c7c38fa58d1a00a27cac3eb10453e4e42586d90d4215bc2b3800d0e9a1b3c390853500e201d44a98f871e4d21962968559001a28a428d8f890d4200c409787630696074c75885450a063e4c1c483d910ca0ca27c9c763002e3c9c0838f8b80fa0f74166809b18ae0c9a7c4c031025e3df635584ef1ef93e1e01280871f5d3ac6018812f0696074c03e83dd059a0c9c0518c5792e224664f189188a3728a42b78567001a156429680431d36146c30186050bfe254c31382d11d6204cc0b285b30b920dd41bb83dd07fa0bac62b451b8086151474d85591d6204cc7c3837514c2146c0b24f878ab20b3435584ef0b6614344ce8a05122606440e88f85821e02827bec04d0a223d464cf8a0711de01f40094a298ec6003435584ef0ab214b47a8812f14523d961c483e1065225b4503899f0b661432763c8431dc928a6350803f0a5a15640068f511d8e020435584ef1e4e041c4ac85030a8a16cc3278a290a1931ce13486bd050d259636b812f06960b3c1ee832712da25c450389e3133e25946394f518a5a00340b383e5007e02043b186ab0ade159c277855900863ac47808133005223dc36b8e99059e0f747a88f27071216cc286899f140e25844b682c5001e0ca27a8c0b712b2193c32d8a449d631aac0988eb09e7b193c2f34f2f809a3cca4e4ca0513923df2793cf0104460c0407d4ec7825e1aac758c38d009a16e47d485109cf724f40b94e6d933e272e50389cb1ef9382615083b49b7b08247974d91840205c2625c8731895328e0978ca29b1701ec7634d758ec616e41c687c69ad7392c1a08345068e0f5c2164d5b8fee3b926aac959017d34f60968cf29a3f392c68f4d219e0229525cdc69b1735125e34d849693b3281c4ec4d1f87460fc41a2417f82fe19e268ec03b02c9285e4fe87bc8f4313bc2d987a1142e143255fc03b157d342e10a84eb044533ce277804d0e823182676c3d9070e0c82651c1cf1d6131ce2888c6380120b12625c3af0c89307642b84b3088637346e488931b812f7636586b50d1d2f5e3688bb780ee14d25b4c3cd06f12cde1a581d300620542594c83f11bd2c3e1ea81a4956700fc0144aa98d420f02549c1ff095d29de185812294ab088c4844a5390de208a517c5af0bd528463b58e4b00b216b41a283f10c3527d61ae81a493db28144fa49cd856a06924d8c2011e7925ae32785ec9287133c0ef83e908a924de685832492370db40d249158ec63b943d487eb068e1f0c7e7832491db0fa40e2486591ca05423bbc4cf09611ab61a58f068a37078c79545178d42006409f89530276145c73945198fe2193472845178db6186a246ca151e85087e3d5834702a105fe4fd89cc824341944c640c78c423b9204bc83f0e99003604b85190a36145c2ac852d1d9a15a42b18121001a05fc06380490b6e04b410f876b0d420f04397807f0eee151c085803105a2123404f8913122a28145038937135a05cc0b7802f03fe0e0c356820a8eef1a841e086df0ed6392c1f280590b5a135a356ce4b041233d41c782f31799087e00680c7025a025c2db85170a323b34024817f0ec60e340b985331272281c4b68325068e0d2c0a386a10b6e06941ea8d590fe2210c3d540c782fe003409085630ad2145c28c8ecd0a36031c725876b027a14cc35083c10dbe01fc10f83a11f2e259c4e3891b0b5a135c2a3810b0eed) (ReplayFast.packedGroup 6 0x25f478787a71dca0d1c41282cf0dae1bdc37a815b0e8a3d0c25b8a15039e10ba4e3c3d712660f9a4c8c2090b4d060e01f8e4b00862ef448589a3015a00a452a8182931326444c44013938e004a4abc9c712ad19e64f18678938b278c73548f393f623ca278c9fb09e126f64fd89bc925f27ec49749b793f627e24cdca071cc9260650389ea92fb281c4c0492d940e24b2475ca0511d525364cd894c8533279c14c495d941e25f233cc9cf0cf123ee4e886788bf727142fd44f1936e13c214cc95d0531004e47d801291e723cc00948eb91d6004a7cbc2c905c201f433382c29f1b3c5c6954f878c3a34ae294800d0fc528b66958d288f2f00ec51643398c4a1e5a0b4c33902d1103620683e69eef3a6c7c64f6585a23d927b9c0891f0d1e8635587a0936304244d84cf59c9633d249bc12f126d29861ba8a609e6702147d141af807e06ba74cce9b1d31128674d84a09e4314bc7bb41cb8396088a24ec49d06d13bce5a48f969d1f3a3c0f240c98c86032204ac69b01290a2e418828a965301345944cab8d3632aa24bc76b092d35d63558d7499db04c4676437f80820dfa52cca591c953aae1a88f7285bf2e7416f4be1821a2f822a5ce4b0a950cf609e833c8993392c26445e389de178a745c1351d550c7618e8e4a9d0718cc32c45a7809a3a0a278c4f10b4d056e03f815a8a2b13bc28a451389de144a73ec04b1e41143e277850e92bf24d44af4d1f8282347a41ec6b91079362e09a8e8a868b392c1a24d139c963bca19fce4b067d0d067258340884b00ec2124ce58a0a0032623ce9b1cf90d0e1f0834293473a6c689499d9c96339213cc26704f10a1e13482868fcf392c3f3496d8d763b324afc6b9074634ca477c2cf1451237e006818b009613bc2ac852d12da237c4b080431b1623bc4798a0713f6267c4b1850f0a2216c42d986a50eca257c5a48911052125867dd800c92bf04bc025838312be267c4d18a0713c6258449e8b491e660eba4afc3830096318428883af0cde1b8a46fc96d001a062c02584ef0ab214b446f87650d72257c43887f7107a220462385b10ae2143c307899f0b96281c1d789611691257e46f87650d7225b40c5800d0ab214b455385450a7200bc2b889ab0c7218fc5028291133a257c6308b49075d237e4b6800d031615642968ea1133a267c5028a071356258455385450a7200bc2b886330c7e3ebc4218bd711be238c3a284df021a167a7ddc5390ae217f42ab4b2982620e344d0c5b902e525b64b681670d72399c3b2818b001a042c4d085390ae218cc31c8c47107a1b44326853500ea28c24d0c01b1a9d025e3a8809692db1b64006818b009613bc2ac852d0d561d8c288899f140e23bc4b68fbb1b16010c2a2853900f6156402586ab0a22268c4f189fd134227ec491899d140a26ac3b1810b01b603642ce859f1f6215c4323864f0e8a20fc31f8ef5165228543f58389090a1efa7ddc6a1120e010c2668cab909632aa6c5c12f1b153ebe167807f0dae408204bc6d9012d34765ce8d1c9f130bdc15c4edd8cde0ca276bc07f0dae0f7416782c520860c82763c6b907060e1c699c9110fc1318e367875a988f18e431f87de98871b444054c1d90ba226425946ad8212026a266c12f0d59062e00684ef0ab214b426687650d72062c72586a10e56307441e87f7110216c41c183a9009a143c4d189e3127a311c7998368983b13340c5800d183a0d8c5eb8c46983b3b5c3a484cd0d72062c554871b0dbe1d9472586a10e5615bc00682cf0c9a3074368853500e213846214c1d8eca171c3f083a90b9617fc42b8ee490cb1ae4733418b801a2f5c0c584cd0eca1a844328ec697531a3c01486df1a65219676b8749099a2194326818b0d421ae43b2856f0f4e3b9441d884d087a196476e8c1d0fc21b3c5d483ae8317133476b86a10ade0034167818b0da21fdc29a864d0e920abc03884e10eb6310e5068c968317133435c87650d420f7476b82cf0dae21942b78567001a15642968c430b6216fc7c488710fc20ebc0c6818b18c628144bf83dd0f4e3b941a38825108220d4216861b07ee071c04381c498c713bc4ce895f18c6143a7c4c4cd10ca3b5c32687650d420f742b78ee51f12006c2818a0d1d6a29c47c9c81710ad3e2632686b90eca1a841ee868f0e561b7c3f08857075e0f9475a862107ee151c6c24ed7801a3b5c5eb884b099a1a847bec7651dc93b5e0068bd7099a1ae43b28e670ade006c4a986a10a063b94483883f0e160b3432686591489219635084cd001a156429688651dae31844ce89a3140a278c4d5893d1efa1b443fb8535005e01c476f4f7d809a1ae43b287a71dca0dd4421843d1e661d241c187e11dbb2444392872b07c229ca76bc4cd0d721d9435088650dae04c400685590a5a0f74630899d133e281450389ab12c225b4778803f0a06151401788710fee1f843d38383068e0c82621c6b90eca0f7441e87df0e922444392887918861caa432c6a1099a1d9400685590a5a21944258c610b6a267450289b91dca1fac3fb8b7f8c9a17b2432c4cd0d72399c00d86d902621a842b7800d0ab214b41ee8c610b6a267c503896112da21942e586110c260ff42818907059a01f47788a3f19e60afc339870505de3b74508c9110e75219600d86a1099a1ae42b7883d0c9a283454845d192220c0439d45178c4a)) (q (ReplayFast.packedGroup 6 0x1ae401d808120ee21c483c813300a61a2c13482671f9a1ce43aa819503260ae283cc131009a0e1c76085b5128941de01d86d70d2620a43a487f320ee1d1e37787470de141de3b089d713b641c42078ec102663a1a1cec829073941d67a39071058a003c78350738c8e179a837c4d907c2406c36b869300fa0b441628f4713ae3a6c825506d820e0402835c20501ad13161c384c48eb31d644045069934e0a2406d4fa78b62002c7d3818ea0cf19342f744d989b224fa815c8250f513f9e2a28e9e93a33d1c4eb8fda89b340ac3af901b09b20b4436b807d0d263f9c48586bb12ee149c0238f1720b61fbc2a39067133a20c44e88fdaa0cf1aec2938f17002a148c33f87750b9a17f4304855709fd418e2a284fe93a3275c4ed8f47081e0b144e8878ca057406c26c8fe70c3a148c2938225008e015c82d901b20561dea82dc2d10dae01f417982090586259c493810b01ad416641f87a8a0af1a6c35d86d907814156520809ea0a70e841a250178fde1d7c3f38345068e0e0c3c890171e4541462028a00a09f1d0c7e58302a08f080408480d69fcf3f9c49f500d9e8e27b43e187c10ce6217442f900d058d3f9e7f3890d09de1364485901b208e1aac118904d8ebe1a4c36b89cb02fe27dc4b18f2320820e0c689504789b2406c4858fe7121a411c74d89d70d261b5c168904b8a8e1bcc7e48500a09319f428050479e8e27b48208d130fce0e0c49a86ab208b08c4791504187ae40f603e901ea07709f406b5039840605c281bc7390e7a2174177848aa06b0e845f24fe79fce24fa815ce9b0d261364418902aa0671fcc3ca45db8d72176a818ce9b09f940be2a280a2a05b082406b502b8dae3f047a389d7200b40147ed4fe79fce136474d8e6309fa1a447c88545205320c47dbc6d71fb63edc7e0502790623f6a812c6b912221b6418087429fcf3f9c49f50218c1618341fd501d80fa1b5c0518f490589406e74d8f0ca0333bb4791497b8ebe3d1c4f682bf0f861f1c17787ed10ba25ea80bc98113ed405648e89f2a02714bc2af8baaa02324744e1500f80f60f6c16682f301363d2415f49879f8a261a806c2ef12f5402620287aca00b151427e5001871e080c8008f22a00714542f980d8a00327fc2fb81709fcf1d7c35584ef1d36398c27e86911f2215144188fe69fff041c04e4ffd8fe217a27fdc3a905211496418878a846316cc292422984621834114435b86b60d9415c4fe78dae3f9c7edc6d71fb53fe634a874f0da53fde36c873c9feb18641194ff386021cfa7f8c6d90d721d4443887389fdb19f43a14feb8db21d4459587389fd3020407e4fe79202275a7f2c30102013f861c7817090b7216c30188529fbf0c047eecb2b12f5136601d84d9008e1f94040804b0a4e19ec2804fd99eb23a0433e84fe8a4b16c42db8f170a493de67bc81709cdb082460744d99cda1aec293805d00a2148c26c893509da24fc01d84fd0a02237c7ea867d10622ad47e5887910e21f3c49d87f30c9a3b1472b44d9927e1fbc35d85271e2e0174028852309da00ec27e850111be19f433f869910623f544048ab51f9613642e68611127637ec719857f0af62dec6278e569fab242c1ad83c9068139b67368fd90a5e157c276893f0076242c27e850111be3f542a8867b0cfa19fc4188de110b6204440b8739068a23341d487ef1bbd3f662da852f0abe37647e88fd589da24fc01d88df127620c46f04fd18c1618442e54fcf859e2a5a7e6c75705f21cf2736c42509de242c7258f1109da24fc2da8fcd0d5639b429785129cdb1d7c3498e6c9f9b237c27682cf127e20c4212852f0d72242c7258f110b6a02043f28055009e1a4c01d84fd0a02151433e8fc90df2275c4ed89e10cbe103c4c48513141e19bc74381650fe60f344388ab51f971d0c18687389f931d143a488710e6113b648384ec9e0f1d841a68f068ba31ae42e84f63821e3d8a7e1c6ab1d1927ae03d810913d53f0603e82cd140e0b12508c6b914213e8e438873a9dfb1d841a689fa9db704c41c683249cd7012c2da88b494230bbc1798a109ccb1d841a688310f2536f62da86ab071a3c8a6b5c12f1df91dbe096876e941f242c49a81c7141e079269ec9231242134c78785110cda345a52acf391e520afa507cd6b13c612e41d14a0787ae0f6c502c3a31c8d27ee415878c93f325c40818fae934b13bc4d2851093d7081406c49e7809616e46de48df9216243468e418b801a14b42ac88df0316392c3b5804b12fa01ec4f386b90d422aa4432872b0daa25841688043006234f409e83a9068a0a441eb85b1058a3b6c28749e78ab214b4006818b00961aac288865f1356267c3dc897d11be1dac725810b0d421cac4f389610a8e010c017859f0b3a02943a286470c9e210c26f8ef493cf1564296800d0316012c3558511134e0a244be807b0216036c17786a111be1dac725872b0db207f45db49cf8136273c04e49e3885610bc4e8c3d7068e1f9a4e7c2c90a8a1c424bec97d0d72059c46f876b1c96062c00686a115521cac370871b0e5e15c431c8633107a3a9c3a4864d144525f635085590a5a00340c5804b0b66143c32f89ab02ce237c3b58aa70a8a00bc4be836310861ea24bec00d17ae062c0068aa70a7215c431985590a5a012c2d9850f0cbe26ac0b38545005e237c0c186a10ed6392c395899f13b2) (ReplayFast.packedGroup 6 0xd1c1c183d7063e3b2a836c30120da0764018821f12ee13bc86a50d782a624bc48b48fb83b20734018821f12ee13bc5c9830121ae3c0411181050dae0b4403e8101002e041c04d89131f8a3d1c16283d721be414c3ae876b0d2623ea86fc76321b623ea86ec2d10dae151c3a486f321b71a4428050d7860207644bb804d0b72435c08081cb21b3432449e50d792ee0764026812d039a00c410f84ef020e435616890d380fa23ac489809a843f087c81250d1802a005c07e50cf87ce24d482950c38062418c7b150bb926a0d12845c3a31f1f0f9c765c935067d35d60a8834706a2212c34d908a843f25dc0ec8b930602087c2678219216e041c4ac8119022e35d47808105002e16cc7658eff87ce0e842554ecb8ec6076409784cf1d96217477f87f10f793bfe4ff89c10fe219348614ecb8ec61b643a184b11dd219ec35e86b307ae0e0c1cc82b905ba0ca413c87b506e627dc77f4d7580fa00c4277812d009a16e486488f3133625c44fe8917133e178c2898573013a027c0e382c90a0e0f9c258845110ba43341b145078ec60e344ba421f86022e4c4bb81d91aea3c041118105020201e401180170102041c01881cd2176244c48b89ed20e224bc10f85b11a42063c09787630706141c0a888fd10ba0d1c425869b1f1e1efa10fc1d9039a42ec48989ed043e0f9c1d09053096a1d743b5885d1d95087e0ec81cd2176245c497891313da00c409787630a0e21743de90cd0fd6212c34d821ea1770764018809d20c73e44831450783b2073401886d909de1d0c39f867b0e8a194c831809d12261ee447589ad0b4a141c2d04d7592ee076402685b91aea072c867893c9aeb07644bb8b93060235d41f385b9009a04b4080810721762174867893d13fa05cc866838306c61dac19f50cf89da4326018807d219142ee0ec804d025a12c425a84b70706194c0b98fe3129e090c0e684ec9aeb16e409686d91aea0e34594885d12721d0c3da867b0d0a42ea866c7ed0ebe1ef27b0c3630ed61ea26bacd751ec22ca2865c69b1dc94326277812d009a2712863c3e7218b0d8c19f50c38a5e17b2860cfd70b5e27fc4e085e8a0a704f482950bf8102256407e50bd8032140285dc8fd1096245285cc8170a2d42de10c8fe4a16b188442b44e789ce0ab427450b394ea21926c5c2131b1542c6024817289b304c402484d8a15f1b643a88738a15b3c5c44350ab8d0e014a854c5151dda1ef245cc9cf0e8a22e2777ceef0a29429e10c8100a13f1d8c84f465d8c6a1972356c07b03a21ab2852c3d5101507660ec893ea14734a4850c2fd1f11427e3e3909d93fa27dc77587b5213934ce35c83af1a65266678083af13314276194909b8016144a84cc0f508a9425e2618d1ca12b0bbc2585093826205ca848c02110c9423e4398880a11b0124098905b116a133a845c7650f51422602b8526a10f18944285085902e24ea841c19120d701ec084906aa103012c297855f0a1d41fe6768f6720b704c482d506f806e3f1404f43498ffa1b4a14cc34f06920a6226cc20909b1416e104838702ed263e4c78488a09701342da85129fb31ed44fb8f22945b14bc63044d99ed205da0ecc4d90ec2076435d85271e2e25dc82d90432096244429185bb0b8228b48378b9d0dae04c402e8051008e008400f801d0b6201fc01d8fd90e8e03d483f8383210206bc250907d1d8e3f2c3ff8ab4a1033a2c1f4810d040212b40b782ef207740ec49e507f973a00ec0474a53835e186c250883714a541f60d784a10d1d25d6194832507ae25d23a3c69310521d243f98e8713de27743a3504b945a13640ec905b20de2e7435d85271e2e011c00f904b0a45416e2768a2d83b213643b0807d20b60d341ee82cd0d7625dc2918527021616c478b8131064e25c483887b5020609f44bf89e9142627dc7d782bf1e363fac36c82ef105628b4216505b83b2406c34986bb12ee149c00a80471e2e416c2fc84d903b2406c16885470d76149c78b813112ee011c00f80150a4616c40858761071a023c0e38949014208044898fe302ed41e60918af8a0a3414479150778426071283ad065064d41be35d89770a4e3ebc78b896302624194783504b8ec216c401d838d011d410e09883870dc5404e82183269fdb081c3c84a5387d6294a6dec2c90589076626c876109de406c34986d720de076435589c913961eb44eb899f13ee101448786ab1cfa36f40408f5b9e02088c6f1c30102092ece2dc85e2932f19ec7f6490f8dae1a4c03e82d10a8e1bdc37982c310521d1417785f196561cfa0ecd01b0dae1a4c26c904b0076076441882cf20ea41e20ecd01b0dae41bc825852f173a00ec48886b920ee012c03f855f2026378c2f8854509fe19f434c8fc90e6234a47e5875b05de03d46ce81d90c9e04345d985a28be324446f1907d01ea36740ec864f021a08e47ad41d9851e264c4cb8c67121e219c2f881d8a0fb1a4c4148749005e280c377507780760c048248d28a0eb0f7483a439d8d260e72825d01b20de1a4c74d85f9a0920b4403e86d7209634a44eb82ef0bf141be80d869309de13643b0906f0d560e244e589f7208941be26c83e120361b5c349906f007641dc41882cf20ea41e64eb8fdb0de215147e484fea0ef13641f0901b0dae1d8483b82f30abe345c2628967124e037c0c8507789b21d8480d906f173a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13bc096804d219223cc49e8963058a0b0c23c847302d922367c885da82ff01f44bb84ef043e07645c9875f046216cc44682d10dae1a4c7bd87ad02fe27dc4b182c308f611cc3e3488d83ee08545c98977111a087a4a8c039008a3be417c8234911b3e442d981d90b5e1fbc297888d09be1d4469682c912a2367c5ff8de51bae11a42c0897b137217924a8c5af1b3e118c5ff488d90be3c4c7eb89ed137108c6096804d21920e3c2dc8e7a812307dc4bb821f03b20f84048808109da00fc0f58959017e02f42a282c904623f92285cf01042a42fa118c6d7025e13bc3b083510d260c9c4b8810313ba19e416086f70de61aac17788290e8a21c439f4091843e0f840fb897703b2024411886b90eca01f428582150bba0b4436b82c512ce3d1c7e289d7111a1fdc41e8871030e1f82446c07d03b200c42a3809f020e434486e45dd8d421772285c387219224f479742318122087c1f081d9025e07dc5c987630712240c3da89f71eca212c11887c30f8e1fac3f8885d09be08763a888e08123087c1f081d9025e07dc4bb876106a20c9c4b88103043a223403e901f012108fe36b82c48123085403e876103b204bc1a8832712e2246436c8f911fe208fc27780310ec204bc1a8832712e201f44e2907113d225cc4e081030b5e14bc32687f304d61e3c2f28333104a142c04880991f7922360ec821f0ec20f840978351064e1ed44fb8b930712411211fc1d90062140427d90d10a8a3ffa10ec76107c204bc1a88327219225c20fbc23f0d4217e411f821d03ee25dc10f81d9111a3b2c6ba488d843a07dc16881d9039a00c411f83630ed61a844bb821f111a04f43f383d7155908fe10e81d9043e25dc11f87c5040616bc327852f0b6a315c2d347c59c9604f4788423f83ee1a4c11f47ad8dae01f43e287ac888b073401885af02a508fe16881d9039a00c410f88b90a8e043c3dc8fc512a2277c36b901d20aa1bcc2308479047e16042c98bab1b3a111463a421d843a1a8455885f887a30f442754c5780b6179a558c21d0d42087c1f081d903ee00c40e682d1155b407450cc54509f5240e3b18389065108760ec821f06a21d8409783e1064e25cc58b89711232040c0fb821d117217e44818871132e1b5c17782c70006255e2d7815692071a4c41485af108922e60e682d10a8e3e1210ec76103ee1a4c4bb84ef043e07645c9838911fa25c436b867883ef3e440fb884b1ec207dc7c8821d0bbb219400d8500843b076409784ed021e07340188f91043e1d8c1c4821d1a5a0b2403e83e10136121e62b8328843b0e243b181d9025e3e4427684bd10be140486c83e103fe121c090c121065107de276810f03b207347c886d912ee087c48185dd0bb601f445c8a090ea234b438682d70a9e255c10e81f71e1a00e40948aad156215f455549579f2213b486c8500917313b408781d9039a00c47c884bd0ca61fb442f868303fe08fc4aa89571232286445c468389da043c0ec81cd21b21a0c86150d98072434477c830b025117760ec821f09da1d841a890d9043e076409781cd0062177286cc4ed00623e441c488fd12e213ec48c854500fa3d8a481cf9109da013448185db111b43644464903870e240c882cf6711f935d63b283a905e917761f085dd1ae93d267a480a2a207188c32d4d5b90861d946ad4ecb8406073476551018f121bba87fcf2f0906169a87bc38307120bd2878c5450a8e00fc27f50ef83fe04120c4c0811e22062407e50df85a24152860c7ef21810bd609e83630681087e17a803f043e0c04487cb2b132e14022fcc03f0a010bd60ec803121ee088c87f82d10dae0bd487890ef0d2219f433f86a121f21d842fc86ab060234a22fcc4ef0dae24040bf89d712c6243a17ad0f721fe1b5c168807d0446076401881cd14820bd487f90df0cca1aac2fc50df85ea13bc0ec81cd21ee43fc36b82d100fa088c018821f01ea437c04d80a3020e151408084ff05de1a4433f86a1058643e43b09008a1bf1b5c168807d12263f147a382c3058a0bbc1eb8eff0956437c1d750ff843e3f7a87ec0450232045c0cc82b8a1f7152430d42f5a1ee422411182f4a1f30f9c82950f783b200c410f812d12ee3f7c277804d0a8e43cc87ac107021e42da879c07d05a223ac489809ea1e308640ec8031211219ec16890ef8a023be486882ef020e151c82a50d79e8e0b1a82ac07d20a941b601890d7013929068688ef9020e0bbc520809a85eb19ec280803921a23be417a81288ca3256485b421f843e08641808ef9020204643284fe58d42140277cc015002e041210fc21f01023d6c10f80811fca0c04694867d20da3be407f50ed87460f9c85d437385b60dcc13c50eb87ce0d12874c15121cf0d1c3d34fe592ee013410f81d9172616e47f281ff039624f47f1894f060241b404080ff002a013477585130bc6194c2bf823d038e194416a80bca0db045401f86509fcb087c8368fe4a1cb0f9c871c36321c31dac3f3506d810204541808105002a194247dc6930ddd194628084fd0cf619f4458873c843f087c0ec8031039a23ec83682230dae0b4432890d5820e3f92328c07d04460ebc04d89130f723d1c4a882c3058a0bbc1eb84ab096e1944121506d91f607640e6821f12ee04b4026906d03fe3b2e026812d006213bc36b82d100fa43240098931127a259c0a8816d058a) (q (ReplayFast.packedGroup 6 0x1b443f084911e85138603f804d0abe420429a89a700ea0a2405f80c102f213840f54aa79222220c2e645d78bae2a9a6f1c023003e378a28cc7490eb6146246dc2f711b61cea2ebc01f218616ac35d816709aa008c095803f09fa140c00685330a6219f4351910b0b9a220c4cb8fcb05fa0c0455a85d71ae60e348448b991dad42265ce80bf024e06722ebc03f0a0613f4006801f218613542d581670d7614cc29886a3221617344418997060219f47e5863d0fde14b42d890630bae28bc4dc89bb0d4e3d1c4c0807f220e4222885c67f0cfa24448518fcb0e621d6c86c51098d2639942608f06a20f1a4c011801f10622e643ca50f5871a1d8c3e150e189fa140c00680770d3214d24bec97d18ad068e03f8a968343068415981a29e8736c44398f42a1b30e6c43987ff0fc143563268e2491b70c4c18c80c089ab00fc46d8d4e87330e6426a8ee8843b2cac07a8a090439434e36b8f7a91b704cc09e817d11b621ec011801f007e418c3f790c30b66434c4cf898104d61a4c0b350d38a5a429a7eccfd911f9430e35d8d2aa14f1aac7508e8d0ab23d6a3c9c7931cca209441480f51656238a844c6d71f961d0c39c82ef0eb60b1c83bc0f51cc1240627786ab1201236e01f88db09f9418e2d78d4e91b70ebc00f8f8717ae236a822c5511eb2186a819c61d1d990f161e287a6a0571b6439c4fc19de23f0280fc61d044a3c5c3f14ed380f63b4a806c03103a6042c807500583a6403a7ffc3e109b13f9615c823506b20d027dec40f0f213e16097899a9a1b0b846864d1f926a347a7a4c2cd21a53cc634886a110621bda76dc1df20ed3b2e2d78fe49cf71a4c3784de5868e0d4c8704dd78cd623aa6cec01312cd31d603f80a492af04b44ab45dd868e0d441f38450814b036c4798922812302440ec85dd03a602923f4c2ef0fd1315e35090f0814b02944f1c6a10bf1177605286a10bba17e24d0c3d70689261e026838f13411a0e41286f48bbb02442ee82d303b200c42a38c570d05243e3b18eda9173041c08790a68d0717742a3809105a6076401880a5203a0f5c1ee876b20a6243c4bb45dd812207644c385dd03a6073c28545dd930e024445c83db12ee02940ec85dd097212ec2858ff1012e00c4166807d1726151405189131e8e27b416282bf0ce611bc2338f308bbb261c04888b907b625dc052869b03b213b401882cd00fa31d410a85dd17261a0c083810121a20bbc8318f49057d1a0e03e80310d361a0c04d83470696244c48c876b027a16cc4c289e3068220941c187a30fd6403263ac07d0062043c341809b068e0d2c48c876b027a261481589e2921f13bc03e8ab1121d261e4bb80a50d3602440ec84ed03a60b3401884ef00fa2ac448989869173029434d830118ea088c45c4c7592ee01340ec812d09de0244276803103a60b3487a90d2921f244c0514651904a25fc216442f827a0d02052c90f012220c421781d906a60294040803f12b2194416783db18ea10b476181c7017a140433d867d0d463f341724c758122243c052803f0d2620c44c289dd200902964878693012220c421781d90062074c2a382d3014a315e1ed901c814b151c10c80a51f8a277c7ed40a5a1aa02925d5c8f913e5243e04884ed059a25dc277890f07b607640e980311f2210bc03e850109f6151405189131e8e2ac415f821505de3be250cc1d302a9261e50c80a2921f10bc10c8f91060222e677c8500897f0b3c11fc3db00fa08fa217c091097e12e448781d9039e0d4c4c38831059e10bc4bf898520e2246445c87c5025e3c1a4c3c091097e12e40ec81cf06a613b4018810f0d070f6c03e82cd0136261c21344bf921e088c1808101020e3c040828081012212fc36b85471f8d12fe48782231e020c04082807901223f7c32984bf0d05290603e8a409313193c2f4490f9756076404881cf06a6315c4188693059e243c25c8203085e25fc7f185a6921f024416786d70602243c2f886f0921f076409681cf13b62784497898902a210bc01584bf121d17c63a287490be1315e0ec8091039e04b42768031219224c40a84413885a104c1934bff879a0df25d5c1d90122422433d83530bf2073c087812d006205444988919059a01f404d405585720bfc02a8c72956304b402688ea955b0e3c87b49518c2222122b2c9ed0f81154e00d8864892f0db43d1421f804a21920bfc3e1120502460bf803f01223f920fbc6650de502460fb817f03d600fc0408959017a0b2405f8545012213b436b87c512ee076410f89350d2601342d785b50a5e125c0ff85a7127a3f8c77589dd1372143c37985810bcd125e85f801f009e051c0d283cd068111ce34988290c9a1fcc37b85e5046327044ef421f8d26013436b84ef17261d7c2dc8f7b1392267c4eb85150a2615f4379417f8122392c4bb84ef043e0764018807d02fe1a841188d7510ca04b402682d10dae23cc4b182c506861402118c09102fe0d8c3b58977043e07642398231027a43dc2d987e72082258c4db8293012205fc1b1876b03b2087c4bb8231027a0d040fb82150d42210c280855310022542149c85f052511ce048849702ff024472581f712ee087c0ec817f0d7224d444682d108e63c0409e821507520d142b2818f208216c44b185af137a103c4bd88710fc21fac29785ea92f71a4c414903288e71b5c03e81d90062) (ReplayFast.packedGroup 6 0x23646df477f88320034677864d0c9e4434819877f049e39b450a477f9f0e0174023801f002a0f5403b910d034a18748198cef0c9a1fdc3688419001a193c6d58b0b1632387c2cc8b55049a09646078165041221cc7538ef50ec2023c31283830efe3ba425789951eda10f258cce1907aa233471087891a3205845d7841d06e21d5c15c4b0b9bfe140c2c68ab50eae387a20cccef0b02160c006864d0c9e1b4403b83d51ede06446ab90c30d76017420c8b670eae23343a882b916d62d7c58587f71702407c58c83b90ed52c2e418878906e22c2a20cc021003e33bc32781910da23a6c03b83d50aea1604326825d049a096420c8e07183613cc06a820902ca33c45958feb132a0c2c39c8ef5188e0ae436f879f10b20dfa20cc319119a1d444ea8ab505720dfc81d88311b76382c5dc8419016e325281dc37702c9355e0c883d500ae40cc69588090cf61a143608b81203e046412c82b913460ddc1dc87a9119a355a80fcb8116ce2c6446683b91fef0da40d54f6f80ee0f540d28e439e2e430a677c6d10fd614b403b83d50bda14d44dc800d20e225b470e90c30a56017478b81a5034e390c0858b65049a33ba721c01f152207940b28e4316ca047455a82b906b60ddc1bf81311e0d390e08385851e0a390c1898f6e9f070e1c2084cef932a306406a8cee9edf09c415c4dbf9c3e16645aa4dbb9b761d4446688311b7d3db642c81669e9b1d4c36c86b912223d32757c131008615144838f6d127a24e44ee87b51d5e0f74167832906423a4c3ae8347104a06aa757cf6d1fc626e449c87b5173a0dd4098893f0a5a1a843d585ed12d6193474884df10861d8c75784548f571fac3d587a710861fc43b24f6d826224fc0c5817302e2011c02481ff010242fc082820306013d760218545127e0014007812b02621dac4d183690306071c0d587e701460b3421f48638b62218a65ec9c112cd303616482be91cb08947c3477991ca055211ac491010201e40da82350b6228ac3bc8217031e0ebc431c5b321851de651585b1020e06d417990c30a5e157c02585b301b6248c49084d31e1e14443368d1707ae0f841d490ba846b047408d84910152041c040802500f206d401f9063181a218c1798f55046a1de24d0c03f036a418c248802501021de628186910cf619fc7c886a11a5623d4112875f0fde1e444f48f4712662d244d04235997a19ec7c886a30d3234ac11a8779044932f683184ff001a14c465e901e9eab42042af804b20d132f62968535001a32f409783e11eaa1c4c481897313823c4c35d86d90ea21cf265ec2f3046a0e9413c830306ce0d7c19587ef1eda0f6c65e4863981a047408d803f20c606d427e88630a053d0641084ae90c714b434886a10d461a6429a8863001a407c755875f0fde3dbc3c84d4f938227c2606c03f09fa06d401f849100f20204083812d11b6012408d8083010a418c2968c0d124626bc6a782ef1e8219342f389b90cbe3f8c840910f02de003406a85a30e8a1d247fb4f4180922cac0a3820b03fe03642ac89970a05353e0da803f20c6124404280830102046c03c8107025a236c2968c0d12c6248c02480d701b607fc2ac855f0d76353c0b98fe31372179c32681471d7d353e2488081020e012403c81b5007e418c0428083023604b446d8c0d1246036c2af86bb0ab2035c0ff896307063afc32685e7137626046a7803f20c606d4755897b02cd3afe50a8feb16561b5c7ae84ae981b01240969065051a134c4de816f02e642042f385eb03fe0e0c323864d0fd628540d283cd181a0d0449a87ef0ed530361c1838d10e618747c384af1102238c3f085c10b76207c78388470c35236e024820905e640ec46d4c078a620ae25d3c07f1e820afa248c03f1f0606d601f801f00462e9c0da8d73034200fc00f812b0046124443d852d0a061a845d381b502823afc006867b0fc635cc8318c0712b242fc12280be980f28ac10488db1fc626e42f585e70fde17041198c070aea303288cc93d222b3bac8404ebf807e140c34c8bb710f535562ba86ee8b5707ac6aa41b5836a04ac248803f0a061a845d3838711fe25cc2fb8f2f0b5506d60958491007e140c3508ba7070e23fc4b985f7036a16aa47fc7611d7d16ae00f8ba71456124409588db20722afa0dac01f007e140c33d887b001a1f8c2d586a10ec212445d3838702ce008c1a888fd20c605144b888ff126e06d408183e107be03125d3c03f0a061a84348887b092204f4099876106a24454006901f20c62e9c3f79117a0e227a43c85115807e140c3508133027a0d443b0849102560f841938973162e44540e3803f0a061a841a8906302a9445601f85030d3221ec01180bf00ea14d2889c68f03ae1b62888c6170ae1443e352904b0d754436006901ea20f170c86150899e52035a7a1c075024e0ac429a4a2b8b6216dc2da8f8691b70824024816e89ab0bcc74041d78dae0bcc03f81d71e71124601f84fd1456135424886b9122219fc14883ad007e008c33e88db073601dc55a4e8180fe0b0a2ebc6b90da21b3c2e3873889ab13542eb804d09de059c01f85b90d5621ec2968513133e434c6a744e18dc23a02248c5d709aa16ac24889111106174a248c03f09fa16ac2eb84d50b9e172c31c863d1bc6059c31885b1004600fc24886cf09c1124635c80230e7e1ce4344855f09c2))) (q (q (ReplayFast.packedGroup 6 0x1f2c3fd87d50b76193475d81db0e92010c2a286d705a23c0c40789da83b7010c2a48f45044a06ac0b281db107108965de837706ea0b3411283870db2428a112ca67044a3132247c0430d4217345c085ff0c1e1da42ab887302621d8c2478e49122a0dd424e866d12e2040c778448f907e1bec3268659091e1a3a439c04315521bec29d46db82ba010c0e2851d046210642fe86090c7617042ab86da8dfb1f9c14083bb09311b6e1ea8c43215d14ee3b58ff6880f319429d8231021e193c0ae86d11d3607143e984190fd614b409980770302061c2f68535137226fc28e85c30b7a1a840218f47157615142d286fd01fa101c36d46fd8d4201f4627812906220c2c08286db12a61b5c16885f1058a313423a8bc68db702240438f730c36155c36d453b8462057420c81c50fd614b429d86fd0ed63f5403b81a68a77049429d85c30c62127a29dc6d11d36193c08781250266101c02187d30cb60f540c0849f0a3a4434621853a880f101c02143e387c62aba29dc125021e193c32d8a31158e00a4102853d0aae3faa118c15d0da23a6c0e287d308321fac29682310c9e01dc29a851d00860f940c189071eb214ec37e81330b8623dc74c8faf12c6203e4de85ec8dfb25ac098804913723f8c45a453b8fd6192c4b589bf13ba010c2a289070dae14ec75783831702423c3e585c111de3a62325c08100863d6448383e50c9e04cc2e18f1111ee196c1338e99059e291405b82e5060e03fa29dc3871d5d127e2af84d0846305740e286d10fd614b403b81910a6a010c0c189071d5e151436b8b810fee1f2c2e0864d1d3217b411888ee844b1bf45d2415d8da23a6c0e287d3083201dc1ea8535101a202428e85c10b761f2c3e7815d11ae203c29687eb02ba191c2f689b91e8e0f5403b86d11012071429a8225034e203432b825111ae1f3c3ea87cb0b76170428e8e9b0fa6106429d8ff10e7e1cc4177864b00fa21a475f415d87aa01dc3688809038a14d411281a70faa203420c87eb0a5a05740ff849f1fe21a4c2a388cb009201ec08582d10dae23440b7813110e5234649e8fe304fa27744dc80d90de616042f648cb8d2608644348873a0523b52434c761026221ca419c547204d127e1ea80770da220240e28535044a069c0ae824f0f9e1f543e585bb0b8214744068419093d138e3b084c4893f07fc7f884e11066127c21282190ec20e1c7608f6702e1127e27181bf0466128424f874289c701240ff83450ec204c4821816f042624f4250810321463ebc16f415d87aa01dc3688809038a14d411281a70f9e1f543e585bb0b8214744068e9b0fa610640ae8869020e047427182ef11960bf440782b9156a1c74133868e91970f5403b86d11012071429a8225034e10643e990bf0faa203410480491fe201fc06b88db124204c47878ed5140e24ca419c027026a20cc83e44e3850e0ae455a82670d1e311c27084e290d3079413288d9101f1cc42708739188e1a2c271c6df06cb3bdc48f415d87aa01dc3688809038a14d411281a70f9e1f543e5880d08320d94271877f132a09940ae8161141621a417b8ee88eff0c64185873e86cb0f5403b86d11012071429a8225034e1f3c3ea87cb0a3a203474d87d30832232c1b2825d02461dfc4858d730682038c143835a8eff0e1c1808ee886cb26541b2826502ba05841a08869069a3ba43bf82ef12e2040c03e8ebe86cb2854468869d070e0d947258e471ae6203c0e18b0a91970f5403b86d11012071429a8225034e1f543e5851d101a3a6c3e98419119626545058265142a23445828e4b1216391c6b9834103860d944078b0b8d1e208641083fa960b1d8420883d912e21364081810101fa0bbc03c82cd057d282e0ae816106820d346878d090b062c124cac4df12920992465c3d500ee1b444048535044a069c3e787d50f96170428e8e9b0fa6097409188cb1daa1d8409889951f220dc413482870d1e038c36e8f4500510dc615c82dd06e209e24cac07d1eca103425748cb8246041c36888090faa1f2c29a851d1d361f4c46582b9156a099c34786d5044a01f41668fc112ce3f142818545119b00dc04f48cb85fe0a1a176c2ed0a8e0b3c56d45258d261492461c5471f6d21ce1c38f64906713cc0da47d38a3e01ac29a453b804e235c0e286310f9e1f4c3e58e9b083220cc279868f0a76155c7a248338e62140a407c4f31f22151c41882d305da32123bfc76102620c9c6768e608c9735cc1a28eb9038620842a0861a89a3193c0868b5688331b4420c441b80f600c47c241c58da2071420ccbb70019071620c86470da21fac29680770bda14d44dc89bf1e8e27741ea90c312da1aec295801d003e3c5c0d281a704a2096c0e2880b101a1a8484880430eca05942a28e7918aa1b5447741c5918a235c32b86550e7e1ce417786890daa1b7c3708ba100fe186c16383d7038910663688bb719de192c326864f0da2003420c83d50efe202435088731b56265446188cd1c4638845858b550b1e37fc407841d082e106c5d78d1919121344189870504e20bb2407c80f10663d84505876311960a3c2358465218625b426c8f169617203c1268259181e2ebc238841d10660a3c4658a0a932b1b4403b83d5101200343278e1f0b1a16646ff8b5509ea09644b68e43034a2e0402489a31a861d8c04783b9003e1b04695487384ba) (ReplayFast.packedGroup 6 0xc744a54d39833a06442db8b811cee04c43b18e751a72008413480251cda0ee41f089031ce613644b9813703b217dc500817d052603f43a8883f036e097c12e88e89cef2e042db9057009a0af45b5899f134e1ee43348f5d02e534e634d86d91cea1aec69c868f076e0ee41408769050a430c2e68aa70ad21d0a73ac04d057a2ca47d08b6a9a732e042db869b0db21aec34787690ece39d42b4800d0b9a0af469c4e758d761d8c2db81d91cea3a642e6863b215e310c73b4e999ffe25b273bc85f0fe235b46ac863b110939d62db8feb0fe2310c6ac85cd0c6219346b04e6da0ae1aec0c88b81033a09a41dc8e6d1ce607646218fea9ce7003415e8a5c9cdb29ac3f88b2b0ea2285473a4e618d361aec48888651e9a14f43a787f9205600343694e4990561e2c77e875f12bd391e04083010ada03fa710c107018604340f24e1980ae3fa2705c06b00ea03fa0bfc12f02fd37fe38886b110aa1a6a409c67f0e1a1c444098855088d36fe02580da9b770d1c1a983511f1d36e627e84fb00722ad26d5c85d10be3fca6abc5b9009a1aac5b58c4f0bc5346602684ef1a1f267c684c07d133700c4096899a99e313cc3474cef8c3e155a3bbc2190eed33b630f9030995b1d241688cac99871aac2dc85e31dda43d2656c5470d2620a437c4c9589de01340988f5116d53226355804d0b720e345b58eed0f853216488839b0c8931f655a85f898cb02f45d8875b03e1313e29685590121313619086a121cd311e1ed905287e70e841f94c1b80fe400a5e3c131071a05da4fdc34713f624325dcc1d306963e2a5d7c1bf04652e8634d868e97331b5c37786f10a8a0b2416781eb01892dae35585b90a252d9e1c183871da92d7e36c881a96333e443884b0b861213aa582c6d7152d2956164807f05c20bcc1ed8a5495df01d43bf4aad87d23b6a523c9cf1efe13124e7c2091c960f842628f390ce624847878d16900f14b4276403d9fbe15641808b2b025e1d8c01e89cf044629141c18ee9096a03d41eb8806939f1aac2dc8b2906fb3e842f1403d9fbe156459587510602290435589711dd6273c5d980810db22cac3a883010e761acc35e8a4104460e647938111022a07c415c8d2d12de00f413c837d107d273e4b889190db2043c0e6803100fa273a522c12f064a0ca41a583d701ea12c2520c67b1f0128962ac855f0d76148a115c1cd006208aa506c6ab0a29282e2a2854710f5274e5cc890f0fc926861a3890e89f3392c02c868f09f200a2283c1310a0d26560e88062906f210c27a48238dbe21b441b877307de208a47bc4330e1d2366024905a9197280c2d048c788da118c15f486f8ec20d4443748c589de1aac7bd486f825e0c9a435c1c70479210633d867f0fbd206e7c8870c8fa715142cd477f8efe049a36ecf9112dd18a641884288a3b19ec73b44f586c61dac3d244198d1239cc47b42fb8b5217243b2423584ce0de472541df80ee05745878044838b3c940fd41b782ba011403a8b0e82fb07fc7f08218811736e40ae404582ba36e40ae86d1038a1f4c20c807707aa06040c3817d0a6a147488685c30b7a310c045825f04ba096402281b7023214f410580e305f643f401441b7836e0c2c10541b7824614f401f8234808b1b4429a910d1886202402281b703be048c29e8235846a02ac01441df86160c6439f82f3117a13d41c481de89eb32b46548581195d077e3508e4b0ed62aa41a28f610052206c43541b789ea00fc4ea812312d20bcc185873f117a1ac42a38cc3194e11a45e84045820e142c08c853d036e011477c82ff057106de350802903be06da29ec26918f9077e03e80310d42210431489530a8a1b5c168809f03be244c7b080ad9e8e3c72045c6d100ee0f5429a910d10121a8462181c50b7a170c28e8187030205743e984190116142c07e80870112434405681b71e4a254c36b81df0cae137c13241df8062074c46541b78112021c3d98f72815b00943508a1510de06dc32b826481170f5436880770a6a44346218809038a16f42e1851d02fa061c0c0815d0fa6106429688c503be082c40480ad04ca022c01f810b05e62bcc55c846915dd02b646388d90e7d022e179808b015a00a47258389148d02b605689a083bf0f5403b86d10dba26544e982650d423c9404584e103ba3cac30d84d70dbe21b413482671f960ae2045c1c70062042c80781df01161a345568a2481171a84014853d0115274e46384df11b21ce4344868b0dc2403426b4995805613d401f810b132a099480284de932b071c0158343012e235e16888388dbb1b4446b80452141150e36e854291af285413286a111ae06dc01482691f1106de3508f25004a06dc437853d8a7a140a437cf2b0c361a3c4378f4091af099c01481b70a0614f404580ac918b0f5440487eb0c8e231446b85ed13723d1c39f89951de642ba4cac2ef00fe3afa468c03103a6042c04e48cb87b601f416682c51482259c2818fc5205d21ce16784d70062074c41cc5472039150601485410d1d1f2e35087a90d1a3cac29e8028880f1a84506415d880e05740c846fb8ec61aac1c483d90db742743e145cf868e243c1b4448f8c12183c2e642318e921d6c0edc1db1901057603b815c844b274c2e741db8c9a02343a4875b192d05760ae8043080e08c43688e9b083207143f5852d0a6a147436d848f0fee)) (q (ReplayFast.packedGroup 6 0x267424c8831059e1cfc4cb85f10de21d5c3aa89db0d4e3a6c20782791d0e0ba40f246fd8082068c349819b0d1219fc19b87390e863f2c3a2875505de0c043538e9b00fe09e41648a971062252414541a392161a4c5f2834110620b3c34486d70e721d0c3a282ef03460c02071c90b0322132420487ef063a003435d85b702ba0e3c37e8d491ab20d0428f86890b521d0c2e6863d0c623a6c5f88d611f4a08242c180e316391bf648581910992102418e800d0d7606741dd805d05023a6c6b987430d121b7c3f381c307f63eaa264c31d001a06442db815d0082132459586fd06aa06445c085b7008204c43b18b6b065213644b980570bee05f460146fd83222e042db85cf06ea0da44b983d902621d8c2fb84d902fa015c60144c983222e0418e85b70082067437e876314ba1f1c33684c90b9e057c0b0837502c625c4047810300122fb2264c191033a1bf452e876302622e0400685b702ba010426482ef14260edc6ae851f16d6136475681ff18073d9485f4b6b87ae0f644fd4a1385de064409880410602012403f8173127a040c50982c68dfb16dc0ae890b06d22ef43b586fd099129760c88b810b6e01043b18a5d0b9e057c0b0837502c625c44b9808f020617dc024817d02262a0636b8ef094bb0644098800d02ba01042648a5d065225cc2fb817102e607fc0238049217e3d941804a5d808206441eb8371127a27ec08183d9142527ee4a484df13f5284e1eb8a1506b63ebc4a489fb90861152264c00d0d761d0c3448c4086b70f5c1ad437187ae04c40b8817308fa01241adc30107ba1dda1aac76b18810c7629680410336064427786ab019a14d44cf89a70d8a1a643348b2921a60f04021853b03061b840744041833a064418e80410fde16dc52e83550d56033432f8eeb137227f42f68f231fae191c326838f10ba1d447c88e9b091a1404368880886ab29740c8819b063a01042db87ef033a1aec50989b91fc627b402f835506b62a042ac800d06e20bbc767840990ba2cac1c78e8486e3012476984ec86b726ec4c089b913da3d1c35d85b70fde193440184c906b600342b48df31bd619642ff85cc86b70a4c2db875f0fde1b640ec8fcb0e861ce417782fd0d9e0ae403f8e9b0d3e0dc4415835b1e461994336878d058e1024161435b87060e34485835b1a2609e41eb8c0c899326e44f68293100626ec4c085b70ebe1fbc42e887d11063a143de8383071a365c332890b13f613247248d130cfe1dd474f83f10a9e43ea1aac6bb0b6e1fbc36c80570ada25b40be8f9115020a4c1808743020a2a9c0128354852716dc1c7829295033fac857838f10ba1f02509c6bb0b6e1d7c3f786d90bda19343a88f911d36140c280854f0a920034298902b0e7a3fac42e886d10ea0e3c77b87c113fe27dc2fb87b502e208244b682ff05f21734760835b077616a41a048bb96563b3a066c04d16d501060c88041009a16d418e86d90a5e03344468a811372284c45d893d1dd631842ac8ff10fe62dfa45dc13102e605bc1c1838703fe244418085d11dd2082c3a284b7099e1fcc326882b11752a06098804d0b6a197c7f18c6102e615641c3902494cb241c55f40cd808206442da831d2102267c3da80cd020e042c446890702623c1c686494b8b1e179a066c041032216d484089a70512157c06682091ead0336020852f032216d44a5831d0db206740cd8a6514ea33940664a7580fe28447aa404180822976296901a8083252c35c831d0db206740cd819114ba24445328559001a15b402480cd0e76284403f82fd00821a547fc87eb0ffa193453a80db1246017c4de89ab0bde3f9c2ce4a75821613b2020ca650ada01fc02485591e9a1ae436c82b90d3e010434785db06e21d7409883dd069a0c9c4b8810304fa0b1c15f8ed301b619d416489c5006e3882066c7510e521d3c3f9864d101a37cc66b825f04a22d040668c0294cb3d3448886b90db207647f88d29204a1ce43f982ef05fa01fc36782b9101a3a6c34f895f1efe0dc409883dd069a0c9c4b89071020627a416386671df9297618e8a6514ba1d844464a65832207644bb855904120124276888d021601ec098838714c9297635c831d0db206740c8800d1fe21fcc53a87390d9e1934406888d14ba26e42f685b11456191402e83b294eb252c0c8888d02620e1c53a805714fb0f847b4892494eb1ae436c90c30fae29ae7c8868e94bb41c4760494b8d720c7436c819d0336064401082691c961d8469c90c318ea29d41d9838714ba00347f8894b0fe61f3c5354a758d7224447a6853d0e9e40ac0068a8114fa3fe43fe864d113229ec1308a7498eb392c098801b0d021b6429681d912ee156402484c51e9a13b427f853d0246042c01b874f1436284463a4d39804228ac725804d1cda14bc7a6853d1a723982736c1311f3139863a7802114561a3435c86d9122217443f090810fd61ff4368865f150229f44dc88970bd934e60268e4b0262008451582690db20e0c1d981731e9a24f429e8eeb0e9e42042e8431d8db206740cd81910d3634e435c8765212228ac18e838307821a3c0988269076639847a6804d0a7a05cc3a7893d222a174218ecd3910ca064469c909114561d9435c86d9033a066c18e87e10ff214f47e58a63831624fa18ecbbd12220e1c18e8a6292971ce47e586cf0a790c763b288790f9e) (ReplayFast.packedGroup 6 0xdc39c84c9801a13fa139c02f0d72038c488837107060fac14886891f0e0174010801f003a00540ce819b04e60ac42e7852a87d70dc41c180e3063a01fc0c880410dae00bc26783e907d6252448883d7033a066c2d885c10b7613642648529058a0b1c16482d105de3ba41269045018514a6024877b026224444b189671e8e419414689271f8a275c193816f03fe3ba417782f705fa14a42c685cf02ba07622e7c00d18f9163635c87e10d1219fc346837f057214ac00687290da514ae0ec86cf0e7114a6349807f00921b5c1688ed30216151c0918559013e1bdc0ec80370f0a05745a744c986e20e0c071831d00fe0644017877b12220f5c35c80410eca132226cc3710706038c18e807f032200bc3bd891107ae1ae4020875d0ec2132676382bd11021fac1fb8963137a2dfa1fbc3750dae133c4a482c5058e0b2416882ef1dd2093484b437181c60c7403f81910092010436b802f0ef604c426783e907d625241eb819d03360dc42b4856307ee16c42dd81730c3624f449c81030f6a0b14190832905920d1c3b0884d08b50fde02080e3005e1dec0c88131063a01240cd819d1292133c03f837107ee158c2b483e912220f5c35c8f87002a007400f802100ba09cc26481af0fbd13263fc87fd0d261d843a48829065241ec5cc43b98d922102139c0e3099e252401789110d7206740cd83f50cfe0a4424c8a4117620ee415c827304ee116a1fbc07f081a1d743b08a6087eb25240ce819b06fe1e5c7af80bc86e31dec09883eb12220f5c0ec83711f0e14ac2eb801f004201741fa86890cfe1d74851840d06fd0fd648881d90bae1dec35c87df05221264694873f132e0ee47448761101a10343ab837f05710ee621e816486e3076436b877b0262244435c85b10b8216ec28f8173127a24e408187b5058a0b1c190832905920b4417783470eba1d8422d803b1a52265c426868b0dc20d9218ec0e3099e00bc3bd891107ae1ae4020819104320c04774838305d225b402b89770ada3b242dd87db0faa041485b8de31df21cfc4cb80250112046412f86cf17521d6c0dcc84711c5038e1eb802f008206440718b67037204c4174831d0ec20ca44b985f7124a25b402b856d0b6205c40ff8869217d0c760c883d7005e038c5b381b905d201043b28375063a25b44bb85b106ab077c620431d8262249449e810312650ba609885b5009a05cc49e89391dd61ed4194866f0ec20af482541b981c6252449441a3870e3dfc26c40e387ae01040c886d7059e068c2da804d01c61564297850f133e269c787866905820b14007816f08fe05ca071c3d704f206440d185b5009a057c01780410336076429682e912c6134c289866501c607fc0dc81010b6a09e449a8e4b20421ae40ae853517ba1b7c39683fb0fbe184c2e541b992b209642a38fb71062268a071c2cf0372038a174c2cf0dae0b1411f8079007607944ac80bd080214d20dcc9631e8e0a344bf817107061a742338bbd068e18a2071c04d126a0b3c36b86b90582258c787828d09a6103c4c581710a260c741c1869d0cca19bc3f08bbd068e1fac071415f8082057c0c841a3805e09e449a890b00820b3c1eb86b90322068c7c3896d002a011c02e820912660bcc0eb8f0f0ab2262c17483fb03720c74148832b02c90c7642e887109761222174c6b90dbe21e4827427987ea18641fb41a38b620b3c36b83d70d72057c02b84250a8e08fc7a38e9b13ae35cc798808710423ae20afc2cf0dae0124104893300fe0bcc0af81d712ce3d1c1c1892713ae2ef406b8693106215e437b415f84123de4499413987ae417c1f3408f92161dac1b487e6805f06440d1838d0ec604c404781d90ab216dc020893f0fde330c35d89770ad201240b989390f6a26040af890f06520d341eb802f003e04e42e68528805f2524020893f0d2600bc74384df03d3209422a41a3811e24fc3af808f03b224fc3f78041127e1a4c74d890b21c2282c29c81a302ca0d1c48688310f1a27bc4ee8fda8347189c2ab81e4805f19342ac8041034617b40178abb137d068e020852f057a158c34988291d363a1c0f281e90aae4382017ca0b005d023e0c885b7008214b40ae808f0fe219342f689b913763f8c4f690711302057c14981a312160d5434988290ebe3a1c4a4825b10b6395a0d1c1310ec60e340b983290f82012442e835a811f06442db8041011e27f44ff89f713ba17dc3da815f034604c43b1838d02e60ca402483e116560d6a0d1c15d12160d543498e9b02ca0794419894882bf26043da83470b9e243c34987ef0ebe2434071c8310f19023e29681910b6e010418e84c90d261fbc3af840901c60d1c0af816102c6023c48688310f1a27bc4f889dd138217b40bec6d7059e3f6c2c686f0811f1d7c3f781910b6e01041c690f5121e3a14047866d12e225cc0048049020617dc0be83711fde044a071c191099210243af87ef00821a4c18e800d0b6e057429680e3071a43d4742866d04f226e44eb85ed0bd6068c1db8d491a2215d42c091008347191c0c8838d0fde0104349819d142a068c24688e307721d144128d551a91068e0208693053a0a6c17e89970be2068c4a48fe7170509e60988fe320e20dc419441a3869a0b3c1728c4481c7064426484090ebe1fbc0208693063a003435d85b70336242c07181a307063c8c33686fd0fce)))) (q (q (ReplayFast.packedGroup 6 0x66c192818882c31fac0fc801d0c9e28c41228765031631040cd818902c20f8a122c7eb03f2193c3f98b610f0e1e0c03b8b0d16e206540c081870a6a058456382ab0d8a2abc11c8b331182110c3f0837b126907e600e834f11ca0e140218133003a0d3c472825903b20e143278b57048a021c04482cb002e13cc1b58f2509e6005c00e81330aae07e41ba884b0f521f2c34285c31a550e1632787ef1f3a2dba1b5caaf02ca07441b583750fde20245b74325821e0c94043806303a207e4557434f84b214c40ec43258c4e265455742cb80760964099864f16ae28c4122805284b30b2c12c42df821e29ec59f812501c9096612c800d1e2e23947ce893e85971a6474d800d0a01096600681331e2e2394327825905963a6c01442cb8c9e3c5c472800d04b204cc00b82cb05be04345b78125015613f216fc05301ca043c5b742cb802e00340998f1711ca193c3f887ef057a0b2c02980e5021e2cfa165c00d021a2cfc09280ab1ba6315c04b4259953229ec3f782bc833b3c5c4728863024a00ec09982450c9e42b454481df033a00a2122cf1711ca193c0868559215a218c35d91072186077c2de8245024a01d409382ad06160c6439e803f0cfa1a2c36f81a902663ccc014424596de1fc40c38b1b0f622dcc5958181040a2b1a0cec64f09a2389c09280ab0fde010a0cdcf43093d058e29f85710101057e35c87511f45010635c88710eae1cea019c02f00660674502819102c60824024808f0082242c49a87e7121a20c434986d700fe281c16782f302be0b140eb8a971456259c2c289271e35058e019819d011e0104485802f126a1f9c486883102c605843498a05033606441ed88c3010210944ac80bd0a5e100429a80e2833b00cc0178041032209643b0819d07d61b5c2b6896d069e16c41f08e6d1d8221a40048971007607940408959017a040c6de419d84b21d840208191026200cc0178049048a28ac00a801f064a24440ce838507060b2c4a484cf092a12c2165c34d1dad06760c88245145600cc0208259064a1b5c01782cb00ba00540ce819b05de0bdc16f82d10216151c82a8ab5006e140a16fc3f512e2010412c819100660914515832500fe0bbc1fb82f7005e2444165805d004216c4098819d03363c1c6c582df05720ee4264800d0bad132635c81d90ad2158c39781af0d1d0fd60c88041006609641228a2b003a0c9417b86d7005e0b2c02e8021003e00543b086b9033a066c08184d91f5e2ad416889490e8e0fd4298875506910c963b09042848b064412c87610082410c0c88041005e00cc165804904b21d843498131122209141c18173127a24e408189dd0f6a0c9474d8347069a2524267897505160b2426c86d70de21bdc3a285f10a8a290426444d985de1b5c740424580921a4c098838505de1b5c03f83f7095e07fc122816f127a040c13e89dd1f5e0b0c06b80e1059215e42c28f2d08ad0fde36b8693142a133c41487491f9d0b2e02481310b6a42044cf89a71e1e19a446c817302de24441c181ff095e3ebc267425983220b2c026825907d700cc017819107d6244410c830106b612d41c182e887d70e1c1c5c3e105d10b2e017876500661ae40ce81910596011c0248a2b1f0e15b44bb815d1d8e0d3c1f083eb0fc218b41c543eb90e21f743268d2f1d8a010a1c5c19105960124017856d0eca25dc0238a2b02ba3b1c35c80410e86265c3708043168e3aba165c033005e09642b682cb069f244410c8301216e097425842cb832209644b685b1026200bc3b2897702ba3b1c0b989390f6a0f846264259832204c40208259070e0d3a12cc02f12220644098803300821b5c03f82cb1292133c1ba89fb08a2115416488250716275c7a3825905860e0c177838487171d243508f7685973ebc4b18f47051a275c1654385895a093c25a434f924a0c7649e8103169109667f18f4702da0b0c0ff909481c716d44188d811afa3f4449d403384b2298c12c855900660f5c02081910dae0b3c07189d70cbe3d1c162807f145a15b2071c04100660b3c36b88310d2609642ac802f01c624441eb81911fb61bc42a285470b221d142c48abf1d36012403f8ba7058a0bbc4b18a4109a613fc630800c84b300cc07183d7005e01040c886d7059e096485b804900fe0b144b18f47051a275c165869310621bc47ed85770be216441778ba68597244435c8273107a22042d8838321260e8a139c6d7094623ba12cc0410066038c01782cf0dae24441eb86b903220964165896312ce3d1c13990651f8a275c3b289a300863d742a288ef11021fdc1c18c4c85970b147e0807f12b109ce4188693059e1b5c7a389d71fb61bc42a28fc91d3900ce01780e312220f5c02081910ef60c7403f82730b6a0ba41c1803306e20fda019c19107ae00bc071877b04e60ba41c185b51222066c01981d90d7214d40ae852b0d121f82019c3eb005e038c3bd876100821a4c0c883d704e60ba41c2838b0b6a0c7403f80490dae04c42ac852f21022694679899f0d5200b43da8f0f064e0b141a782cb00650fae0c883d704e616d418e807f00821b5c16882c506e3258c269908084e7038c18e807f0322010436b802f0ef604c4267894912220f5c35c837107060fac7c38291002a1a2433f875d0eca09cc16882c512c6259c7a390651f8a275c19383470216151c691809f0e8a) (q (ReplayFast.packedGroup 6 0x8ca13dc3eb03fe05d4639805d0abe3b8c02386bd04d20a8c14e82ed04f60bc43a1873d0c861d6c11988710c2616e41c785d31a850bc633e8689059e444a13dc2ed07d605d4639805d0abe3b8c02386bd053609ec151829d0be2084c03f82e5059e30dc6248c8d05e21d6c5958a150e8612b40bd86df07fa04e41df8963098e134c4c9895d072216e450642ed87d605d4639805d05360a8414e86410ae214e417282470216048c1764247803a00540608247018918062fe86010ae10fae0ba8c7300ba157c7718047003e0a8c150829d07d608241798f3903ae2f3449082cf0a0f0e3c1c38f0f138e25021f5c3eb02ea31cc02e8ee30d7a0a6c151829d04161d243ad85070e763ba437086df099e15c417282cf105a17f442b8c9e8a0f157c277863f122215c42dc86ab0c1e14e42f185d3133e381c249d0d30a8e25f21f5c17518e601742af8ee305460a741d8820b0be21d6c6a38c130e7e05ac48882251c3d0ec610482f317a505d60ba83ad874a0ec41d582850d7a0bcc3898b49025e259c49381e90ab2157c0c387e283d3037c0194175809205d42af81e904123ce4491892109a63c3c5a483a70d562eca0f4c1750abe01241c1839f075a04c435585b91f52178a030c061178d05d60ba839f075a1d8c0988285218618a41c1829f05421a9c49e8939020624643da8faf121e0ca41a383d707d607a40cfc1eb033e2e720f4c62907060a148618175073e0eb4353893d1232040c7d789390f6a243c1a381310ec60ca41eb83eb0e5e005c2d886d713ba19a450086fd1fc626e413e804903d2043426780330a0e11541a880af1086418c3268ffc83d30f5c03f86d7073e0eb43b1838305460a7406b80d9057615642f8877b0eb61cfc24981e90d950fae14d82a1053a151c085812305a20b9c0508adb038e0fac2ab472f82ea0e7c1d68383050a430c35389390f6a24f40818faf0cd228047f1894f13ba1b5c2d886fd0e5e07ac086864f10d51cbe1c18285218616c40ba839f075a1b5c353893d13ba24e43da86691402040c7d786fd02621d8c19483d7121e0d1c13e807f009209a415182a1053a1cbc086812702f2035c2ac82bb0be21dec3ad873f01922b223bdc0f508aa209473d88428e5f04c43b1832907ae243c1a384cf0a0e115416488250e5e210c47e80328e5f1d2437a854507c51b2e42e86cb16551bf6098876306520f5c487834703fe080426781eb0962141c22a885d16560b2441286cb8f8e1d2433286f08d4f04c42d890b082eb0a1486185b100920e0c10481750d4e1b5c17986cb127a05dc002812d0fca151c08590de8d970bcc03f86d7020609f426a80d705920b3c1688107021a07ac360c03f01791a9e14290c30b620c720bac285218616c40ba831d863a23620bac07904120a1486185b100920e0c35382f302ea035c086803282eb08240ba89228d4f0e9c0248285218616c41048383025a05dc7f189b9127a09f4081802300f20bcc79c8ef301ae15fc3f78a2e8d3b0bcc5e8462d8a8e0f8a314c60f0c120a1435e82a3054228ac314855f0a6a14bc2e58dd90a72282c6e846298dc2183c30490c30ac617343ee87428baf0adc4e645cf8b7640ca2c6c347069d14a62d788f089a331e42ca8ae489931a84772449f855e06a224acf1711c9114e02e86c10a4d0fde01f8efa87eb209447d884287d7189422c43e3807e06d401443b98fba40ca1c2c2d119010dee34d83631f350dae02684ef1a1e355a1a7cbbf0f490c9631d88850f9d0b2e1228b33166a228c59c4245848a22bc4538b76848b2db44528b7084732dcc4578b78846f180c30283fe833b01dc08681270115062603b80530c3e066c0998e9b0a061a040c48f10833714d474d86cb0a05022e03b819b01161b442d885351c85066e0298077033614d42af8e9b0d96140c30f865b0c6618c40ce419b80a614b4006819b03f2196c30f804283f33c5c883419d96b62d4c2ec8b5483373c5c472864f0fde430c43191070cb6187c31081811d3a2d3c5bd85ed15963e4437689b908a63d1c26c41898326014c78091070cb6187c33090c30d7600340c48129032a060408082ff156a3a720c4cfcd1d363c2a029c1330c9e3a6c0c4807500a604940948f0105620c2c18c83110a6a096447286bb220e430c39e88630b7a19f4344868b0dc21b640ef8ba905a23a7475a87ef1931014e0c480531e8609640ce4053831201d474d81330c9e3c04855808100a635cc345819b0a6a1b3c3688a9903f2062c07787ef0fe63e8a0fcca950d16020409990ab151215dc7ad873d15060f8407580b514e228e451a816504f208e42188a7883373a6c099805321563c04327825911ca34ac2d8864b03be1fbc54c41899d3604cc3278161021a043c78090ab0102014c3f2818904b223946958e19031a088c1c48a6683133a6c0b0810d0266043c029864f151a3a6c0b0810d0266043c029864f0336062454c419b81023c042ec8a91032a060451c80fd046e062c51a8a5917390586099864f1462066c74d8161005201ac78b8f010a6a127c36586cf0da22dbc0fc85031eb22d842b885d90c722d920fcc503093e062c3f7864f12c22d8436c85d914e9066e32781d9167e14bc12c41618c9e07e40b08b6f03131b440c9853482c3193c0b08b650bb22d820b0c7eb03f200743278a3102c21fbc3f880430316) (ReplayFast.packedGroup 6 0x322c126818b0c3218147c8841790aa1c3a19bc4bb03e21d4c36c8337061e2c6219bc2f90ea60ac415782eb059a05ec188832b166a2cbc2bb858916620cdc596432b85620abc1958da90af2162c6d78da3066f14d42b6432b85620abc2cb85910b0a366c6d2853500190bae16c8115063507c63a986d9065612ec1ed81f106160c24183817b059a0bac48383911ae216446bc42eb87b612ec36c85f516460fac8108ebb072107c619584bb05e60ac415782ad053a0bac0f88311061e042c57942eb86560bcc3a9833705d60b340858ad085d70f6c179841719762bc42cc85910b0a0bac65a8d4d196d105e36c890707210cde19583db09760bcc3a98315186632cc1669021049a181419b43918d62205c1fd86051bfd0cae1c884210db20b5c3a9841505e6105c19586b10e22213c520863f066e0c6c22480c2866f047418a8653097a18a2195c6d90ea60bcc16b84150722105c19b84210aaa0cac083811d062a107c32984bd199e21fc314c65b198d0cae18d84dd040a194c0868ab915f60cac5844391866e1084179830b0db20b5c3a98415072204342f1c9071a190cde21086d905ae1d4c20a82b1055a217442f86b90e763f2c1858309066e20342e943378c66198419b44218db20b5c3a9841505e61084185830902160e4442e885f0d723f2c1f586330cb23aec42786b087d70fac44b889916650fae5b6889b16690e46184830b0ea61b6415882ad0bea0e4416583eb0e6e1ccc3148b6d16b228cc456857516ea2d3440287c90bc518a615882ad115622bc5188b6f16ae20143e485770d1e1c1c5a5439186160ac415687f3101a0e445ba87371d8a2d6c2bb8b4e8beb2cec59a8737166216042bb8b331d8a2cba2f1c7070d1d174e60e85d31b92225c6e145d3912622446e045078c862212274c3e11119108636c82d70ea6105417982b1055a042c20b841f0d721cec31f87f3101a2bfc67f8315199622bc4528cf90dd2341220fc2b1055a217c40287ed15fe33fc68383150c7e332c44288a51022341220bc2b1055a1cf435c86bb100a1fb42af8ce6882b1a6c7d643fd97ee30444578c1287d70fac1858309061a08e459d43eb99fa2c0c18c83151a0622bc667439185620ab440687f316fa0c2c683437d8d6210fc06143379d763432195c6430c821cfa0eec4bb03ba139c663831b048f0bcc08a41dd87b604740ee82eb19ee364c23f824d037e30820eec11d048e0774175c3db05361b6412686190c0a241c6ff429b964e16444838d84849b1b641fd8817103a290438741dd87b6325c6af8d9304f20cac6928421083e394c5dd881703ba0fea123c749059e325a05dc55f1b7d02e6024902c815f02bc18a831105e60b3c0bd84b9017204742af8547186e3eec61a40b985e602bc1888247055a05d425c811d0a8e0b4c61a80b9092a09345e1846908e2118c6178c3f18620ed419b832b10da30b420a8417170a30f43138859117a310205cca3b186a01ec024820901ae24843dc899b119902be17982470eae0a6c1be831b054a2bf451086d700fe0f6c1758d1715e2259c13c9021124e3c640578af70aee16243168af915ea058c00640af944202ec05780b9154a00a420a833115d90a6e18782f3059e2b42123c4bb048e0a6c18c831706fb0bcc579429b8e9212ec123829b05e62bf214dc31507d5097612e8dcb062a2dda12ec319062e2ce2123c4bb105a1d24123825d06fa0e4414d875a86fb12ec40b881105e21d6c15a84e505e60f6c65942f18dbe1854305873f0e7615c435d425d89761d24178885b10ae0df43ad83eb09d209721f5c2f319910bc6416874905e20e4625d8d011b96139427483c704a6359c23f8c2886fb0adc09183e485e31d6c25d882d05370ad427282f31999091e1c8829b048e217c178881110ae17f444242f189761d2459d837d16f10a6e36f885705e60f6c30283fb15e1091e35c839110b6091c24a829b10ae0bc45544391897620b43a48b7716720df63ad82b509c90bc61ec855f0c0a18041fc8b2485371ae4305861510f215c43a14247897620b40ba8209048e0e1c1ec829b157a2c7c588881718d90a6e3a483b3056a0f1c3ad8b34848f1ae425d882d0e92091c45984e516722cd442d8eb90d2e1d6a123c93504121ae413d8abd1572091c2408879159d09ee67a86410c861d0a123c6b9105a1d245648acd1d721d6c429869682eb0a74150817518e63b8c123810d0402049c13d8229149109ee0ba8c73008e3b8c02e855f048e0434100827b003e01fc0bc892312420a34787828f026239aa147c93502720d1213dc5b90d56306a123c17518e601742af8ee3008e007c1f581ff04f60bc436b82470b721aac1be85e321ca23144cf4247851e05d4639827b05e201fc26783eb04360174771801f0d7a0a7c14d82a305420a74851891121da15c439d8fb5095a04c43ad88810722091c2a3810b02460b4456d43918ec20f5c36b82c9058a00cc4b18eab20e90a3e13d82f1099e0fac10d81ff02ea31cc02e855f1dc6011c00f829f05460a8414e86890dc215c42f890eb0722351c698875b0e320a3c6a5899318ce0df41dfc8670bea21821bec5b90d560df45e34391a1d60e347ba90ed1d8e16c40ef81a503b10bc613d83eb03fe05d4639805d0abe3b8c023801f05460a8414e82ed05e63ce4654850712410bb632085710c2e))) (q (q (ReplayFast.packedGroup 6 0x30a049c027082e03a40ee86d705d6024c2a28627062a20b461e83319022215a18ac1c703d6252403e803117110bae16784148127009c12280e9186e30d40498c33062a15e4568409383ba151c0f84027882e03a40ee82f90dae01fc24484bb0126009c0e381f112920b4401882c312ce3f145f0809a804f024c00c848909760be403f81dd0dae1ccc3968309061603a426182d10586259c7a3892713ae083c01382eb03820ffc09e8be101710bae25d84571e9e209436b807f05a21d2454b420f903a0baa013c545004e1b5c10781c107fe0cec198868f08b61a4475b420f8a8a115c22888250c4a1bdc42886911db1024e24484bb03ba1b5c17c8309061603a404989331de613541eb82d103e2030c22b8811210d024e244841703ba024c16881f100660774122830b06121ccc07480c31e0a083c17c830d055e0ab43a48ec50c9a069471281810abe1f8a19bcff51109083e76282648127259c7e2848909760be403f830d06120c2c20b8093041e18d42318264841f03a410789671f8a12ec03f8885066e10ec231c1c703e22524018843f8216026a21dc43b12c6103c0ee82af055a099422d8033068e069411b8d750b5e25ea11bc2370cb110ee21f86e904c90cde0ee87491792118c62d420f897620744088457066e229462f84631795024e24484bb061a0c2420b80e90c86024c442881d1022115c1258337115e229464d40938c8607fc787898b091212ec15882ad05f201fc0ee86d70e661cb418683090616105c12280e910f2024c1f09037070e083c1ff8a3f18b622944558c5f18ba1f24406879d0d1d024e0ff8f4713ae259c49389350a2e08cc1d484951aea0d141a0804b0d2620a421e843b0dee2e3c2a280c30126035a28bc605037e06cc22b845110a20d8a244c30901d205ec18683090616105c12280e903ba0b3c16881eb01863b143304417848a077425e841706160c24186824d0cc1105e25e8417083f194c1268cc6882f077418b8246848b03a40ee87250e6e091420b831b083e10d612384dc883f091439b80e903ba20b416783db187a30c440888570c0a0fea20bc2450e6e1c9407481dd082e0b440ee87491875105e08e82478e92194c1268cf6848b09141238245062a03a40ee82d105e605ec25e8118848b1c9407481dd0e920c44762824486233b8417983f6848b077407487370e4a0c6c188874905a20914572810f09b90c460ee874901d21cdc392831b05e6020412284dd0ca6325c15d8d93086a1b02122c82d059e107c64f40e983ba0c44189830f048a105c07482d505e620b43a48b351b960cac20fc8110a2d105e1228307061e0c4c24481dc81d3105c122830f06260c440ee80e905961a9c3a48dcb1b8220a42ca841e8d4f0c440ee8417048a0c3c18986608cc7185437088850d721cf2074c31105e6077420b8245061e0c4c07486618e922cd46d785831b8103a62b385470e9203a46d44417848a0c3c18981dd082e198416a882d0cc61d246e54663902242d2330c307061e0c4c0ee82b1055e11b417984898e92332220bc1dd0dae0914183830f06220b2442e841709aa0bcc7878cc515e6262c0678489179e0f6c16a810904a1105e183831105620abc0488417010218a607f85f58a6a015a20bc245060e0c3c18981dd0a8e1d2420b8da88843242c48687e6848b0c1c189831103ba0ac415784bd09760b5421082f3048a11b42c8c251020111b62b685670a5e151c67787490a6a3752122c2c903ba12ec36b82d500fa108423082c51e8e275c4b184d308da0bcc25e8307061e0c4c18882af055a09142c884e7042a0404656818a8b231b5c0488547195a1d2486e86f30eca006c348872a89cf06940194245895212f42278245110a1b7c40e84e7042a355c35d856d0e79139e5f9859917e912a6321863f0201113e25d84bd1022113c442864304c91086210874903b910860ee84bb0dae0b2416a807d05863d1c4eb830706260c4457e842109ce340425488a7110a18d467b44e78592209422786f501262e52254c1dd06260c1c52884bd0622340441488a70eca1a8467b872b095209445ed442189760c1c18981dd055a0a7440e8819102221e465d8d0108be0f844148caf06c61f9c1dd813c882b0b440f54337897a316c64f8463114e2f241258c9685d7204422b41f1897a12ec0f541dd83e20be43a986d905620ab40ee82d7082a0bac18a84dd0ca6093419b880d16de39440878591120e383a19bc24d0ca61b6420a8337021e108467b8c970576364c21b84311ca61e1469244218db210543f6842109a33e443874421886e112414d80c307c21c1c2ed433796da2b8c57d889d05762dc421b8b2685d71b640ee82d70ea610540f882f90636046432984bd049a0ac415687f3101a370a126c6630bfa19820eec1f105f21d4c25d833703ba0bac166817b06221c2c20b82cb049a37046e585830b2a20ac6d7841f8316368a20bcebb1d8a15bc39f424d859616642cb85851b4237146d6882b0315077619b81f105f2139c18783150842077448382cd0c9a2b8a0eec315061e0cdc0f882f90ea607742c18599049a0b34483424d87b61b646468c5b09a2062c1268f910a9e186420b41dd83e20be419b84e7062a1084187875303ba0b3464b85970b0a107a210c2571d7615bc080441f87b607c417c87530db207741668c7718b2) (ReplayFast.packedGroup 6 0x73c104838f03ba157c17985812186033c5ec41dd804e30441fe8beb11460f1c27284371829073e721855f037b19342d98e1c822b046408a90d4833f24d41d4813d0689045608c855f0c9a045424a8f170fe20844728411581260464179864d19ee1cb42af86bb004e08246108643046618643028617037e06f40dd88851b260f8475c893509f20d1445983a70d461a6402882b881270464013873f022a024c2d890d50abe1aec81587390d120c0c151828108a6077c28c87e0812704640494115804e1d2481586b90d761acc42f855f1c5622a445188af1c6a38dc6da83d3100a139442540938c9a04543a4902b0d721aec2af8092822b1cfc0138e250abe045208ccebb1d8a02b631b8631004e1cfc0568115a186033e02e8302815b1cfc013855f01261ae481587390e921a246098291060608241d6409390be16cc7114027855e0ac40ee80270e92046408a80ad05aa033c25e81f1023a024c782819f039e08b475d86312186157c29785351bb908b625982110abe389444d8e3084231aec8618527041f16c40ef41cf896e0abc15685391a9a00cc13286410ae2083a0cfc119019e12f408e80ad05aa07c47828093096e0454179802703ba0c340cf85590e421c6c29c8d4d04ca19042b890c3030201241198a470c32145a0cfc4b705620abc156819f006609940e7855f041f430c0d28180839f33ac44d8ce2833f3aec31890c30abe14bc29a8cd0819f046405682d5022a0bcc0ee80cf062e0c3418c841f15e607ac0498f05033e33142af85832186331c3188eba833f35343268cc6819f1d240cf8cc906162cd408681eb0126033c6a6864d1b81033e3a48b351b5e19840678ebb0c6e2ff20cfc309086902b608c811500fe0bcc0ee86d70e9212ec41682cf07b62a5c26a86910d263d1c1f2897f13ae10ac5148f77039e1514056411583ba083c18b8313022a12ec167817a822b083c08c8081022a0ac415782ad053a067c0f5803f18c9067e08c811505f202040cf80ff0ade03ec108820f06260c5c01384bd0ca6093420f817b1b8e371415d885f090235dc69a81bf102e08b41ff83a8833f083c1898119022a0abc1568f05033e3c02108c1190102045417c81dd05620abc41482110c520242108c18b13c5083e17c81dd0e92009c39f856f041e084426e8653049a091c72a885f08f6121435c8d9318421cec21b81bf0dbe394c11683ff105235d2108c20f061e0be408c811503ba1d2441682cf07b6327c61d8c5b1f261894188420f8232045417c81dd0e920c6c16a84bb105a0f6c6bc8b351b9642e4195411983ba046416882f90a8e1d2401386d7041e041c087821112c63d1c14689d7145232b437a84dd0d4208fc189873f0ada062c0198501002a005c07d81ff0b4e085211fc54702f6229c4478c9d011a321a108c07d0dae08fc16282c309ba118423d817b06263732107c25d03ba046416882f9004e083c108873f14820914280425d80fa077436b82d10a8e00ac04f8913123a3d1c4f082c5195a0d0a122c5590a8e1d24296818b0b3e280c6564211862e0c4c18c817b08de2baa107c07d03ba1b5c16885470e920b0c82a89671e8e00c47dc8fc513ae1a4c0508f03038e083c4d1411983ba151c08581190dae0bcc16880d109aa00044b3892720d600ca107c1dd0e92009c156829d10be0ed41c48b21063235a208cc10b03ba151c074c03101a31b5c17990de815b077441684bb0dae0bcc16783db09aa3d1c4bf842b038e0cec187830719663e4c666409385aa030a013c119015a024c01382ef048a03a40ee8749049a151c1c283190b2207740748245004e024c05680d10e92151c1c28319062e046431086230c0617f444282ef055e042c0578b2f168a2d4422d855f105222841ba8495161e2d3a08cc0ad0126091407481dd0e92151c1c2831905a231ec56d858318fd03460568093004e0bbc12280e903ba0bcc16880d1023212a42a38c7b15b6160c32c8c7e81a3077404982d1015a03a432e86530a8e31fa056c093004e0bbc12280e903ba02b425e8653049a03442ab820f062e0b4463540d183ba024c056810f049a194c3a480d1097a03a415885fd0c4a189c442825d105a20a435087651d6a1ea462a82d1039a2e2a107c6090cc50346049820f03b902b604981dd01a202b4107c6030c2a155a068c02705e60462056c0ad041e024c01382ef048a03a40ee80d106361c7c38c82ef05e604040488215095203fc2798885004a1a3c75c88690ec90346049802705de091407481dd09ba20b41698c8f15d20344080821107b60fec62f420f804e091415882af05e617d404840ad8a8a024c01382ef01d20774412862510a2215c26e831b0e921b5c168807d0e3e1c6437a8aa9015a275a049c02705de091407481dd05e6020408a810101fe12a400a8f011e0a03040f881b30c4e08b40f582eb049220b41988c70804f091407481dd082e009c049831508c604743a48ec508760b3c26e820f0636099438f87190c8622141ab845708b606fc24483ff10520d8a244cce91602160c67d43578c4a21443b2835714422bcc57d868f115a1e7457f43578eca122452783568913160c2ca8a4d19e23342231c1dd01d2091420b802701260c543a48ec505a210ee61b8c3b18720c642c18ad0862b0cec3a4854706290cee08e80c2862b30d466e82d10632)) (q (ReplayFast.packedGroup 6 0x18cc05640a78e921b64049802705e6029c181829f0d7a139405486590c6a18cc81540a987b612ec30186050c420fec3a6882b1af5029e1ed87490db2029c31986590c06181431083fb0e9a20ac65f40a78e921b6439f873d0c6a117432c40358126009c05582f3006a12ec05380a909ca0a7c1818ce30aee336a054cdad0aee369a053c4bb05e6009c67b8dc100cf0c0c14f84e4806b0bcc0138093015605b408c803505c21d247128e0d19ee15e418180df007e06d414180a9005100d60138093015605b401a808500460074179811900ce1d247128cf70abe045418186bb2186084429882811ca214643f987650fc221fc2dd84d680cf024c36c8b18806b00d40138093015605b473f4035804e024c055816d03d6043406f81270166029c01382b3006a03040628067023601d40f884eb022a36b20b6c10b01be048c0338075022a380471285891bb504562af888681bf2db45ab8577169502ae05583db01bd02ae0b6811501561d2404982e11a1a1ac406184bd021a112459940df82da0454055874901260a6c06f82e106f9037e03f82f30db21564049839105920afc4b38f47124e25fc06f81cf0e9a3b0c1a98032839f09e4810881707f6181430b88550ae2415a0b6c11501561d2436c85590126041c7c884ed0e22003417982c905c2012c1ed8ba6822b02ac3a48093004e042c08a8b4b00db3e440364115821602ac3a486d9004e046404985891f22206c388806d167e062c0068601022a111c40988550e561a3c39a82f0822b2ccc1f584bd097608e4227803308961cdc446835105e63292055c093004e3834055854702163e445b6806d824601b403a84fe815702ac42f81cf1ca902ae0498e0d004e046451187371caa0c0c14f82810506357c241846b02da30846e086090c2e14fc11784e504a618b468640938126353432681150156073e39b8a228157045432680931a9a3954511811501263534326853910be05b46af8027015505b624184771842364c3208baf0ae2125208ac64d012635340138749022a217c0b6873706060a84483810b02462dca0b6c1150e92009c0498d4d0c9a0464179885f19fa18fc442881910221cac67d869b0d2a229444e8cc719f20f4c402411984d20bcc1818a4e822b1d2436c864d0126353429c8559004e1ae408a804b0ae218fc32086390e7604640db816d037709a418141b7926a3fea0b6c0931a9a19343a486d90d72045430085390ae2182c31f864110ca05b431c860d036e0e0c241847508d20a446cc8dc70cfe0fe421b88f6836f1d2436c86b914d6024c29c81150ae218fc3268d4d036e06ec445889d1aca1f3472c41bb9ac6396c3e688911cad06de0498d4d0c9a1d2436c86b9022a180429c85710c1618fc320886502da1cec0138855036e02ac6b241b79132224423e81b70f9a370c21b8d94836f34bc21b8d3482db309c44c889111162fec6118c250e0e215421b868f17e61f3423b8bee823308244e78c271122222c6118c250e0e1a3c75c87cd070e2fba08ac6b90e921b6432680931a9a15642b4800d092a082402481150232165c7ab8923051a22341c3813102d904661048df718020d845d78df51afe1c1c1f08eb8822b1d2424a80490ab2273c43287f3016322347c883871d521caa055c2810605024e0498119022a1d2436c81b70d7221e4179873d015602c43268d89039e1f440dd8d4508ea30420e7ca89174a36c4713889d1c52189442a870708861a3c75c8d1b0fb20c7c6a241bb8d722a2436c8ba51b121f243e8868f1a8a1c24383845f1c5236b441583d31616094c5ab8be107c20d12058c64d016206dc08c8093022a1d2436c86b905e61cf4055887915122e940dd8dad1b6211a43e88d44837706ec714882b0866073a0ddc62510aa10da058c3d70232024c08a81b70d720bcc3a486d90e7a02ac42e81bb151202c20ddc599115e263c06e40b1823204543a486d9036e1ae404982f30e7a02ac42e887f01622e940dd86e51821073e3a484d083771d2475c893507521c1c217864d1c52229441584311b5902c61eb82090092273c5d78ba5182204844518eb90e0e3052055c87f10f21ae43a486d910ba009c2af85810b0a15f424a820903760f5c5d78a39158e30045d28075024615342aa80b10156048402c80cf005104861c381310ec2048424541bb892a082443f802703762b1c59383e1126a33d41d383028377125443f8027019e430c10887dd03761fcc4329057037b0e1c53341bb84121ae436c80271b2a37cc6118075046608a412981bb1b860f8425d8eb90d2a25020dbc1150e92024c08c8027039e07740db855f0b02161478b90ad0fe208445b7807518d106de11f88850c3220440db822f037a228c2cc88af16ba094c6d941bd9c5222941278dac836f06f40db822c837b3c5c32687f10422389a0dbc23f110a204440c87490db2217402586ab037a16c428a8eeb13fa433434d82451152228c2cc85931c662d740db8de0848b2a246c4868f08f21ccc671423f8c7606f4721422d809630442cc85931eae17cc3fa41dd84120e3c0ee822d0c8618ec1fe8beb181e0f1c2dc83bb050a430a116c209110a18644088233182a228c60841dd871e08243a486d90abe160435d873d045a221430c823303b908b61c782090c8607767b58bee839f04540498119004e207444286430c76) (ReplayFast.packedGroup 6 0x19e01380a901560bcc01a80b30eb60adc367811903761c742af80cf13c62aa408581230176019a08cc55f13c6042c83c40b38d360bcc05580a90096157c01a86d9019e046442e8727149a02cc4324119806a02a42af80ab05e6033c01387430376019c054804b0abe217c059c6ab0165033e35c87230e3e217c67540bb87122f8c58a40ab85e602a401a80ab0e9e1b3439480930c0202ec41488510fe6341205dc0a9006a02ac3a786cf0e521c940138c570176217c6708fbb13c502ee394871b0e4202ea055c03501521ca438d8721004e033c055818b05e602ee2978a4b00cd02ae0558205004e00d43ad80a90e521d14179807f0175037e30691108177024c300855f0c9a14bc06f81190b4629bc05d4119820e042c2f140df905621547418cfa8157033c01380350eb602ac05487250e42012c2af87450c9a1fcc2978f391246017c269840f1356420473e85a30b3616c43328107021a042c2a281b71dfa3432067c0a90abe012c01a80270eb6217c067875f0d561fb42d990a8819f1c6c390869b0d56012c2af80b387820e243b185b31ddd02ae01a80a90e521c9410482ed0156217c1798bde815702a4025855f139e00d401380ab0e361c8403340a9806a009c05488b10166125402480cf0ab2273c06f875b0bb6138c43240df806a033c05480b3092a187401388b105460ad4366871b1d720e1c1d980b3092a01240678559139e02a46a6861d006a009c3268d610fe61c6c03340cf819e009c05984950c3a037c344875d126a1d0c821817681bf009c01a80b30c3a02a445880df0a4639e4367875b0db1037e03f82f3004e00d405984950c3a02a445885b10b82193475d81190d1e1b6438e875b19c61b3c0ec8cd5025a15fc46d40cf804e00d405984950092082430e80a91162217438c8eb9070e0bcc1f0848b024226343b2828d1cf216c482d40b385e6217c05480350d7602cc78b8f8d0b8619343f88ebb019e33f472c87290421033e3938725042233e2059c2f3006a02a410480b31d8a1c9c067864d17b102ce1c7804904121aec179885f006a009c05488b101be02cc2ac800d0ad21c6c39489cf19b233f45ef8cb10d1e16543298233175e0edc58186190c0a06cc66083c1065e094c1ed845510a21c0206fc20910be3aec0b685b70c62307a059c6bb05e6217c01a802701661d0c6758cfd0db215ec3ad86cf19b102ce1c7885f015200d401383031ed60a8c1418d650eb608443808d6d113e35ba054c02701be06ec01a80a9015a1b6435d80b3092a22347bf8387026229f20bfc9730bee24920bbc1bb0db20c0c141862b111a0f840d1416d8c6e3d4a093ce35185615e412a8b7c8167009c01a80b301be1c9c177800d015202b442f87f1024e08240248293071e16dc4fe89ff03be09f42fb8e351d6615e406b4127801a3c5c1088e350af22df403a812302cd037e0138035015202b405986d90d7600343a1864d01be046c08c8127110a18ec3218e43041216dc60c4127903229aa08dc6350cb2180c44240df804e00d405986bb015202b436c800d0e86125443f820901be1964302823305e62f5451b8f9f10c9037e32680270db21d0c08c886501be1fcc43f86d9175e0bcc67c8cb9178a1f241f0827a81bf0bcc10483b10aea2f62067c643066d02ce05984fa8183179c02d816e8167009c01a80a91f2202b62a3875b007e14c436384fe815300d401380a9015a1d6c36786c70d6e13fa056c0a90d7602cc293852303b242b402385b1041202b4096885f071e05dc49c86690f6a28040bf87c10fda415a059c03501521b6435d80ad1f2202cc72583c10d1e1fb43b9880310be385c7018727110a337c32180d5181102ce7c880ad0db21aec06080cf0fe202ca067c38910be02a435d81df042216c478b8e7904120edc3b38d410a0e2fa2060c6bb0fda200c059c38910be385c5428d3f0d1e0edc40c8f8d0b862212056cf91004e02a435d86d9015a21743a185db016606ec34740b3892a0e1c05487650166430c10887f30fb634fa059c02701521aec36c80ad10ba033c3a140ad892a0824013803501521b6435d80ad0e862a1c1778067016603042ed40b3804e00d405486bb0db202b424a820918161d0c33f80b30c6e193470840b38412302c5d78d8706060f841408cf4815b1254104874f0d76009c393887f016619fc34f869b015a1f743f1805105e60e5c060c3e1024102b610480ad070e33d434e40b3892a1b6435d85db070e02cc73c868f0fba297a059c7d9015b0bcc65340a9815200d439280ad10be1fb44018e16815b00d4394871b0d7602a42ac8027092a02b40ba875b056a1b1c3668eb9070e0ecc3f98d3e815b1254055c4e3111902a62ac8035004e1aec392871b0e5202a442f849500ce01244e740a985e63382033c76510ca1a3c363875a806b019c32680348127182c30a857080cf024c05486590c42019c053c74916bd019e03380a90cb21884126809305e6029c12f80ab1142223c05680b30216343441483e481670bcc301802715fa2dd45bc8b5906060c9422e855f05061f8a056c601001a21ec0858afd0e6e2de2055ce1516ee15e42c58e2f1bf2180400640a78126093405486590c42019c1308dcb04be36a459a810b0af234346d7882912f9019e05486590c0a180c01384bb014e0bcc1ed83fb1976019c6bc40a98c6a))))) (q (q (q (ReplayFast.packedGroup 6 0x9246e040ab85a20b9c2a38230815300843a480a70ab200d401380a905520adc3ad80ab0a16151c16882e703b502ae0138021056e1d6c01a80a70ab2024403a82b3097a093427586608153009c01a80a70ab2008404a8091015209340558519015b14d424a40a9804e00d40538559004202543a480910a16151c168808d0eb614d424a87f1015214647628e12811b151c3a4864d05561b3c1738c81011a325a055c035014e156404886cf056a00843a4864d004e12f412684eb1b81025604a8090804300d405385590122008404ac1df0da216c45db896c80431b6401a864d012a02ac38f80b30042046c54c80b11e02218c722863b110a20640568ba0816316dc722863b12a21732010c0b3012a02ac393871f006a029c2ac80910d9e1b643268f91111a0f840108f01092a14d403a8101042a09340584021806a029c2ac864d070e008434787d70fb240cc2da8d58804300840128ea3020a03fc12682548167025405587270e3e00d4053855901221b3c36c864d0fe61fc434d8865043e0f0443f801b1c1614d420383b9037a1252055c035014e156404880950d9e1b6405587f30fe21a6c432821f21221d9435c8eb90fbe1f8401a80a70ab2024401380b301fa01d41e4853c8167006c13487f30c9a18f40c6840707662a7c1e3889514f102ae01a80a70ab2024404a86cf176e02aa058ca991b2a1a3c40f83ff037e070c07e40ab8db2029c2ac80a90d721d0c01a80950c9a25b424a8ec9015602c454c80c716de15e470786ff111a1a3c1c380b2818f2a640758c231f22120c34780b38fb63582058c0351d92196475d86030c0a1884058869b1ef902c67c8888d1d3e0f841ff8d8e815719345508e5910ca3aec7cf8e408153029c2ac864d006a217c72c824d015218c432c8ebb0bfe188c70b85c90b9a2f040938537035a18bc2b0820d129a26a2054c96d0b66393a04ac6d9006a029c2ac8091012a1ce435c86bb0d66217c3f885351cbe01d42c28b7c812b1b6405480950db2029c2ac864d006a39442c2857716de383c05880ab0c7625b42d98e448157193454c80ab015a2212058c09115321ae439e80e701d633c449a8ea90fae1f641f08387031e36540e08402815b180c30886151022207440c8e571b2a20ac1f08ee70b5e38ea055c69b10ca221440888191dc9025636c864d0fe61fc434d86b910ca21fc75c83e1015622ac44e809514e229e454e8279086d025632c8ebb012902ae3268a95046e29ca04ac6210129029e05880c7015a00d405380570ada084405540b1818e02c401a80a700ae009c24a87651d9202cc51586590c4203ec08b90cb03be25da08bc0570e921d6c2b682111c59031e05880a7006a1fac3f887651d9202cc32c8621099102ce01a80a70ada00d4053861d016219340138091151214b405981191ccd02b60588035014e015c326802710be15b44bb82111d9214b405688911112031c54480b302322192063c7650cb2188471780fb0eb6432a056ce2715163aec4328e030e9202b471640b1806a029c02b864d0fe602c442f856d04223b2471386591d76188471989e51c3502c63f98035014e015c32680b1092a3b2451580c7001a077c7138e350cb20ee43108d491c66386c1c3882b0b5e3b52063c03512ed02c63f980a7006a200c2b680ab8c9a389c08d8e34814f14bc06387f3014e217c355875f0b661ef47768e8c814f02ac06387f30c9a14bc08b80a71c4e2edc54c8035004e0ad43678e510e921b644468bdd07c236540bb8e590e6e3aa40588cf908fe119c6118d0b1b8505de72880271116174c72b84e5086d045e35c87f30c9a00d40488df314f6045c6f887490db205dc40686c90d1e1f243e68df70e7634ec07c8483180105de1e583d31a76368423584671bee1cdc66a41178fe637cc36687250e5220346fb8cd50796120469d40c78c9a14bc0558027018e045c08c886502db2a240c58a7a82331d243ad8df10316389208bc52f0c9a1aac2d987f11d1a197c0f640c7815614bc32680350d2e031c3fc86d110be16cc0488a7b1bee37a431f82fb0e55031e297864d018e1fc4713818b1be5031e34b852f0c9a1d9435a80b3012229ec36980bb8e361a3a059c7650c9a062c3678a891c4a2f743a486d8815700d401380710166024435080bb0a6a1b4436280ab0fe21d9406780c70cb1033e31a86310fbd02ee01a802700e2019c059c52f006a009c6a686330316196430185ff0c42033c3b280fb0176432c1ea80b281f71d9434b87f91dc9033e42f88850b6617246f740b38a5e35340c580bb016614f4405886481771d243ad8c571ba902ce31986590c42188c2ff818b1a9a093429782b3056e013c08b880b01661d24505875b1ba902ce0c586330d361b6410f870d0e2a1ca407d821504ae28ac2e590b31bda2cf45d686bf1ba101c603880a700720242053c6d1017500e66a684fd09f621ec01c8f910d321d6c23640718fe614bc0558d4d0c66196431080711bf627946f340718fe6029c15b80710a063e443a4875b10523972053c7f319ca066c2d780a71c7902ae04880670a6a1b3c3628e2d0e921b6481580a99d8a18d4374881a80cf01dc0484035804e00d4054855f0156019c059875b0fe614bc4648ddf0a6a01d45ad810b02cd02ee40682b30a6902ce054852f015600d436786cd00ce02a42af87f31bbd) (q (ReplayFast.packedGroup 6 0x17e211fc02f0472008412282310fde27c44e0805513d2197c0eb8f1710c642b429685ea8473026402a802f027a0e841f390e51d5643e4689875f0b5e1fbc34987910d0a0d7c1ac89e913e2085432f89c1210208344c484cf042e08b477f90ad05ee065c603422d899e085c0ea42158b6208b204cc02f0132282402a821504963e442a289070db200c4085807f1c961a3c3528d2d0592027c489865f1cfa1aea10ac02f013209147c881db120e15242a78d2d005e00c402a810b0a8a1dd43b9876b0eba08e403f813d05921c1404f8913122e197c7a389ed081e075c78b910710c6186c1f682150cca19b43c884d507423aaa10ac76b0eba1a2434282391fae3c8c42e83830e76344c17783471f2e1e420edca090495026611c8055005e04f401083a107ce439487c8d130b5e200c34481d100da11342258c911c0a059c04c8bb483a319342d78021120e042c71d8b63049a3b1412a8263095d01b62d78f9110361c5418982e100da042c5b14055849e091c0108f01005e04f43e281db0a8e0b44431825704ba077c0e8800d1c861aec2998531042a08fc332866f00aa0d143f38383074a0d1c1af8fe505f21d5c39f885d06c61fbc3c8856513d10156017813d0d123f3402a84db1a2501561af8359065e015211fc6d7047e1d743b587ef0d262a3c8268679068e27bc3c8421580fa00bc01883d7208240744b18967038e07344de8fc509be085404f810720e609920e8c1db04ae1f1403e8f0110c60b442a3802f0062093c123813d0d56074411f904112c6259c26989bd1f8a3a3404f85830bcd074635584ef0dae1d743b58693118a07443d689f708ee3f5a12ec6d701222e4c4bb85591f86267c78788c520821dac11f41db83b6095e29682538a5e25da0edc7c500fa08e41238021141200bc018824f049615140ed894720223d8a0edc2470042282436e82c90ea23c0443187c500fa08e47c8824f09be085412981db1ec1094e01081df182e23a46db8647118e32f42f241db9e02218c09e809112ee15642b781db031e03ac3ba85c8849f091c0108245005d092e36c875110350926168901c848f00bc09e90e50b5e34842d8813d21ca1d7c1d0802f1d560f9c12387ed0c9a17a44dd892d130205543c8866521821f1442e8301039a1dda123c22301ea0c0477f42458b5e210c3508f60847f1f9c1b185af0d26405a11cc7eb0fde08de3b5837a84631dac17a422f8352133a116c5b31f19083677182fd050d081e3f78e8683e30bbc15f41d19e46434c4fb41c3818e1b5c80440f1830e390a045c9eb032100be045802f0a5e04f407883a1206a06440ee81d90ade3a6c327813d1c961f1407281d1021e0b7c8818aaa81e3022c017813d0042070c0e780f103b207741c183a90d563c8c4ff89c11e4206420eecf010322014c0c486370c62063a0c4c0530312196a078ce4b1d36022c780813d005200bc01081c3039e1f1429785590ade039407980f103b600cc08781610cb606245898af508fe2b020edc38307521aac80c8e8c83af012c2af852f1d422d0c28785b1038606dc06ec0211221022e045810d032102be36b807f027a3c3c46280c707520a3a045c02f011600840e181cf01ba02ba0e7c76b06d20d5449f40dd805e022c01081c321023bac4fe89a70512157c06e802f011600840e19081133e3c3c0cf83d71265070e2d885b30d7221c40db40dd8d563c8c7eb848309020372057c04b0abe14bc4468ea10d5616cc3af87ef134e3bac854828913fa3d5c2418f22811700bc09e83a1206a0fcc5de81911d3614bc327808b03b2180473482df09da20c449d8df481173d0c045402f9e2e00bc0ec9107015e0644029824d0cb62cac0c481c195de0676086808a815f06440e08f17005e441c0ec813d00a63a6c32d8b09220606242818165033a022c7c8890d061602ba0e0c191021a043c3e2402f892a3c5c883800d005e09645849030837f0f6c49982070a4906f672588648377355c4d38669130d06ce1e78381055620120d6c67f0fcd06ae2d7839c83471cf439f86a50d7221741c485b3213d066e277804b002505de296855903b1049e0978b3681f700c409780fa82370dd40d5411983a200ca08bc7650ff6125a07ec6e10d1d03ee046807f1b3a24ca075c34108720d12073c7e1052e0a42054c6b90eda02a2063c6d7059e1352059c6d705e601fc1ed90d713d102c64998b4907ae24d421040ab859e075a054c8790fc1029e3b5835d072a10ba04ac389071e1dac87b408d8096012424a4067926a10ba01ac3631881009e13382e3147d008601a80270c9a029c2ac809100421d246318067097a09341e88dc080cf00d4010809505a2019c0548027014e1564048808d01560a9c2734095806a256404080a9014e156404a80b3016203f478285d703c902c601a80a70ab2024405986cf056a25640408067015200843a4864d016202f40d2803a816700d44ac808100ce00843a480a70ab2024432680270eb614d470c803f016202f204ac03512b2020403380210e92029c2ac80910c9a009c04a84bb08020b943ad853504ce0a9c02b896d1c320f8c272863d0aa219646e04095806a019c0548027014e15640108095056a139a04ac959010202543a480910c9a1d6c29a896d1c3200fc31e85ab1d76146471c8c530065019e01a80a70ab2019a058c24b03e2) (ReplayFast.packedGroup 6 0x8441f869b027a25bc82b82c90db200843a886bb07c22e7c2b68ff10e7a068c177800f057d068e1c487630d760f84481813714022e7c02b856d10c61ce439e885d05de1f1c33682c0833f04b42fb8b171b1a05ca09eceeb004220fc34d896f0ea21b64164852f027a067c0668014833f1aac2d98eeb02063a34289855900120f840f881a28333008441f869b002a04bc48187650fee1e8c1a38327002a1d8c3ae8198827b008474b40f18a5a15640c580a78d261e8204bc7650fee0152032c6a11ab500be7a38650802b005401787c480ab1ae443887e0805f03c402a802f03a6067c3b582cd00ca20e41eb8c4680cb015409e819f005e074c07880151e0201941ed8021059a01f4446809720ae218c2a286ab0146244c48c8f4713da261415f82c5084e119c339846f0f8d019602a82cd00fa067c053876b005e074c0788015074234841119053085e16c41eb8367036e01940d982bf05de1b74105849f05c506ce4b18967137a3f14051809b0e2e163c13f8b9a80cb06dc0d9819f0d421dac03285da836f067c3b5905307ae005469085b1074210bc02a82cd00fa04f4350802f03a603c4412879f085a25fc4c1865f1e8e24bc16290e90cda095c84d905683670154166819f0ed600bc0e9801505620aac17181b71a42414c1f881b30c9a06f442481fb171606fe3188658837b0aac15882e30d421dac0de86cd1dc906f636c870e836f0aac15882e3004220fc36e41b390022e6a09ec055059a067c3b5813d068e0d041d0802100aa00bc6f283d70d42074c078883920b1067e02a82cd005e16bc02a835303a6055401785af00aa074c078893111f224bc48c89c313e6260c0cf8f9100fa028c04d858b0b1e17bc3f785da833f00bc02a835310621a4c216879507ae1fbc0cf419980421fdc5cd418f9232028c2c5809a81e3005401780310f890276412834e80cf14546278512802b03c400a8067074204f43b5834106ce01fc04e869b00aa415c02581d70abe14bc4d3865f051226e408f81bd0b66063479e883f12de082c04b890705ee0b8a0c6c52f0b663c4a08fc1ff042e043406c41098d7a0832078c01500fe027402a802f02ce00c40e982cd01e214a42a280a31226197c0eb905681e3005402a82cd005e074c018807f013a03c4489843e81e3197c44680b320ad005601785af005e03c4018805506a604244988919002a0b343564015802a12543af802f00aa0d4c3f780671e2e03c408488f913e61e44332878f105620944e1892b13da02741d0813d042e28540c785b1033217a47eb864710ba3bd43ac88e2821300bc50c805481e302740b340e9930202bc3c74015813a00540b340b38a5a3a82057c8251056092a00ac09d015e3e44017805506a6019c1d08e4b03a602cc19e842f07e21dd400a85af172d005602a802f03ea07140fd8217002a17f42e4890881670154166802f03a602bc04e8f91027a019c1f983a1079a0e0415282a904ea09c4059821701d23c940e283f120a61a1407881b3105621543f68ca081e33fac50a81d481d30154017838104e20aac1d08b8701d220245c640e98fda1ec45958b908167074c08481f5023e2a8a057c88d013b019c02a802f027a392c057809d092a3c5c35d8e43220e16f407487f1105a216c2d788031c7d02be059809d813a0154057899f03ad0276033876b20a601fc04e813881d724142fc40b380ce0154017813d1c963c5c35d8e43220e16f405980e98ed61a8482980fd07ae21ca059cf17092a218c0338b2b0742015401788310d261d7c2d787ef0f1627a44f88f471382262410b8a15095e01fc09c406780aa00bc8068067004202cc36c8751107e241c3a640b380ce1dac02a803f07ca1a8407480b303ad03a609e8e4b1e2e1aec72191070a8216f448f406780ce0154017875f0fde16bc0df816681a31aac02585128167267c78780c680cf008402a802f1c9624d41d4849500ce1ae4438834711021f840db87eb0ffe17141c0827701fa02cc2b88ff0816716bc418869301661e5202ac055219e00840cf83a900ce10f449a813d01d61b7402a8d75005e1ae4867802110e206dc2d785bf0b8a16c449a83a90fc2067c0338431087a0fb41f7849501a2077c29780911416159c30d80e91dea1ca46cf8d3708ce334a074c61f1b9d034602a90cf033e0f5c24a8933013b258c26981d68133027c04e82c9038e1142042c1090455020e421834e80ab00bc11c8021048a026402a813d01d203c4068808321c61a4c11882150dae0e0c010875f0fde1a4c4c484df03d602144bc89e91e8e27b44808d170f823e3423e8465031a2fe2042c45708aa0b241a38fed09a9020e04c80d10dae03c411c8021104600bc1228055027a392c4dc89bb0cbe3d1c4c081d709aa3bcc78b86bb1f1a441c164875f0fde1a4c01f85bd12f21e440148347010a020c22c81f30c35034604c802f0472015401880d084631a1435286bb0b66405a078c0e9013201544e3896309a6075c07840e98472008404c802f048a015409e8e4b04621fbc074834711ea344c34289c7042a258c7a389bd13ae262426f823e81a3151c08580d0847f1b5c34985eb0bd2164c2c38d23082a1bca074c09904621a4c3f7875f04720084017824500aa04f43c889e913e2197c7a389c103ae271c78b834510c619fc11f800d21e217ac2f4859501d2))) (q (q (ReplayFast.packedGroup 6 0x2e2052c12f006201ec277819b02b602944b9892305de21bc47e80d907ae0c52192c1ff0969079e09781e712550c8e260826a836331842da81b0863f26f42f7431d80420bbc0af419f92e640cc2d885af033d0c660cf8972862b07fc189c38309690c3e1878916862323e44f98790861f24bc093430d8d560e3c2dc804d0f8627f44ff8eeb0bee355c0ae812d13cd0c1e01f874685ff1a4c3c942fb8d0a106217ac6b92215039e06e80e683bb04cc0ee40cd819a429a08fc11f04450bc616887ac85db283c5ce42eb8096400a172c621067102c606380b085770fd4504412182420042159c40901b90aae03d88d0854f0d4c2ee42a589de2ac2151c04920fd0a8603d9046853f012445a4179809205e214ec76f17390a6e2db9000852f00c47b142958dae23ba057c831015d0a4e26c8300852300441b4428f8d6614aa143c3e106b50a16434801085071d8c6444281821622e213fc38d1d8d09ee3498e6484ef3bcc09e40c98192037213acf83002104562ac811482bf1b640af42719c160242134cd9716cd098e1a58de484bf0f745034183830624fa12ec26706fd0956208801084a71da42d6424f926a152a123c0dd1d4d08fe06e829084730374440423581ba1f82118c0dd0fbd019606e8064842b16dc10a410987560422115c0dd0c89083606e85c683f722341ee82cd0a5e1b64046810b0abe2e9c1778a1102be1d1432685a31356197c7a38e7d0cda3f020fac6b901ba22345ff876510ca08d41cd87fb0fc1037606e887083e73e442a78e9c83e31934087824d1ca22dbc18c80730251079e47588f90cd627cc13541ab83562eac4ab41d78bd609b40ab41c586ea31020e1c1d30ef221ba0dec9350746242c1a041b786ea34720d1c00d09d9066616483f682ff04b4008838702fe23f20bbc08d201503165ce803b018904ae1a883a31b7503ee095813121d9034603f81e6812f19bc3c640958a5e1252032c67b1aa1011e01088430022005402380950b6e20dc3f5853b048a01942f5852d012e269c3348f2f12ed025e00880151aae25da032c9b90cbe077c06840478022008442187f709e90046008802100ca004404b8495027a03ec2d8831d0022025c24a80210eca1fdc09e80551e9603ec02385bb0b8225dc0bb87550a66051c30e87f70eca3a6c3508043188214cc7728eb506de14f441a80fd0aae0d920bbc0970ada008400887650fee015443884950e621cfc14083c50765011e2d8804700ae147c290907f0696076207dc011012e125430e80211f0e0a5402e84f6812f0084008883d07c2025c07d85b102ee0e0c0c3812f009a3cbc49e89391dd61ed476e8066812f00840088096805f1b5c3fb876505a201f43508c411fde3a447728347005d05de1f08021002205dc1c382e882ef061c04b40fb827a03ec4cf81659e1e2d220adc03100f623ca07dc01109de04f41f08b4912c641940b280fb02b50596010883d0b621d943fb8055070602340ae866f093a31020aec51302ee14520adc12f004200443b287f700aa0e0c41e85b1011a04f4371866f0a26011629689e2802304f4008812f0e26004409783890ec604f41f0890312e225cc77585f701a2062c022805710c6056c0b881ff0406300a0adc13d002204bc1f0890312e23bac06880450a6625b435d818b0d420e243b1815b0b860f94270850b0cb61edc3278f1109b6299a022c021027a004409783e1120625c477580d103161a8409b8a0112e62c5c08183890ec61aac6ab815b0a1616cc3e38067008a217400080091946210c36b851d1dca0b1c344878082b704bc7b240d192ee02442ac82530b663f0a008c011026200842db893f02ba018c1ec890312e2040c1c4813d0dae3bc4757401182660e243b1813d002219b41f080d1068e0dbc1ba832312e2040c7788ef304f239c452d8269076903460b2801181a20f8400840d182660e243b1813d00420d1c1b7837507b20c8c4b881031dd6056c15e85b31d1a034484f8559059e21740ec87e90e7e1d540ee8e090a69056e3b1834707120dd41ec832312e2040c09e8f171c8624fc74d818b0dae031c778864b0a1500460ad86bb042a00420adc5b3002300441c4876303321f0c3f58c4080230e243b18685042a056c00887eb036e068c3e141b78f3205920adc90312e20e243b1813d1eca040c0e240118d0a085434483890ec6002c00881bd064625c409b81031dd628040eb81b70f8e0ddc1b7837510ba04f449f852d0316144c7e587430a5614cc15c82ff02b6070a0ebc0210cda07147788062838b1a34099813d1de639c20dec347036e05963558f17220e04cc49f8e9b02ca06448818052836f1a1410a868907121d8c01081a30f8e217449f834f0316064439c88d300a5068e3b18199927e010c2968191213a3c5c8838b0900a504f609e89fd12e200843a886d903461aec82b83e1036e12540cc8389042a06f43f587c110ba1ce4006893e837b008441f81a320ae0f840db8495071204f44b887630b1a0c8a0dbc021107e1a6c0d1905707c204f44b88131070e240c19087650fee0d1c3d141a3827a27f44b8893d004220fc34d8e970d56068c2dc838f03661fac87a8f2f0ed60da43d441b39dca0d3c4d0876a834700540108751107e1a6c4b7813d13fa25c43b186ab071216cc3e387c310ba1fac470834f068e3cd4220413d8206) (ReplayFast.packedGroup 6 0x2b4297831e800b01f400a80ad07c2055429784ef00160cdc00886d705a20bc42a3826f12c6259c7a389b31f8a275c3798e950e96209c417819120ca1aa4357864f021e027c050859d000a00b40e485090ab6157419384f1053217ea0bdc33707121aac2d9909d00d5055600a80110b5e0d44056800b066e00841f0806f10de21143f7897112e620940818abb162e053436b88e7169209bc040803f02f6000c1ef82c50dce1bb42978155038e02f40c3c1071d7a25620bdc01507c200442d7886f12e62c5c6b5414d8dba092c0af82c9120e0bbc03e82be826f16c41c1823e819f16bc19188fc815b00541f0801500220cdc00584950fde01bc1c48021015a09540678405032203e45cf89330592282436e40f983f206244bb40cf802a0cdc24a83890022002c3f7806f1e2e218c5008f230f8219b442e80cf05e6345c4b389271e2e07a40c8855903820452067c1f912ee02be0c48190815b00540088337001612543f7806f1e2e218c35d81f9071200844b881370206280479187c10cda217468b89770ada42bc13781890a1501be1a885af222e21ba005c01500221994333869307c2002c43789710206345c780806f092a0e244318fd880df0f84008886f12e2040c09b8a011dd60084035815f1fe20bbc2ac82c70a5e0024288400b80de0764056852f001502b600a801107c2199c33284951e2e0e242b6886320a2345a037c01500220f8434986670cca008403784951e2e00341c487510db21aec431873d1e460bbc4fe89f702061ed4163800f120501be296800b82660054008806f00161fbc2d986fa801700441a683e10d26199c010815f1fe20bbc2ac800b12c6345c7e082c101de241c0cc400b8cca41942698f0900161442037c01500220f8434986910cca0cdc0108d2d14fe258c83284d3136e39f478a806b02be3fc407c85590a223e9c746406b80220e242d98f22805700ac5718adf0bbe17542f0837915b101a6034806f005100ae0568621005601ac46988bf11aa2b5c05782bd10862b640c580330e7e196c25c83010c62067457085b7107902be056806b117e234c467862106b602bc734865b0c62083435c8738815f00ac019406b815a09340358ae706ca200c0a6406b815a188432c863515d6093444a826102f500ae056862100d6234c45f88cf11aa2b945758ae715ae0f0c18280af0cb6033c263899318ce0efc1ad87b10f5e2b54570802b030d033e056862100d602bc32d88d515ae22fc575847104a22ada057c0ad11aa2b5c4678ae7117e2bac31886370caa2b8455b87af08e20684625406b815a1884010824d0cb218c43198ae115ba42dc2af8a250d76390c861821500d60d9464281a4815b02bc36e80ad15d20d841af8ae6815f02bc0568ad915d214bc35d80cf15ba42b429185270ae618c40288adb034a2c2412d8261079a2a8c56b841d08b5033e05680cf14162b6a067c0ad15b214bc2b180af19de00fc1b340af95d202b40ec863306fa02ba056cae906ee0cc41bd80ad0d7602bc1b7837d0c6207e457085b7107a0c5c3b280ce86fb2c2401940af95b6151c0618043015e2e721bdc37706622ba41b7818a815b0ddc1988ae915ba157c56f80ad008614ec30f8011216e0c0432d863702010dde1bd837f06ed0dee0c5869b027a0df44b7824d216d0cc61bd837f0662187c1f2854715b50dee1bf818b15ba157c5eb837a86632ba41bf833106be196457381f903be16dc18b433195be14cc35d86a107022b9c77285d90eca0cc45708b2b09b62bac3d88ad48703077c10a87f686ff16bc56f437d943a062c34d8add0abe21944b786bb0fe208541bc437b83160d3c3508ee500ee0f3419881a9216d0de60ef8ae686ef2ba456f80ad0d3625bc126803286df2b7c056c7890f062b4c57383cf0da2202403b8033034e02b21b3cecb15bd0d9618b8ae90c4203745758021049a1964305814d10aa133c0bd889915ca1b34464414d8f3e096c56f8ad315460534019431781ba2bac50e888b111e2b940bd86cd062e0f4c406875b10c90d7e44487f106bd0d86126802106c2200c41580dd099e2bac447817a86c3093456c82bd06c2175c1ea8261101605ec06e888f15d50d8656c852f1e2e0d8436186cd0a4e2b946a6858915b50d86852849486bf0374575402b8b6200ac49f804303be2b7c57385e115c600cc3188b088057210c1af876b0056089429787f700aa2b6403b84da8057210c41f835f0b62287c015435f86962b4c3cf879b06be09fc56a435f89b60f241548378805704b4350835d12ee43c428085f9009200ac879435d8ed61a840ef853313ea1e9a1adc8cf0fde2b9a1acc6d90ea20ef21aac6f10e8a1cec3a48b2a800f197c74a8e9306aa001c01883590d2627221acc049127e14b478f8357806e010a1aac04900f60d0c09681310dae1bdc349876b06d224fc620807707aa069c01943439bae1bdc33a88ea867b04bc412884b03a60f741a582cd0825006e09e8031002a006c09787630f323cac5dc894280371a6c280801b0db21a3a19dc1c703a60f9c22a43398abe012c3fa865f13563ec207fc0ff04e204140948218866f1d84008433180221daa197c191065704940ce40db80f6245c49180db0002027a18ac5b71e45066e6c8803282b701ec08585af025a00c41a981d312ae075c83688f90b0e270c2f440d98216)) (q (ReplayFast.packedGroup 6 0x3e405280f100ee14d408082b102510296005801503b224fc2ac80a68037064400bc00500ea0c04111800b0062005c06e83af096a0f5c00d80ad039a235a00dc00500ea088c180801701ba0ebc25a83d70062002c0e988d6802f00c403a825700160b4400283010a8e029436b807d002e027c48e80d3136a193c00d85a50ab217c200bc07504ae0014180800b002a041c1408f270ab215b4078801721b61e82069c913123a3d1c4f689e10229029600a87630016151c758407580ea042c052832b024a05840ec8ced1cd102960c88075821601ec0028015025e00c403a80dd075e125435c808d0abe036c05285b10eca08fa03ac031002a04bc085807b0016151c00280e50212027c489891d12323d1c4f689b513c2255403a81150c9e073411e824303fe12dc36b905518a2034c06a84b1068616844528b2a822b00543b1800b000a085c26786d718a212c4255885d16560e0c3a487f103ee1efa084c2d10015039600a800b0a8e0c3c15540ad800a085c2678ee880eb002c00282d1052501c6303860f0ae1002e0b3807100ea01c4002800b1e9a0c040c8815f021e09340b08193025101c6002800b1e9a12541d780dd0db202b409585af01ca04241118301204a174425a815f1dd215643a7864d0fe6132c2188071101a349a084c00b092a03740028015011a157c08580a481cb0014005812b002a0f740e140ad80620054097800b092a14bc03e86b9000a0ebc06e8765043e08fc69985b10ff602b406d822306023c9c7748073045d036e277808d0e824202056c00b0d7200141d78765047e16c469981df002a0d2c0fa8a5710c9022e86c82b8810f0b3482e400b8016059a01cc64d0cb205b2005c00b0322002c045825700721fbc74d80050602088c099810f010e2cac7ef8359073215bc34386b301ca20240c48b40810f1fbc3268803049a014c6f940398116002c043884b007203ca043c00b01163c044318257002a1d8c00283dd127e021c0c581dd0d563f7c1c187f10db5022e00580759f220cbc731406d8b3a203c4d7403d920e32aa005c00b02cd006e08780ac801700c400a812f00160d442d787ef00363c0412b886303ad006e00a8109002a1d8c085813f00160d447c887ef0b5e00c436c800503f21aec00d8d2d03b622ec7f582c90a8a0bbc2ac905501b6199c7de401b8fde200c00d854f109e01b200dc64d0b5e196471d400b802a1d8c002833d0036088c780830104ae218c04386ab001600e4595803d043a082c14387eb07061b6a01cc0871e02218c12b800506021a6c00a87630db21fc432680390e1a01d40c581df0a3a1cf203ac6ab012215646a68e8d1bea37c4775888b142d00e604380050602088c3a780390a6a062c03a810080731d3c3a9864d0fe2095c04890a5007237ca005c005060201f400a812f06960f740e982cd027e0c9c140818b0015021e002830104461b642b681f90d763d6c3a18ef9010e022443e808a8037005400d810989de1aac73e804b0836267a00dc10b1e2e430c00d81810211006e35d81f9002a1d8c09f833d000a092c59587511fd603d410e85490a9e003477a8b09003504260fc80150ec6042c09f833d0d3600c409786d9000a1fc432681090e1e1c3416b85451d7604548528e5103de395c26788a51b85045608582b7056a048c0d484cf0595042632687f11e2e218c0fc810b0d361b6400281090e9e04540ef853313aa2dbc75d8715069e0db416e41158e9e1d1432687f103f23c5c085807d215a045439490a502aa151475d85a1184633e454d89ab01a623aa0aac69b09f504fe018812f177103ce079893e8277021c47640f38236018c3428380815f16bc05740ef8a92150a057c44504da251a045c08b12a6186a056c2970f761672045c13f0b7a094a035c00502762ab2013cef107ba404a005c03112e225cc48c8b17014605642a28528800b005405681550266001401d83e100163c04297808102f60374013806b00ee00a429a868b051d01ae0138155001615bc0574027802a02b400283e102aa002c297817b007604cc85580811e0200840ec819500521a040138a4b05f21ca40c983490a79009e0aa80ad001614bc00a800507c205ec06e8081026600ec78080290d160654855802105de1cec0208755032614f2005c0ad0a5e02b42af8155002a02b41f081910096081469e8f38800b0554056801500420014025800b004e022c2978ff1063a0f842ac85110cda01ac68b408b82aa022c0c840a1869a2c1c13d408b81160014056804b002a15644f581651241022e00a80ad02aa0014025800b00423fc417980b100d7259c4939082804f00540568155000a012c0058021133e3c3c013855916923fc2013c9a7051202b40aa80050096022a005c6ab0b6601ac776815c800b055474d801502aa04cc05683e10a5e05ec00282cd1e02002c008802104f200b47f8815f05f203cc0138028805b151c41889d1097d00160aa8005002a004474d8191015a0f84297817b004200b405081d91fe201dc29a86cf0d72037439887391d3e1b8467740a19d3615bc58490e0805b193c0aa813300a60b7c0ec4005802a02b41f081550a5e05ec01080050ea21b647f88a0902be15bc077802d09be043c0b08f9116121c32016c021002a02b41f0852f02f60014504875101ba238477a87eb005a258c0a6402d8c8e) (ReplayFast.packedGroup 6 0x26044dc87910f1626241a381eb0515023600283e70b5e0124096808d068e1e444f489f11fc6270445b816f0bd2133c0ff864d0475023619f80758cfe17e200bc00500fe1a4c09680310a8e042c00b906d068e071c1458075202a1e2a042c6930b5e20c429289ef13e227744e0817d0bd1012e002801b00d61fbc02485b7025a01fc04283e709da00c4046838302e624f433489c51402012a046c00500fe01ac2d787ef0ebe01240968031011a0d1c0ab80171bae24aa046cf91217a344a042c00502b613b2035c0050b5e16dc1c6805986a20c6447e401b800a01242db812d00d6315c00d8173127a040c775891921021a8435d80851c961dac55480fd0dbe01fc09c808d06c6439403a83e500b102360028049025a16dc00d8173127a01ac350891901d5016635d801f00b215a42934085800a01ac024812d0b6e006c0b9893d1fc6253c49c87b513ba246462b8763121e0ca41a3834b07ae01fc03a803f1d9602140a4808d04020434811408d8dae133c0f5845108aa0b244128965108502160028763025a16dc0b989390f6a0ca41eb890f06960d1c3348a01125a3e1414e86710f861fc4421909880eb00c40858085099e026200dc01b13c501c65958d5280db001416785b702063bac4ee829321020a5410590c30436173200dc00500d60e343b5838318ae0124096807b0036002c862401b8072006c00c8eca80d7001402485b7025a1a6c0358173127219a427687b51a12280433886770f861fac3f8883f036501ae0028383071a1dac276810b218e01960028031009204b40e98f4909de415a025c6711e4500e60028031025a074c16980a31226245c7a3892f02a2049c09c82628037001435080310b6e04b40e982d302a62374495893107060e347a389190ed604e405183450a8a006427f4017800a04b41888156802b0014018812d03a614945d58152801700141f3838d0ec61032002c01b000a005c0408f5b0ab23c9c4ac81071e02002c12b864f002a04cc01d8fa50072266469985b10fd6077c505806c8073005c002801b01023c9c4ac864f04ae3d6c2b684ef0ab2041c00586ab00ca267c32f89ab0926167200ac017000a006c78080811e4e256432782571eb61564083830104460054025806501ba0ebc35c84b507ae00e44d589af20e226f4437876501cd019600d8017000a3c0404082571eb615b443180cc8097005c00d800501023c9c4ac8f010c9e095c7ad8559020e197c4d580398b3a1514248401b800a006c35c83af002e0194099803b0072012c2d885c50b7e077c05482350cfe3ccc0c28fa48097125400283af17ae08aa01cc01b092a157c00a80390ec2012c00b8065173a04cc00586d7000a01fc04683af03b201c406f809300d616c42e29081208a058c4cf89a7018a0c1c7878289059203d408f8c5103a901ae00d8005002e0ebc0294065800a006c0468495075e005c04a855f00ca143c2d8822b17ae014a032c01b092a157c01c85af002a1d84002804b00fe02341d780dd0016267c4d387b513020a24437839d023e41da029c0650bf100e600b803f00361ae424a8005075e002c3b282390d420f9411f8d330b621714297855f0e9219340ef8407007237c405d8dda8097006c24a800b002a012c02987610d2620c47d7896309a6103c050908080a71ae400283af0eca24fc11f820f1a65012e00a83dd0016012c2d788e68097006c35c8495000a0ebc00580150eca08fc2d883711f5d006e00d8133002e002c00a804b0dae014c297855f0f421a4c0db4053803600140c8806b001a014c0ce8aef049a2caa035c1f9002e00ec0ec8259161213f2025c01b00160054035804b0d5616cc0ae899f1e1e3eba035c0150036002c0028f1710c63ebc4b189bd081e0644035852d0a6600340ce8fbf16561dfa035c1f9026600543b1800b03b224fc12c87ef0d2620c48818e86803700543b18017001600140528107021a085c01f801b03d6133c36b8265032e191c035804b0d5616cc297855f1d42269432f8693137217b42f387eb0fe23b2c59588430a6a1d54470406b802e3c5c0fc90c30d7616f403a90ad09c214b403540759e2e430c2de86bb03f2158c03a40a5802a1d8c0058005003601fc056852d014a13bc35585b30abe02cc7aa82eb133e197c17781ff1e1e26ac36b89cb01e217c42cf85a30dd6193c3268c51099e3dc2052c0ad0a5a006c00b800b002a3c5c0fc90c30d7616f4006886309c201ac05287ef0d2616bc053406b90c600543b1800b000a085c267806b0fde1a4c2d780cf04d601bc1c189f107ae27042578f13165502b6002807f002e00fc00a87631d9602b402586ab0b6614bc2af8f550a260bac177899f0cbe07fc3da89b91e7a0634595820b07062912056c017007e3b2c00d800b002a3c5c0fc90c30d7616f429388630ac601d405287ef0d26029e1358d4f131102963278017007e1a841f282fb0f6e196c26b8a3100e63ecc0d44075802a1d8c005800500d61fbc34980cf00de0e0c1eb822c80d7005c01f80050d420f9417d87b709ae1a2c012806b0c3621f441d8f94803700543b1800b13f2133200bc00b000a151c03a82d104ae005c099801b075e12544cc81910b62193c08781dd03b215642ce89ab135e26b432f89bd13b23a342f385ed1cde3a5200dc01700ea095c00580050602088c00a86d70036)))) (q (q (ReplayFast.packedGroup 6 0x59a04cc179006502562db80048127001403f800b0216024c2dc86ab0abe0bac10080328127001404980850db2002c35d800d1fd61fb429985b70c9a200c04a8d9701321d140f8803281331b64085902b0e7a129453b8b1c812b3e443f6800b10560254725868f0ee629a42a788551cae06fc7264095800a0b343f6834d07ba243c4b89071020627a41998efc81270014042852d0216012400584a30316024c2dc86ab02ba157c4d382891da60bbc19c8fdc8127001400584a31702042c03f90570ec616dc1ab81df0126212c1ba834e8127001409882cd07ba121c04f40858016406a036c00b127d01ae03e803103a60b340514065927a040c063404b899e0b5417b811d0eae0c6a01ac2fd02e9001e002891d13c2244c41882d3000d005e1eb886f07cd005682483548017001409685b7002e002c3f78015071e00d40408257145e26e47f18f4713da00640b981711e463a1417780090cda11f41634035800a002c3f78015071e005c2db803504ae0b4451786d700fa26e47f18f4702e209bc23c82c2806b00142db801700161fbc3af8015061a008412b8a2f1372197c4f6910f056615b48574015800a002c0358e4b0b5e1fbc3af80170b6e005404080350d261b5c12b8a2f137226ec480898100ae14943c8878b1c8e0f8c1f38347016a0a2a01ac005002e0054040800b00d6392c3f785b7100e28bc4dc865f1aae015c48383e2802b0014005806b0b5e1fbc3af80170b6e04b401a86d7002a151c1f3830104ae0b4423980af16561dda01ac0050062002c03585af0fde1d7c00b85b7025a0dac01a804b145e075c05789bb068e133c496898102a6071c19d82a7104a2824381878b0c9a1994860856d1b55012e00b8256806b001403e80310b5e04b41a981d3059a255c0eb818f1261002e0028017025a002c0dd80050016005c2db801106ba25da005c005002e16dc180800b010200d432f80191aae0e340424035800a002c01f801700da095c1808035135626e40328ecb20c6062c2a285f1030e068485b4019800a197c7f18d5702e2015c2b690ee8017001401a806d025a01f400580930ed60d8c872833f00320e4c350804b048a3b2c62187a68097001401a809321ca005c036807d05a200c412b85b700ca012c4dc81cd054a08642b68de28127001400b806d00fa0b442a380310dae095c18085b7192a25dc2b681df0be20a0404f8913123a41c44f0890f0dea0d1c04e406d806a005c036808d81020b84276890707ee124432481110a0a015a036c03510961a6c7b08005002e0dac01a884b0b6e01b40ef853312360d3a036c005071a005c1b5803510961a6c2db812d01222e4c2b589150073001434287690b9a3b3201ac005002e16dc01a876b00da1b5c18082cf04ae00e4350803f010a01346ab899f134e197c4ec866913723cbc0e58383011a418c765854503be062c77285f10d050236002801704ae0c042db8f131e7a082a042c3e5007e02041808e4b00ae15b435d8029020a138455481430282089c3d94039800a04b4018854703a601f401c80a300961a8400c89171d9624bc0ef90e880db001400b806d010213b44838491009e015c2eb853480db001401a801706d6415a025c005006204b40a9893111f224644e180a31296026a01ac005002e16dc096838d0696243c4b889731dd617dc58b8d5702e605c4093800103fe328c089401b843242fa00bc0050b6e04b40248017071e0824492893d1fc6040c775827d1372420400d87ef0b5e17ac2f4857b1e71006e002817f027a1aec55486d5018e01fc1798277058602e41648be0802f001402485b7025a005c29681df00361d7c3f785af00d617ac4dc89bb1fc627b44c088b702e605bc1c181ff006a0f9c26784ab095e21747eb86650f1601c4393872d104a20a40e8881a806b00142d7835302b6021448380e8803700142db801703be006c025876b0069012e00285b7002e0124096838d02e624f477590810a66051c0254065800a16dc2f585e71e263cf432388431029012e0028049025a16dc1c6817312721ed44878347003601fc350801703be012c0a787ab14da3e12025c0050036012409685b7071a05cc49c87b5121e0d1c3508fe31372005c29687ab0bd5006e002801b002e062c2db81df0a5a0124096806500961dac350803f0dae0b3c0368383073e05cc49e8fe302063bac4ee89b9052642042f885330a6202348318ee50a8a1a0a046c0050d421dac2db8f1316561cfc3ab895b0f4d01b6002801b0b6e005c0ef80650092012c167807f007e1a843b5852d025a01b41eb813912c63d1c14684d3137a25fc4eb88b702de443c0ff8aa9011a418c77287a70a8a20941a3842d1fb6052c33588f2811b00142db85e71e26191c595820b0e3a1232036c005003616dc00b81df00ca012402582cf0dae1a843b5818b068a007c0da81430a8a3b94412806d127a040c4ee82930be21bd2036c005002e14b402485b7025a22dc0b7806d03fe26fc79d807080cb0014024812d006201ec2a382d30d420aac489891d20e227840d988250685006e00285b7002e077c024812d0d36006c4258237071a05cc49c87b50365006e00d8166809700142db812d071a1d8c4a284cc8037042c0328763027d005e00280490b6e04b400d875f0fde16bc035804b0d2602141f38017011a0e0c0b989391fc6) (q (ReplayFast.packedGroup 6 0x540e9805b003201744984019800a00c40968151068e006202ec9190a8e01aa02dc015024e24ac7a38a808073001c00289350c3a08d42d789570fd600965d587948033001c1d18765049e0d041eb82490a8a31ba00ac007002a04ac446800500620f744378973162e255a00ac0071e9a1d942868015074607d41a04015800e0d2c166886504ce0b8c5b48a3c80170374003c0050016009400384ef009a16e4355815d133e434c00280150032002c003804d0b721aac0ae899f1e1e00940088047138e023a00ac0050016005400cc0050016001c02685b90d56057400c838f134e19a481c8032803300140058007009a16e4355815d133e13bc01290d3000a002c003804d0b721aac0ae89a70cd2267c787802517020064002800b000e01342dc86ab02ba267c3da805c8033023c09c800f02e50056003804d0b721aac0ae89a70cd2267c277802521a62ca47684007800a00540058019000e109400883e1071e1d8c098832912e627044b685b112ee14b43f780a48033001400a8019000e011c4b685b112ee14b41c7800b0fde00cc101896b00b605c200cc01512da16c40038025001600640e78693005900660028025050a001a00ac00b002a006446f8007000a00943b190428033001401285470216001c104800b0b6e00cc09282290c9e2b145618ac7091e33ba00ac005000e082402480250136043403f82f32112031a003c0050016001c02b830112ee15b44b6852d0b6200546cb80630102006c01c864f0fde00640f64039800e15b4180805700c6020408282270016084400a80390389018e0028007060215b401285f100ae084400a86d70016365c4b685b112ee14b4168854700fa123c03186930fde029c37989bf13fa275c4b58e851e8e0864267885d18a212c2031c0250a8e002c1ba80430d4207141a785570f560b9200ac005000e15b41808057004a002c16785f1002a1a4c41880630102274c36b80ca80c7009400a88310d261d7c00383010ada17c4167800b0502151c04986f90dae242c4ed89df1f8e103c7e28e8f040d00560028007060215b401285f112ee14b402b800b170200542128e4700c625c40218abb0a8a061a00ac00500162e0400383010ada00942f88057042225b42d889770a5a0a0404a806312e2123c00a40958016073a031c00500bb04c43b18240802b002c25180251576169402186470c9e19342ab8b2b142a1df2003c00b000e017446f8005004a0b3c031883100fe1b5c00586930b6e1fbc04d801503b214b44b589b9137e017c4ee80a702f201b62bb86f0802b001400380630016026c0868025059e20c403f86d70d2600ec02486bb0ab200340bc80d112420bbc4ec801480bb0014005805d03b214b41c680630b6e1fbc04d8d9100b625aa031c0070016060c002800b004a2e043b1805d03b201b41ba85b703be14cc35080630f5600cc12680a280db0014098806c80bb002c2ac807f012a0174019406d87ba27e4194405d800a0804086805c806f3cfc0194007800a0124012800b00f60b44036800d0216151c2db853303be02a43f780ad006e027c48980071fc6365c0cd40ad82162d3c4b48c82814f040c4ee80a6815300142db80250a8e0b440058357039e027c0988913123a23ac7a38dd713c219d4053c2930be21bca049c005004a1a4c418834d0df241ec487406d800a0094036800b0a8e042c168807b1d36140433f8093133a001c04f80372061024e002800b03b21564098838d136200ca030c6931052193446586f880bb00140248060804b0014012813d0ebe01743f7830c80bb001401280210ea21b6400586bb01260174212856d07c21ce439e885d05de0484042c1ff0406044a02ec00501261aec01280210ea21b641c7800b010a003439c873d10ea3dac02e90c3042200140128209027a0e3c3f785cd17e2184c1194085800a0094104809305e6012400580850cda04f43af802103b215642628f3714aa24847878d1707ae0f6c210867f1a59024e35d802500421d4436c809312ee15b44b6852d0e7216c442e8005004a04f41c7800b0fde3a144ff89c1014b25ac0194093800a01f4042866d0d76009401087510db204f43af800b05e6024c39c810b0172248c4db82b2812700141798049004215642628ed30216242c49080d11e1e0b241668d17121a34b41eb81ac80bb0014104803b003a017418182d906160c2405e8b9d03ca078425c8be6810b00140058025027a0a6c0194025800a024c01280a5010a029c2dc8d570cbe3bac4dc89fd000a0c043f78257062a25ac1c182190415029e0128093060222ea052c02501261a941808358810b0094049800b14c63f7a012c0050126002c042852d014a1fb401286d9014e16e46ab865f137225ac53240a7800a0c04040800b00ae109435d800d0422006c1c68743020a093432984a71ac1009600280930016021405287ed0ebe0c040128d570b721aac77589fd0f86365c36c90cd10ba07f400282cd0b72077c29a8225055e0aa41718c92804b1b6418080570d7600344b6873d0e861d4c07f8025000a1b6455385a914d50296005851b000a02140c5852d0126002c2db87f1014a0a0c0e740a5800a1b64180869b00ae1aec4b6873d0e861d4c4418aa701fe17fc7b940a3800a194c086820118462dbc6b080c90efd027615681a68137002c01940938126) (ReplayFast.packedGroup 6 0x1fc02480290a6614c449e8abb04fa00b4327810d0402169406b82ef0be100b60038001005a1ae40f580390ff6084415c801d05aa047405e4039800e00143b2823507360692017c007000a009c35c8765025a0124017855f008a01e4012402f800a009c0bf8009006a00a47f189b90342001c00086a1007e00b435c876513c614b42998531005e08d4118839b0b620ae42f3864d009500be00387eb20ce1fda014c005000e05fc0048027006a1a8401f802d0d721d940968049008600a43fc87fb05ee0ae429989e2805b00041b94029800a009c004812d00920684003800100161d9435c80430fee00fc0f589e30316084439f801d1762318a013c07f00120b44013401585260052013c005000e1d9436b80310d7204b40248547021643cc04f866b122624747f189e100861bcc3a487f6802b3144007c00b000a12b4258838317450026002800102fe012403f800906a216bc3b08f910db2003c0088031120e13b4170852d1a5a1c5432688250bde353c3c74011800a16bc1a881e712ad003e00087eb0fe60872004c0010db200f40008007000a219442590911456009c35c869b022e1d9403f812d009200c40858009127a271450d8073034900260028049005e010a000c005000e002c000806507b600e416780291d36002449a801510621a4c008804d0b6a14bc36b88c3010235cc027805b0fd20b14007806d03be14d401686cf127a1cfc77585590a1d01b60038005001600e403282cf0dae00041ed805b058200a40048e9b126a00543498831118602046b980110a5e024407190851bfa03dc2428c0480b7001c00280390dae00a4008852f0b6a01340048935002a1a4c41882cf12c63d1c26989d70a1e01b47ed402d800a001c0088009126a00040108055070616d402681728023001c01c8029001224d400a869300ca000401684248013001400083db00720b3c098827500220e1c1a6876112e225cc83888310d26040c2fb897f13d210a4050817302e200244634029800e0014005800100ca0f6c01c86b9025a016c49a8257010e00fc047883106a616bc014804d0b6a025402190ff03be360c8428dfc812b0014047835300020f6c01c893d1272040c496906112ad00a6003803f00ca020449a8e4b00020f6c01080570ada08440148055065a0cd468a408f800e00140058065010e020402d800107b600e416786b9004208e41c1808f1e5e24f40818eeb0fd200942ac809381221cfc1388504811f001c35c89351c961a8407e8001004208e43fb80650b9e3b2402b816909ad021e00083db0072074c01888d680f306c44d387eb00d719a4021405b8072000402d801080cb001400380010412012401c806500d624d400a82cf05e6031c03f80ab10621a4c58289670b0a249c803406b800a00e4000827500220d343b0907110621a4c15189e901410196002800700720004096817f126a019400280070d720004031c925026e05da00ac007000200843fb80148073001400580070d720004010813d215e22342ac82750ec225c42628eeb0ada0096516800480371fac021401981b2001200ac29118810006003800b0002097c01c82cf0dae1ae400a803b00320e8c4af81bd048e2ef43f583470b621a4c418801b004a258c4c189db05260b1417684291fb61bc403c807f096e15143a280bf1dd203b439f4025800a0134269840f012e057200dc00b0d261b5c212807f058a258c7a3840f13ae40fc3ca86f10a8a1d1474f9031001a1cc200cc005001600e416786d702620064349883122123c1c4b8810313ba0a4c7ed86f10a8a1d145208e9e80330014003800104be1d9400d85b50032001413f82e88037002c00380010d72005400d8081060215b42e78ec900ae04143a1899704421a2c370907c8037001c002876502621ae4000803900923ebc4b18f47051a275c13987f70085000e20580048003001c01c801b02561a4c418806312be0b3c3f580250002000c003800500161ae412385b112be1fac1d18693025604b42d7879513d23f8c7a3816f052604e41924063800a00e400d812d0b5e442200dc0070d720054350801b12be091c2d8806a80bb001c2dd85c10c35006e01c82cf002a00fc1ee834b00ba001400387650d4204b400d804d0b6a018c035c1df0bf1018e00380050d7209fc0218f670641006e003830101021ae42b68ec900ae391c248801b0422041432780b7161208d424d8c5880bb001c002834b0d421ae40968faf1dae258c7a3838320ca275c11c8f091dbe21da02dc5af07ba239a021c007000a08d411883831fa500e600a8166804f001c2a94015800e005401381bd06d200e43498831118500e60038027111900be0ef8f0c804f00bc1a687610072001409886d7004d00e60028007005e1d841a68131002a01f416683dd064e25c4838810312fe021c177815f10560464216402f800a001c01c82d30262005415e805b0086151436b83dd1de2258c7a3906509a6275c82586650cde3a5443b8327084600ba02dc005007200541ab854707ba04641244039800e0f7400a82bd0072016c531902480b7001c0fd4039800e0b347a686d921221d9435c886504ce0b8c51f8a43001a34a41088499046900660ef893e802b001c0028031002a0b4c00c812b0d2620c402d83a312be00e43f5807d054a151c81f4025800a16bc01289568033))) (q (q (ReplayFast.packedGroup 6 0xc008800901f6004c02685b50d720c04168852f0dae151c00a8693001e31842ac80911a52029c0ef8689127a010a007c007000600040028011002616d400a807d00121b5c1688301009a03ec4cf89a71e1e27643348c51195a03d40074015927e077c00f40138006002c0038005002200244bb9033001a16c42a381df06020b4400f86d700fa265c14085f10d261bcc4ef906f1d3900460008007000a000c00580fb0026020400a804d0b6a1ae4180803f0a5e00642ac8025133e269c3da86691e5e072c00e8383002212d200ec007000a1564026876503163b2c00d81b08033002c0018092802b001c0018005002602044bb90330b9e015c00685b103be0c044af81051a52088434581451565004e003800500060004005800901f600c400a84ef009a16d400c806706020b44336807d2192004c49e89671e5e072c62883128033001468c8015800e000c0058031001225dc819852d001a16c42a381df06020b444af807d0be20a0404f8913123a3d1c4da903d0b4a193c1434009800e000c00480150a5e3a6c7c886b90db20c0481285d106b215643a2864d004a197c28189ab0fa5005600080070012005c3b88e9b03e6005200bc003000204d40f182210275005600380031d92173c786861b001a022407740118002005a004c007000a000400186b90602409412b83590ab215b432684ef009a16d4012899f0cbe34244dc85e70b5e0232001c00500060bcc014810d001201fc05c4009800e008c0048027000700040028007001603ec00486b90022076429680290c9e043400e8545002a248c02f828d137a26ac00185a507061d1451380e6802b0004002800b000e002400a801103b20074279825d005201dc08682010032008c35c803500fe01240bc80d70abe0bbc2988d290e7e1a243ab808a803b002c0008005000e002400881d9005201dc0118aef0c9e080400c802b0a5a03ec00a8b9d0076012406180bf05b6007451580c11d3e1a6417a4019801200440118033001600143a4864d001207640868aef00ee09345b6809d18c500460008007000a008c36b80fb0ab200644918921051a134c4ec8025001a00440168003053e0e0c2d88a2b045601443ff81a6805b0004003800d0ad2158c35c8035002a0024745804b035e00b486c85511b7100460048749127e20a43498010805b001c00080150012158c7528a52805300240194023802a008c483800b000200240ec801505c22e740618aef0065008e00a85590032248c2698025034500662ac8005001201fc04c4015800e005403d800900460bcc0588f290031008e0008007002a008403d831d141200644908f0f09d2053200ac007005a00a47f882d1002a17c417782931e52008a00ac0070002001401680291fe21b5c168854701f600ac34980a7127a03d403d80490de6275c7a3801480570004004884301e500a6003802b0a5a0024085864d0052151c16886d70e9216945018f028053001c005864d005a00ac29686b90216002436c902b1a521d1417780291f221fcc011892300be26f44d585a50a8a3a7c2f74023800a00240248022805b00ac03d8559001a00944d38289005900ae085800903b21564017854705a23a6c49f80390a02001400382d10092042c36b80d105de00d435c867d0cfe1a8c34c804121b20ae41738073005500e63a48060805f002480d402d800a002404c4029800e00043b2884b0235009e79480b080470a84019401f800e00043b281c48023282c3774009800a00442da800922322642004c001000e001400885b5001204b41d183e72232009a008c0070002001400885af001224d409680490c3a007c1048023127a3f8c081827d137200a4179888d0dae01fc79c84d501ae15fc2c182c9020e04342f381eb1e0a28aa014c005000e04b400489350c3a007c011893d04fa01ec1798018804700140038062803f001c00280010c3a00442d78009126a04b487683a31a3e0f9c123812b003e008c0a182350b6217043f5802712723f8c49689b912ae17a40188491208a19344114027800a00040058049053e05bc2678a9280230024000800706c6004401087f7010500460008007211500260028007009205fc004802706a216bc3b08011005a16d435c802f0fd600a403a852d0abe00944cf865f130226e483982fe805f0004002800b005a16d401387610b5e0024349817f00de09ac06783d713d20e0c7f185a7211a2a4a016c005000e004401385af00121a4c0bf80490c3a01fc016852d001a00bc3f581df04d6033c2d8816b13d227c41c18f7500be270417780e10bde160c06b402f800e00140058009004e0044024817f0d261874016800d09c214c429980290d123f2c39c875b0342000400580f5005e195c0dc402f800e000400580f50eda00bc3ed805d07d2084c257402f800e00140a3822a805b001c00287610b5e04b403a80290fd601bc13580cf07ae27a44f883831fc6270402985b10bd226240b7864d03fe01c2014c005000e04b411a804307064412008c001000e001400580270ec216bc1a8800902fe04b4024807b0062255c0088937035624ac3f5838301ea3f8c838822b10de16c41eb8a9302dd009e0038005025a01243b286b9004e00fc0178ecb005216d42af802503be01ac4d34029800a05fc0048027007e00bc83180350a8a3b2c0c5852d0d42) (ReplayFast.packedGroup 3 0x24d444686d70032156404881df008624f47f189dd13723cf42f384df0c8e16042ba82bb11c50066001800f000e001400985af002a16d400b8935009a095c09680790a1d005e004800f000a0e1c02c4015800e000c006800512ee14cc81985b103be005449a814700a900560048005001e000c003838706a2067c47e4013800e1ae2008c13111fd003e00480010006011a006c021001300040018007000a03ec008801700120204006804d0b6a1ae4180852f003215642b78567004a269c32f8669137206bc007801b12d5003e0088032801b000c00380090022005c4bb85cf1d92003418084a11a5100260008007000a)) (q (ReplayFast.packedGroup 2 0x360008009000a005400582690715002e00380050006000400a89770a66002c01b8ed48017001c006800b002600240008005000615b485790330b6200541348285001e25cc2fb8171001200140018084801f00140048011001d00560078005000e000c009800b001a000409685af002a01342da8257002e) (ReplayFast.packedGroup 1 0xe00240018001000a0054134800b0b6a003472589351daa242c210888d0066080c0b8893d0206410404080691e7d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529658 : (runProg 6 (evenMask 217) (s529658,get4 s529658 0) p529658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z993 := (m.upC 19 0 [18, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 3] (by decide))
  have Z998 := (m.upC 19 0 [17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [23, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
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
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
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
  have Z5337 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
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
  have Z5491 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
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
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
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
  have Z5886 := (m.poolC false [53] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [54] [] 0 0 (by decide))
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h21 h34 h40 h44 h55 h76 h106
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := Z989
  have u84 := Z990
  have u85 := (R u21 Z1023 21)
  have u104 := (R u40 Z2030 40)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u98 := (R Z5882 u34 34)
  have u119 := (R Z5887 u55 55)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s529658 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3089,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z729,Z3857,Z729,Z729⟩,⟨Z1500,Z5272,Z1500,Z1500⟩,⟨(R u109 Z2315 109),Z5791,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z221 65),(R u119 Z3255 119),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z967 84),Z4586,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1571,Z5386,Z1571,Z1571⟩,(R u113 Z2510 113)⟩,⟨⟨Z350,Z3329,Z350,Z350⟩,⟨(R u119 Z1175 119),Z4811,(R u119 Z1175 119),(R u119 Z1175 119)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),Z5504,(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,Z2774⟩,⟨⟨(R u76 Z545 76),Z3599,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1340,Z5068,Z1340,Z1340⟩,⟨(R u40 Z2038 40),Z5670,(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z2953⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u109 Z3151 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z764,Z3990,Z764,Z764⟩,⟨Z1518,Z5303,Z1518,Z1518⟩,⟨(R u109 Z2358 109),Z5826,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z271,Z3277,Z271,Z271⟩,⟨(R u84 Z1010 84),Z4726,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1594,Z5415,Z1594,Z1594⟩,(R u113 (R u98 Z2556 98) 113)⟩,⟨⟨(R Z401 u104 104),Z3384,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1256 u17 17),Z4837,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z1809,Z5574,Z1809,Z1809⟩,(R u119 Z2819 119)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z3645,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1379,Z5136,Z1379,Z1379⟩,⟨(R u40 Z2054 40),Z5712,(R u40 Z2054 40),(R u40 Z2054 40)⟩,(R Z2993 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3196,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z802 u12 12),Z4270,(R Z802 u12 12),(R Z802 u12 12)⟩,⟨Z1537,Z5329,Z1537,Z1537⟩,⟨(R u109 Z2423 109),(R Z5851 u106 106),(R u109 Z2423 109),(R u109 Z2423 109)⟩⟩,⟨⟨Z296,Z3294,Z296,Z296⟩,⟨(R u21 (R Z1045 u17 17) 21),Z4774,(R u21 (R Z1045 u17 17) 21),(R u21 (R Z1045 u17 17) 21)⟩,⟨Z1627,Z5453,Z1627,Z1627⟩,(R u113 Z2617 113)⟩,⟨⟨(R u65 Z449 65),Z3430,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1285,Z4865,Z1285,Z1285⟩,⟨(R u109 Z1917 109),Z5624,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u119 Z2838 119)⟩,⟨⟨(R u109 Z663 109),Z3730,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u20 Z1405 20),Z5191,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2232,Z5743,Z2232,Z2232⟩,Z3022⟩⟩,⟨⟨⟨Z141,(R Z3233 u55 55),Z141,Z141⟩,⟨(R u76 Z822 76),(R Z4443 u106 106),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1555,Z5363,Z1555,Z1555⟩,⟨(R (R Z2486 u104 104) u108 108),Z5873,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨Z326,Z3312,Z326,Z326⟩,⟨Z1122,Z4793,Z1122,Z1122⟩,⟨Z1651,Z5480,Z1651,Z1651⟩,(R u119 (R u113 Z2719 113) 119)⟩,⟨⟨(R u76 Z497 76),Z3519,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1320,(R Z4884 u106 106),Z1320,Z1320⟩,⟨(R Z2003 u55 55),Z5644,(R Z2003 u55 55),(R Z2003 u55 55)⟩,(R u49 Z2902 49)⟩,⟨⟨Z702,Z3817,Z702,Z702⟩,⟨(R u21 Z1458 21),Z5224,(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨(R u44 Z2254 44),Z5766,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z3102 u108 108),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z741,Z3875,Z741,Z741⟩,⟨Z1505,Z5282,Z1505,Z1505⟩,⟨(R u109 Z2319 109),Z5804,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3265,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z993 20),Z4630,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1577,Z5391,Z1577,Z1577⟩,(R u113 Z2515 113)⟩,⟨⟨Z355,Z3333,Z355,Z355⟩,⟨(R u84 Z1213 84),(R Z4819 u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1782,Z5513,Z1782,Z1782⟩,Z2779⟩,⟨⟨Z551,Z3604,Z551,Z551⟩,⟨Z1354,Z5077,Z1354,Z1354⟩,⟨(R u40 Z2042 40),Z5682,(R u40 Z2042 40),(R u40 Z2042 40)⟩,Z2965⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3169,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z771,Z4010,Z771,Z771⟩,⟨Z1522,Z5308,Z1522,Z1522⟩,⟨(R Z2381 u106 106),Z5830,(R Z2381 u106 106),(R Z2381 u106 106)⟩⟩,⟨⟨Z276,Z3281,Z276,Z276⟩,⟨(R u84 Z1014 84),Z4755,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1599,Z5435,Z1599,Z1599⟩,(R u49 Z2578 49)⟩,⟨⟨(R Z405 u104 104),Z3390,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R Z1261 u17 17),Z4846,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R Z1815 u97 97),Z5579,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u119 Z2823 119)⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z3688,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1383,Z5147,Z1383,Z1383⟩,⟨(R u109 Z2121 109),Z5721,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2997 u106 106)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3201,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z806,Z4322,Z806,Z806⟩,⟨Z1542,Z5344,Z1542,Z1542⟩,⟨(R u44 (R u40 Z2440 40) 44),Z5856,(R u44 (R u40 Z2440 40) 44),(R u44 (R u40 Z2440 40) 44)⟩⟩,⟨⟨Z300,Z3298,Z300,Z300⟩,⟨Z1076,Z4780,Z1076,Z1076⟩,⟨Z1632,Z5460,Z1632,Z1632⟩,(R u84 Z2669 84)⟩,⟨⟨Z476,Z3454,Z476,Z476⟩,⟨Z1292,Z4870,Z1292,Z1292⟩,⟨(R u98 Z1956 98),Z5629,(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R u40 Z2854 40)⟩,⟨⟨Z673,Z3765,Z673,Z673⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5204,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R Z2236 u108 108),Z5747,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3026⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),(R Z3237 u55 55),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4451,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1559,Z5367,Z1559,Z1559⟩,⟨(R u49 Z2492 49),Z5877,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z333,Z3316,Z333,Z333⟩,⟨(R Z1126 u85 85),Z4797,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨Z1656,Z5486,Z1656,Z1656⟩,Z2750⟩,⟨⟨Z525,Z3525,Z525,Z525⟩,⟨Z1324,Z4891,Z1324,Z1324⟩,⟨(R u119 Z2020 119),Z5649,(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R u113 Z2927 113)⟩,⟨⟨Z710,Z3842,Z710,Z710⟩,⟨Z1476,Z5238,Z1476,Z1476⟩,⟨(R u44 (R Z2265 u12 12) 44),Z5774,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,Z3051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u109 Z3134 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z752,Z3885,Z752,Z752⟩,⟨Z1510,Z5287,Z1510,Z1510⟩,⟨(R u109 Z2323 109),Z5810,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z261,Z3269,Z261,Z261⟩,⟨(R u20 Z1001 20),Z4674,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1584,(R Z5400 u106 106),Z1584,Z1584⟩,Z2522⟩,⟨⟨Z380,Z3341,Z380,Z380⟩,⟨(R u84 Z1220 84),Z4826,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1788,Z5518,Z1788,Z1788⟩,Z2783⟩,⟨⟨(R u76 Z592 76),Z3613,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1363,Z5087,Z1363,Z1363⟩,⟨(R u40 Z2046 40),Z5695,(R u40 Z2046 40),(R u40 Z2046 40)⟩,Z2970⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3176,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z775,Z4030,Z775,Z775⟩,⟨Z1527,Z5315,Z1527,Z1527⟩,⟨(R u109 Z2409 109),Z5834,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z286,Z3285,Z286,Z286⟩,⟨(R u84 Z1018 84),Z4764,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1603,Z5442,Z1603,Z1603⟩,(R Z2600 u55 55)⟩,⟨⟨(R u1 Z420 1),Z3417,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1267,Z4851,Z1267,Z1267⟩,⟨(R u98 Z1847 98),Z5600,(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u119 Z2830 119)⟩,⟨⟨Z639,Z3692,Z639,Z639⟩,⟨Z1387,Z5167,Z1387,Z1387⟩,⟨Z2189,Z5729,Z2189,Z2189⟩,Z3006⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3205,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u76 Z810 76),Z4354,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1547,Z5350,Z1547,Z1547⟩,⟨(R u44 Z2454 44),Z5863,(R u44 Z2454 44),(R u44 Z2454 44)⟩⟩,⟨⟨Z310,Z3303,Z310,Z310⟩,⟨(R u21 Z1086 21),Z4784,(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨Z1636,Z5465,Z1636,Z1636⟩,(R u84 Z2674 84)⟩,⟨⟨(R Z480 u12 12),Z3470,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1298,Z4874,Z1298,Z1298⟩,⟨(R u98 Z1968 98),(R Z5635 u106 106),(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R u119 Z2868 119)⟩,⟨⟨Z685,Z3773,Z685,Z685⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5213,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R Z2240 u108 108),Z5755,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3032⟩⟩,⟨⟨⟨(R u84 Z183 84),(R u119 Z3242 119),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z920 84),Z4494,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1563,Z5371,Z1563,Z1563⟩,⟨(R u49 Z2497 49),Z5883,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z341,Z3320,Z341,Z341⟩,⟨(R u21 Z1132 21),Z4801,(R u21 Z1132 21),(R u21 Z1132 21)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5495,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2756⟩,⟨⟨(R Z535 u12 12),Z3559,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1331,Z4896,Z1331,Z1331⟩,⟨(R Z2025 u104 104),Z5654,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u113 Z2934 113)⟩,⟨⟨Z716,Z3848,Z716,Z716⟩,⟨Z1485,Z5244,Z1485,Z1485⟩,⟨(R u45 Z2297 45),Z5779,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u44 Z3058 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z3143 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z758,Z3891,Z758,Z758⟩,⟨Z1514,Z5298,Z1514,Z1514⟩,⟨(R u109 Z2327 109),(R Z5817 u106 106),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z267,Z3273,Z267,Z267⟩,⟨(R u20 Z1006 20),Z4698,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1590,Z5409,Z1590,Z1590⟩,(R u113 (R u98 Z2551 98) 113)⟩,⟨⟨Z387,Z3376,Z387,Z387⟩,⟨(R u84 Z1227 84),Z4832,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z1797,Z5560,Z1797,Z1797⟩,(R u119 Z2815 119)⟩,⟨⟨(R u76 Z597 76),Z3619,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1373,Z5119,Z1373,Z1373⟩,⟨(R u40 Z2050 40),Z5701,(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z2976⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3189,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z780,Z4234,Z780,Z780⟩,⟨Z1531,Z5322,Z1531,Z1531⟩,⟨(R u109 Z2419 109),(R Z5843 u106 106),(R u109 Z2419 109),(R u109 Z2419 109)⟩⟩,⟨⟨Z292,Z3289,Z292,Z292⟩,⟨(R u84 Z1022 84),Z4769,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1609,Z5449,Z1609,Z1609⟩,(R u119 (R u113 Z2612 113) 119)⟩,⟨⟨(R u65 Z441 65),Z3424,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1277,Z4857,Z1277,Z1277⟩,⟨(R u109 Z1899 109),Z5611,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u119 Z2834 119)⟩,⟨⟨(R u109 Z654 109),Z3725,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1391,Z5181,Z1391,Z1391⟩,⟨Z2209,(R Z5737 u106 106),Z2209,Z2209⟩,Z3018⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3209,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u76 Z814 76),Z4402,(R u76 Z814 76),(R u76 Z814 76)⟩,⟨Z1551,Z5358,Z1551,Z1551⟩,⟨(R (R Z2482 u104 104) u108 108),Z5867,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨Z322,Z3308,Z322,Z322⟩,⟨Z1118,Z4789,Z1118,Z1118⟩,⟨Z1642,Z5472,Z1642,Z1642⟩,(R u119 (R u113 Z2708 113) 119)⟩,⟨⟨Z484,Z3508,Z484,Z484⟩,⟨Z1315,Z4879,Z1315,Z1315⟩,⟨Z1977,Z5640,Z1977,Z1977⟩,Z2877⟩,⟨⟨Z697,Z3811,Z697,Z697⟩,⟨Z1448,Z5217,Z1448,Z1448⟩,⟨(R u44 Z2245 44),Z5762,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3038⟩⟩,⟨⟨⟨Z194,(R u119 Z3248 119),Z194,Z194⟩,⟨Z934,Z4534,Z934,Z934⟩,⟨Z1567,Z5378,Z1567,Z1567⟩,⟨(R u49 (R Z2505 u17 17) 49),Z5890,(R u49 (R Z2505 u17 17) 49),(R u49 (R Z2505 u17 17) 49)⟩⟩,⟨⟨Z346,Z3324,Z346,Z346⟩,⟨(R u119 Z1165 119),Z4805,(R u119 Z1165 119),(R u119 Z1165 119)⟩,⟨(R u98 Z1757 98),Z5500,(R u98 Z1757 98),(R u98 Z1757 98)⟩,Z2760⟩,⟨⟨(R u76 Z539 76),Z3566,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1335,Z4900,Z1335,Z1335⟩,⟨(R u40 Z2034 40),Z5659,(R u40 Z2034 40),(R u40 Z2034 40)⟩,Z2946⟩,⟨⟨Z721,Z3853,Z721,Z721⟩,⟨Z1496,(R Z5261 u106 106),Z1496,Z1496⟩,⟨(R u45 Z2311 45),Z5784,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3099 u108 108),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z730,Z3861,Z730,Z730⟩,⟨Z1501,Z5274,Z1501,Z1501⟩,⟨(R u109 Z2316 109),Z5793,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z225 65),(R u119 Z3257 119),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z968 84),Z4602,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1572,Z5387,Z1572,Z1572⟩,(R u113 Z2511 113)⟩,⟨⟨Z351,Z3330,Z351,Z351⟩,⟨(R Z1176 u85 85),Z4812,(R Z1176 u85 85),(R Z1176 u85 85)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),Z5505,(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,Z2775⟩,⟨⟨(R u76 Z546 76),Z3601,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1341,Z5071,Z1341,Z1341⟩,⟨(R u40 Z2039 40),Z5671,(R u40 Z2039 40),(R u40 Z2039 40)⟩,Z2958⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3153,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z767,Z3995,Z767,Z767⟩,⟨Z1519,Z5304,Z1519,Z1519⟩,⟨(R u109 Z2359 109),Z5827,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z272,Z3278,Z272,Z272⟩,⟨(R u84 Z1011 84),Z4752,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1595,Z5416,Z1595,Z1595⟩,(R u113 (R u98 Z2558 98) 113)⟩,⟨⟨(R Z402 u104 104),Z3385,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R Z1257 u17 17),Z4838,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R Z1812 u97 97),Z5575,(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u119 Z2820 119)⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3647,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1380,Z5140,Z1380,Z1380⟩,⟨(R u40 Z2055 40),Z5713,(R u40 Z2055 40),(R u40 Z2055 40)⟩,Z2994⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3197,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z803 u12 12),Z4274,(R Z803 u12 12),(R Z803 u12 12)⟩,⟨Z1539,Z5331,Z1539,Z1539⟩,⟨(R u109 Z2424 109),Z5853,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z297,Z3295,Z297,Z297⟩,⟨(R u21 (R Z1046 u17 17) 21),Z4775,(R u21 (R Z1046 u17 17) 21),(R u21 (R Z1046 u17 17) 21)⟩,⟨Z1629,Z5455,Z1629,Z1629⟩,(R u84 Z2663 84)⟩,⟨⟨(R u65 Z452 65),Z3443,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1286,Z4866,Z1286,Z1286⟩,⟨(R Z1920 u97 97),Z5626,(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u119 Z2839 119)⟩,⟨⟨(R u109 Z664 109),Z3732,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u20 Z1412 20),Z5193,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2233,Z5744,Z2233,Z2233⟩,Z3023⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3234,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z823,Z4446,Z823,Z823⟩,⟨Z1556,Z5364,Z1556,Z1556⟩,⟨(R (R Z2487 u104 104) u108 108),Z5874,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨Z329,Z3313,Z329,Z329⟩,⟨(R Z1123 u85 85),Z4794,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨Z1652,Z5483,Z1652,Z1652⟩,Z2734⟩,⟨⟨(R u76 Z499 76),Z3521,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1321,(R Z4886 u106 106),Z1321,Z1321⟩,⟨(R u119 Z2015 119),Z5645,(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R u49 Z2908 49)⟩,⟨⟨Z703,Z3823,Z703,Z703⟩,⟨(R u21 Z1464 21),Z5230,(R u21 Z1464 21),(R u21 Z1464 21)⟩,⟨(R u44 Z2256 44),Z5767,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3103 u108 108),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z742,Z3879,Z742,Z742⟩,⟨Z1507,Z5284,Z1507,Z1507⟩,⟨(R u109 Z2320 109),Z5805,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R Z244 u85 85),Z3266,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u20 Z994 20),Z4638,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1579,Z5392,Z1579,Z1579⟩,(R u113 Z2517 113)⟩,⟨⟨(R u40 Z357 40),Z3334,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u84 Z1214 84),Z4820,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z1783,(R Z5514 u106 106),Z1783,Z1783⟩,Z2780⟩,⟨⟨Z554,Z3608,Z554,Z554⟩,⟨Z1355,Z5083,Z1355,Z1355⟩,⟨(R u40 Z2043 40),Z5683,(R u40 Z2043 40),(R u40 Z2043 40)⟩,Z2967⟩⟩,⟨⟨⟨Z35,Z3171,Z35,Z35⟩,⟨Z772,Z4015,Z772,Z772⟩,⟨Z1524,Z5311,Z1524,Z1524⟩,⟨Z2382,Z5831,Z2382,Z2382⟩⟩,⟨⟨Z277,Z3282,Z277,Z277⟩,⟨(R u84 Z1015 84),Z4758,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1600,Z5437,Z1600,Z1600⟩,(R u49 Z2589 49)⟩,⟨⟨Z406,Z3412,Z406,Z406⟩,⟨Z1262,Z4847,Z1262,Z1262⟩,⟨(R Z1817 u97 97),Z5584,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u119 Z2827 119)⟩,⟨⟨Z618,Z3689,Z618,Z618⟩,⟨Z1384,Z5149,Z1384,Z1384⟩,⟨(R u109 Z2122 109),Z5726,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2998 u106 106)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3202,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z807,Z4330,Z807,Z807⟩,⟨Z1544,Z5346,Z1544,Z1544⟩,⟨(R u44 (R u40 Z2446 40) 44),Z5858,(R u44 (R u40 Z2446 40) 44),(R u44 (R u40 Z2446 40) 44)⟩⟩,⟨⟨Z302,Z3300,Z302,Z302⟩,⟨(R u21 Z1080 21),Z4781,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1633,Z5461,Z1633,Z1633⟩,(R u84 Z2670 84)⟩,⟨⟨Z477,Z3456,Z477,Z477⟩,⟨Z1294,Z4871,Z1294,Z1294⟩,⟨(R u98 Z1957 98),Z5631,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u40 Z2856 40)⟩,⟨⟨Z674,Z3767,Z674,Z674⟩,⟨(R u84 Z1429 84),Z5206,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2237 u108 108),Z5748,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3028⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3238,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4458,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1560,Z5368,Z1560,Z1560⟩,⟨(R u49 Z2493 49),Z5879,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z334,Z3317,Z334,Z334⟩,⟨(R Z1127 u85 85),Z4798,(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨Z1657,Z5487,Z1657,Z1657⟩,Z2753⟩,⟨⟨Z531,Z3553,Z531,Z531⟩,⟨Z1326,Z4892,Z1326,Z1326⟩,⟨Z2021,Z5650,Z2021,Z2021⟩,(R u113 Z2928 113)⟩,⟨⟨Z711,Z3843,Z711,Z711⟩,⟨Z1477,Z5239,Z1477,Z1477⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5776,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,Z3052⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R u109 Z3137 109),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z753,Z3887,Z753,Z753⟩,⟨Z1511,Z5288,Z1511,Z1511⟩,⟨(R u109 Z2324 109),Z5811,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z262,Z3270,Z262,Z262⟩,⟨(R u20 Z1003 20),Z4683,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1586,Z5405,Z1586,Z1586⟩,(R u49 Z2527 49)⟩,⟨⟨Z381,Z3372,Z381,Z381⟩,⟨(R u84 Z1221 84),Z4828,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1789,Z5519,Z1789,Z1789⟩,Z2784⟩,⟨⟨(R u76 Z593 76),Z3614,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1368,Z5091,Z1368,Z1368⟩,⟨(R u40 Z2047 40),Z5698,(R u40 Z2047 40),(R u40 Z2047 40)⟩,Z2971⟩⟩,⟨⟨⟨(R Z61 u34 34),Z3181,(R Z61 u34 34),(R Z61 u34 34)⟩,⟨Z776,Z4034,Z776,Z776⟩,⟨Z1528,Z5316,Z1528,Z1528⟩,⟨(R u109 Z2410 109),Z5835,(R u109 Z2410 109),(R u109 Z2410 109)⟩⟩,⟨⟨Z287,Z3286,Z287,Z287⟩,⟨(R u84 Z1019 84),Z4765,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1604,Z5443,Z1604,Z1604⟩,(R u119 (R u113 Z2602 113) 119)⟩,⟨⟨(R u65 Z434 65),Z3418,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1268,Z4854,Z1268,Z1268⟩,⟨(R u98 Z1848 98),Z5602,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u119 Z2831 119)⟩,⟨⟨(R u109 Z648 109),Z3694,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1388,Z5171,Z1388,Z1388⟩,⟨(R u44 Z2197 44),Z5730,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3008⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3206,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z811,Z4358,Z811,Z811⟩,⟨Z1548,Z5352,Z1548,Z1548⟩,⟨(R u40 Z2455 40),Z5864,(R u40 Z2455 40),(R u40 Z2455 40)⟩⟩,⟨⟨Z317,Z3304,Z317,Z317⟩,⟨Z1096,Z4785,Z1096,Z1096⟩,⟨Z1638,(R Z5466 u106 106),Z1638,Z1638⟩,Z2675⟩,⟨⟨(R Z481 u12 12),Z3471,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1307,(R Z4876 u106 106),Z1307,Z1307⟩,⟨(R u98 Z1969 98),(R Z5636 u106 106),(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R u119 Z2870 119)⟩,⟨⟨Z688,Z3774,Z688,Z688⟩,⟨(R u84 Z1438 84),Z5214,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2241,Z5756,Z2241,Z2241⟩,Z3033⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3244,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z922 84),Z4498,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1564,Z5372,Z1564,Z1564⟩,⟨(R u49 Z2499 49),Z5886,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z342,Z3321,Z342,Z342⟩,⟨(R u21 Z1143 21),Z4802,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R u98 Z1750 98),Z5496,(R u98 Z1750 98),(R u98 Z1750 98)⟩,Z2757⟩,⟨⟨(R Z536 u12 12),Z3560,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1332,Z4897,Z1332,Z1332⟩,⟨(R u40 Z2031 40),Z5655,(R u40 Z2031 40),(R u40 Z2031 40)⟩,(R u113 Z2937 113)⟩,⟨⟨Z717,Z3849,Z717,Z717⟩,⟨Z1486,Z5253,Z1486,Z1486⟩,⟨(R u45 Z2301 45),Z5780,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u44 Z3064 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u109 Z3145 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z760,Z3895,Z760,Z760⟩,⟨Z1515,Z5299,Z1515,Z1515⟩,⟨(R u109 Z2328 109),(R Z5820 u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z268,Z3274,Z268,Z268⟩,⟨(R u84 Z1007 84),Z4699,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1591,Z5410,Z1591,Z1591⟩,(R u113 Z2553 113)⟩,⟨⟨Z390,Z3378,Z390,Z390⟩,⟨Z1232,Z4833,Z1232,Z1232⟩,⟨Z1798,Z5561,Z1798,Z1798⟩,(R u119 Z2816 119)⟩,⟨⟨(R u76 Z602 76),Z3620,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1374,Z5121,Z1374,Z1374⟩,⟨(R u40 Z2051 40),Z5708,(R u40 Z2051 40),(R u40 Z2051 40)⟩,Z2979⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3191,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z798 u12 12),Z4255,(R Z798 u12 12),(R Z798 u12 12)⟩,⟨Z1532,Z5323,Z1532,Z1532⟩,⟨(R u109 Z2420 109),(R Z5844 u106 106),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z293,Z3290,Z293,Z293⟩,⟨(R u21 Z1025 21),Z4770,(R u21 Z1025 21),(R u21 Z1025 21)⟩,⟨Z1610,Z5450,Z1610,Z1610⟩,(R u119 (R u113 Z2613 113) 119)⟩,⟨⟨(R u65 Z443 65),Z3425,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1280,Z4858,Z1280,Z1280⟩,⟨(R u109 Z1905 109),Z5612,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u119 Z2835 119)⟩,⟨⟨(R u109 Z657 109),Z3726,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1392,Z5183,Z1392,Z1392⟩,⟨Z2229,Z5739,Z2229,Z2229⟩,Z3019⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3210,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u76 Z816 76),Z4422,(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1552,Z5359,Z1552,Z1552⟩,⟨(R (R Z2483 u104 104) u108 108),Z5868,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨Z323,Z3309,Z323,Z323⟩,⟨Z1119,Z4790,Z1119,Z1119⟩,⟨Z1645,Z5476,Z1645,Z1645⟩,(R u113 Z2712 113)⟩,⟨⟨(R Z485 u12 12),Z3509,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1317,Z4880,Z1317,Z1317⟩,⟨(R u40 Z1978 40),Z5641,(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R Z2892 u104 104)⟩,⟨⟨Z698,Z3813,Z698,Z698⟩,⟨(R u21 Z1449 21),Z5218,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u44 Z2248 44),Z5763,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3041⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3250,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z936,Z4570,Z936,Z936⟩,⟨Z1568,Z5382,Z1568,Z1568⟩,(R u113 Z2506 113)⟩,⟨⟨Z347,Z3325,Z347,Z347⟩,⟨Z1172,Z4808,Z1172,Z1172⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),Z5501,(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,Z2768⟩,⟨⟨(R u76 Z541 76),Z3568,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1336,Z4901,Z1336,Z1336⟩,⟨(R u40 Z2035 40),Z5661,(R u40 Z2035 40),(R u40 Z2035 40)⟩,Z2947⟩,⟨⟨Z722,Z3854,Z722,Z722⟩,⟨(R Z1497 u85 85),Z5263,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R u45 Z2312 45),Z5786,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3100,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z732,Z3866,Z732,Z732⟩,⟨Z1502,Z5275,Z1502,Z1502⟩,⟨(R u109 Z2317 109),(R Z5799 u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3260,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z970 84),Z4610,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1573,Z5388,Z1573,Z1573⟩,(R u113 Z2512 113)⟩,⟨⟨Z352,Z3331,Z352,Z352⟩,⟨(R u20 Z1200 20),Z4813,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z1765,Z5506,Z1765,Z1765⟩,Z2776⟩,⟨⟨(R u76 Z547 76),Z3602,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1344,Z5073,Z1344,Z1344⟩,⟨(R u40 Z2040 40),Z5675,(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z2959⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3158,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z769,Z3998,Z769,Z769⟩,⟨Z1520,Z5305,Z1520,Z1520⟩,⟨(R u109 Z2363 109),Z5828,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z273,Z3279,Z273,Z273⟩,⟨(R u84 Z1012 84),Z4753,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1597,Z5426,Z1597,Z1597⟩,Z2575⟩,⟨⟨(R Z403 u104 104),Z3386,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R Z1259 u17 17),Z4841,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z1813 u97 97),Z5577,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u119 Z2821 119)⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z3649,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1381,Z5144,Z1381,Z1381⟩,⟨(R u40 Z2056 40),Z5717,(R u40 Z2056 40),(R u40 Z2056 40)⟩,(R Z2995 u106 106)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3199,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u76 Z804 76),Z4294,(R u76 Z804 76),(R u76 Z804 76)⟩,⟨Z1540,Z5337,Z1540,Z1540⟩,⟨Z2433,Z5854,Z2433,Z2433⟩⟩,⟨⟨Z298,Z3296,Z298,Z298⟩,⟨(R u21 (R Z1048 u17 17) 21),Z4778,(R u21 (R Z1048 u17 17) 21),(R u21 (R Z1048 u17 17) 21)⟩,⟨Z1630,Z5456,Z1630,Z1630⟩,(R u84 Z2664 84)⟩,⟨⟨Z455,Z3451,Z455,Z455⟩,⟨Z1287,Z4868,Z1287,Z1287⟩,⟨Z1924,Z5627,Z1924,Z1924⟩,Z2840⟩,⟨⟨Z665,Z3738,Z665,Z665⟩,⟨(R u84 Z1422 84),Z5197,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2234,Z5745,Z2234,Z2234⟩,Z3024⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z3235 u55 55),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z827,Z4447,Z827,Z827⟩,⟨Z1557,Z5365,Z1557,Z1557⟩,⟨(R u49 Z2490 49),Z5875,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z330,Z3314,Z330,Z330⟩,⟨(R Z1124 u85 85),Z4795,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z1654,Z5484,Z1654,Z1654⟩,Z2748⟩,⟨⟨(R Z510 u106 106),Z3522,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1322,Z4889,Z1322,Z1322⟩,⟨Z2016,Z5646,Z2016,Z2016⟩,(R u113 Z2921 113)⟩,⟨⟨Z708,Z3826,Z708,Z708⟩,⟨(R u21 Z1465 21),Z5233,(R u21 Z1465 21),(R u21 Z1465 21)⟩,⟨(R u44 Z2263 44),(R Z5770 u106 106),(R u44 Z2263 44),(R u44 Z2263 44)⟩,Z3049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3104 u108 108),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z746,Z3880,Z746,Z746⟩,⟨Z1508,(R Z5285 u106 106),Z1508,Z1508⟩,⟨(R u109 Z2321 109),Z5807,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z247,Z3267,Z247,Z247⟩,⟨(R u20 Z998 20),(R Z4654 u106 106),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1580,Z5393,Z1580,Z1580⟩,(R u113 Z2519 113)⟩,⟨⟨(R u40 Z362 40),Z3335,(R u40 Z362 40),(R u40 Z362 40)⟩,⟨(R u84 Z1215 84),Z4821,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1786,Z5515,Z1786,Z1786⟩,Z2781⟩,⟨⟨Z557,Z3609,Z557,Z557⟩,⟨Z1357,Z5085,Z1357,Z1357⟩,⟨(R u40 Z2044 40),(R Z5688 u106 106),(R u40 Z2044 40),(R u40 Z2044 40)⟩,Z2968⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3173,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z773,(R Z4023 u106 106),Z773,Z773⟩,⟨Z1525,Z5313,Z1525,Z1525⟩,⟨(R u45 Z2395 45),Z5832,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z282,Z3283,Z282,Z282⟩,⟨(R u84 Z1016 84),Z4760,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1601,Z5438,Z1601,Z1601⟩,(R u49 Z2590 49)⟩,⟨⟨(R u1 Z408 1),Z3413,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1264,Z4849,Z1264,Z1264⟩,⟨Z1818,Z5592,Z1818,Z1818⟩,(R u119 Z2828 119)⟩,⟨⟨(R u45 Z622 45),Z3690,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1385,Z5151,Z1385,Z1385⟩,⟨(R (R Z2133 u97 97) u106 106),Z5727,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z2999⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3203,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u76 Z808 76),Z4338,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1545,Z5347,Z1545,Z1545⟩,⟨(R u44 (R u40 Z2452 40) 44),Z5860,(R u44 (R u40 Z2452 40) 44),(R u44 (R u40 Z2452 40) 44)⟩⟩,⟨⟨Z308,Z3301,Z308,Z308⟩,⟨(R u21 Z1084 21),Z4782,(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨Z1634,Z5462,Z1634,Z1634⟩,(R u84 Z2672 84)⟩,⟨⟨Z478,Z3467,Z478,Z478⟩,⟨Z1295,Z4872,Z1295,Z1295⟩,⟨Z1960,(R Z5632 u106 106),Z1960,Z1960⟩,(R Z2862 u55 55)⟩,⟨⟨Z682,Z3769,Z682,Z682⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5209,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R Z2238 u108 108),Z5749,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3029⟩⟩,⟨⟨⟨(R u84 Z179 84),(R u119 Z3239 119),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u20 Z895 20),Z4459,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1561,Z5369,Z1561,Z1561⟩,⟨(R u49 Z2495 49),Z5880,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z335,Z3318,Z335,Z335⟩,⟨Z1128,Z4799,Z1128,Z1128⟩,⟨Z1658,(R Z5491 u106 106),Z1658,Z1658⟩,Z2754⟩,⟨⟨(R Z533 u12 12),Z3555,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1327,Z4894,Z1327,Z1327⟩,⟨(R u119 Z2022 119),Z5651,(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R u113 Z2930 113)⟩,⟨⟨Z714,Z3845,Z714,Z714⟩,⟨Z1479,Z5241,Z1479,Z1479⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5777,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,Z3053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3139 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z755,Z3888,Z755,Z755⟩,⟨Z1512,Z5290,Z1512,Z1512⟩,⟨(R u109 Z2325 109),Z5812,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z264,Z3271,Z264,Z264⟩,⟨(R u20 Z1004 20),Z4694,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1587,Z5406,Z1587,Z1587⟩,(R u113 Z2549 113)⟩,⟨⟨Z382,Z3373,Z382,Z382⟩,⟨(R u84 Z1225 84),Z4830,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1791,(R Z5525 u106 106),Z1791,Z1791⟩,Z2785⟩,⟨⟨(R u76 Z594 76),Z3615,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1370,Z5098,Z1370,Z1370⟩,⟨(R u40 Z2048 40),Z5699,(R u40 Z2048 40),(R u40 Z2048 40)⟩,Z2972⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3185,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z777,Z4170,Z777,Z777⟩,⟨Z1529,Z5318,Z1529,Z1529⟩,⟨(R u109 Z2411 109),Z5836,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z288,Z3287,Z288,Z288⟩,⟨(R u84 Z1020 84),Z4766,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1605,Z5445,Z1605,Z1605⟩,(R u113 Z2603 113)⟩,⟨⟨(R u65 Z437 65),Z3420,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1273,Z4855,Z1273,Z1273⟩,⟨(R (R Z1869 u104 104) u108 108),Z5603,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u119 Z2832 119)⟩,⟨⟨(R u109 Z651 109),Z3696,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1389,(R Z5175 u106 106),Z1389,Z1389⟩,⟨(R u44 Z2198 44),Z5731,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3015⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3207,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z812,Z4359,Z812,Z812⟩,⟨Z1549,(R Z5356 u106 106),Z1549,Z1549⟩,⟨Z2471,Z5865,Z2471,Z2471⟩⟩,⟨⟨Z320,Z3306,Z320,Z320⟩,⟨Z1116,Z4786,Z1116,Z1116⟩,⟨Z1639,Z5468,Z1639,Z1639⟩,Z2681⟩,⟨⟨(R Z482 u12 12),Z3472,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1309,Z4877,Z1309,Z1309⟩,⟨Z1970,Z5638,Z1970,Z1970⟩,(R u119 Z2871 119)⟩,⟨⟨Z692,Z3784,Z692,Z692⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5215 u106 106),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u44 Z2243 44),Z5757,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3035⟩⟩,⟨⟨⟨(R u84 Z186 84),(R u119 Z3245 119),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z923 84),Z4514,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1565,Z5374,Z1565,Z1565⟩,⟨(R u49 Z2500 49),Z5888,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z343,Z3322,Z343,Z343⟩,⟨Z1163,Z4803,Z1163,Z1163⟩,⟨(R u98 Z1751 98),Z5497,(R u98 Z1751 98),(R u98 Z1751 98)⟩,Z2758⟩,⟨⟨(R Z537 u12 12),Z3561,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1333,Z4898,Z1333,Z1333⟩,⟨(R u40 Z2032 40),(R Z5656 u106 106),(R u40 Z2032 40),(R u40 Z2032 40)⟩,(R u113 Z2939 113)⟩,⟨⟨Z718,Z3850,Z718,Z718⟩,⟨(R Z1494 u85 85),Z5254,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u45 Z2304 45),Z5781,(R u45 Z2304 45),(R u45 Z2304 45)⟩,(R u44 Z3066 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 Z3147 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z761,Z3986,Z761,Z761⟩,⟨Z1516,Z5300,Z1516,Z1516⟩,⟨(R u45 Z2339 45),Z5823,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z269,Z3275,Z269,Z269⟩,⟨(R u84 Z1008 84),Z4702,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1592,Z5411,Z1592,Z1592⟩,(R u113 (R u98 Z2554 98) 113)⟩,⟨⟨Z393,Z3380,Z393,Z393⟩,⟨Z1235,Z4835,Z1235,Z1235⟩,⟨Z1799,(R Z5568 u106 106),Z1799,Z1799⟩,(R u119 Z2817 119)⟩,⟨⟨(R u76 Z603 76),Z3642,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1377,Z5122,Z1377,Z1377⟩,⟨(R u40 Z2052 40),Z5709,(R u40 Z2052 40),(R u40 Z2052 40)⟩,Z2983⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3193,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z799 u12 12),Z4258,(R Z799 u12 12),(R Z799 u12 12)⟩,⟨Z1533,Z5325,Z1533,Z1533⟩,⟨(R u109 Z2421 109),(R Z5847 u106 106),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z294,Z3291,Z294,Z294⟩,⟨(R u21 Z1038 21),Z4771,(R u21 Z1038 21),(R u21 Z1038 21)⟩,⟨Z1616,Z5451,Z1616,Z1616⟩,(R u119 (R u113 Z2614 113) 119)⟩,⟨⟨(R u65 Z446 65),Z3427,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1282,Z4862,Z1282,Z1282⟩,⟨(R u109 Z1906 109),Z5619,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u119 Z2836 119)⟩,⟨⟨(R u109 Z659 109),Z3727,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1393,Z5184,Z1393,Z1393⟩,⟨Z2230,Z5740,Z2230,Z2230⟩,Z3020⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3211,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u76 Z820 76),Z4430,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1553,Z5360,Z1553,Z1553⟩,⟨(R Z2484 u108 108),Z5869,(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨Z324,Z3310,Z324,Z324⟩,⟨Z1120,Z4791,Z1120,Z1120⟩,⟨Z1646,Z5477,Z1646,Z1646⟩,(R u113 Z2713 113)⟩,⟨⟨(R u76 Z486 76),Z3512,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1318,Z4881,Z1318,Z1318⟩,⟨(R u40 Z1982 40),Z5642,(R u40 Z1982 40),(R u40 Z1982 40)⟩,Z2893⟩,⟨⟨Z699,Z3814,Z699,Z699⟩,⟨(R u21 Z1452 21),Z5219,(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R u44 Z2250 44),Z5764,(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3044⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R u119 Z3252 119),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u20 Z943 20),Z4574,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1569,Z5384,Z1569,Z1569⟩,(R u113 Z2507 113)⟩,⟨⟨Z348,Z3326,Z348,Z348⟩,⟨(R u119 Z1173 119),Z4809,(R u119 Z1173 119),(R u119 Z1173 119)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),Z5502,(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,Z2770⟩,⟨⟨(R u76 Z542 76),Z3572,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1337,Z4902,Z1337,Z1337⟩,⟨(R u40 Z2036 40),Z5666,(R u40 Z2036 40),(R u40 Z2036 40)⟩,Z2949⟩,⟨⟨Z723,Z3855,Z723,Z723⟩,⟨(R Z1498 u85 85),Z5264,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u109 Z2313 109),Z5788,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3101 u108 108),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z735,Z3868,Z735,Z735⟩,⟨Z1503,(R Z5278 u106 106),Z1503,Z1503⟩,⟨(R u109 Z2318 109),Z5803,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3264,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z988,Z4618,Z988,Z988⟩,⟨Z1576,Z5389,Z1576,Z1576⟩,(R u113 Z2514 113)⟩,⟨⟨Z353,Z3332,Z353,Z353⟩,⟨(R u84 Z1209 84),Z4817,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1772,Z5507,Z1772,Z1772⟩,Z2777⟩,⟨⟨(R u76 Z548 76),Z3603,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1353,Z5075,Z1353,Z1353⟩,⟨(R u40 Z2041 40),Z5679,(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z2962⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3163,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z770,Z4002,Z770,Z770⟩,⟨Z1521,Z5306,Z1521,Z1521⟩,⟨(R u109 Z2364 109),Z5829,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z275,Z3280,Z275,Z275⟩,⟨(R u84 Z1013 84),Z4754,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1598,Z5434,Z1598,Z1598⟩,(R u49 Z2577 49)⟩,⟨⟨(R Z404 u104 104),Z3388,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R Z1260 u17 17),Z4844,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z1814 u97 97),Z5578,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u119 Z2822 119)⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z3651,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1382,Z5145,Z1382,Z1382⟩,⟨Z2107,Z5720,Z2107,Z2107⟩,(R Z2996 u106 106)⟩⟩,⟨⟨⟨Z88,Z3200,Z88,Z88⟩,⟨Z805,Z4318,Z805,Z805⟩,⟨Z1541,Z5341,Z1541,Z1541⟩,⟨Z2435,Z5855,Z2435,Z2435⟩⟩,⟨⟨Z299,Z3297,Z299,Z299⟩,⟨(R u21 (R Z1049 u17 17) 21),Z4779,(R u21 (R Z1049 u17 17) 21),(R u21 (R Z1049 u17 17) 21)⟩,⟨Z1631,Z5459,Z1631,Z1631⟩,(R u84 Z2667 84)⟩,⟨⟨Z459,Z3452,Z459,Z459⟩,⟨Z1288,(R Z4869 u106 106),Z1288,Z1288⟩,⟨(R u40 Z1940 40),Z5628,(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u40 Z2852 40)⟩,⟨⟨Z671,Z3756,Z671,Z671⟩,⟨(R u84 Z1425 84),Z5203,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2235,Z5746,Z2235,Z2235⟩,Z3025⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z3236 u55 55),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4450,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1558,(R Z5366 u106 106),Z1558,Z1558⟩,⟨(R u49 Z2491 49),Z5876,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z332,Z3315,Z332,Z332⟩,⟨(R Z1125 u85 85),Z4796,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨Z1655,Z5485,Z1655,Z1655⟩,Z2749⟩,⟨⟨Z512,Z3524,Z512,Z512⟩,⟨Z1323,Z4890,Z1323,Z1323⟩,⟨(R u119 Z2019 119),Z5648,(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R u113 Z2924 113)⟩,⟨⟨Z709,Z3830,Z709,Z709⟩,⟨Z1474,Z5236,Z1474,Z1474⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z5771 u106 106),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,Z3050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u45 Z3108 45),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z751,Z3881,Z751,Z751⟩,⟨Z1509,Z5286,Z1509,Z1509⟩,⟨(R u109 Z2322 109),Z5808,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z259,Z3268,Z259,Z259⟩,⟨(R u20 Z1000 20),(R Z4663 u106 106),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1581,Z5395,Z1581,Z1581⟩,(R u113 (R Z2521 u97 97) 113)⟩,⟨⟨(R u40 Z368 40),Z3337,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R u84 Z1219 84),Z4823,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1787,Z5516,Z1787,Z1787⟩,Z2782⟩,⟨⟨Z564,Z3610,Z564,Z564⟩,⟨Z1360,Z5086,Z1360,Z1360⟩,⟨(R u40 Z2045 40),(R Z5690 u106 106),(R u40 Z2045 40),(R u40 Z2045 40)⟩,Z2969⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3175,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z774,Z4027,Z774,Z774⟩,⟨Z1526,Z5314,Z1526,Z1526⟩,⟨(R u45 Z2397 45),Z5833,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z283,Z3284,Z283,Z283⟩,⟨(R u84 Z1017 84),Z4763,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1602,Z5439,Z1602,Z1602⟩,(R u49 Z2591 49)⟩,⟨⟨(R u1 Z414 1),Z3415,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1265,Z4850,Z1265,Z1265⟩,⟨(R u44 (R u40 Z1823 40) 44),Z5593,(R u44 (R u40 Z1823 40) 44),(R u44 (R u40 Z1823 40) 44)⟩,(R u119 Z2829 119)⟩,⟨⟨(R u45 Z628 45),Z3691,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1386,Z5166,Z1386,Z1386⟩,⟨(R u44 Z2152 44),Z5728,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3005⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3204,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u76 Z809 76),Z4350,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1546,Z5349,Z1546,Z1546⟩,⟨(R u44 (R u40 Z2453 40) 44),Z5861,(R u44 (R u40 Z2453 40) 44),(R u44 (R u40 Z2453 40) 44)⟩⟩,⟨⟨Z309,Z3302,Z309,Z309⟩,⟨(R u21 Z1085 21),Z4783,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1635,Z5463,Z1635,Z1635⟩,(R u84 Z2673 84)⟩,⟨⟨Z479,Z3469,Z479,Z479⟩,⟨Z1297,Z4873,Z1297,Z1297⟩,⟨(R u98 Z1967 98),(R Z5633 u106 106),(R u98 Z1967 98),(R u98 Z1967 98)⟩,(R u119 Z2867 119)⟩,⟨⟨Z683,Z3771,Z683,Z683⟩,⟨(R u84 Z1435 84),Z5211,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2239 u108 108),(R Z5754 u106 106),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3031⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3241,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u20 Z897 20),Z4474,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1562,Z5370,Z1562,Z1562⟩,⟨(R u49 Z2496 49),Z5881,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z336,Z3319,Z336,Z336⟩,⟨Z1129,Z4800,Z1129,Z1129⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5494,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2755⟩,⟨⟨(R Z534 u12 12),Z3557,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1330,Z4895,Z1330,Z1330⟩,⟨(R u119 Z2023 119),Z5652,(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R u113 Z2933 113)⟩,⟨⟨Z715,Z3847,Z715,Z715⟩,⟨Z1480,Z5242,Z1480,Z1480⟩,⟨(R u44 (R Z2268 u12 12) 44),Z5778,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,(R u44 Z3055 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3141 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z756,Z3889,Z756,Z756⟩,⟨Z1513,(R Z5295 u106 106),Z1513,Z1513⟩,⟨(R u109 Z2326 109),Z5815,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z265,Z3272,Z265,Z265⟩,⟨(R u20 Z1005 20),Z4695,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1589,Z5408,Z1589,Z1589⟩,(R u113 Z2550 113)⟩,⟨⟨Z384,Z3375,Z384,Z384⟩,⟨(R u84 Z1226 84),(R Z4831 u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1796,(R Z5535 u106 106),Z1796,Z1796⟩,Z2786⟩,⟨⟨(R u76 Z596 76),Z3618,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1371,(R Z5108 u106 106),Z1371,Z1371⟩,⟨(R u40 Z2049 40),Z5700,(R u40 Z2049 40),(R u40 Z2049 40)⟩,Z2973⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3188,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z779,Z4194,Z779,Z779⟩,⟨Z1530,Z5319,Z1530,Z1530⟩,⟨(R u109 Z2412 109),Z5837,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z289,Z3288,Z289,Z289⟩,⟨(R u84 Z1021 84),Z4768,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1606,Z5446,Z1606,Z1606⟩,(R u113 Z2604 113)⟩,⟨⟨(R u65 Z440 65),Z3422,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1274,Z4856,Z1274,Z1274⟩,⟨(R u45 Z1873 45),(R Z5610 u106 106),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u119 Z2833 119)⟩,⟨⟨(R u109 Z653 109),Z3701,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1390,Z5180,Z1390,Z1390⟩,⟨(R u44 Z2199 44),(R Z5735 u106 106),(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3016⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3208,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z813,Z4382,Z813,Z813⟩,⟨Z1550,Z5357,Z1550,Z1550⟩,⟨Z2477,Z5866,Z2477,Z2477⟩⟩,⟨⟨Z321,Z3307,Z321,Z321⟩,⟨Z1117,Z4788,Z1117,Z1117⟩,⟨Z1640,Z5470,Z1640,Z1640⟩,(R u49 (R u21 Z2688 21) 49)⟩,⟨⟨(R Z483 u12 12),Z3473,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1314,Z4878,Z1314,Z1314⟩,⟨(R Z1974 u104 104),Z5639,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u119 Z2875 119)⟩,⟨⟨Z696,Z3810,Z696,Z696⟩,⟨Z1447,Z5216,Z1447,Z1447⟩,⟨(R u44 Z2244 44),(R Z5761 u106 106),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3037⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R u119 Z3246 119),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z924 84),(R Z4527 u106 106),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1566,Z5377,Z1566,Z1566⟩,⟨(R u49 Z2502 49),Z5889,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z344,Z3323,Z344,Z344⟩,⟨(R u119 Z1164 119),Z4804,(R u119 Z1164 119),(R u119 Z1164 119)⟩,⟨(R u98 Z1754 98),Z5499,(R u98 Z1754 98),(R u98 Z1754 98)⟩,Z2759⟩,⟨⟨Z538,Z3564,Z538,Z538⟩,⟨Z1334,Z4899,Z1334,Z1334⟩,⟨(R u40 Z2033 40),Z5658,(R u40 Z2033 40),(R u40 Z2033 40)⟩,Z2942⟩,⟨⟨Z719,Z3852,Z719,Z719⟩,⟨(R Z1495 u85 85),Z5260,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u45 Z2305 45),Z5782,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u109 Z3150 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z762,Z3987,Z762,Z762⟩,⟨Z1517,Z5302,Z1517,Z1517⟩,⟨(R u109 Z2357 109),Z5824,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z270,Z3276,Z270,Z270⟩,⟨(R u84 Z1009 84),Z4706,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1593,Z5413,Z1593,Z1593⟩,(R u113 Z2555 113)⟩,⟨⟨Z400,Z3382,Z400,Z400⟩,⟨Z1236,Z4836,Z1236,Z1236⟩,⟨Z1800,(R Z5569 u106 106),Z1800,Z1800⟩,(R u119 Z2818 119)⟩,⟨⟨(R u76 Z612 76),Z3644,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1378,(R Z5131 u106 106),Z1378,Z1378⟩,⟨(R u40 Z2053 40),(R Z5710 u106 106),(R u40 Z2053 40),(R u40 Z2053 40)⟩,Z2985⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3195,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z801,Z4266,Z801,Z801⟩,⟨Z1536,Z5326,Z1536,Z1536⟩,⟨(R u109 Z2422 109),(R Z5850 u106 106),(R u109 Z2422 109),(R u109 Z2422 109)⟩⟩,⟨⟨Z295,Z3293,Z295,Z295⟩,⟨(R u21 (R Z1044 u17 17) 21),Z4773,(R u21 (R Z1044 u17 17) 21),(R u21 (R Z1044 u17 17) 21)⟩,⟨Z1622,Z5452,Z1622,Z1622⟩,(R u113 Z2615 113)⟩,⟨⟨(R u65 Z447 65),Z3428,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1283,Z4863,Z1283,Z1283⟩,⟨(R u109 Z1912 109),Z5622,(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u119 Z2837 119)⟩,⟨⟨(R u109 Z660 109),Z3729,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u20 Z1399 20),Z5189,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2231,Z5741,Z2231,Z2231⟩,Z3021⟩⟩,⟨⟨⟨Z139,Z3218,Z139,Z139⟩,⟨(R u76 Z821 76),Z4434,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1554,Z5361,Z1554,Z1554⟩,⟨(R Z2485 u104 104),Z5870,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨Z325,Z3311,Z325,Z325⟩,⟨Z1121,(R Z4792 u106 106),Z1121,Z1121⟩,⟨Z1648,Z5478,Z1648,Z1648⟩,(R u119 (R u113 Z2718 113) 119)⟩,⟨⟨(R u76 Z488 76),Z3517,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1319,(R Z4883 u106 106),Z1319,Z1319⟩,⟨(R u40 Z1984 40),Z5643,(R u40 Z1984 40),(R u40 Z1984 40)⟩,(R u49 Z2895 49)⟩,⟨⟨Z700,Z3816,Z700,Z700⟩,⟨(R u21 Z1455 21),Z5221,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u44 Z2253 44),Z5765,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3046⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R u119 Z3254 119),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u20 Z945 20),Z4578,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1570,Z5385,Z1570,Z1570⟩,(R u113 Z2508 113)⟩,⟨⟨Z349,Z3328,Z349,Z349⟩,⟨(R u119 Z1174 119),Z4810,(R u119 Z1174 119),(R u119 Z1174 119)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5503,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,Z2772⟩,⟨⟨(R u76 Z544 76),Z3598,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1338,Z5057,Z1338,Z1338⟩,⟨(R u40 Z2037 40),Z5667,(R u40 Z2037 40),(R u40 Z2037 40)⟩,Z2952⟩,⟨⟨Z724,Z3856,Z724,Z724⟩,⟨(R Z1499 u85 85),(R Z5270 u106 106),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u109 Z2314 109),Z5790,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3085⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529658 ok529658)
