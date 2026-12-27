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
private def s529061 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926621089889) (lf 57349) (lf 57349)) (node (lf 52228882882575) (lf 7600833256674315042832) (lf 52228882882575) (lf 52228882882575)) (node (lf 95509714830349899516968988) (lf 9371783759039157452854) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 141302345474209)) (node (node (lf 15944059559947) (lf 3178773) (lf 15944059559947) (lf 15944059559947)) (node (lf 89464347826477860477239304) (lf 9150296715071022415900) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 70922862567457) (lf 1080973869248577608) (lf 70922862567457) (lf 70922862567457)) (lf 139104127639757)) (node (node (lf 18143082831885) (lf 3178841) (lf 18143082831885) (lf 18143082831885)) (node (lf 16174817457) (lf 8855364983772758523934) (lf 16174817457) (lf 16174817457)) (node (lf 7315628109) (lf 1458226) (lf 7315628109) (lf 7315628109)) (lf 112434676557187077582389300)) (node (node (lf 100615985488019) (lf 1008895937198424092) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418967) (lf 8264961095818015064110) (lf 135801968418967) (lf 135801968418967)) (lf 135804653068439) (lf 17114816755))) (node (node (node (lf 1335431) (lf 141304358904033) (lf 1335431) (lf 1335431)) (node (lf 122608365592719) (lf 8264952072126085890064) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808194401632412) (lf 8265105215404137693238) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1876131)) (node (node (lf 86321394720907) (lf 3490079) (lf 86321394720907) (lf 86321394720907)) (node (lf 8560118009300832780424) (lf 8855256896282189807644) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 141300197728417) (lf 9150666036628746534988) (lf 141300197728417) (lf 141300197728417)) (lf 8523669583)) (node (node (lf 792721505079378056) (lf 3195245) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 8929061901273685835922) (lf 6862999537914772619308) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 122609439662223) (lf 113039213253971786519593046)) (node (node (lf 101165808402568) (lf 837769597188259894) (lf 101165808402568) (lf 101165808402568)) (node (lf 12953526455) (lf 8855337970971087274030) (lf 12953526455) (lf 12953526455)) (lf 12691900407449786155080) (lf 141304224768189))) (node (node (node (lf 1105927) (lf 9482761497348356702400) (lf 1105927) (lf 1105927)) (node (lf 10625756967207516209168) (lf 8265042144118633463824) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 69823216705583) (lf 8855364999165921312826) (lf 69823216705583) (lf 69823216705583)) (lf 2007269)) (node (node (lf 1171471) (lf 3277107) (lf 1171471) (lf 1171471)) (node (lf 130304812916909) (lf 8855446047466539712540) (lf 130304812916909) (lf 130304812916909)) (node (lf 47833655336967) (lf 9372026966613175435342) (lf 47833655336967) (lf 47833655336967)) (lf 140753663525096)) (node (node (lf 1220629) (lf 3309941) (lf 1220629) (lf 1220629)) (node (lf 134702322573477) (lf 8265006130714777223212) (lf 134702322573477) (lf 134702322573477)) (lf 6510190665) (lf 140204310323383)) (node (node (lf 33537319477269) (lf 1117004865827602499) (lf 33537319477269) (lf 33537319477269)) (node (lf 138001528627387) (lf 9150593962542034059310) (lf 138001528627387) (lf 138001528627387)) (lf 1728715) (lf 9445872510601273245884))) (node (node (node (lf 9731907717) (lf 3457285) (lf 9731907717) (lf 9731907717)) (node (lf 1368227) (lf 1080943082922999824) (lf 1368227) (lf 1368227)) (node (lf 140200551866551) (lf 9298167925027583557696) (lf 140200551866551) (lf 140200551866551)) (lf 16175145161)) (node (node (lf 96217938927759) (lf 3506497) (lf 96217938927759) (lf 96217938927759)) (node (lf 4228243471) (lf 9297969747952281223198) (lf 4228243471) (lf 4228243471)) (node (lf 1035945575462789254) (lf 9298239994716249522262) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16846315699)) (node (node (lf 47830836371475) (lf 3408255) (lf 47830836371475) (lf 47830836371475)) (node (lf 65425170161715) (lf 1116987273641623596) (lf 65425170161715) (lf 65425170161715)) (lf 16309215443) (lf 136905775554745)) (node (node (lf 103914386137229) (lf 1117024657037197379) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570860085) (lf 918833285667848244) (lf 68723570860085) (lf 68723570860085)) (lf 15101321375) (lf 9445881521099733975230)))) (node (node (node (node (lf 90119) (lf 116061638510497148659695712) (lf 90119) (lf 90119)) (node (lf 105014166282395) (lf 6715398548333900709904) (lf 105014166282395) (lf 105014166282395)) (node (lf 103916399599773) (lf 918834385179476022) (lf 103916399599773) (lf 103916399599773)) (lf 140752589668512)) (node (node (lf 24740957921293) (lf 3293461) (lf 24740957921293) (lf 24740957921293)) (node (lf 1368201) (lf 8264916049926136627228) (lf 1368201) (lf 1368201)) (node (lf 106115691421881) (lf 9150593976835685220424) (lf 106115691421881) (lf 106115691421881)) (lf 139104396091565)) (node (node (lf 2214731789) (lf 3293529) (lf 2214731789) (lf 2214731789)) (node (lf 11289668611578937106450) (lf 9371909846634584522782) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 13758980237) (lf 1933420) (lf 13758980237) (lf 13758980237)) (lf 139104933028083)) (node (node (lf 7896026205551422750854) (lf 918828887084392492) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135801968320663) (lf 9150422825756193669166) (lf 135801968320663) (lf 135801968320663)) (lf 1108007568553951382) (lf 16846250171))) (node (node (node (lf 729663413244969092) (lf 141304224751809) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 8191210140077751713934) (lf 7896026197850478526480) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356244535) (lf 9371909859828724056118) (lf 35738356244535) (lf 35738356244535)) (lf 1990891)) (node (node (lf 112711552835723) (lf 3293473) (lf 112711552835723) (lf 112711552835723)) (node (lf 163830319906826) (lf 9371810766343270563868) (lf 163830319906826) (lf 163830319906826)) (node (lf 9445602263833815416992) (lf 963883575726997582) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1648386740367179854)) (node (node (lf 3422724115) (lf 3342701) (lf 3422724115) (lf 3422724115)) (node (lf 64325524299827) (lf 819749695819005996) (lf 64325524299827) (lf 64325524299827)) (lf 122059683872910) (lf 113039213253971785714155574)) (node (node (lf 10537361555) (lf 1080963977066709046) (lf 10537361555) (lf 10537361555)) (node (lf 16711622837) (lf 9371864819434403758126) (lf 16711622837) (lf 16711622837)) (lf 1549304248956272712) (lf 141304224719085))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 12953329823) (lf 7896125277042280857616) (lf 12953329823) (lf 12953329823)) (node (lf 96114251527134608856891438) (lf 9372026955618059157562) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 843847)) (node (node (lf 81604190059559036492267526) (lf 3473717) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130303739076749) (lf 7084324430306089467934) (lf 130303739076749) (lf 130303739076749)) (node (lf 98531217821732469624815622) (lf 1117010363385823316) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1153054011597586608)) (node (node (lf 10182981059645553156114) (lf 3228023) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 134702591025301) (lf 9371810775139363586092) (lf 134702591025301) (lf 134702591025301)) (lf 6510190609) (lf 9372063017957968232630)) (node (node (lf 85837127537679366701088780) (lf 123156241842260) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138001528610995) (lf 9372062977818008420398) (lf 138001528610995) (lf 138001528610995)) (lf 2056347) (lf 8658083903))) (node (node (node (lf 1646729) (lf 3178765) (lf 1646729) (lf 1646729)) (node (lf 12148121765) (lf 8855401004873196158992) (lf 12148121765) (lf 12148121765)) (node (lf 140200551833759) (lf 9372062987713613070400) (lf 140200551833759) (lf 140200551833759)) (lf 15906726091)) (node (node (lf 113810124955787) (lf 3211591) (lf 113810124955787) (lf 113810124955787)) (node (lf 96768768655502) (lf 8855256897381701435422) (lf 96768768655502) (lf 96768768655502)) (node (lf 15638012103) (lf 9150666047623862812768) (lf 15638012103) (lf 15638012103)) (lf 66528306159701)) (node (node (lf 10256777031044682629126) (lf 3277185) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 93696104730989123407757334) (lf 9150593961442522431532) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7852499029) (lf 141303956283577)) (node (node (lf 6936696433977169445004) (lf 6862891436130552741904) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738221977645) (lf 8855364995867386429492) (lf 35738221977645) (lf 35738221977645)) (lf 17114587343) (lf 2105473)))) (node (node (node (node (lf 548875) (lf 116061638501487749844697152) (lf 548875) (lf 548875)) (node (lf 105014166282383) (lf 7527055287578597376016) (lf 105014166282383) (lf 105014166282383)) (node (lf 139101174472885) (lf 7896134305132256542774) (lf 139101174472885) (lf 139101174472885)) (lf 827459)) (node (node (lf 42333143932933) (lf 3227927) (lf 42333143932933) (lf 42333143932933)) (node (lf 1351817) (lf 7600842270470639566876) (lf 1351817) (lf 1351817)) (node (lf 106115691389089) (lf 9372026963314640552008) (lf 106115691389089) (lf 106115691389089)) (lf 9298240007368016167084)) (node (node (lf 97316511015053) (lf 3514795) (lf 97316511015053) (lf 97316511015053)) (node (lf 11289920815357227327506) (lf 9298239963929923944478) (lf 11289920815357227327506) (lf 11289920815357227327506)) (lf 1062970472097464460) (lf 9298276040563618513076)) (node (node (lf 10805764233) (lf 837765199141748782) (lf 10805764233) (lf 10805764233)) (node (lf 9076626847213796245654) (lf 7896071250339426730030) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8120885333) (lf 70926889558125))) (node (node (node (lf 1409392645) (lf 141303956250817) (lf 1409392645) (lf 1409392645)) (node (lf 53328528793629) (lf 7600923328666862616592) (lf 53328528793629) (lf 53328528793629)) (node (lf 35738356211759) (lf 9371954895824997842998) (lf 35738356211759) (lf 35738356211759)) (lf 1876069)) (node (node (lf 112710479093893) (lf 3244331) (lf 112710479093893) (lf 112710479093893)) (node (lf 1417261) (lf 8855355975473992138780) (lf 1417261) (lf 1417261)) (node (lf 15369576581) (lf 8265105228598277226574) (lf 15369576581) (lf 15369576581)) (lf 1648386739695894574)) (node (node (lf 12013707411) (lf 3260783) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593222676) (lf 9150404810258172526636) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 7583948877) (lf 136905775538359)) (node (node (lf 10671579275) (lf 927847081589628992) (lf 10671579275) (lf 10671579275)) (node (lf 1531963) (lf 8855364992568851546158) (lf 1531963) (lf 1531963)) (lf 1810643) (lf 141304224522429))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 10805813393) (lf 927820693713305616) (lf 10805813393) (lf 10805813393)) (node (lf 106115691405495) (lf 8855355995265201438784) (lf 106115691405495) (lf 106115691405495)) (lf 16577781959)) (node (node (lf 81605370723245044590043142) (lf 3309885) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1062946280693858444) (lf 7600842271570151194654) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 113812943986823) (lf 1117024657037197396) (lf 113812943986823) (lf 113812943986823)) (lf 7986896947)) (node (node (lf 10537312403) (lf 3342711) (lf 10537312403) (lf 10537312403)) (node (lf 134702322458773) (lf 9371864818334892130348) (lf 134702322458773) (lf 134702322458773)) (lf 7583899665) (lf 2039929)) (node (node (lf 86322065875085) (lf 1080981569252753494) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126003273486450842) (lf 7896026217641687826484) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 15101304989) (lf 141304358985919))) (node (node (node (lf 122891) (lf 3293453) (lf 122891) (lf 122891)) (node (lf 11745419399) (lf 9371954874934276915216) (lf 11745419399) (lf 11745419399)) (node (lf 9371810785588751548574) (lf 8265060189303468556360) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 68726792429613)) (node (node (lf 113811198828687) (lf 3342663) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702701) (lf 7600959365160463040542) (lf 11879702701) (lf 11879702701)) (node (lf 13893214411) (lf 9372063005305799114848) (lf 13893214411) (lf 13893214411)) (lf 68727597867061)) (node (node (lf 84023517546408279781031942) (lf 900809545336029200) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091735) (lf 9372026947921477763116) (lf 105015777091735) (lf 105015777091735)) (lf 5839052823) (lf 1121531563521933496)) (node (node (lf 8117414155484147122316) (lf 9150287701274697891856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723839311917) (lf 8855401024664405458996) (lf 68723839311917) (lf 68723839311917)) (lf 1843297) (lf 70927023808577)))) (node (node (node (node (lf 1204357) (lf 141304359002305) (lf 1204357) (lf 1204357)) (node (lf 105014032031887) (lf 6715425569931664982032) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905971869) (lf 1008906378532257846) (lf 139100905971869) (lf 139100905971869)) (lf 1594336947097862210)) (node (node (lf 81000834017446539126980612) (lf 3375389) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1908913) (lf 810733700471226396) (lf 1908913) (lf 1908913)) (node (lf 141300197744801) (lf 1080976068271833164) (lf 141300197744801) (lf 141300197744801)) (lf 9298240007367613317292)) (node (node (lf 97317584773261) (lf 3260771) (lf 97317584773261) (lf 97317584773261)) (node (lf 6863008549520194945170) (lf 7600842279266732589100) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 778319) (lf 1135043461982748852)) (node (node (lf 828750302433935496) (lf 1080959579020197934) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 4362543159) (lf 9298023799943902789678) (lf 4362543159) (lf 4362543159)) (lf 6510256201) (lf 114852675792889672658288700))) (node (node (node (lf 1155205) (lf 9482770506747171700928) (lf 1155205) (lf 1155205)) (node (lf 10625612834976808796176) (lf 9371810759746200797200) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 69823350956079) (lf 8265006138411358617658) (lf 69823350956079) (lf 69823350956079)) (lf 1908965)) (node (node (lf 7527046280383705464964) (lf 3375405) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7315234829) (lf 1008892084881096732) (lf 7315234829) (lf 7315234829)) (node (lf 125358017413252) (lf 8855446074954330406990) (lf 125358017413252) (lf 125358017413252)) (lf 1056881)) (node (node (lf 14161207443) (lf 3178869) (lf 14161207443) (lf 14161207443)) (node (lf 103915996995749) (lf 7527136367765052981292) (lf 103915996995749) (lf 103915996995749)) (lf 5302198289) (lf 136905775308983)) (node (node (lf 6862900449933387776138) (lf 927851485340483656) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228341811) (lf 8265105211006091182126) (lf 4228341811) (lf 4228341811)) (lf 1827027) (lf 9445872513900345131196))) (node (node (node (lf 1140924421) (lf 3350935) (lf 1140924421) (lf 1140924421)) (node (lf 15101075617) (lf 9150512881256066826256) (lf 15101075617) (lf 15101075617)) (node (lf 106115691307167) (lf 9150512907644345892928) (lf 106115691307167) (lf 106115691307167)) (lf 16175145189)) (node (node (lf 113809185431691) (lf 3277119) (lf 113809185431691) (lf 113809185431691)) (node (lf 401455) (lf 9150368773764572102686) (lf 401455) (lf 401455)) (node (lf 118211393151111) (lf 9150593984532266614870) (lf 118211393151111) (lf 118211393151111)) (lf 16443662515)) (node (node (lf 12147990677) (lf 3416479) (lf 12147990677) (lf 12147990677)) (node (lf 9002839869819446395028) (lf 8855364991469339918380) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 12396716463577138528272) (lf 8658034805)) (node (node (lf 103914654638229) (lf 1117015860944044099) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738222026797) (lf 8264979113515059462196) (lf 35738222026797) (lf 35738222026797)) (lf 1826911) (lf 140204578889919))) (node (node (node (lf 10403045515) (lf 3244303) (lf 10403045515) (lf 10403045515)) (node (lf 303113) (lf 9298275985030361579536) (lf 303113) (lf 303113)) (node (lf 1581121) (lf 927851480038883400) (lf 1581121) (lf 1581121)) (lf 13429788193594314162220)) (node (node (lf 7600842271574581174410) (lf 3244369) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12953460909) (lf 8855355976573503766558) (lf 12953460909) (lf 12953460909)) (node (lf 13893197963) (lf 1163278) (lf 13893197963) (lf 13893197963)) (lf 68727329300533)) (node (node (lf 12282224791) (lf 79170474893328) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841239) (lf 7527091332868290822190) (lf 105015642841239) (lf 105015642841239)) (lf 118211661586583) (lf 8523833403)) (node (node (lf 34636831121431) (lf 9150296708473952649232) (lf 34636831121431) (lf 34636831121431)) (node (lf 68723570745373) (lf 9298167918430513791028) (lf 68723570745373) (lf 68723570745373)) (lf 794657) (lf 70926889590881))))) (node (node (node (node (node (lf 90117) (lf 70926621089857) (lf 90117) (lf 90117)) (node (lf 86441664369572614550798350) (lf 7895981161854204739600) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 103916399665325) (lf 7896071254737473241142) (lf 103916399665325) (lf 103916399665325)) (lf 140752589668572)) (node (node (lf 15944059559941) (lf 3195157) (lf 15944059559941) (lf 15944059559941)) (node (lf 1368229) (lf 9371657643955939688476) (lf 1368229) (lf 1368229)) (node (lf 96716463925156082222497824) (lf 8265105225299742343240) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 130307900154029)) (node (node (lf 1140973581) (lf 3211609) (lf 1140973581) (lf 1140973581)) (node (lf 16174686353) (lf 9298086841542593069086) (lf 16174686353) (lf 16174686353)) (node (lf 7315496973) (lf 1540156) (lf 7315496973) (lf 7315496973)) (lf 112434676557187077582258228)) (node (node (lf 118208171532435) (lf 1116978477548462108) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015642742935) (lf 8855256906177794457646) (lf 105015642742935) (lf 105015642742935)) (lf 135804116066455) (lf 17114816747))) (node (node (node (lf 1204363) (lf 141304358772929) (lf 1204363) (lf 1204363)) (node (lf 8191075032088930599054) (lf 9150395787665754980368) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9298010295745849426076) (lf 8855401025763917086774) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1925351)) (node (node (lf 95117487743115) (lf 3178785) (lf 95117487743115) (lf 95117487743115)) (node (lf 3959808045) (lf 9150404801462079504412) (lf 3959808045) (lf 3959808045)) (node (lf 141300197630113) (lf 9298239989218691383372) (lf 141300197630113) (lf 141300197630113)) (lf 8523669551)) (node (node (lf 792721505079361672) (lf 3244397) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1482805) (lf 7084360466799689891884) (lf 1482805) (lf 1482805)) (lf 122059683872966) (lf 113039213253971786519593014)) (node (node (lf 101165808386184) (lf 100061195821110) (lf 101165808386184) (lf 101165808386184)) (node (lf 1515703) (lf 9371846805035894243374) (lf 1515703) (lf 1515703)) (lf 1549291054145634376) (lf 139105067245805))) (node (node (node (lf 1543626759) (lf 3162371) (lf 1543626759) (lf 1543626759)) (node (lf 10805829789) (lf 8855337954478412857360) (lf 10805829789) (lf 10805829789)) (node (lf 69823216672815) (lf 1008908577555513402) (lf 69823216672815) (lf 69823216672815)) (lf 1876133)) (node (node (lf 25840603766799) (lf 3309875) (lf 25840603766799) (lf 25840603766799)) (node (lf 130304007577741) (lf 9150593952646429409308) (lf 130304007577741) (lf 130304007577741)) (node (lf 98531217821735768226848834) (lf 9298276019115222040654) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 132506990739632)) (node (node (lf 46732801187861) (lf 3342709) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322573461) (lf 8855301941074556616748) (lf 134702322573461) (lf 134702322573461)) (lf 7583932489) (lf 140204310192311)) (node (node (lf 33537319477261) (lf 1008919577168183374) (lf 33537319477261) (lf 33537319477261)) (node (lf 103916399648923) (lf 9371954891426951331886) (lf 103916399648923) (lf 103916399648923)) (lf 2056403) (lf 2089087))) (node (node (node (lf 13490004101) (lf 3482023) (lf 13490004101) (lf 13490004101)) (node (lf 1466531) (lf 1116971880478834704) (lf 1466531) (lf 1466531)) (node (lf 105015911243935) (lf 9371954901322555981888) (lf 105015911243935) (lf 105015911243935)) (lf 16712016073)) (node (node (lf 113810124972175) (lf 3522881) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015240155279) (lf 7600878300367170224158) (lf 105015240155279) (lf 105015240155279)) (node (lf 1035945575865442438) (lf 9372026971011221946454) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16309182643)) (node (node (lf 30238650327047) (lf 3178881) (lf 30238650327047) (lf 30238650327047)) (node (lf 30239992635415) (lf 8855401020266358947884) (lf 30239992635415) (lf 30239992635415)) (lf 14430134419) (lf 141303956300009)) (node (node (lf 121506572181645) (lf 1144046257687216240) (lf 121506572181645) (lf 121506572181645)) (node (lf 33539064438813) (lf 8855355988668131672116) (lf 33539064438813) (lf 33539064438813)) (lf 14967038159) (lf 1153061709118423230)))) (node (node (node (node (lf 155655) (lf 116061638510497148659564608) (lf 155655) (lf 155655)) (node (lf 88521357582479) (lf 6862972500923845558288) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100906021037) (lf 7896125297933001785398) (lf 139100906021037) (lf 139100906021037)) (lf 140752589652128)) (node (node (lf 42333143965709) (lf 3326229) (lf 42333143965709) (lf 42333143965709)) (node (lf 1908903) (lf 8855211860285916020764) (lf 1908903) (lf 1908903)) (node (lf 106115691421873) (lf 9298167929425630068808) (lf 106115691421873) (lf 106115691421873)) (lf 132507057627309)) (node (node (lf 3288473613) (lf 3342681) (lf 3288473613) (lf 3288473613)) (node (lf 11289920815357227335731) (lf 8855446048566051340318) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 15906611405) (lf 1998964) (lf 15906611405) (lf 15906611405)) (lf 139104933028069)) (node (node (lf 10805764245) (lf 1008900885470511148) (lf 10805764245) (lf 10805764245)) (node (lf 7010591510958326464662) (lf 9371783754641110941742) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1108003719927611542) (lf 9372081034555501134010))) (node (node (node (lf 1089541) (lf 141304224686305) (lf 1089541) (lf 1089541)) (node (lf 1318945) (lf 8264961079325340647440) (lf 1318945) (lf 1318945)) (node (lf 35738356244527) (lf 8855446061760190873654) (lf 35738356244527) (lf 35738356244527)) (lf 1925283)) (node (node (lf 112709673787525) (lf 3408169) (lf 112709673787525) (lf 112709673787525)) (node (lf 1342104577880981514) (lf 8855337961075482624028) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 581699) (lf 1080977167783460942) (lf 581699) (lf 581699)) (lf 1648386740367179822)) (node (node (lf 3422740499) (lf 3162479) (lf 3422740499) (lf 3422740499)) (node (lf 64324987412501) (lf 7896026213243641315372) (lf 64324987412501) (lf 64324987412501)) (lf 122059683840142) (lf 113039213249465437307715638)) (node (node (lf 10537361547) (lf 900822190994817082) (lf 10537361547) (lf 10537361547)) (node (lf 1581241) (lf 927837186387722286) (lf 1581241) (lf 1581241)) (lf 1549304248956256328) (lf 141304224719069))) (node (node (node (lf 13355786375) (lf 3227907) (lf 13355786375) (lf 13355786375)) (node (lf 15100813471) (lf 8265060158517142978576) (lf 15100813471) (lf 15100813471)) (node (lf 96114251527134608856891422) (lf 7527172407557188288576) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 7986798663)) (node (node (lf 81605370651179753903570950) (lf 3359031) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130304812884109) (lf 9150359766565317345310) (lf 130304812884109) (lf 130304812884109)) (node (lf 98531217821735768159698950) (lf 1135024762163740756) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1990771)) (node (node (lf 10182981059645083369476) (lf 3252619) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103915996881045) (lf 7896125292435443646508) (lf 103915996881045) (lf 103915996881045)) (lf 7583932433) (lf 9150697582724241866934)) (node (node (lf 85837127663781805736230924) (lf 131952334995540) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1126004373065261234) (lf 9372080992216517935150) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 9224371956932425629850) (lf 8523800639))) (node (node (node (lf 1138699) (lf 3195149) (lf 1138699) (lf 1138699)) (node (lf 12148056197) (lf 8855446040869469945872) (lf 12148056197) (lf 12148056197)) (node (lf 140200551768223) (lf 7600977402648716738632) (lf 140200551768223) (lf 140200551768223)) (lf 137454793089226)) (node (node (lf 113811198697611) (lf 3227975) (lf 113811198697611) (lf 113811198697611)) (node (lf 104465417232526) (lf 9150422816960100646942) (lf 104465417232526) (lf 104465417232526)) (node (lf 13490512009) (lf 9298240000213807661152) (lf 13490512009) (lf 13490512009)) (lf 68727329415253)) (node (node (lf 10256777044239291965458) (lf 3342721) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 105015777091763) (lf 9298167914032467279916) (lf 105015777091763) (lf 105015777091763)) (lf 7852433429) (lf 1153058410315284712)) (node (node (lf 8117288054694580748428) (lf 7379400270195359711248) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738221977629) (lf 9150512901047276126260) (lf 35738221977629) (lf 35738221977629)) (lf 14966972575) (lf 70927023841393)))) (node (node (node (node (lf 9518817189505810874372) (lf 141304359002361) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 122606352326799) (lf 7600842263873569800208) (lf 122606352326799) (lf 122606352326799)) (node (lf 139101174472877) (lf 8855364996966898057270) (lf 139101174472877) (lf 139101174472877)) (lf 942183)) (node (node (lf 42334217805837) (lf 3277079) (lf 42334217805837) (lf 42334217805837)) (node (lf 1908901) (lf 8264925057125391384604) (lf 1908901) (lf 1908901)) (node (lf 141300197744825) (lf 7896134317226884448332) (lf 141300197744825) (lf 141300197744825)) (lf 8855504637150434525356)) (node (node (lf 88520417992841) (lf 3162467) (lf 88520417992841) (lf 88520417992841)) (node (lf 102816619602099) (lf 9372026940224896368670) (lf 102816619602099) (lf 102816619602099)) (lf 1695823) (lf 1135043461982863540)) (node (node (lf 12416458903) (lf 918829992434565166) (lf 12416458903) (lf 12416458903)) (node (lf 9076653869361651826838) (lf 8265006131814288850990) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6510272585) (lf 70926889558077))) (node (node (node (lf 9592469058911473827845) (lf 141303956119745) (lf 9592469058911473827845) (lf 9592469058911473827845)) (node (lf 35736342749201) (lf 864770298930003984) (lf 35736342749201) (lf 35736342749201)) (node (lf 35738356211743) (lf 9150666024534118629430) (lf 35738356211743) (lf 35738356211743)) (lf 7852630117)) (node (node (lf 112711552966797) (lf 3260715) (lf 112711552966797) (lf 112711552966797)) (node (lf 7315267629) (lf 9150503880653881835548) (lf 7315267629) (lf 7315267629)) (node (lf 15369609349) (lf 8855401038958056620110) (lf 15369609349) (lf 15369609349)) (lf 1974385)) (node (node (lf 14161191059) (lf 3285391) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447603) (lf 837764094328520748) (lf 103916265447603) (lf 103916265447603)) (lf 5302231057) (lf 140204444672231)) (node (node (lf 12550660251) (lf 105558753960000) (lf 12550660251) (lf 12550660251)) (node (lf 34638710399027) (lf 9150512897748741242926) (lf 34638710399027) (lf 34638710399027)) (lf 1810635) (lf 139104664527069))) (node (node (node (lf 13355901063) (lf 3293443) (lf 13355901063) (lf 13355901063)) (node (lf 15100813469) (lf 7896134284241535614992) (lf 15100813469) (lf 15100813469)) (node (lf 140200686117051) (lf 7896134310629814681664) (lf 140200686117051) (lf 140200686117051)) (lf 16577781927)) (node (node (lf 81605370723245044522893318) (lf 3326269) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1062952877965025420) (lf 7895990176750040891422) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 127008023060679) (lf 1144046255204073556) (lf 127008023060679) (lf 127008023060679)) (lf 16577896691)) (node (node (lf 12147925139) (lf 3187075) (lf 12147925139) (lf 12147925139)) (node (lf 6936804533563976614036) (lf 927836086876094508) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7584096273) (lf 70926621139061)) (node (node (lf 103914386186389) (lf 1117010363385823299) (lf 103914386186389) (lf 103914386186389)) (node (lf 1126004372998078618) (lf 8264961099116549947444) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16980353229) (lf 141304358953183))) (node (node (node (lf 9597722763) (lf 3326221) (lf 9597722763) (lf 9597722763)) (node (lf 15503581351) (lf 9150666003643397701648) (lf 15503581351) (lf 15503581351)) (node (lf 9371810785588751483038) (lf 8855355999663247949896) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 13429788193594314358860)) (node (node (lf 6420178585566483398790) (lf 3375437) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12953460911) (lf 8265042151815214858270) (lf 12953460911) (lf 12953460911)) (node (lf 15772262603) (lf 9372081019704308629600) (lf 15772262603) (lf 15772262603)) (lf 66528306045013)) (node (node (lf 10671546515) (lf 918813493921603600) (lf 10671546515) (lf 10671546515)) (node (lf 135802505339063) (lf 9298276000423524368428) (lf 135802505339063) (lf 135802505339063)) (lf 7986667543) (lf 1153058410315186360)) (node (node (lf 8117414157133615890572) (lf 6420178585559972954128) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723839311901) (lf 9298122882434240004148) (lf 68723839311901) (lf 68723839311901)) (lf 794719) (lf 70927023743073)))) (node (node (node (node (lf 1335429) (lf 141304358969585) (lf 1335429) (lf 1335429)) (node (lf 105014031999119) (lf 7527082309176361648144) (lf 105014031999119) (lf 105014031999119)) (node (lf 7084401006900703232156) (lf 1080963973643927606) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1892581)) (node (node (lf 81000834017453136398098442) (lf 3391773) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1515657) (lf 8264952078723155656732) (lf 1515657) (lf 1515657)) (node (lf 141300197728441) (lf 1117004865827668044) (lf 141300197728441) (lf 141300197728441)) (lf 8523751503)) (node (node (lf 720655664502898824) (lf 3309923) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8929061901273753084066) (lf 8264925065921484406828) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 647183) (lf 2023543)) (node (node (lf 87970997764232) (lf 1144009973803499566) (lf 87970997764232) (lf 87970997764232)) (node (lf 8120639543) (lf 9371810776238875213870) (lf 8120639543) (lf 8120639543)) (lf 8120967253) (lf 114852675792889672121417788))) (node (node (node (lf 11074183301) (lf 9482770506747171569856) (lf 11074183301) (lf 11074183301)) (node (lf 10625756950164884652048) (lf 7527172381168909221904) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 69823350956063) (lf 8855301948771138011194) (lf 69823350956063) (lf 69823350956063)) (lf 16443613413)) (node (node (lf 7527046286980976582794) (lf 3162419) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 59927477723149) (lf 1116978477548601372) (lf 59927477723149) (lf 59927477723149)) (node (lf 15302459524) (lf 9150593980134220103758) (lf 15302459524) (lf 15302459524)) (lf 8657969261)) (node (node (lf 12013756563) (lf 3195253) (lf 12013756563) (lf 12013756563)) (node (lf 103915996995733) (lf 7600923344060025405484) (lf 103915996995733) (lf 103915996995733)) (lf 7584096335) (lf 140204310421719)) (node (node (lf 1286173) (lf 1008916278633300040) (lf 1286173) (lf 1286173)) (node (lf 3959840795) (lf 9298122879135705120814) (lf 3959840795) (lf 3959840795)) (lf 1827019) (lf 9445872513900345000124))) (node (node (node (lf 4899020805) (lf 3375365) (lf 4899020805) (lf 4899020805)) (node (lf 123708011454609) (lf 9298086833846011674640) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200686117023) (lf 1080969471202066496) (lf 140200686117023) (lf 140200686117023)) (lf 16712016101)) (node (node (lf 87420906365063) (lf 3350935) (lf 87420906365063) (lf 87420906365063)) (node (lf 4228243471) (lf 9371729702649489375262) (lf 4228243471) (lf 4228243471)) (node (lf 1035945575865450695) (lf 9298167937122211463254) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 16846348531)) (node (node (lf 12147925125) (lf 3539325) (lf 12147925125) (lf 12147925125)) (node (lf 9002857885867424645268) (lf 9150512896649229615148) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 12396716473472877428752) (lf 8658034793)) (node (node (lf 121506840682645) (lf 1135030262339436640) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738222026781) (lf 8855274923874838855732) (lf 35738222026781) (lf 35738222026781)) (lf 15101321431) (lf 140204310257855))) (node (node (node (lf 13624270987) (lf 3260687) (lf 13624270987) (lf 13624270987)) (node (lf 466993) (lf 9372062961325334003728) (lf 466993) (lf 466993)) (node (lf 35738356260897) (lf 7896134315027861192776) (lf 35738356260897) (lf 35738356260897)) (lf 13429788191944442740780)) (node (node (lf 7600842271574581174406) (lf 3260753) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11879686289) (lf 9150503881753393463326) (lf 11879686289) (lf 11879686289)) (node (lf 1053955576194228362) (lf 1212436) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 68727329169461)) (node (node (lf 14429708439) (lf 1008895936393117712) (lf 14429708439) (lf 14429708439)) (node (lf 135802505322675) (lf 7600878309163263246382) (lf 135802505322675) (lf 135802505322675)) (lf 135804116164759) (lf 17114833147)) (node (node (lf 34636831121423) (lf 6420241635954756255760) (lf 34636831121423) (lf 34636831121423)) (node (lf 95507501207548606221221916) (lf 9298276004821570879540) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 8657838113) (lf 70926889590849))))) (node (node (node (node (node (lf 155653) (lf 70926620958785) (lf 155653) (lf 155653)) (node (lf 88521357615255) (lf 8264916043329066860560) (lf 88521357615255) (lf 88521357615255)) (node (lf 103916399665309) (lf 8265006136212335362102) (lf 103916399665309) (lf 103916399665309)) (lf 123709958095008)) (node (node (lf 24740152582149) (lf 3227925) (lf 24740152582149) (lf 24740152582149)) (node (lf 1450151) (lf 7084324429206577840156) (lf 1450151) (lf 1450151)) (node (lf 96718788228421268288241696) (lf 8855401035659521736776) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 132507057823949)) (node (node (lf 2214731791) (lf 3227993) (lf 2214731791) (lf 2214731791)) (node (lf 1466419) (lf 9371873817837565493278) (lf 1466419) (lf 1466419)) (node (lf 12249124504285601153036) (lf 1556542) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 112434528969722038816768052)) (node (node (lf 118209782145171) (lf 1008895937332641822) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322663) (lf 7084387489496965791790) (lf 135802505322663) (lf 135802505322663)) (lf 1108007568553951430) (lf 17114816699))) (node (node (node (lf 1335435) (lf 141304224751857) (lf 1335435) (lf 1335435)) (node (lf 8191210140627843104918) (lf 6863008529720864587792) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298023808193998979228) (lf 9150548930943806783542) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1990887)) (node (node (lf 112709673787531) (lf 3211553) (lf 112709673787531) (lf 112709673787531)) (node (lf 1342104577880981514) (lf 837755298235498524) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 9445602264933595545776) (lf 9372026965513663807564) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 6912860207)) (node (node (lf 1204243) (lf 3260781) (lf 1204243) (lf 1204243)) (node (lf 31339638579221) (lf 9150395803058917769260) (lf 31339638579221) (lf 31339638579221)) (lf 999912930287337614) (lf 113039213253971786519461942)) (node (node (lf 2080612379) (lf 1008906383028650038) (lf 2080612379) (lf 2080612379)) (node (lf 16711622839) (lf 7600977388355065577518) (lf 16711622839) (lf 16711622839)) (lf 1549304248956272724) (lf 139105067245757))) (node (node (node (lf 4764852231) (lf 3187075) (lf 4764852231) (lf 4764852231)) (node (lf 123705863954589) (lf 7600977371862391160848) (lf 123705863954589) (lf 123705863954589)) (node (lf 69823216672799) (lf 8855446063959214129210) (lf 69823216672799) (lf 69823216672799)) (lf 1892455)) (node (node (lf 43432789811215) (lf 3326259) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915460010125) (lf 9298167905236374257692) (lf 103915460010125) (lf 103915460010125)) (node (lf 98530627489893313900199942) (lf 9372062995410194464846) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 140753663525040)) (node (node (lf 10182836931262867980292) (lf 3162487) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103916265447573) (lf 9150449846254446313516) (lf 103916265447573) (lf 103916265447573)) (lf 5167980561) (lf 9372063017957968363734)) (node (node (lf 33537050976269) (lf 1080977171206242382) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001394393267) (lf 9298239972726016966702) (lf 138001394393267) (lf 138001394393267)) (lf 2056395) (lf 8658083959))) (node (node (node (lf 1187977) (lf 3514795) (lf 1187977) (lf 1187977)) (node (lf 3020201989) (lf 1143993478645710864) (lf 3020201989) (lf 3020201989)) (node (lf 140200551866543) (lf 9298239982621621616704) (lf 140200551866543) (lf 140200551866543)) (lf 9150666052579048063176)) (node (node (lf 113811198713999) (lf 3547567) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015105872015) (lf 7896026205547059920926) (lf 105015105872015) (lf 105015105872015)) (node (lf 1646665) (lf 9298276023513268551766) (lf 1646665) (lf 1646665)) (lf 9224480056519836713138)) (node (node (lf 47832447049751) (lf 3211649) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633258007) (lf 9150548925446248644652) (lf 65424633258007) (lf 65424633258007)) (lf 133055269986450) (lf 141303956299961)) (node (node (lf 121508719730837) (lf 6346382602065745772560) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570860077) (lf 927840484922605620) (lf 68723570860077) (lf 68723570860077)) (lf 17114587351) (lf 1153061708849987774)))) (node (node (node (node (lf 548871) (lf 116061638510497148122693696) (lf 548871) (lf 548871)) (node (lf 105014166282391) (lf 7084333429808762830864) (lf 105014166282391) (lf 105014166282391)) (node (lf 139100906021021) (lf 8265060179407863906358) (lf 139100906021021) (lf 139100906021021)) (lf 843877)) (node (node (lf 42334217707533) (lf 3162391) (lf 42334217707533) (lf 42334217707533)) (node (lf 1450149) (lf 9150359765465805717532) (lf 1450149) (lf 1450149)) (node (lf 106115691421857) (lf 9150666034429723279432) (lf 106115691421857) (lf 106115691421857)) (lf 139104127393965)) (node (node (lf 79724190736521) (lf 3359067) (lf 79724190736521) (lf 79724190736521)) (node (lf 11289920813158069854226) (lf 9150593953745941037086) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 14832738445) (lf 2015350) (lf 14832738445) (lf 14832738445)) (lf 139104933028021)) (node (node (lf 10134659209) (lf 1080958479508570156) (lf 10134659209) (lf 10134659209)) (node (lf 9076653869361651925158) (lf 7527136368864564609070) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6510272597) (lf 2072701))) (node (node (node (lf 872488965) (lf 141304224555201) (lf 872488965) (lf 872488965)) (node (lf 18144022470673) (lf 9150404794865009737744) (lf 18144022470673) (lf 18144022470673)) (node (lf 35738356244511) (lf 9150593966940080570422) (lf 35738356244511) (lf 35738356244511)) (lf 1990819)) (node (node (lf 112710479126669) (lf 3162411) (lf 112710479126669) (lf 112710479126669)) (node (lf 163831125213194) (lf 918820091528314908) (lf 163831125213194) (lf 163831125213194)) (node (lf 15369609417) (lf 1117005965339295822) (lf 15369609417) (lf 15369609417)) (lf 1648379043114500142)) (node (node (lf 10134659219) (lf 3211631) (lf 10134659219) (lf 10134659219)) (node (lf 64325524299797) (lf 8264961094718503436332) (lf 64325524299797) (lf 64325524299797)) (lf 5302231113) (lf 140204444672243)) (node (node (lf 12550643867) (lf 1008908582051905594) (lf 12550643867) (lf 12550643867)) (node (lf 16711688377) (lf 7896134300734210031662) (lf 16711688377) (lf 16711688377)) (lf 104576584825608356753915930) (lf 141304224719037))) (node (node (node (lf 10134610055) (lf 3252619) (lf 10134610055) (lf 10134610055)) (node (lf 123705863954577) (lf 8855355968876922372112) (lf 123705863954577) (lf 123705863954577)) (node (lf 96114251527134608588390430) (lf 7600959383852160712768) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 16577798375)) (node (node (lf 81605370723237347941498886) (lf 3178813) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 846773498580074636) (lf 7379481342685233922078) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 118211393167559) (lf 1080987063388209236) (lf 118211393167559) (lf 118211393167559)) (lf 7986913395)) (node (node (lf 83418980840616371454885892) (lf 3277175) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702859460773) (lf 8855355984270085161004) (lf 134702859460773) (lf 134702859460773)) (lf 7584096329) (lf 9372063017957162926262)) (node (node (lf 88521223397525) (lf 131948912214083) (lf 88521223397525) (lf 88521223397525)) (node (lf 9224227824150620029082) (lf 7600878312461798129716) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15101305037) (lf 115457138711704186634616894))) (node (node (node (lf 1006739467) (lf 3244301) (lf 1006739467) (lf 1006739467)) (node (lf 8412526040113556504708) (lf 9150593946049359642640) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7084410014100092207262) (lf 918844280784126024) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1941613)) (node (node (lf 96217938911367) (lf 3260743) (lf 96217938911367) (lf 96217938911367)) (node (lf 855780697969049742) (lf 7600923336363444011038) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 127556839325832) (lf 9372026976508780085344) (lf 127556839325832) (lf 127556839325832)) (lf 68727597867109)) (node (node (lf 10256777044238822162438) (lf 810727102260609040) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717107957911) (lf 9150666019036560490540) (lf 101717107957911) (lf 101717107957911)) (lf 1761367) (lf 9445854497302812360888)) (node (node (lf 8117414157133615939732) (lf 7600761199080276983824) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723839311925) (lf 1080962874132299828) (lf 68723839311925) (lf 68723839311925)) (lf 17114587295) (lf 70927023841345)))) (node (node (node (node (lf 1106053) (lf 141304359002353) (lf 1106053) (lf 1106053)) (node (lf 122608365609119) (lf 8855220860888101011472) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472861) (lf 9150512902146787754038) (lf 139101174472861) (lf 139101174472861)) (lf 843843)) (node (node (lf 80999653353768227677749252) (lf 3293463) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1515697) (lf 9371729701549977747484) (lf 1515697) (lf 1515697)) (node (lf 106115691323553) (lf 8855365009061525962828) (lf 106115691323553) (lf 106115691323553)) (lf 9298240007368015970476)) (node (node (lf 97317584773263) (lf 3195235) (lf 97317584773263) (lf 97317584773263)) (node (lf 100617462112403) (lf 7084333445201925619756) (lf 100617462112403) (lf 100617462112403)) (lf 647239) (lf 1117027414004498612)) (node (node (lf 10805747849) (lf 927837185984978990) (lf 10805747849) (lf 10805747849)) (node (lf 9076653868811560468630) (lf 8855301942174068244526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8120967255) (lf 70926889492541))) (node (node (node (lf 1122437) (lf 141303419248833) (lf 1122437) (lf 1122437)) (node (lf 53330676293663) (lf 8265006115321614434320) (lf 53330676293663) (lf 53330676293663)) (node (lf 69823350956087) (lf 9372026953419035902006) (lf 69823350956087) (lf 69823350956087)) (lf 15906709733)) (node (node (lf 6346382602072256233604) (lf 3309867) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4094009357) (lf 7896134290838605381660) (lf 4094009357) (lf 4094009357)) (node (lf 15302492360) (lf 9298122896727891165262) (lf 15302492360) (lf 15302492360)) (lf 8657969261)) (node (node (lf 10403111059) (lf 3309935) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740181) (lf 8855274919476792344620) (lf 101716973740181) (lf 101716973740181)) (lf 6510207049) (lf 140204444672215)) (node (node (lf 12550627475) (lf 1008911880586788928) (lf 12550627475) (lf 12550627475)) (node (lf 4228358203) (lf 9371873826633658515502) (lf 4228358203) (lf 4228358203)) (lf 2056413) (lf 139104664527037))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 12953329809) (lf 8265069165716397735952) (lf 12953329809) (lf 12953329809)) (node (lf 106115691372719) (lf 8265069192104676802624) (lf 106115691372719) (lf 106115691372719)) (lf 15503777959)) (node (node (lf 87420906365067) (lf 3211583) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707709976289488437388) (lf 8264925058224903012382) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 118210990497927) (lf 1144050653250650196) (lf 118210990497927) (lf 118210990497927)) (lf 16846332147)) (node (node (lf 99516339626131) (lf 3219847) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 7896134299634698403884) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 12396716473472877428808) (lf 8121147509)) (node (node (lf 103914386186381) (lf 1080987066810892384) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548349) (lf 9297978767246163886132) (lf 1548349) (lf 1548349)) (lf 14832738461) (lf 141304358953151))) (node (node (node (lf 10403029131) (lf 3162383) (lf 10403029131) (lf 10403029131)) (node (lf 8486322024707295297670) (lf 9298239956233342550032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9371810785588483047582) (lf 9150503904843137646664) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 13429788193594314358828)) (node (node (lf 7600770206283894702214) (lf 3178833) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879702673) (lf 9298059819944828796958) (lf 11879702673) (lf 11879702673)) (node (lf 13758980235) (lf 9372063014101892137072) (lf 13758980235) (lf 13758980235)) (lf 66528306044981)) (node (node (lf 12282159251) (lf 927831143100301328) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669463) (lf 9372062976718496792620) (lf 135802102669463) (lf 135802102669463)) (lf 65426780905495) (lf 1153058410180968632)) (node (node (lf 1302559) (lf 7600770206279531741200) (lf 1302559) (lf 1302559)) (node (lf 68723570810925) (lf 8855446060660679245876) (lf 68723570810925) (lf 68723570810925)) (lf 794717) (lf 70927023743041)))) (node (node (node (node (lf 1138823) (lf 141304358969569) (lf 1138823) (lf 1138823)) (node (lf 122606218043535) (lf 7600869285471334072336) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401697964) (lf 1116992771199762486) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1925349)) (node (node (lf 81000834017453136196747268) (lf 3490077) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1908921) (lf 819740899725983772) (lf 1908921) (lf 1908921)) (node (lf 106115557105825) (lf 8855401037858544992332) (lf 106115557105825) (lf 106115557105825)) (lf 8523751471)) (node (node (lf 792713258540826760) (lf 3342691) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8929043885775664726162) (lf 9150368781461153497132) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 5302181903) (lf 69827109511255)) (node (node (lf 101165808402580) (lf 1144009971319988270) (lf 101165808402580) (lf 101165808402580)) (node (lf 4362543157) (lf 7527172397661583638574) (lf 4362543157) (lf 4362543157)) (lf 8120868937) (lf 141304224768245))) (node (node (node (lf 1220741) (lf 9482770506746634698944) (lf 1220741) (lf 1220741)) (node (lf 10625756967207516225564) (lf 7600959357463881646096) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 34638576148527) (lf 8265042167208377647162) (lf 34638576148527) (lf 34638576148527)) (lf 1941733)) (node (node (lf 7527046286980775231620) (lf 3195187) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90673421238059478307602444) (lf 8265105201110486532124) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15302492292) (lf 9150666037728258162766) (lf 15302492292) (lf 15302492292)) (lf 141303419347177)) (node (node (lf 14161436819) (lf 3228021) (lf 14161436819) (lf 14161436819)) (node (lf 134702859460787) (lf 864785692092792876) (lf 134702859460787) (lf 134702859460787)) (lf 6510206993) (lf 140204310421687)) (node (node (lf 15944730714125) (lf 1080976071694614604) (lf 15944730714125) (lf 15944730714125)) (node (lf 105016045559987) (lf 9371909855430677545006) (lf 105016045559987) (lf 105016045559987)) (lf 2056415) (lf 9445872513899808129212))) (node (node (node (lf 9731907719) (lf 3391749) (lf 9731907719) (lf 9731907719)) (node (lf 8265006124671624773776) (lf 9371873810140984098832) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 105015911309487) (lf 8855446067257749012544) (lf 105015911309487) (lf 105015911309487)) (lf 15638241481)) (node (node (lf 96216999387271) (lf 3375425) (lf 96216999387271) (lf 96216999387271)) (node (lf 516143) (lf 7084360459103108497438) (lf 516143) (lf 516143)) (node (lf 963883583378350214) (lf 9371954913417183887446) (lf 963883583378350214) (lf 963883583378350214)) (lf 16577880275)) (node (node (lf 810733704834072708) (lf 3359103) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1499191) (lf 963864884029325356) (lf 1499191) (lf 1499191)) (lf 12396716473472877395984) (lf 141303956300021)) (node (node (lf 103914654638221) (lf 1144037461594194016) (lf 103914654638221) (lf 103914654638221)) (node (lf 33539064504365) (lf 864790090139303988) (lf 33539064504365) (lf 33539064504365)) (lf 15101321423) (lf 1153061709118619870))) (node (node (node (lf 909811796654784651) (lf 3293455) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 401417) (lf 6420178592157042720796) (lf 401417) (lf 401417)) (node (lf 70922862583869) (lf 8265069196502723313736) (lf 70922862583869) (lf 70922862583869)) (lf 110016824881924623227781164)) (node (node (lf 7600842271574514024582) (lf 3293521) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16174686381) (lf 927828390294700062) (lf 16174686381) (lf 16174686381)) (node (lf 1679437) (lf 1228822) (lf 1679437) (lf 1679437)) (lf 64328208916533)) (node (node (lf 12282159239) (lf 1080953530431176720) (lf 12282159239) (lf 12282159239)) (node (lf 100617327796375) (lf 819750795330633774) (lf 100617327796375) (lf 100617327796375)) (lf 135804653068487) (lf 16980599019)) (node (node (lf 17044242358287) (lf 7084324422609508073488) (lf 17044242358287) (lf 17044242358287)) (node (lf 95509714830349899919687724) (lf 7896044233139708969014) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 8657838113) (lf 70926889525345))))) (node (node (node (node (node (lf 548869) (lf 70926084087873) (lf 548869) (lf 548869)) (node (lf 88521357615247) (lf 9150359758868735950864) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100906021045) (lf 8855301946572114755638) (lf 139100906021045) (lf 139100906021045)) (lf 1153045214564941984)) (node (node (lf 42332338626565) (lf 3277077) (lf 42332338626565) (lf 42332338626565)) (node (lf 1515687) (lf 7600833263271384809500) (lf 1515687) (lf 1515687)) (node (lf 96718788228421268288176160) (lf 8855446071655795523656) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 139104396091597)) (node (node (lf 3288473615) (lf 3277145) (lf 3288473615) (lf 3288473615)) (node (lf 32439284441139) (lf 1080950779504394270) (lf 32439284441139) (lf 32439284441139)) (node (lf 15906480331) (lf 1622086) (lf 15906480331) (lf 15906480331)) (lf 112434676543674628493180980)) (node (node (lf 118209782210711) (lf 864785697394393132) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505322647) (lf 8855274920576303972398) (lf 135802505322647) (lf 135802505322647)) (lf 999917328870719638) (lf 16846315707))) (node (node (node (lf 1335443) (lf 141304224751841) (lf 1335443) (lf 1335443)) (node (lf 8191210140627843104910) (lf 819734302656217104) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564735) (lf 9298122883533751631926) (lf 1564735) (lf 1564735)) (lf 1892515)) (node (node (lf 112710479093899) (lf 3244321) (lf 112710479093899) (lf 112710479093899)) (node (lf 163831125229612) (lf 8265006121918684200988) (lf 163831125229612) (lf 163831125229612)) (node (lf 9445602264933595545760) (lf 9372062994310682837068) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 8523472943)) (node (node (lf 1543675923) (lf 3309933) (lf 1543675923) (lf 1543675923)) (node (lf 33538661834773) (lf 7084369473998944649260) (lf 33538661834773) (lf 33538661834773)) (lf 113813011087502) (lf 113038991888536552793096246)) (node (node (lf 3959676955) (lf 1008906378532118582) (lf 3959676955) (lf 3959676955)) (node (lf 1515701) (lf 8855355985369596788782) (lf 1515701) (lf 1515701)) (lf 1549304248285167688) (lf 139105067180221))) (node (node (node (lf 4764917767) (lf 3195139) (lf 4764917767) (lf 4764917767)) (node (lf 10805829777) (lf 918813494458548240) (lf 10805829777) (lf 10805829777)) (node (lf 69823216607263) (lf 9298167921729048674362) (lf 69823216607263) (lf 69823216607263)) (lf 974951)) (node (node (lf 43433863667727) (lf 3391797) (lf 43433863667727) (lf 43433863667727)) (node (lf 130304812884133) (lf 9372026939125384740892) (lf 130304812884133) (lf 130304812884133)) (node (lf 98531217785703672605851654) (lf 1080981565829988436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140753663492272)) (node (node (lf 10182981046450943836164) (lf 3211639) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 134702859493557) (lf 9298023798844391161900) (lf 134702859493557) (lf 134702859493557)) (lf 7584096333) (lf 9372063017957968363702)) (node (node (lf 85835946946058649289785356) (lf 1080977167783411779) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 105015911276699) (lf 9372026949020989390894) (lf 105015911276699) (lf 105015911276699)) (lf 1663131) (lf 70927023792191))) (node (node (node (lf 13490069641) (lf 3383707) (lf 13490069641) (lf 13490069641)) (node (lf 3557072901) (lf 8265105194513416765456) (lf 3557072901) (lf 3557072901)) (node (lf 140200551866527) (lf 9372026958916594040896) (lf 140200551866527) (lf 140200551866527)) (lf 16846266603)) (node (node (lf 96217938911371) (lf 3162439) (lf 96217938911371) (lf 96217938911371)) (node (lf 104465417232550) (lf 8264961087021922041886) (lf 104465417232550) (lf 104465417232550)) (node (lf 598087) (lf 9372062999808240975958) (lf 598087) (lf 598087)) (lf 2007157)) (node (node (lf 10256632915856606773254) (lf 3244417) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 65425170161687) (lf 8855446056262632734764) (lf 65425170161687) (lf 65425170161687)) (lf 7852433491) (lf 141303956283625)) (node (node (lf 121508719730829) (lf 6641530507245635469328) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860061) (lf 7896134304032744914996) (lf 68723570860061) (lf 68723570860061)) (lf 14967038111) (lf 1148555360443547838)))) (node (node (node (node (lf 155659) (lf 116061638510494949099438144) (lf 155659) (lf 155659)) (node (lf 122606352326807) (lf 7379481334988652527632) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557138605) (lf 9150503894947532996662) (lf 106115557138605) (lf 106115557138605)) (lf 942181)) (node (node (lf 24740957888517) (lf 3211543) (lf 24740957888517) (lf 24740957888517)) (node (lf 1515685) (lf 7084333436405832597532) (lf 1515685) (lf 1515685)) (node (lf 141300197744829) (lf 9298239987019668127816) (lf 141300197744829) (lf 141300197744829)) (lf 9298240007368016167116)) (node (node (lf 88520417992845) (lf 3318163) (lf 88520417992845) (lf 88520417992845)) (node (lf 11289920815357093109778) (lf 9298167906335885885470) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 15906480269) (lf 2097280) (lf 15906480269) (lf 15906480269)) (lf 1135043461982863588)) (node (node (lf 12416376981) (lf 819750800632234030) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651925142) (lf 7600923345159537033262) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 5839167561) (lf 68727732084845))) (node (node (node (lf 1409359877) (lf 141303956250849) (lf 1409359877) (lf 1409359877)) (node (lf 35736342749213) (lf 9371765723749927010320) (lf 35736342749213) (lf 35736342749213)) (node (lf 69823350956091) (lf 9298167919530025418806) (lf 69823350956091) (lf 69823350956091)) (lf 1089999768121016482)) (node (node (lf 112711552868493) (lf 3195179) (lf 112711552868493) (lf 112711552868493)) (node (lf 163831125229578) (lf 8265060165114212745244) (lf 163831125229578) (lf 163831125229578)) (node (lf 13758963845) (lf 1135020364117213262) (lf 13758963845) (lf 13758963845)) (lf 1648386740366983214)) (node (node (lf 10403094675) (lf 3244399) (lf 10403094675) (lf 10403094675)) (node (lf 93089501971846011145191444) (lf 8855256905078282829868) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6510207053) (lf 136905775538391)) (node (node (lf 10671579283) (lf 1080966176089964602) (lf 10671579283) (lf 10671579283)) (node (lf 2039993) (lf 8265069182209072152622) (lf 2039993) (lf 2039993)) (lf 1827037) (lf 141304224653501))) (node (node (node (lf 11208351879) (lf 3260675) (lf 11208351879) (lf 11208351879)) (node (lf 123708011454623) (lf 9150503874056812068880) (lf 123708011454623) (lf 123708011454623)) (node (lf 96114251522628260181950494) (lf 8265042170506912530496) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 15638257863)) (node (node (lf 81605370723245044590043146) (lf 3277117) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 1062952877965025444) (lf 7527055295275178770462) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 127007486189767) (lf 1117015860944044116) (lf 127007486189767) (lf 127007486189767)) (lf 7852679219)) (node (node (lf 10182981059645553156100) (lf 3309943) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 134702859460757) (lf 9298077842039919706156) (lf 134702859460757) (lf 134702859460757)) (lf 6510157841) (lf 9372058511608756486326)) (node (node (lf 103914654638235) (lf 1008923975214694486) (lf 103914654638235) (lf 103914654638235)) (node (lf 1126004373065261210) (lf 819754093865517108) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 16980386013) (lf 141304358985975))) (node (node (node (lf 106507) (lf 3260685) (lf 106507) (lf 106507)) (node (lf 12282355879) (lf 9298167898639304491024) (lf 12282355879) (lf 12282355879)) (node (lf 9371810785588751548590) (lf 7896125307828606435400) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 68727060930637)) (node (node (lf 113811198697607) (lf 3293511) (lf 113811198697607) (lf 113811198697607)) (node (lf 104465350049934) (lf 7527172388865490616350) (lf 104465350049934) (lf 104465350049934)) (node (lf 1663051) (lf 9298276029010826690656) (lf 1663051) (lf 1663051)) (lf 68727597867093)) (node (node (lf 10256777044239291965446) (lf 819744752043212816) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802102669491) (lf 9298239971626505338924) (lf 135802102669491) (lf 135802102669491)) (lf 7986667591) (lf 1153058410315284664)) (node (node (lf 8117414157133615939724) (lf 8264843985735028801552) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738221912093) (lf 1116991671688134708) (lf 35738221912093) (lf 35738221912093)) (lf 9371954918370892693662) (lf 70927023808625)))) (node (node (node (node (lf 1138821) (lf 141304359002337) (lf 1138821) (lf 1138821)) (node (lf 105014032031895) (lf 9371729694952907980816) (lf 105014032031895) (lf 105014032031895)) (node (lf 139100905971885) (lf 963870381587464246) (lf 139100905971885) (lf 139100905971885)) (lf 942147)) (node (node (lf 81000833945388945089052676) (lf 3326231) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450121) (lf 7600869292068403839004) (lf 1450121) (lf 1450121)) (node (lf 141300197744817) (lf 1008918473160163404) (lf 141300197744817) (lf 141300197744817)) (lf 9298226494919463764140)) (node (node (lf 88520417976457) (lf 3228003) (lf 88520417976457) (lf 88520417976457)) (node (lf 102816619585683) (lf 7527055302971760164908) (lf 102816619585683) (lf 102816619585683)) (lf 5302181903) (lf 1135041812513980596)) (node (node (lf 12416458901) (lf 1008901984982138926) (lf 12416458901) (lf 12416458901)) (node (lf 3825655861) (lf 9150449847353957941294) (lf 3825655861) (lf 3825655861)) (lf 8120885321) (lf 68727329366077))) (node (node (node (lf 10000375941) (lf 9482770506747171700960) (lf 10000375941) (lf 10000375941)) (node (lf 35736342732817) (lf 8855301925681393827856) (lf 35736342732817) (lf 35736342732817)) (node (lf 35738356146207) (lf 864793388674187322) (lf 35738356146207) (lf 35738356146207)) (lf 16443580645)) (node (node (lf 7526974222789667537028) (lf 3326251) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7315365933) (lf 8855364982673246896156) (lf 7315365933) (lf 7315365933)) (node (lf 13691846788) (lf 9371909873022863589454) (lf 13691846788) (lf 13691846788)) (lf 925805)) (node (node (lf 12013723795) (lf 3342703) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025331) (lf 7379562415175108132908) (lf 134702591025331) (lf 134702591025331)) (lf 7583948873) (lf 140204444672183)) (node (node (lf 12550627467) (lf 1116998268757762112) (lf 12550627467) (lf 12550627467)) (node (lf 4094124083) (lf 1144009971320127534) (lf 4094124083) (lf 4094124083)) (lf 1810587) (lf 9445872513900345131228))) (node (node (node (lf 1122313) (lf 3326211) (lf 1122313) (lf 1122313)) (node (lf 15100813457) (lf 8855364976076177129488) (lf 15100813457) (lf 15100813457)) (node (lf 140200686117047) (lf 8855365002464456196160) (lf 140200686117047) (lf 140200686117047)) (lf 15638257865)) (node (node (lf 96216999387275) (lf 3244351) (lf 96216999387275) (lf 96216999387275)) (node (lf 1433647) (lf 8855220868584682405918) (lf 1433647) (lf 1433647)) (node (lf 127008023109831) (lf 8855446079352376918102) (lf 127008023109831) (lf 127008023109831)) (lf 16443662547)) (node (node (lf 10537312389) (lf 3391869) (lf 10537312389) (lf 10537312389)) (node (lf 9002857885867424759956) (lf 8265069181109560524844) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 12396644405983100600336) (lf 8658034807)) (node (node (lf 88521223348365) (lf 1117015863829921888) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222026805) (lf 837768492375031860) (lf 35738222026805) (lf 35738222026805)) (lf 1135030266232406172) (lf 141304358756543))) (node (node (node (lf 13624254603) (lf 3211535) (lf 13624254603) (lf 13624254603)) (node (lf 319497) (lf 9372026932528314974224) (lf 319497) (lf 319497)) (node (lf 9371806279240076607646) (lf 9371864833728054919240) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 13429734148748914294828)) (node (node (lf 7600842263877932630150) (lf 3211601) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16174686383) (lf 918821191039942686) (lf 16174686383) (lf 16174686383)) (node (lf 15772278987) (lf 1146892) (lf 15772278987) (lf 15772278987)) (lf 66528305913909)) (node (node (lf 14429642899) (lf 927820693310562320) (lf 14429642899) (lf 14429642899)) (node (lf 105015642841255) (lf 7896017207143898185774) (lf 105015642841255) (lf 105015642841255)) (lf 135804116164807) (lf 8523849851)) (node (node (lf 18144022421519) (lf 8264852992934283558928) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570810909) (lf 9150593965840568942644) (lf 68723570810909) (lf 68723570810909)) (lf 1056865) (lf 70927023611969)))) (node (node (node (node (lf 1204359) (lf 141304358969537) (lf 1204359) (lf 1204359)) (node (lf 122608365592727) (lf 810727103401459728) (lf 122608365592727) (lf 122608365592727)) (node (lf 9298023808194401697948) (lf 1135007169977679926) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1990885)) (node (node (lf 81000834017453136398098436) (lf 3359007) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1908873) (lf 8264961085922410414108) (lf 1908873) (lf 1908873)) (node (lf 141300197728433) (lf 8855446073854818779212) (lf 141300197728433) (lf 141300197728433)) (lf 7583948847)) (node (node (lf 792721505079378060) (lf 3178861) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 8929061900174174208146) (lf 9371729710346070769708) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 113813078204559) (lf 69826975031351)) (node (node (lf 101165137297544) (lf 1008905283517022260) (lf 101165137297544) (lf 101165137297544)) (node (lf 12416639157) (lf 7600959373956556062766) (lf 12416639157) (lf 12416639157)) (lf 8120967241) (lf 141304224768237))) (node (node (node (lf 1351813) (lf 9482770504547611443392) (lf 1351813) (lf 1351813)) (node (lf 10625756967207516225552) (lf 7896107262643771342864) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 34638576148511) (lf 8855355991966666555450) (lf 34638576148511) (lf 34638576148511)) (lf 15906676901)) (node (node (lf 7527046286980976582788) (lf 3227955) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 103915728511117) (lf 8855401011470265925660) (lf 103915728511117) (lf 103915728511117)) (node (lf 1630279) (lf 9298239990318203011150) (lf 1630279) (lf 1630279)) (lf 141303419347121)) (node (node (lf 7748434236364146507923) (lf 3277173) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 7896071249239915102252) (lf 99517816152213) (lf 99517816152213)) (lf 7583948817) (lf 135805995245751)) (node (node (lf 18143888187405) (lf 1080976068271767619) (lf 18143888187405) (lf 18143888187405)) (node (lf 105016045559963) (lf 8855446057362144362542) (lf 105016045559963) (lf 105016045559963)) (lf 1826971) (lf 9335178535360133824700))) (node (node (node (lf 13490004103) (lf 3416479) (lf 13490004103) (lf 13490004103)) (node (lf 1351843) (lf 1008885487811330064) (lf 1351843) (lf 1351843)) (node (lf 105015911309471) (lf 9150593972437638709312) (lf 105015911309471) (lf 105015911309471)) (lf 16712081641)) (node (node (lf 113809185431687) (lf 3408193) (lf 113809185431687) (lf 113809185431687)) (node (lf 385039) (lf 8264952079822667284510) (lf 385039) (lf 385039)) (node (lf 1035941177416278150) (lf 9150666042126304673878) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16577880243)) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 34638307680279) (lf 1080958476085788716) (lf 34638307680279) (lf 34638307680279)) (lf 12396716473472743178256) (lf 136905775554793)) (node (node (lf 121508719763613) (lf 1117024659922944112) (lf 121508719763613) (lf 121508719763613)) (node (lf 33539064504349) (lf 8265042163909842763828) (lf 33539064504349) (lf 33539064504349)) (lf 17114603743) (lf 1153061709118619838))) (node (node (node (lf 1155085) (lf 3326223) (lf 1155085) (lf 1155085)) (node (lf 466953) (lf 7084261378811794538524) (lf 466953) (lf 466953)) (node (lf 70922862583841) (lf 8855365006862502707272) (lf 70922862583841) (lf 70922862583841)) (lf 132507057873101)) (node (node (lf 1187857) (lf 3342673) (lf 1187857) (lf 1187857)) (node (lf 12953460881) (lf 7896134291938117009438) (lf 12953460881) (lf 12953460881)) (node (lf 7315497035) (lf 1310752) (lf 7315497035) (lf 7315497035)) (lf 112434676557187077582389332)) (node (node (lf 14429905047) (lf 927827290380328988) (lf 14429905047) (lf 14429905047)) (node (lf 135801968418983) (lf 7896026214343152943150) (lf 135801968418983) (lf 135801968418983)) (lf 122609976533143) (lf 16980598971)) (node (node (lf 34636696838159) (lf 7527046280379342618640) (lf 34636696838159) (lf 34636696838159)) (node (lf 95509714816837451367415836) (lf 8855274924974350483510) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 141302345490593) (lf 70926889394241))))))
set_option maxRecDepth 524288 in
private def p529061 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb5c23a4dbf80ba36cc686875500da36fc6e2c845115a370e16f82a89b7f01fc30788691272026c38181c30f260fcc67f8d0f093227f406e82df162936ce03680410042007c36f83210762146c15a82ad05be36fc45a4d719a0236cc6b88d069b770edc6b94d7180a633f40288cf91ae213f42878cf7020601b46dd4dc199f60e9c0ae4dbf819a36f642a887c9b7704ac3078041003e00541db82b5055a22b44588845109a21a442588bf013635ec18781bb19f60c8c0ae4db98c1a1f0c3ea86a91b6b1ae46874db39a0218c430780151aca239c4748845109221a448088bd1b6633ec1db8db5061e0014007812b19fa013467c84bd09fa143c67b8103056a02626dbc6810c5d36d627384bf06460ca46858d3d00be13b433187150e321b4c3d48d0d1a1e15bc2fb87570b5136ce4748849117a04a41938d8a9b631f2c17086b09b5f0b6c6d34d1f824e347a6d6c35d1a0a008400f805100a6015467c8cfd03fe0d7c1b38d011a1a194416d86df0c5e0c843338669079e146c17785bf036614a45684dab9122213443c8da985b6146c6d3c07101a536961d9830a9acb183402081e71b2e33e26b0c1270ae205b237ac60f0c1a15bc395405d8082341402e8d031aca33dc37a80511a0e139c15a806f1ac1368e1a187148deb359467b805d1a06341467c806d02061bd26cfc021003e0d741b3831d0dbe34326c3c329061d1bd616d86f51b0d364617d811c8deb1bd46bfc8af1ab3255443b405d80ba33ec6ac8cf7059607846c84d599a0a3564428894d1afe013402881e719fa341c4748571109222bc0378d9f1b430b741574d9f8c1e1834010801f07620ee4680833b063e0c6436c86df06ba342c6868d9b8eaa1c9a6bfcd051ab221444a68cf900da040c16d86f510ee21244578d7e9b2f139c28b84c69b2b0ac41544d7f8c1e1834010801f055e0ec41dc8d0106760c7c18c86d90dbe0d746858d0d0eaa1f2c3914d5990f623b40f38cf900da040c16d86f580820334064851703fe1056683805319f9079e308860d008201340288cfd1a0e15c427384c880bb341431886f510a2365c02e8d9519ed01760a08d591b2235fc02e81e703ba1ebc3da841519fe182c6878d0b0bf211fc3ac8c5f075e068a6cac87b109e01040378d7b19fa01340298cf91a0e145c0818d949b2f22cc427804105620b2c67b806f1b3d1bd668286310c22183402088930dea342c3da8d7f19ee365c68384e71b360ac46d0884911d2132426385710a2e36166c28cfc9b4301bc0208847115e367e6bd82a919fa0b6c6c24d618c1a145416e8d609b37341444986f51a16365c31887b5002a12ec02f84ed0cc2198c3488d998c521c3a6cbc0410042007c028805319f233f409381ff02d2059c2b9835d06be343468086d3067a0c726bfc0150a1e0b2c6ac8d9109721a6402e81dd06061984090805109d91bd648388870c62007400a856b1b3e36646bf8cf70a1e02f425c81dd09ca33fc2fc814f0dea16aa6bfc60d008200c46bf8d0709ce366c67e804d19f2145c03681031b2d367e306804105620b2c67b803100de35fc68384e71b3633f40268cf90a2e0b6c6b0c4c71ac20aa26cec955115d36660dd80411b2233dc0188d7f1a0e139c6cd8cfd009a33e403681031b31366e2b58907110e049c2b8814b0dea169a6ccc4e70c1a145c6cbc4c711d6213443c8d9585c203326bfc56b1126221c0208021003e01440298cf919fa07fc093816902ce052c2b98d7f06ba0c8c6868d011b271b7c18e4d91803a005428780bc9b1f183c1d883bd1a020cac1874d838c1e1094210832307620ef46c14d8d87821e9c2104d8b8c1e36261db830e9b0f0b6c1da82ae829f053c00281488a57126467f45278a4e16ec2954d85809a33e26c1c30f1a0136060df82409aff049c6bec32b0295215e42c88569af718440188127002535e63188015097535de263855518b3200c4734c5586060472401c95311e920066bb88011976200c62a48019002201c62c4d77997a32e44028c569aeb0c646804d73856a0ab26b8c631002a12f26b7c94d1adb24cc4764d6b88ea34126b4c70f1a15037617a805d01ba04726b3c4fd0979359631880151ab935460958d509ac70d7c1884d61915e357e4aa88e89abb143c25e4d5b820603326acc01d002a143c05c4d578a1e33da6aac33706820a826a9c2b105960ab40378cf69aa30d7c041c3b9062102060408083002521ce42c88729a9f04c40144d4d8dbe18ba6a5c6d30c7618ba6a4c009001e05c26a3c327061905be1d8831082d705ac005816e9a8b00e401e8cf7037e33ea392c7250c261ca26a1c4b70976174c31e87be9a831e342b586ff0e0618cc1968d3f9a121ebc6814d3d8c8200f425d4d3b808a131a69cc56b1a6f12f469ac03d19f534ce02884de9a6334b42b9872a9a5f183c33d4d2d86ba0d9468082630db234ae1a18131063934a625584c29a4f0de409b81889a4b1b340928137025a340467d832b06c20c32691c6ff0e0215ac1918cfb007a0572690c2dd076a0ad41534d1f8ae205a268eccf7007202f268dc329065a340467d8263026200dc014474186460ca41968d0119f61b7c098862f0e820c7268cc2dd0d61345e3678618898f12ac2634d1585ba3412689c2b71a230b741da82a6813f0aec0e2809b8136000c04f40d183f6033e067800901a1) (ReplayFast.packedGroup 6 0x38641548dcd076e0ac4681848d08e207d410a82091c061b6c36e85cb0a1201dc05e4d5d94160d7416f805900b60014001800103ee032443a887710f22114424884d114624e445788bd112223ac0b4856d0a36387c6e68d010e9e1d3430f86cb0da61d44685802f19f600b467b80590056000c70c8a2505520ec41838d03056207846da84210f1a1c043198d5c9c5f1b7c6804e2d8c6638ae33b867305621e342124d5d9aba34226dac479091e36d411f4a25876e361a505c2df00b2000c0008a0b0f86146c066887d10aa24d47108d0f0faa2892505ca0b144b28946864e29909221dc713c51b0199289616f8059000a000c00085730a3605b470880cc941738540fb8cff03ea282c16f805900b6001400180011c4e146c066887710f2212442688bd112223ac0b68dcd0ada1d3c70f86cb1a020c441d88471091a340c1db82551449389e0178cfb005a33dc0eb80c100b200ac22a826f05d2030408c82f105ee02d405f825d00ee143c684851b0d6e295c2ee85289b97098c0988dca9c1b1b2c3678e049b2b00140018311061a0edc1918d031b2a106a6e9c6b71bad282e16f805900060004505835d1ba633fc28d80cd10ee21f44248855115e24d47118e0d0f86388468786b10faa38963238d0c9c470ec470cc003055d374e50582df00b20014001800103ee032443a887710f221f44228849109a215445188af112223ac49a81690a3638647118d0f0faa374a711c7c31c431ae43574e198ada0d7402d80011c3234046e98e1f8dbe37343a74e1986ba000c70c8e1d87620aba70cc059000611bc23c82af047e0edc681848f1b6b17f46874a0b85be00bc67d802d19ee016402d802b000a000c0008e1503ee33fc0eb8db50a36033443c884d112223ac0b6856d14161f0c70c8d0104c604c46ee85731a1a1b7c6e6837b0faa0c74317874b066a18e43ba4e198006000402c802d19ee146c066887d10aa24d443b8849117a22bc0178cfb03ae3864002800305520abc35882b1076e184c681830d091a0c8c20d4a0b8002001416f800300b2016c70a81f719fe146c0668879109a22440b6856d11d607d45058d010ae6343436f8dcd1c370dec3a74a0b80b2282c70cc3b100b2000c0008e179b660332505c473091a340c1db8255141536d670a81f719fe07d416f8059000a000c000851b019a21dc43c887d1092213442a88af112224d40b6856d0ae6343470b87c30faa36d43574e178c52188c001874f06f6340415783b1076e11cc2468d029c2b0b7c02c8005000600040648e1382ce384643c8e0f92962242501cd0d05be016400280030002280c0644e0d88de092423b4e0b8bf216aa704c95102da381e42c88969c0b37ac6854e0385be016400280030002032443c884d1122059c0b4835d0ada15cc700c74f1a19361e0028d869bff0dcc24884749bfb046417e80b49bf715cc0b64df98c72190c1504df792a624e26fac9491be7252c4974df19186079c0b64def826615926c3c6cf1b0d37b605984bc9bd719043174de986460c326f3c6290c3a37961a787169bc718cc68b4de19a02377e098833b077a0c7a6eec131068605726b3cd670cf1376e2bb857d0b95376628684bc9baf13f42ac4dd580060ac41564dd38ae634326e8c6cd0c66373e42489150c3137363228651098e341a6dfc61f097936ce43b8d7b909222bc1574d79800a1b441884d71862235964478b6392aa22f2501c879109a22442b981688b1704c4131833b077a0c620f3c85511290176680813106760572029cd7107aa0d7402e80410042007c03f80530206042467c8cff009a01440f3821119fa341c4748571109201bc15a8847115e35ec15682a919f60ec416b8321063211b436c86e30dbe0cd419f84950932342c2c58d0d059a1dbc3aa8b6480a701fc6b883d506ba280c5b18cf900da36cc0298d0d056218c4010801f002a0b341478291052609a46c8831d06321b641d88d0b0ee20ab43aa8a23115e1be44248a7911d21a243468d6514e612e45278d070a62134452c40539a1a0a5c14c82fb1af213b402984d109aa33f42b9851b14a52d8e158807f0082008400f804d00a201240f38cfd1a0e23a42b884e71092211c457806f055a35ec1d88cfb06420c6419f86e30dbe0b342c5829905f613b451f4a038c62008400f8015056a01bc6df84b900be280c02881e709da23a433088490d2622bc31482ad07620c82501c631002a36fc25c805f056a01fc67c8db31a1a280c68384ed0a2e0a6408e85271401280e02f805309a2135467e857316962d54501853118aa2d8a6dfc06f056a18c400f801509fa12ec6df83b1055a22b44578845109221a447480990136079c6b28031037633e46838cfb02ba36cc02984e909aa0cd41a18d0d19fa1dc468587551ba136fe00a86310976017c15a807f0042007c19083190db21b8c36f8d0b1a1a1d546e68cf91b7e15ac67d83351b9e13b43b8805309aa33f46e8c57316c9373e14c8663023a281a6e6c05f009a014467e858b1a0e13b42b8866316c9372e36f83209b9321a46e3c953115936fe02e8db31a1a01b4285850709fa0ad4307860d0082008400f87551b7e0c8c18e83190dc61b841d883c7055a172c45688af108a2124434890110ee23a44a3809b1b2e070c6838cff00a6085467e85730e42169c2d287c30bee14d468780cd0932)) (q (ReplayFast.packedGroup 6 0x160c14c84e31c92148430249719c6a1f0c0168cf7005600bc67d827119f201cc71e80511a9e340402c805b000a00046fd810f03ae02d44b882b11ba6343436883650ae6191c729c16d0e56391e44a890f129d374e0398051005204bc099850f1a121adc286850909fa194472985130a42374c2e58a0311ee1e0c424862f124218c433b4dfb805a33dc2878d090056015c02c802f19f609c467c8e3d1c6a1adc0af84fd00e601446a78d0100b600140008cff0bf2157c47a8845111a391c68683651bf5391e2878d090d6e13f467f85f90abe23d4422892b0f861434284805100e6391c0148133025e394c28985210d5e172c3ec8d149ca7194426f84e3095a179439d85cb1ca31e0c3174e4f8746068271ac02d19ee143c684850d09fa00ac0178cfb04e233e40398e3d00a2353c680805900b6001c71a8d0d1c9e33f409680290c4e062c67f85f90d6e191c2af88f5108a244c6f18d0b1a7a13a472486050bba15fc2714e499a121adc4bd8e4913a9200e40189129c9f38d4686802b005e33ec0168cf704e233e40398e3d00a2353c68083650da2143c68484fd00b2016c0038005000215cc0b6888d111e2254422884910aa23d448f88bd122a253c18683231c9e17e467f810f03ae02d415886b70c8e19e433b8de30e4e1e343188d0b0ea21c62727c6b70abd38d60168cf70a1a143c1388cf91c7a0144039802f19f6016402d802b0ca238d467e812d0b0600a4271818b0a4233fc3028e410bf204444bd4e359c7a00b467b850f1a12142427e802b005e33ec1388cf900e601446a78d0100b2016c00286b71c6a043c0eb80b5056225c4014812f1c9e144c2908dd7140623d447b8845109222ec49086770cf218c4319878d1a161c5c1a783231b16340a727c07300a200a40978133021e075c05a850f1a121adc328850d0a12138c26f80f701ea15f427484ad05e2084450185cb0d8634143178a770efa1f24124824b1c9b20f468749718a1e342435b897112fa13a46fe86c29c6b00b467b850f1a121adc0af8e3d0ca2142427e827119f20144039802f19f6016402d8057005633fc2fc855f11ea23e4422884d111a24147238029025e38d427185211406392e3a2874f074a0682724c1110d8538d671e8651005a33dc02d802b000a00042b6857d02da16a45018e349c8f14342878e411c8b0a540d04e4199fe17e468486b700a2390429086051376275427486c29c8333fc2fc8d090d6e194427184df0afa13a430286c313a938fe41f8d0e9be737cc4754db99b72341271ec27119f200ac0168cf7005e33ec000805b00b2341c71e8e431c82013467e8cff04ee342c32480071c7d390e039810f03ae02da720c02b005e33ec0168cf704e233e40398d4f1a0200ac000805b00b200b467b8d071c7a09dc6858649000e12f431e8d090a2a378c2638d5f9abe245271fc5710992239c42288f5120214542fc855d0b461adc2484e3d8c92143c68485151ba631642634e3b92a6239a71cc93311f538de00386330c3138d61ae87510e8d38ce2fc855e9c4704cc09785ca9a9f098c6a74db38052188425e427180b200ac0038003000209c4686864705be36cc13b8d0b0d9a146c06688771092245430c8db58c6212f26d9c02d19ee0b7c02c805b000600042878d090a36374c0668d9591ea2c864a9887491970b7c06648b98eaa1b342d3890112062114424894512761c84306870490fb254c48044919a720da631e8d08857b15bc2fc87550b5109fe477861910aa246a138c02f19f6124467e818b04e109f6681833b1a0109c61388d0519fe07ec1388d05092233f40178cfb00b2000c00082db019236cc1d883b91a020e046e54271805e33ec2488cfd031609c213bc641097909c667f80590006000416f851b019a21dc42488af055e0ec413887c30faa09dc68742798b06341a13bc87d10aa24d46e64271892233f41c3802f19f604b4060805900b6000c000827703ea11dc23882f305d209c40c4851b019a2c847114277805e33ec2488cfd070e372c68084270e3600b467b805904fe09f413c8277000e000c00080c910ea21dc4228849114624e445788bd122a0abc15483b70562340c0f08db50842106c3c68323069e342c3678d9506d2232c43388b9057a378c31986450c921c0468387510b061d326dac0591b6938c642c890a9b67000c6d94e2980ea07440dc4e23800e00042b68583098a341a501c61f0db61b745014e158a1201dc27d4e038cc213b2590c8791417252c4754a039bb2172a248c02f19f60164001800105be124468281ff0192385443b835d06be0d9c4248d011a1a22bc7118dca89230b7c0178cfb14160d742488d0d1a5a342c3668a0303ea07dc0b28cff0eaa191c5908e030f86146c3908df50d612c8602c800300022c82701c4710932343c3e28e029407280c248c4910faa343c3e182df1c05388606686af1c3f21f448789349c07016400180010a36033443e8855126a38826e6c51b1c41357623881f502d1124616f8059000600042488b218762386471488ae8923357467f8a0b06ba00bc67d8dcb1a02373430d861f0c7a19043218e031a12342c0fa8471091a124424a8d0306aa0b3c1db8329056e2c826e6c02f19f6282c1ae8dcb1a0200b467b8d5d19fe075c16f805900b600ac00180011bb2146c066887710f2212442688af11d6) (q (ReplayFast.packedGroup 6 0xae433b423f894208fc0fc8cfe9a2f345c749830c9d8b24cc4604ec3800a1b3c194830c9d830ae41564ebf9a023af61bd858a9d733ae420f423f88f2128467f85f9047d3aee424888f02d938de367800507620c444628e3710b2247275cc41d03760ac404d4eb78da61d7431d87a90e1d376e36f865106f6372c3a783c70792376a401c34f0f5a1c4a07dc4fd0a1e14242868d0901f6200a758c61f097503ee328835d1d5a342c319802b000e1adc758891f108a2234489892b1bc6186468086cb1d361d3c67c856d0afa15dc28d8e9d01f63412758c63306ba19cc3cb8d0303c23ac475acd011d67098c09886df06760c72758c6330ce61e5c681867705621e34003800506be1b3c6f18d051232123c4288e2d08422304757c32307620c3a756c6d30eba1d1a755c1ff02d13aa61048e29877e38a248ac845122638da401c651000a000440186d30c821d7438a874506460d3c1a1856d1a0634041db8df10611200e2878d090ca200ac27e8d0b1006139435b8915108a24ac7448d011d3633e428d8ea785be1ab248ac6b70c6600ac003891f0ce61e5c68181e11d2a33fc752888f1122212442689151d1621e430c8d010d96098c74d8ddf19f23a5c6824ea5800a0004751816d19f215b402884e09d4700140008ea183ee059a74fc13104c60cec18f83c3078a172a74ec37b1b960f1c1e485ca9007342c2878d090056001400084fd100633fc0eb86b71d2a247c4908845109222344958e8911ee340474d8cf90a36156435680c302cd3a6e0398e9980a2353a74bc0030002146c0ff82e101a53a563198007000a19cc33b878d0f2e0ac468184a1084a1084191833b076234041848de31d27230449989189d232114747c88d02d93a360ff81669d13244c7444e8b922a3a260038de29007001400085f9100615b40b6888d111e21144248901122a168c2d486e91c6d3a1e0288cf89007194401580070d6e3a1467c807300a2353c2718d010a26378c40185549d0b001400081f7020a059c2af88f51d07254c4464e81821e33e273fc5cd0c05368e15b867a9a6339f46858d2d0c8234c439486cb0da21d446d18d009cfb1b343aa87209cf718cc48f867a9cf31b3473bcd9b1ceb251c42489151c6d39ce16b835d06ce0d946828d010b1639046814e718e1e1c5c3a883430e4e1b446804e6d86ba0d9c7368d049b371b346cd4e6f86ba0d9c1b28d051a02162c68182b50136070c67f8e6d8422126423a4e6b800a00040b64e698c92145435c8d769ccf06ec0ec809b0576340a732c6b70d51379633b86790c6218cc3c687951a16340c3698de49cc70ec41da83b91a0634040ec833b0845398600182a89cb700146b140fb8d521ab40028001088e110c0b840f981f2007407d4e55921e21c2727c2b912e1392e002800103f205a2722c3b31b0d39060018e3d856a0aa268ac7af094220f24b8c0030552160e33b8271915a078e4a9891e80b70014001800102d2384406940599c22032a02bc5f70d761552017c6490d6e1ab2016c02b00ae00b4017805919ee33ec1388cf900e638f402889711c8633fc0f18cfd025a00a412f82610c42189c3168dd9097217e402d8d0d0b06138c290860512f6044472d405b805600b467b827119f238f4028802f19f625c40f18cfd025a01cc01486211c8633fc2fc82771a1634e46a78d0100b6001c32387550b56240442288bb122628946f18d031a12078416580bc83c725c41388cf91c7a00bc67d802d19ee016402d80570056392c6868e410f86390c67f82771a1601cc2fc8e550a2639140f18dd9017a18c431e82b11a121adc2ae88f511ee2114424892b12421abc33a87911a1e1f5468a4e458a3e148467f85f902be01cc0288d4f1a0218147228e4f0052097c130862d1376396e32884e9099a0a841d783a30e95393e099812f1c9e1f642e54e558ca2057c7218cff00e601446a78d0109be138c274857d0e861cd472a86050c1216dc6ec87d5104218f468282251a120d7c0fc86b715d139567218cff0bf2057c13b8d0b00e6353c6808e451caa00a44d289d706be1d6468287d51a1d395667f85f904ee342c0978e5b1c9e1f5468786c70eb233a2725c02b005e33ec0168cf704e233e40398e3d00a2353c680897104ee342c367800500020d942b986470eaa05b472387269c8338f4328815f005600b467b802f19f609c467c89711c86015c72a85210a3e39042db8a03096e13347254e418a3e1484721815f00a201cc7228e41099a12da720c65109c213a4720825f04c218b415083af0e8939063028cff0bf2057c6a78d01005204bc7208e4e9cbf38d46844e55805600b467b802f19f609c467c89711c8638f4328815f00a2015c271857d1caa16cc2db8a0303420ebc1d187469cbb21544844e559c8633fc2fc815f00e618147228e5504c218b44ee89c30d4e37ec17389969cab181467f85f902be353c6808029025e3954727c15f19fe3414112835f03f2393c5734e5b8d6e39666848e578c7a12f272ace411c2a18a46fd4e41940637ea71ac6670c5d37ee0d08373075e1d1a6e9cd7102d925c61388cf91c7a01440168cf700e600bc67d805900b600ac27e850f0a1a342471a87c312e233f40968029031633fc2fc86b70abe23d4422892b1ba6343432386a90d56144c16b82dd01fa086c6824dd399fe17e431380511c82) (ReplayFast.packedGroup 6 0x21cc75c4f1b8f5e13f43688ed71b361c9c68587510c760d3c38c4f1383c233da76bc6d1000a25144a38845109221a445e8ed7061a35e467b83230762078420f4e779a1a00ac6848e771a0a0d9c7898d031e32340413181311e36342c1a186d9063e0ec43e588d919f2014474d8d4f00f606dc28885b5079d23661708e9703fe113c43d893311b13c7e0ff8171111e21244578f1d80060adc1564f1b8ae63c2600280011e113c661b38eda9e27343468283670ae600ac0018f131a02098c098833b1cd6223c44a884910aa22bc4a78d9b1a161b6418f83b11e2f0ab415782b905b633dc78ace9b19f13c4e6868d051e1715cc7854f0d8f5a0d3c36883670ae6190438c87510e4e25144a3894f108a212442a8869117a225476b8e4b094233fa785c6d106ce00140018001077235e445e88bf109221344478947116205c43958447055d39de68484fd1cee340c7858d011e1a34b468586cd122b245473dc797056e39ea786cf0d1a113c460f1888c924b21444924f0d8ae63aec7868d0a9e1f247c3394ebb8262098c002800300020d0c36c831f07620adc1568ebb115d3c362b98e789e1713f46848e771a060d9476d4f078da200141868d7907c20f7433c4edb80060adc1db8f069d9f2d8c4a34e778ae60014000848f1d9e33dc73b8d0104c6162c1de8ddf06ba1b646858d9b128e253c4248855115e22540b881f51db611ca73bcecf19ee123c2b986d106ca39dc685834f0f5a190438c87510e4e25144a38845109221a445e8ed69cef0d9436885731ced3b3e2b9800500023b3c68082630b16377c1ae86d91a163c260b68e471b353b3e0f0848f0ae6000c1b28ecf1a160d3c3d6841f084a0ec41588f079af23c164608eef855a3b8e42888b29d9f366c7458955128d03ee015865101f63b3c1ae8ead1a163b8c6818eef0c7a3c0c6828dad06be34046e58d4d1a9e199c0db83ce9e0733dc28585070ca23ab46858ddb1de63402772c0030002040c28d8ee5019612640fb8cfe9de728947798f01917e252c4584ef3876e3bca777cd0306ba33dc32884fd1a120aec3cb8eef1a0a0d7c680826302621b7c6e5831d0e8e0ec419187511dfe21144568ee69dff18cc48f89391a5e1c02777cd090f2e33dc15d8633000e13f433d891f108a22b44898de31d9a3402771cecf06ba03ec67b8ee10ca23acc680835f1a0a123c77185070a161ebc775884510ea22b47778ef89dd71ebc2478ee111463bac457884910ee3be41e08efd877e172c7748cf91df7040c76e4ef988e23bc477b8cf902063b9277bcee90432172a778c6db0cce1e2a775cee11dd63bbe1d883c1077e38642e582df1ddb3ba467c4eeb88de11c416b81f51cc20ac4042808f0842076467f85f904753b8e1ae8eb31a023ab468586cf1a123b8c48a891e9dc70d747568d0b1a1218cc67b84fd0d6e3a4a76dc00305ae3b4e15c82a89d9f03ec67b84fd1da63424283850b1d6e342c771884510ea223445688bb1db6340c7618d011bb63b3a76dceb71a163b843d78edb1a0a3a5c67c8ee91dce0ee47764edb8ca200142478ddb1a021b3c7758311061a21ac1d883231092107c47b81d919fe04247518e871db53b8e07d8cf71da6342475b8d0b0a16141c45188f51dc6340c1208d051c273bbc7098cf89ddf18f47708651005601447748d211162213445f8ec31a0235346a7866700f2172a120ceb71a16142c2838ddb1a023b0c45e88bf1092213443b888f11620904081810919f233fc10884991dde3bd423942418ca213f41208ef11deb0ec4779c0031ae5090623c849919fe17e40e182409de33b9467c80511db633fc10884731ddf0b5c7204ee58006000428d80cd01960b5c0fa84729dc721a427e80fb19ee3b4c6848eb71a16142c2838ee10f5e3b8c6828ed90206042467c8cff1dd207642508eef083e108419d8ee51a0222cc7628eea9db31ebc45188691d6e342c7708651047e384c67c8ee91db23bbe1d88ee71162213445f8eeb1ddb340474fc6df1d3d3bae3678ed69db323d47098cf900a221a431e8eb9067634043678ed7117a22fc424884d111e22c476c8ee508413ba602886510afa14842714ee785ba3862772c2b105ba3982709c00500023a5c0ff8e129dc703ec7698d090f5e21a427e8cf71d6e342c28585070006123c6ed8d010d9e3b5c45f884d11623b7c0818085021233e467f82111cc20ab416b83b108e53b7e27e88690a0e142c6ed8d01091e1ebc75b8d0b0d9e3b5c45f884d116222f4424888f10ee23d431e8ee10ca23b7467c80511db23b6c76f8cff07820efc10885cb0afa17fc29085ee9dc31b742bb8dee9db700140008eda9dbf123c3d7842105623b7a76cc02b000a00040ec8cff097617e476c4edf891e1ebc28584fd013639840dd82d7084211cc34582210422181441e4edd8006000428d88ca9db717e47528ed982da13942b685570a26138a76bc00506220c341d883231d72107c0848ed583b233fa6a6c2631a993b4e67b800309fa1adc7648d0b0da619043ae870f0e2a200c3c683431a06340415d8679123e21144568ed1876e0ab2764c6b70c663b2468182bb0cee247c42288ad11763b0c6808ecd1d9f34846824ecd80060dec6e58ecb87620ab2764c633000e000c7648845115a244c6f186191a021b2c131813106760c7c1d88ec09d9318cc763c91f1d27)))) (q (q (ReplayFast.packedGroup 6 0x1ef43be8f369e43343c68486bb0d8a33aa743cd2d1a1a1b4c1a78e870c823ce438b85d30a213a1e369802b0f49245607a8cf887b301741ae80531a1e342435d85f70056057c73b83d91a0a0d9c1af8d0d1a02194436f8e9b1b961d3c3a38cf90afa3a1c0ff8e7f161606cc11443d980a6342c684805d06ba13f41ec8d0d06ca1b34680858b122a340a1eccd0f1a12342c3c8875906ba1aec2fb84fd0ca23c8468183d91a021b7c70d8dcb0e8e15f41e48e871cfe1ee467543d98f2218cc36783290e0224e449d893d108a212442688bb12ca248c6c3881107b219ea790ce771d7a196c6804e779a1e342468587910eb21aec2fb8f2119c233bc7438cea8cb719446878d091a161e443ac85f70a1a39dc2be8e7f0cb61b6c39787b719dd196e6878d091a161e441ae86bb0bee1d1c74389d519d61edc3bf877d188a18bc183865b17ea3c9e1a287749d0f197c36482950ee939de3288d0f1a12342c3c8835d0d7617dc3a7874d0db61edc720860301f7177426d84e901f53906675865f01f70ebc3ba405d80a6343c07d8d0500ba34342b987570f8e3cb43944d678262340202ec0fb1a0a014c6878d090d7600ac002805d17d633dc320870b06460d3c1a18d031a021e5415d83b31ace0c246efce4b123d1c2e36986511a1e17dc38b87150ba614442dd84f309e239fc317870b1ced2fae6828d0f17d6340c23e8d030da619446848d0f0bee14343208ddf0afa39fc79a8f27068634026efc7950ca21aec2fb87450ea220444b2884912420adc6b34beb9a0a343c2fb8bea8e171b4c3858e8697d707841a786d30ca2343c68486bb0f4a05742be801f09c61b142ee87c919d9017632880fb1a0a014c6878d090d7617dc68587911bbe0174681850d1c821f046808beb0dbe180c2ee860b0afa136c3a281971cf313a43ba4ddf9a1e342468587910d7617dc7908beb19c3173430185bb0a212fae6878d0b0eb233bc6758c2f074a2faa02ec7591a121aec2fb802b03c201743c8800500023a2474588451092258c4478809102210ec0b340fb80a603ec68785f71a1234342b98e791a161d5c0f1487d84c61b646ef41e3800a000469e84e502da16a443e888c81f734240298d0f0bee19440f180fb19c21b4c3208f390a2217342e98717069e340c3ca8f2b19b53ce66878d090d7617dc2dd84f31cfe3cde31786c513a933866878d090d7617dc68587590f223c84670857d1cfe30bc39c8cee9e43174c28885c50f6d33866878d0b0eb2309c6728ce106e62fae32f877481f734240298d0f01f6340c7908d0b0da62fac131837b1a552fae0298d0f1a1203ec6818f211a1619442fb8d0117d615f473f8f358da6343c6848d030f2a14343208f2b0f7a1df43bf862f1e670edc4d64f2b8da630bc39c870e9e4f1b4c38b87150f7a1df47434f219c823404284850d1bb503ee0298d0f1a121aec2fb802b09fa078475e8d0117d603ec2be8d0b0da61e92362c6c505321b02743c62f0e7226923d2c34f03c2142428686410e2e05743d28e2283c719440298d0f1a121aec2fb802b09fa15b470d8d0117d633dc0f18d030f2a390415d8d0b1a7a19042728d671242212447b80570abe144c0818e8709c5078e2b686511c362fac0f186d3069e190438b85d30a2213cc2788f1b8c5e39de01084e283c715b43288e1b1a02014c6878d090d76001c27e8d0b0c661e446f1867303c6244a737c30d1c97211445d4e1b8dbe386a5f5c0531a022fac6878d091a02340c7208d0b0ca21b4c3a2875f0f2a1aec2fb802b0a1a34f432084eb0d8239b40eb8e4b0e1a33ac30185dd1dd232fc28d8cf89cdb057c6fd4e4b8e2e05743de877d004e18ba720c7950c663b0c19487590d9e38de462870110b2250a5f5c0531a1e342435d85f7005613f40f080fb1a1619f61a786d303c21944284864102ba1c5c01387a50cd618ba07dc6331c6e3a243ac87910d9e211448f893912c619f4380881105620c8c23c841a80a703ec68685731cee014c68283670a1e33dc31e8beb1a0239046818f2b128e391e42488af1a41390631e83670ae61ebc19d8e6b112a21544a78d9b1e4e342a5f5c3670ae62fac68183b31af222f442489470f9634c25f5c3670ae613f478d8f0d0942342c67f8d9b1c8e392a4f2c2150b95014e27e80fb1a1a15cc73b8f2106ba0d94680858b1a0634b468586cd0a1e33dc283850b0056001c00182b51c820ec41e383c9055a22b44588845109a21a448089170c32014c6a7807d17d60cd419f8e6d05ca0b8c07580d7059a27940ca82a10c9e13a426f49e599ee340c67f81ef0212070c4f24e6d9cda39bc0848cfe97d733dc6868d0b0eaa04c413184fd063a189437185cb0a42137c27284e902ba06ec0f7809b032e16a42d3853d0ee21bf45f54e4186ba162c681813104c600ac003831906420cd419f86250dc61b847998e41115e22c4424884d10ee245c772861919f2014c6a780790b960884290847709be0b9417184e909d60a82799c2d705be11dc67c82190442172a798c20919fd3cbe42489030b4d3c862b98f211a0218f47968f2b9b363cac6854f2d800a00047044f2b8f523ca61a18f278db21c5a792c94b117d3c862b98f211a06001400083b71be235e2791c0ff0abd3c8627e848f0f5e3c6c680826306760ef46ef841f0db207640f08d0b19fe33dc6cd810912a2) (ReplayFast.packedGroup 6 0x19cc3cb8d0303c23a5467f81f902ce223c4488849109a3a2c43c805c87b300ac43a8e8900bb3a5c78a8d0080a7057c0298d0f00ba0f640f18d0307ba34342b987571a5a0fa438485dd0bb627743e28ce693bb277426d866319b927766868d0f0c9e1dcc1d287c518511c266878d0d0eae18ec2fb8709166a343c686875713ba1f1467849dd8fd627743174b358d961b643938d01128e212445e83b71af127766868d0f0c9e1dcc1d287c518611fae1308263134a0e941c847098cfe1ae4254c7c519d90fa66878d0d0eae18ec2fb8e7f07d2162425486870e121ae46744709875e1dcc3318d3c89531b5c0028cdb1ce20c8c1a189471a02212436888bd06190fa66878d0d0eae18ec66c8c21139e311c1d286810e121dcc327862e87bb18ec68785f70ca21b4c1ee87470e8a15f473f83e90f1a1a043438bd51a9627543f789dc87d31b4c31d870e87bb1b4c32881e30c76343c2fb87610ebe0f742be85770e7239fc1f489db0d021a1c6a586b913a90fa63698f2b1a02340c68781d11a96097c13089dd0fd61fb44ea89b506020a840ca84a883a3199c3348dfb0baa2cd42e581d119ed0f7632881e31a06343c1f48ee919f20f742ee84e30042352c341867f0a1e33dc35c851b056a2d621eec5bf0b7a1944681863b0bee33cc34686810e1a352c6a6899f13160f741e889ac99e719442fb863b0da6276c6798d0299cb34042df85bd1a0619fc1e886b9076e31121f4c6d30ca21d3c3af876103c6340c31d8d0f0bee057c73f8db70d1a1a043868d4b1a9a267c010825f04c2262c1c584e107d201a467289b49b6f39fc0f18d031b6e343a6fdc6830cfe1ae456083f916cd36de2fb86510c761b4c4ed8cf38a1e33dc38b815919e52cd633386830cfe172c35c82b5076e06b459a4cf395c2352c4ee89810fd60fe44ea868b131533961c282a1092a37ea570c67f15c1078e3b58d0f0bee34346968d0f0eae15cc0f14cdd875e1dca66dc6d70e2d311e6878cdd1842336c3f583a519ae197c3b9476b869e1ed431d86d30e2d0f660298d0f0bee057c685875907b234342b9840f0ed6311c2d785b10b9a162466c4c479a16343c6818793081e1d642fb8c4719ca16f42ed87bb19dd33966858d0f1a061e4c20787590bee39fc2c48cef0b861eea623cd0b1a1e340c3c987590bee336467286030b7a1eea3b5c3d91a1a1dac5f9c35d06ce0d943b7cd050b1634023b5c3d91a1a15cc7848d0a881f1dac14e876e87b3014c6878d0b0eb201742fb865107b20d7428580fb1dc218f42be8e7f16d6340c3c9840f0e8e33bc36d87ba881f342c6878d030f2617dc39789db0d0235343178d01081e0ca44cf49db93b618bc33f86b919d52dae73f8d0f0bee342c3ac863d0a1e33dc285850706ba3acc680835f1a0a1e9c2e58b6b03a60efc3978bf3188e1a34340862f1302023c4c54c479a1e17dc4ed8bfb15c218ba5f9cd0f0bee1e345fd8ae10c5e27543f589dc95c31a0c62340fb9a1e17dc685850b06ba19443a7874d0dbe1b6c68080fb1a061eec3c98329081e2fe45f986030bc20594570440f87520d54149877481f70d74328874f0dbe340436e86db0c52187c3a68d0f0bee143c67b840f1dd203ec67c8103075e1dd414c829f0cbe047435c8a6a881f0d7c6828d0f0bee143c67b850b0a0e39fc2e581d3077e36dc207868d0d0e311e35c8b67011e2b02207cd0f1c8233cc6238bfb0fea0c1c3488c61081e2fe26dbcd0f0bee1e345fd86910d7233b462287ed060e31742078bf497f71a2c32f8f2708450f6632880531a1e342c3ac805d0bee38d4681879307b215f473f863d17aa30b461789a50e5e36da5eac73f0e72275c6db8cee87b3342c0298d0f1c6a340c3c9865100ba17dc28785070a160f643a7874d0dbe1b6c68087bb065230bc5ea86030bba0ea473c84da87b333dc6858d0f1a061e4c32887590bee0f643a286df0db634043dd832919de2fec301839f06aa3ba4146829119f2047453cc10314f138d632880531a1e342c3ac805d0bee143c67b8ee10c7a1cc42be8e7f1cde30b454f89a50e5e38d2737ce7f0c7a343c2fb873f0e722dac4eb8e348e6333dc2838ee10ca2343c68587590e620f6479a874e8e6333dc2858ee10ca2343c3a286cb0dbe1b6c7378d0087b30e94398877505160f62743ccf71dc2343c68587591d0e15f43d38a9f0e722daa3d3c3c10f4e3bc2743ccf71dc219446878e870e9e1d3479ac6db153e3ba407d86b919ee33e40818d0f0bee28ac615865f18aa0a6c3ba4a9f8a16141c68785f71cfe172c61881d3153e023c596868d0d1630bc3f58c2a9d0f342c75e8d010d9e33dc28585071dc21944687875906e60e141ec86db0e6239be5b58ee90d7233dc67c81031a1e17dc015800509fa3a1c2ee860b09b6138c0ec84e5003e157c0ae88f5064639ba743ccf719f2040c5368ce918aa012c03384e096d7142c2838d0f0bee39fc2e58cf103a62b0c0478b690d1a1a2c67787eb19d10f663288d0f0bee1d143ba82990cbe198c26d84e100a233e429482e90d72177416f8bbe80bb014c68785f71a121aec02e835d07b234b468686510da61d3c3a3857d0ebe39fc7438d030f2a3c8467b82bb0c823ce428885d319d62dac17e86c89e57098c6954f219a1e1944369874f0afa39fc2fb8d0f1a12340c3ca86510da61aec320850d1e42)) (q (ReplayFast.packedGroup 6 0x7463068003084a107c71582b1076224a4156805d90b222da029c0050002014c3e1805d1a1e0fa41b183e9066218ec029805d0846343c2fb815f0ca21b4c1d0835d1e5634041af8d050fb61ae42308d0302aa352c4ea868b0d0e0edc4c589db135a0fc422989b482ab1b4c31d86830d0219fc3de8b6713b61cd41fa8dfb03a22fd40aa856488c30fa43b5833087431b4c31d8d0f0b861d6c68184611a0a11f44058d4b1a9a09844d289b507420e2a405c75b0c76343c3c186810fc61c441a18ce488c31b4c2e1875b1a0637ac68087bd1a9626942308f328f7b18ec340870e8eb718ec3da834f0e21170e3a8873719ba352c33f86b918550cc61f4805300ba343c3e1800500020cc41b1cd0d0ae61d5c6968e090e490cc61f4805300ba108c3698281850234144d08d0f1a121aec21185f70f8613f41b18d030f2a11f4406896312ca211442488bb12420e5c19886310ce50e5e0028323068634041d9830886c7343c21185f7069e1904198c6d306621d4438a43319a1e342435d86c51af230aa140cd0f1a121aec2fb87d90d8a170c61582811a061e5467585d30f790a066f58d0106c61b9c0a0802d07aa0d3c5fa8267072e0c1c1988c45118e1194233885f177e2c2c45582d902ca0a0466b875b0e6a33a22e1c5f71a121aec3a1873719ae33a42c88ccc87d3014c02e84231a1e17dc0af8d0b0eb20fa41f1880b1a1a103c2b98cd90bca16242e187e0901734143ac85f70f8619445fd8d030f2611f44058963108a22ec7228d0104c61b7c31e862f0d02276a5fdcd0517f636b61ae835f1d692fee32887590bee1cf466e8bfb166b1f0c3c1867f166a1ae46bcc73719d133764eb873713490f8e6878d0b0eb217dc3e183e287d301746878d0b0eb2014c21185f702be0fa4686840f0ae633642f285890b861f725fdc63d0c5d108e2ef8e7e87d3014c3e1805d07d2343c68587590bee19443ed87d91cfe143c770863d0a0e142c67b85cb011e340c3dd879319de1cb44ed408f9a1e1ae468587590bee074c1df8ae1084618bc3968ce915861a2c0478b688e7b1cb439e8c2c8847343c685875913aa275c3438bfa87d3343c68587590bee0f8e27e8d090d7618cc3c8880912ca2124490867280bb014c3e184fd00ba0f8c31d87a919ba34141f48d0d0ae634b42118d031af23ca46804d798da20ecc3958ecf1cb5108e69685730f5218ec1a784231a021b647358711112a1d4442a894f0e51108e1a78d2d0ae61ea43688f0d0e5633dc4a382cb03c2212421188bd076235e21f4c7a90c760014369875d04121c446818323068634041af83b307d20c2266ec7c3000a00043ea8deb1a1a34042b98d2d0da2394a1f1c05d00a613f468483e31a1a15cc6968cdd1a0a36b436c8f0b1a0136b627e8d091a1a15cc6968cdd1a0a1f0c0158dad1a063c64680826302620d0c18f83b10f0a23643f38cf90b5e16ec74d85109b5b34b42b9802b00060d3c7858d0104c604c418f8e6b0762223c42488af1e2d33763e186b719ba340c6d68d011bd71b641a1813104c634ac6dbc461063d36b6368872b128a251c4228849123e22f47834cdd891e21f43d68d010da23b5c39543e380ba014c36987d51a0a0f8c4d0c35d06be3cac68043e380a61f543e7805d0da619441f18cdd0e863cac22589a11bd533ce17e86c2934334146808d0307660f2c4d04cdd80a61f54682805d0da6194468487c30896340c3208f1b0a26344c732889d915e162e4aa892c88971d74369880287c71f3c279866a8633174c3874225800a00042fc847b03f2059c4468891108a2134451891f11ae08f422583e707c619e2104c75d0da60d3c3d6871080bb014c3e1802b02be13f4685805d1a12089468685730d9a1d543908947109222bc44e835d06ce0d946828d010fa21f5c13181310b16143c6818cf70c7a141c2858cdd041216242b084bb09a618ba104c3651a0204c413183671a0a0d741048625064237bc1e385ca84130d741b38d0506ca34042c58d030262098c2b9862f0dc6172c1e3831919e612641048e7308d933ce67f86050bf2070c0ac8abc99bb098c3148ef50641227668582251a1a1b3402987c30ae61d54796872090cb219444e4c4784c63402112c4fd00a6342c02e8d09005619443ea87cf1a0a08941ae835f1a023acc618cdcb078618f46a643c38c3a36b41e781b71a9d089602987d51a0a1f3c32884fd1a16017468487c318620f0c1128cff102e33746234ce79d36340266ec6831cc63b9c46c88af19f22124028892d09c6144c68c4c319a161f0c3a18b34844b014c27e805d1a121f543e987cf186219443e182251a0a1944623c63d1a9a11263848d008787001400084fd0bf207e40b3888d1122211442688f510f23a5c67c805109c6138428984e50aae04246ab42259a0a18a431586810cfe1d2c42082dd0e1211e4680837f044a340c1da8ee7089222bc4aa88d4844b04c468282dd02be128424f833b19fe0b9c18f85f903f20f0c1128ad498631f0c39b8b3497ab0ec446c8cf8966b341401587091a023acc6e583b1079e23640db89dd9d3233e2384c6cf0772396c1f4cf011dcd01763e1805d1a1a15cc36687551cea1c8202ec6330faa341435b805d06ba0d7c6808eb31b96340c1d887970ce6247c1ecc845115a3c7202ec6b70c6600ac00280011d9233dc1ec8845123e) (q (ReplayFast.packedGroup 6 0x13f435b8673123e2484422884910ea23dc77d8cf900a2084426f825d066313947914215842a0cc42388875080e1adc422891f1c5908fe0ec835d1d6634041af8d05091e342401584fd107a20ec1f486b3047d0d8e68380531a1602041ae8eb31a020d7c68282651a12191430684fd19fe0d8c3c6885109e2142467b81090d6e19cc48f8921108a212443a88f71df6157c67c84e51a6521463d085d30f1a341c1ae8eb31a020d7c6828265091e342432286130c1a13f42888ee103c21adc339891f1242248c4228849109a223447b893d10a21d343a888250dfe2b0462e8cd70b1e08dc2af4851800a00042b6857d02d2388c2e581f51c510d8e1ae8eb31a020d7c682848f02be20f441d87630eca0d8a23ac42108de0ac416b897084cb342435b85f919fe07642f8848f1a12183427e82650f1a174c3d08673123e211443a88ad1dc20cc442e850919ee3bec67c821108e211d41d882d71c310cc6774821519f2097407f8edc84cb17e467f81d90be2123c7598d011a1200ac27e81d1107a20ec11fc32306961d8c132823f0a1a33dc41f842105fa0cc241fc613000a000c1d8830f0827230415c8eee86630b4421042659a12183427e850919ee1b0c17b8475042233e416f8e4e847f14440ec8ee10d860afc17b8dfd084211d403a83c113c902066858d091a0e014c32284fd06620204681823f0b9a099435b84128bb3184c306800500020ca476185d9117622f442288491272223c383859102d9104e68487970c8a18340158005000213f4339891f108a223445688bb1d8634043de8d050826144427984f109ea35346a784ad00a2136c67c856d03fe05c2209c6df026218343398923109a24f448f8845111a191430981d708251ef66ed8ecd0a120aec67b423f9a16340c029823f1a121adc68487970c1a00ac27e8673123e249c4228855117621c47618d0102621b7c3de81bb0baa075c67b85110576026c08184f513b91ef630686731246213449e891f108a223432286130827348c3a887450ada39aa11fcd0b1a12340c3cb805309fa33fc11f85d30f7e171428886b708251dae428887a88271e5c306802b0ed619cc082891f19f2211474d88bb1d86340211fccff0c8a18340af8c2f0746068403480651d4a322c537888d0aa2211478740819a0e014c1988d090c8a13f411f85cd04ca07642ff84131a0a1ef43c6882b0d6e3424309860d000e001400084fd0ce6247c4228843111a22ec41f8ee101023a7c68083b91cb51ef668383310826341468486b70942076427e81d106761122209c5ff0b9a342424787bd0f1a1e8441586b70825217e770885c88273af468081d91a1218340038005000213f42098673107e247c42288431dc22174040c50909e233dc0408ab70d422b1a42ec5111c463aa42e547bd891e076468486b70f79216e30980050006109420f82b10762203678283108f7b3af468086130c1a001427e81d106460c3445d8845123e19dc1588ee108420f041df85cb057211862848cf68827184c3068005111a223c4228849123e22f46f48e2a84cb33fc302857d1dd2177467c84db09ca1adc742423f9a12014c01584fd04ca341411d880d08c212842098cff0f7a223442288a3047e03fc084810519ee33e403980b488c313f46848d05047620343c684610f7a33fc40580ff0d6e20fe322860d000a00043398921109223dc2af855b09ca144c26d856d02d91186309860d111a211448f89390ce61acc41f87510e02348c191813108c2340211dc1bb03b2078467f8cf703f21ef4084889104762134453480d8c2600ac002880d094233fc3de888d111e211442488a3117a08fc084810519ee33e474d80831a012036309860d000a000441e883b07d21acc3a883230676340418688bb117a211442488f51272223c38287bd19fe202c07f855f0b1e05b23dec005000219ee0fc816684cb342402986450c26183400284fd091e3af468082650f1a1ef433d8751107e1acc339891f108a223445d830d06220c8c1d8841b05fa1b0c14986611d4a33fc40580af05a1202e002800104ba07d40b3467b8c8a184c306867a8f7b1e3468484fd03b2078467f8cf702121adc3b5c6450c1a19cc48f8921108a212444688f71d4a13942af467b89fa1adc22945d98c2618340028e370619170e6fb88ba88c3184c3068005111a223c4228849123e22f433d831105620ec420d4453800a0004339891f1242248c4228849109a223447b893d0dfe348c00f816d0ada163c27185130aa909962478d0900a6057c41e883b0ec61d9413281d906c71b0c14b81a084cb123c41e86b31d7a340421383d50fd21c6c309860d028200b400284fd07d20c8c18688bb117a2114424891f111e19cc33b878f05620994770842107820efc15c82b319ee00cc286850910b621742e5886710be1764774895d11be33e43e68ea3090e318a198cd090c1a001400083631a061e5c229891f066221142ca8e8e88a71e5c27e8da286c717e467f85f11a12183427e81d90942114c230832306760d8c680446187d21e3419886b70ce50cc6309860d000a000448f8923108a2134446893d0661114e2f8860d000a00043a88595107e20ec0b686b30f1a225c1fac67310b224a2198c3310dfd0fa641e86b303a10d8e309860d000a000418688bb117a21144248939111e1c14198c58d02d9) (ReplayFast.packedGroup 6 0x3a1c21187db0fb218f4283850b1dc2023e04785ca8263014c322802b02621f543e987cf1a0a0764681822506ba0d7c6188d0083b3141c2858ee103c104c60298645005604c41ae81d91a0608fc682835f1a02372c31e8d4d0cce0f0a11fc50f1e050766098835d0f5e3acc680835f1a0a123c3d3850f19ee141c2858ee11dd6211443a8efd1df104c60988d0303b23414112c50f19ee141c2858e1283b3143c67b8f0306f6340476188bb108a228c47a8240826313f40988d050a1e33dc283850b1dc2076467c8ee903c33a7c22441d982063a5c5908ed882631ebc0298613000a123c75e87a71a02143c67b85070a163b84098885b06460c3445d88451dbe040c0848cf919fe3ba41088e230b960efc03c81b882633b840ec81d319fe172c7748cf91df63844751410f90b22312016cd07005a014c71281e10da6043c2118280821f1b4c0f087c31a12014c27e87d50eba34142258d0313421adc306822519fe043c67b82bb0cee190448f8715108a22ec1cb410f8056075c0878d0104c604c41a18e9b17aa0c7a087c6b70c261834015800507660c4446c88bb19f221140878073123e02d4158867683c33424029860d000a000427e81e11a06099c68786bb0f2a19cc48f8845111a08fc68685731a5a05b211fcd0904ce343c35d81d109fa17dc029860d03c2340c3ca86731242212448186450da608fc1ae874f0e8e0cee2b6832f8ea216a211fcd091a1e1aec27e860d1a061e54339891f108a22ec015832f1a0a2fac1cb823e865f342468786bb09fa183468187950ce6247c42288bb115a184c002832f19ee0aec76686411a0237a4385432f89fa342468786bb0c1a340c3ca8673123e211445d8613000a3c841bd8d01076e0c42133c2671a1a07846818d091a5a15cc76d8ebb1a01099e0f08d031a12014c322815f0da63ab43ae8267065e190438a831906920d0c288838b09e60984317432f84ce341436980530c8a1d743a2856d1d5a0d74309802b000a00041978d0104c604c41a18e9b063e33e41d88f1e865f15b400280010766374a133c001000a014c3228ead06ba1b4c3ae87450ada13f41bd8d0102da184c002888d111e2114424891f117a0d8c18683e1062109964aa890283c3014c0f08e24847f190438541e19a12112c68786bb03a2014c306802b09fa07843c686731242212447b8057047e19f4670423f9a12343c35d85f70d8a1a8467641e18da60d3c07a41d189ca34f207ac6410e2d02062478d04805b342468380530c1a13f4685802d07c60204681879701ea38943ea81d11a0a0d7c68040f58f2e18342ec8d0103a234342b980f483a300ac3ea8d050d6e19cc48f884510ea22b474b8cf91d36348467b40818f86342c0408d0d0ae61d545f98f2d0e4902061f187d51a0a36b468483e30faa34143e18d0b00a6183427e84490d6e00ac13181310dbe0cec18f83b111b233e416e8e4f1d3633da016cd07005a020207acda3000a0004748891e810338940294033864637c4186402d9a16342468380530c26183427e80811a1e39dc2fb86bb0eb21e4433989211246212442685090a1a259449e88110e0200b4681847d065234146ed8d00805b00b427e8d0b1a12343c3c880530c2618343ac8e7700fe050435d86731246213449e870104ce00cc4308863119217dc490884912ca20441ce864507aa0784197865b08a502066858d091a0e014c322802b02be02041ae80f51a061e5c0e885cd047e16ec2e285c709e213d430287bf04ca34141af8d010dbe353c3a3874f00a213544178cf9045207fc57a8b030a6e2c42132c79709fa0d8c24c891f04ca211468088ad0f7908fe2e68d090f2e0d7402986450c26183427e83d90f2e19146ed8d0106c6099424c823e86c718346d142658652184c30680050002247c4918845109a223445d893d1b0e1c1c38083b10b22357211fc15f047d07466858d091a061e5c1ae80530c8a00ac0af83630b6616ec2e285c709e213d43df81d11a0a0d7c68086df1a9e1d3c02884d519f208a40ff8af5161e14d458141d19a16340c3cb86450c26183427e81d104c604c436f831d0d6e1d1c191826486c7342c6848d030f2e0d7402986450c2618341b183d99a0a0d7c680826302621b7c18e83210e8e0c8c1d887510e020f6449c43639a06342c684805309fa0d8c2e981d104c604c436f832107620f6473d43639a163424681879700a61914309860d09fa376c680832903a21efc36d87470ea20cc63808939108a22ec51241d19a16340c68083290f2e184c30681d1093220f441d86b304cb1d443398701124608564a5893c83a3342c6818d010652057c67f85f917f20e9c0d0829106a903d6040835d1a12341c02986450c1a13f47598d0106be341413282150b9a07443c687a1104e1d342be860510be13c427a86b70ce6247c4908845109221d447b850919ee3bec67c80510422137c19880f483a31734029835d1d6634041af8d051a121914306815f06c616ec30281d908c2123c30684fd0d6e0744191883f084211c415882110cee33e44948ee507d3216443f43638b9a123c68484fd0a2207841b185ff10be0f0435b847486c7173411fc6050afa17743a684e30eca012c0d042159a0e014c685808106ba3acc680835f1a0a09942478d0909fa0d8c0ec823f0f1a174c3d0821510be118427886450c1a))))) (q (q (q (ReplayFast.packedGroup 6 0x34021c2cd0d070a341222ec45d1a0905d60ba8cfc830b061467e445588aa341241cc8391a1d21c66a08d0e821b33e40868cf68423341467f821119f1147e683851f19f1013e0278cf88093012467c405199f2014468344dd89ba341a1c9c4270e36057c1c941a182be08ac0d0438b82be109c182838a86a70c141ea814106a50d660a086e7060a0d620ccc22b02be05040cc41a3845605040d1419d82be08ac0a0819c833f057c0a0819e86af0c141ea86e702820d5a166c07f07aa0b32251cd0f094633fa24bcd0f092e341235fcd0f0d7e342224accff092a341224ecd03093a33fa08accff022a33e2245cd030916341208cccff023233da088ccf7022233e224fcd0f093e340a171cd0505c633e241dc83b1a1d1c463888d0a8e2f1c5c68547198e32342a389c7131a1510862108d02883f107c681441d883a340a348c6911a111a5e34b8d0890cf340c6c18d048d131a24684468d8d1a3422345c68b1a11218e060807f1b210afe68182bf19ed0b1e68182c71a110b0668482c11a050b0e68482c319ed0b1668182c519ed0b2667b82c91a1107ce0f98d08859f19b41ea82ce8673340419c8d02867f340419f8cfa8687340467d83431a150cf66818d0b067a3402430cd0b1aaa340219accfb066a34021aac3050dce0f541aa4407880e340a20bc4171a05106620c8d0286b70f540a086e706b510162028d02869f342c681834f19f50d1667d83451a050d2e681834b19f5100e2018d0282b3056467d4315862a34020a9c15319f5065e67d819719fd090e1218cfe84a7094c67f485f9e6234120ebccff19f6075c67b418b99fa33ec0c58cfe90bb33fc7408cf684a3094467f41dd9a0633dc0ee8cfe90b7340c76a8cfa8ee31b9c38d877089db12fc27644db89b6341a42cccfb1a7a342a42ac3d50dce350a326c64d1a19194e3298d0c87870f0c683464f8c9e341a369cd0b0da634321c0c3811a1921467178d0c84f333f413c8d0c870f33f468283871a190cce68183331a010db667e836d1a010dee6868d0506f634021decd031a020ef4682427d84fa33ea426cd6719f50c5e18b8d009093341467e8d271a011a3e3478d088897112c68446938d26342233fc67f1a111a0e3418d088d031a04684450d8a1a33da285c50b1a11141e2838d08815302a467b46858d0a3422059c0b319ed144603f866d0a2102ae0558cf6908b355c68442d58cda01fc1ea82d485a701fc33683d505a51f963f4871b084e1f92293c0c1097e149a320c6411a150c7e36c801b00320ec41da831f067a340a41fc647107b1f2c68c4837802a193c270467b824e19ea3fbc26f05cd1fc632387cb0d551f661bb836b05411c1e16b80f381e633e21b7c36f06fe0a820a6c12906561ef43a4814c8b87170c38347bd82521b3c195830c8f5f2164445474f86460cac18e474d8016052a1c0ccfd070234020c4c18919f91d2e41b8d0e8e93392c4404747876e0a9a1e4cd010792341218ec31d1a011d1602181270e7b07dc0b447318c8e3992387c36f1a011c2e34286c88dbf145401746999d5a3432212c4251a051a561ae82628cfb0e0c1b882a08cb7170c18746518e8e343231ec7451a1917663a58d0c8a6f0c7c68045098c921422271c4e31a0d143e368861888c7118c68245098a3a34ea24cc36d06fa0a82247c6470d6e3a9a243cd0d0fb23412242c043002511d601c863d0971114e03882df1c410b2e01c8e5683e7340c1658cf6823f047c14b811a83d307cc2db81e888971a6430e86948893006401180b484f7121413d848681db03b4073802887f30d741af8d6704c50f5e2b883d71a0d0136026807300510f8e31186290e890f763a486250e990f6626685230b8216121ebc56d0ae6138c1e1c6511a19098e1af83671a0234341318d92874313c42f485ca872f16d42d787e286c71b64388434986920d8c54a843715050d8e21c843b14f90d265548a8f088e29fa198c039016e097428485ff0b950a061408aa507d62f5a140c3db07ae2a6213bc291052e0b3a133c3a3033d090601c8dec847f34046db831c847708ec67a87f719d108ee40287f119d9031e0fa80f919f208ec50a80c714ad08ee06280c3176108964af889e817b02f467b41e380863a820f0c06f055900f601e8276835b0d8439141559b321a3a029c13b027a172a002c007000a1b3c1958d16805b341c029802c811f1c3c38b83a90ee5014e029808f1c4904c613186d90c5d023e029808f0262340c0f08d0f0bee18ec0e8864502be1b4c1ee842307420d747958d0106be34143ed87d90d7205546a589bb13aa1a2c3438661076e262c4ed86c7135a0fe41f8830107a206b455341e19d6e3892098c08f00a604c40f141d9928a211448085a8826318ec1048e24811f014c0478e2481f7033443b8849115e0aa2047cd0b00a61914309860d0262343c3ac808f1a061e4c287863d19ee03ec6a68d0106520cc207dc6830d0219fc35c82b516dd023e685813100a619140ec835d1d663404287863d0a0e142c770835f19ee341407d84230fb61f6404740fb9a1604c40ec8ee100a6191407d857d16d5076668581311a1e1d642fb80530c8a076431e81e108461cf459a8cdd0c5d07860298d0b0262343c2fb81d91a0a08ec2878cf70c7a1d6432287310afa15dc73f8e6f15c2269454f86db0c5d0766322850f19ee) (ReplayFast.packedGroup 6 0x1e467c407780ee33da1e2cd03078a34021e3cd05078e34021dfcd05077e340a1e0cd050782340a235c46b1a0911962328d0481cf039c67c40eb81d633e206bc0d719f115ee686857b19f9061e0c38cfc8e771cec68647358e6a34322bcccfd0af2341a0bdc17b19f9161625f871b0b09162638d815f0b11161e0af84bf0b0d15de68385771a1911be2378d048dcf1b9c3f487748edb1fa438d86e70ed91dce3f4871b0ee5207640e8d0e904f209c687482f905e343a39cc7391a191cce3998d0c881f1b9c38d87e9081d1cbe3978d0c8e5b1cb468649a19a0233ec6958d0a8dab1b5468546d78dae342a386c70d1a151d9668687651a1d0d1e68183471a150cde68583371a011da668587691a1d1d8668687611a150d36685834d1a050d46685835119f50d0668083411a1500ee01d8cfa85cf109c17346c78fd21b1a176c0c1084e0bb2174c0c105d10bae21380c105d5076e67d81db19fd073667f81cd19f5074e67d81d31a05073e68181cf19fd10262048d0283bf340c0ef8cfe83cb33ec0f28d0283ab340c0ea8cf682af055c67d40a7814e33da050c0a119ed204e4098d0e905720ac6874815902a343a3d0cd030f42343a3cfcd0f0f3e34223ddc7e90dce0f543dd479d9a1e1e7468547a39a161e8c68447b39a121ecc685440d881a340a3d6cd031a1e1eb468547b59a0634243da8d0a8817102c68140bf817e33da05dc0bb19ed02d605a8cf6817302e467b413d827a340209dc13b1a0104be0978cfa826704cc67d417782ee33f20b9c17319f9060e0c18cfc92cb349467e4139827233f209ac13519f904b667e812d19f504de67e81371a01106e20d8d028e2b1c54685415d82ba33ea113c22b0182109c11341eb828201fc11581ea83d3050403f83d5045607a20bcc17919f905fe0bf8cfc832733f40c98cfe831f33ec0c78cfc82fb05f467e415b82b633ea0a8c15119f5066e0af81410456066a1beccfd06fa34021c1cd05070633f21c4cd0d071233f23b3cd0f0ece342a3afcd0b0ebe34320caccfb032a33fa0c8ccff032233f20c6ccfb031a33f2274c4e91a0d23666848d0b1a96343236ec6dd1a191b6e36d8d0c8dc31b8468046e38dc6340236ccd0b0db23402343c6871a111b163f4866d0d891b263f4866d0d9118de31b8d0a8c77342c31d8d088c6b18d4684463f8c7e34223a0c7411a1902de05b8cf6919333ec7898d02815b02b467b46559a3633da058c0b119ed00de67d803719ed00e601c8cf680e733e40398cf689a7134c68344d589aa341a275c6551a0d137e2758d0680ab0154683404b8096341a1e8c4df1a0d0bbe21380c105dd0c1618283d507a10f2e18283d5084e0f2a03ec07f018201f2463cd051b1e340a172cd0505ca33e2455cd9f1a01229e67d8d2d1a1504fe0af8305028204fa360c7e90cda1b02361c66d0d850b4603f866d05a11ede3f4866d0dce1eda3dcc7e907aa1b9c33687b88cd319a468446678cce3422451cd031aa63422418c8311a1d20ce4198d0e88231044681445b88b63412252c7e9084e0f542524249849233fa127c24f19fd115e22b8d04892734142498d0e8913340c2448d049047208c687481f903e343a253c7e90456109c1ea84a684b3096467f448d9a0633fc2468d0484b7096c67f449b9a1e126c681445988b2341240cc8191a1d20d641a8d0e905b20b468748299052343a12ec25d19fd21064208d0e8f63343c3d88d029037206c6874825904a343a250cd0f19fe128468146bd9a1e1af4684475d9a1e34343ae8d0a8f53343c68487a91a151eae68787ab1a151d8e68787631a191f566828d0f0faa3432295cd0f0a563412040cd0f0102340a44fcd3f1a1d11b62368d0481fb03f467c45ff9a1e17fc67f457d9a0e15f468647d39a1e1f4c686457f9a0e15fc67e421f9a0a087c67e420f99fe083c67e421d99fa087467c458199fa160468647db9a0a1f6c68642219a0a088467c47d79a0a1f5c687421399fe084c67c47c18fd21b9c1ea866d0f811efe33683d50dce1efa070c0e119f1036e06d8cf8848f091c67f425584aa33fa12bc25719fd048611580c10241048e03f822b0245047e115807f0182047a08dc0c100fe08ac08d411d818201fc08e4897818201fc62a40dd80fe037208bccff022e33da089ccff022633e2057c0af19ed035606a8cf88147028c67b40a5814a33da06cc0d919f111c62388d0488ef11dc68241ef80fe0f5411581ee879f0f5421383ce87a7109c18283d283e3050403f83d503e107b61ea8141045607b2372c71b060a1b9c37243cd884e0f5418283cc8cd719b433544d789ae341a267c4cf1a0d03c60788cf88a4b030425f85248a5303042944523897e148a071c0e319f1037e06f8cf881d303a467c40e581ca33e2077c0ef19f1136626c8d06899b133468344d189a2341a290cd070a4233e207bc0f719f10c861908d0086370c6c680447388e6341207cc0f919f10f761ee8d0c89c3138468347438e86343239fc73f1a191cde39b8d0c86eb34341ba8cfc871f1c6c0af8305084e0e3a234c4691a091c3e3878d0c871b1c6c213830507190e4638d815f060a0e421cac15f084e1c6c182839486270c4c680445188a234121b5cd0506d634021b9cd0d06e634121b8cd0506e233f21bccd0519fa0de4680445f88be34121bbcd0506ee34021bfcd0d06fe)) (q (ReplayFast.packedGroup 6 0x14e429f8b37168601a433084ed108a20dc27183c30d8a1f62564c5cd0bba13c41148253159200dc6824ac993fa17342ee876d1686154459b80690452092c5648b3f1a4a05040b28b269a4b00e42e684f10bba261c1148253089214a40264d1d8dae33fa68dc03900991db62ee876c9a2f005400e80b49a1f18946b44d0d842203ca685cd35097534062f4852896472ce45918b430a8e152c5a089fd19e6095a591c7f7167e34042ee8b229a0319843fb8b3f16622c8e5658b40940f281c5914b3196722cfc3b685d1167a2a142c88b45075e20bc30486e704ae19044fe84bd011600e23b6c603105e1db23fbc5e30fee27f45988d01099a342c59c854b0a92022c2818b4316822a141b485d10c0620ac34b84f70a45342e68084cd0bc613c42914d0980d212fa680cd010fee27f45988103166e153c27385451682147c59c85cd0a22341e1b484ba9a031fdc4fe85e31a022cdc2a785510a8a2d045a18b3917aa20bc59e859d1689340601a87f713fa133425784bf1672152c5a14b3180721fdc4fe85e316622ce405c854500e613e459b852509992cc65988d01166d2cc627885e30fee2cc44fe854f1682094c682c0b50a5201ca680c4f10bc61fdc59884cd0a4a01cc05a8069097e094c6804b3193fa041408480730bf22d0411485cd0ba202ea3fbc5e30fee01942fc8b410452173c2e685d116620c0c090812301b234723fbcd05166e095c3fb8b409a0b019c2668257097e34025b9c06909da16445b94d0196862d042a68553166e27f40338b3d1a0213b42c684cd167d3406331859b16891c2e32c870a99ff1b542e54cfd8c860d6267dc317005133e61d8847299ef04b401b804c99e72d0c59c8b310a62173c59d8b758bba08a25b9c66316892da6423801296632d0c59c8b470cde112a41bc837168a2cc459f8b658b222cf2598c4d5166e167459e40c58496095c56480c513f920de41b8051082a012c00e8015075e068412b825313fa040c05a4837968220dc592cb3f1597163459e4a0787ee109241bcb4109aa2cdc3fbc59916791fd618181228fd308a430585dd0bb62cec59f853116861f66410882f16921c745a2476d968a2cfc59e882b10422d1c5a486ef0e3a1b4c31e861b1ad11266272823589fa0da425a41798eda12643ec87e90fee125c5a2818b02f22b2c119822f046a281c5468b6905ea05645928b610df62dcc206881708e505e60bd817904362d94598871f16ea11ac16f8b1c8edb0a6414a876d0ea612643ec87e90fee122c5a2818b0bf61fd45b48acb043e18223fac5fb16d208cc1178a07151a0c0c0f28b6d0c0e1fd42ef8b748fef0a54146832906aa2c923f4c295050a0d841c68b308fb30a54142839106ca2cc2336c86511c1126614a828d06b20cac592431f9a160c7c6804475906e341a1b7cd0d06de3402213c4270fed0fe668287d91a010f8e680849919f90e5e1fc8cfa847f08fc68242cb87c63432120c24119ed00f6685803d19f5099e3f48427072d055668581551a11057e68482cb19ed05060af814104cd0f5667b84751a1109de1ea866d04ed19f6682867d19f91c2e3f4870a8e3719b467943319a1e33fc1988cf681db03b467c404d99fa33e40268cf686c7342c1b18d008893112467b43d98e360f6268acd3119f5340e75c8d0299cf34346f28cfa826334040988d0a99cb34046a68d0c99c3388c67d46999a161a646874bf39a062fcc67d4cdd99f634046868e9d1a09336e6808cfb1e56342a66ccd0319f6341475f8d0c991733ec6808d0d1d66340a43eccfb1a063404685887d1a0931566838d0d19f23bdc6824c3199f233ec67b8ce71a0d2fee6868eed1a0d2fe667d8e6319fd03d607a8d0a811f1c6c3f4808f1a1501fe03f866d0fd233823d3cd051a12340c3d38d0c97d7340467d8d0b1bd63412211c7e90845014e0298d0097ab1fa473f43198632342a5b7ccff1a06341467b8ea919f52dae66d8d0a966b34346828e1b1a012c4667d8d071dc234323f5c71b02be1faa401ccfb1a06343c4018d0a8f4b340c6858cfb0f4a33da3adccfb1a06342c3ad8d08961f34346858d0f1d6e3422104cd031a16343467d82091a1d202e4058cfe95eb33ec7338cfe805b00b467d41d199f607446854ae19bde33ea563cd0d1a0a37fc67f44bf897e380a554cd0b1a06379c67d4aa79c2a33da54fcdd919ed2a6667d8d011b96343254acdb91a192a3e6878d031a12345467f4a8399f219b47248cf6940734345018cf694ff33ec6a78d0094fb33fc6fe8cf6845708ac6868e6d1a09289667f8cfb19ee390c67c49e59c56340a4eece2d1a05276e6858d011bba33ea3f0cd0319f63784682476f9a061dbc67d460b84561fa4305424b849633fa122c24519fd09361268cfe841b33fc682820d19f9086e67e8d05043633e20c0c18119f9082e67f8cfd041633e2301c7e90c05181e3f4822b0c0d182611587e90c1118163f4871b084e1f82114c22b0c0903060af8427018208a2111c22b02be030411146019a1e180467f48219042343a40bc8171a1d1f7e3f484270e361f7a3f3c4270e361f9a3f1c7e9084e1f8a3eec7e90e361f72233c4671a09085e682821719f90866682821919f1081667f820519f9081e67f820719f11f4668787d11a091f3e68687cf1a1d1dd66848d051b1a340a03ac07519ed01ee03d8cf880f3) (q (ReplayFast.packedGroup 6 0x2c4427480690f36141421784cf09a2133401481610a4201cc03c8b7f165a2f4625e861f06d238042ec86b7103620746154b2d8a16173435b82b918561c6c5964b7f89f228ac2e589a78db638020b0c06b1a6a2c445b985af0bba17ac2f48b2b134e06245738e010eca068402181ff02c2187c36588510a5612f4238802d0762004c1888ec5109d2dce27c852896cb3c941864b3f876211c259dc4f90a4201e42e54a2b89f217a43e78a2a965713e42ec83dd0db617a4515c5cb0a5201e24aec0730051247618186c68f371e6c28284cf099a24742ec86630bee133c1d786e70c8218bc35c8c2b0d8a2574363867f02be2cb41818c0d011a28aa48ec5f70f361b4c3ac8c2d0cc624723cdc4cf099a1e6c572c3dd12af3804331891d0da51e6e2ee879b0c3e1b4c396895692c3077405d495d85fa1b1a4abcbd50eb234e460e479b8bba133c26884cd0bb2198c3048bd50f3601a41d7824b033e1b9c0c488f38c82205600c84bc8f9b0c0c17b80f28f37198c1d786e70079141626784cd0c4218b400d8e010bb217a428285f7134a17ce5ea84bc8a0b0984310862b0faa207440d881305ba26944d4898f0d6e154c173869105f625ba277c63b0d1d10be21784cd099e13bc2fb8c210bba2f5430185b50b9e309c60b85050f221242282c6d30fc63802217c4cf099a10bc2ec83dd184a1b4c3ea87cd0f36308c2f48505180620642f947cd902a17ca3cdcc21102e17ce61386ef182d10be266842f0bd21f5440e881f103630846018c230a0b151c2a98c0b145213c429480e501c62dfc21b8ae4885f1d943ae84cf099a380461486290c3e1b6c42886dd09de17cc2ee8833104e20bc6018505085e10ec27885cd17fa2b940d985ca8be730a461085f90be61e6c4188c03087210ec5bf8ae505ee0bac078479b984e393425083290f2e2f44348866f84d20d522f9c829104a300c611842f0876151c5fe8ae5181617ac0d984f10ba6172a282cc23184e187c314866f181513be2668b2b16922cec2678b3f16ca30842fa85f30bee1f542958b351c021b6c27785290b7e17ac6b584710a0a308c35b85470aa6302c514806705ea047442245058faa30a441282f7184e1b0c3bb87cd12c225644ab83050f3513be2fb87d5185217cc2fa8b3b09de13c460585490a8e28a46118067104a0c0c44b8c270d861ddc28287cd11e6257c4ae4b65967e177429485b309ee13c43018c0b0faa209c4178e01184e308c30f866f8cde1a3a5a4c5f918422d162ee8229168316cc2944b2b899e1344266852116562cfc2fc8b471842086c0c48609025a1d9403481a29657133459d84cf09a213941088b3f0ea22cac1718b491682062c424875d0f7a15ac4628e310b4d2cae1088b4500f203640398a2916ca1f542fb86b916823084611842305fa302c0468b2a96cb2cd47008d6b08ee1b6c182848c96932cfc10882d705c62d043ea875d0a562cd423886cf02560ec418888bd11822554499888f11660abc004816c968f01a41d781a0968b0844079811516821f545a1c52b1ad52d0635c86c718452cfe2ec83dd184a1b4c59ec7590fa92cee331866107ba308c35c87d496730b741dc82ae966f12ac2b8804709892cc632684ed099d2c9e0cf856b075e0e9c3698b258c821c52591c6670fc52c563c187dc95970274564cdc905512a1602e82a882af086c0cd815702a203b2489c953122618624fec72f0c5d261e32084b4923b0ebc37340bb8176005c05f47f79916216c3678d228fd3082c0c44539923a1862296c047099503162968b37018a1fa45918b3a8a5b14b40628b390a82151429c47e98a5a031459c852f0a6614e65a0825713f914b60628b390bf22d0467985390b5e177459d852d0a662cdc4fe80690cc20c0c3f484ed02422fea29cc0c5167233cc29c8b370a8a27f4032830302461db601c84b68a73031467985390cc22cc229cc0c516721fdc59d852f0a6214b42998b4116862cdc4fe85db00d2095c1818229024604842e8803900e602f2062c9870eda007c29c8b3f018a01942e68257045217742ef83d7169204b40ba81a3164e0ebc38f83dc8edb14e459f876d16ca2d1241bc0df01b200a23b6c0c50eda174c41b8987968214e4592483784ae182c413476d8a722cfc3b68b370b1e2cf23b6c539167e031403289870cc62b2c2768b41095e12b441b85cd04ae00a4114860b014a13d42ee882f0a22138c2a8c6230d2114e60628065130e1fdc59d8539168214d429d8b371686198427685f70bf212bc41b8251167a166c5a283af104a1db43ec85510051281e0bf85890e711f660bb819f02a51db65a38a07150915463fb8b3b018a14e45a0853b168601940528897018a14e45a087f7167614ec5a185f7167a166c5a2881b1692035c3538b148a7317342ed822904ad03164fe85510fee2cec29e85390a7e2d0459b8b430b9a176c034866109da08a45ea84ad106e092c062882b105e2cf448a8b47168a13d403c86ef1ad2158467f45518aa22c945a04551967e27f44c385cd15920424081824b0fb217742788bd50a221db41b48b430aa22cdc03484af167a16445b98b4509a20ebc40e882716921a4434e8667162a03ac0148ce1033e349609a8d058272172a3eccb3f13fa2cec07c85390a7e2cdc5a180690cc20bdc276883709c60f0c36387d895932cfc4fe8ac91676) (ReplayFast.packedGroup 6 0xb7c1574281899e13442668281188e21444d0884d153238042ec831d0f0a198c1d486e70faa14140ad8a7e88b700dc6188b7314fd0f3618086c68503133426782810a2605841e6835f08b60f742ec86cb0da618a4316861f0e821eee3c984818eb21f0c2fb86b91012258c4b38953129624ac49e8a950e01116e14084cf099a255c240875108b605841e6835f02560a04268851309ca1f0c24385f70d720edc3dd880f10120fb41f889691266230418786130d5224d4496890f12aa23f4457855d10460a9a4b4c93111f622cc357855d10470ab416b82df01fe01ac07947bb92c625a44a98933125623ec357855d05ae0b7c07f846d01e606dc18244818cc60a0426784cd0a2611e41d684a70dce1f0c3a884e50bee1ae44078969126623ec2aa846789fa00f222dc161079a0d7c14084cf099a119c22d83dd075a129a233c5eb02c20f341af828108ce0844240879b9682180a240c161079a0d7c14085eb08ce08440cb8247048605841e6835f099a133c14084a7090e120429485b309e213e469a803d016e1e4c3ac87bb0dce29e2240c5f705260a7433186610cba129c2ec86290c5a1b4c35c874106aa2fd2233c4cf099a17ec240860900d206841d785d918be1d6436943cd8502133c26884cd025a06240c5818f0bd617ec24083cd094e119c22d8609076e30e2253c3dd1c02198c37386d2879b12042fd85eb0766129c3cd86090f9230e4631878507991e6e2fd85b70366181c61c4281899a133c21789a702c21e6c41187510eca268c1af87d51c0218a430f862d0dba0a02515c61f0c520b5c50186910d661ab2501c2d707620ac4153428182560ca436784d10a26139403481a10a560a041d8830f117a23144aa88db125a240c4a185ab0e0a1c0c2f8860d0f1a393435986ad05ae35ac16f821085030ca4367851308e211bc0fa85eb0486084442f82d700860a040a9815b06aa09a4014806b09f2034c2e58879129624f438287030c661e34285869685030a045ee49a390461e6c26684cf085e269c268812d0312268c1db821703161d941828329140630dc5eb815906aa09a455283ef1665268e26684d1025a062c0c488230f36133c4d383b3134611ec61b8a03906617e462148238f36133426789a702c213441ee87d506be0ecc0968189031611ec4d185f91886208c61b49a383660f323cdc4cd099e10bc0b084d109be1e6c50185d907ba187c3ea8d3906be17340c789a2940716cc2db85af085e34d419486cf0ea21d9451589a302560d7c3ea8e010c3e280c69c84fd0a161e5c15d8eff12a622ec6c44a2b8b9a207425e861f1c01268e096818b0bf206242d985af085e34d44cf8ae70051267e194825f06aa267a3cdc42f1a6a2c4419489a70f36268c3b28a9d1c021f54515835f076604b4014818b04be17e41e5835517b12a763b28d351622187c316872d1a7213c45958029153a06242f581b10b952a761af8a9d0b9606c40db81a1181b14ac2384a9d8b7e17ac0d0852b15392cae670812d0bd60d7c5958c05834214aa595c12f153b0c1423849a38bb20f74595862d0faa00a41af812c8f3710bc4d3879b0bb22cac30f862d134600a23cdc5dd085e269c40e88331c02187c3168d39134613c401485cb036206dc0c4835f08e1058626784cd0f36058421745c38bba170a4d1c5dd0ad634e42e1c4f10b9a3382282c1b7079d10de2e1830c885f1b4c3ae85d882c30584217858d0b2a307428285af0f36133426789a302c210bc2c68595153a10dc3ea4bd186561ef40188bcf91862cb60a58b29921e222254ece010c52187c3658851065604a43de88c111862314499890f11b622cc4448943029e052c43887030e0a000c01886330a1a1a5c15881f307ce0ab24d1c5050b6616dc2d781610be21e6c21784cf099a17e40ed858d13460f7470086630c3e34d425e8a03153a174c2858c1f0f2e128472686c30e360c0c5948089144d268e21781610a0a16542c68c1d0f361f54217858d0b5e10de40d84368a0b10bc3cd8161165a187c365885117a217c426684cf0a0a1344274858d0bf216540c58d350dba2144365861f134e268c25e8c1d09e200b43968c05179e0ca442d815d181a008c35b8511183629f43614c0d89422a3c44f8c098d161092602c12b0646054c1868029118201ac59d89330086300e427801297a30cac09487bd118623142c68595121e236c60e8bcf1112250c3b2835902961c14135803116ff18cc5bec84509792cb60b0879b085e133c2668e010bb217a43ea881b0b1a10de60d85470aa6302451384f10a520b740728b7c82c31e6c26784cd02c210dc70085d9103a15ac60c4ae78a5203a221bc43702c201a426884cd10a20cac09487bd118615ac4878c19179e22242ee822904ae092c1d383590296094c0cf8269006211240c4443782c210dc30f8851065604a43de88c30ad6243c444814b005600c454f44378b6616bc0b080690f36133c26684e51c0217643ea881b1026207c3a88765103a14a46158c050ad6067c0d186b70b56082c285844b12022b9c1588953086e10b445682a682c31e6c26784cd1a6a05840a98b7f165a2f425bfc12f109a34d458889a716fe0f74700861f097a13c42e585dd18322f4c37d8329185e209444f86b718552dfe4d383a117a1269e3e789a6965b174c2e68c2f18321bec5e941619a6a)))) (q (q (ReplayFast.packedGroup 6 0x98c031802b09a2144c0cf82dd031224f40fa820b00e22b7445788b112aa252c43b88850e9a034a1d0c4cd099e0a0470085e90362052400c801b04c6198c3a8802b02c213442728129096215ac56f862f074213dc3ea852906be1fa2140c1b10292006400d82630ea200ac26884cd09ca21440948039007e15ac56f82810312082c1d78247075b040c1ac8a1e850306c40a4872d00c610fa131c32b10a21d3a102c6cf06561c120a4c2050362133c26684df02921b4c2ec8761033d05261028161099e13340a487510eb217641ee87d506be21420a4c1b1040a137c26784cd02920c8c195832d188e214470085d9063617a43c283bd0fc60eb20a4c4e90362133c26681490d96176413183a10ec9098e26f8205033e06c20a4c1b109be08140b084cf099a0a040a4835f04c621442ec84a78752067a0a4c1b1040a13a426f8127099a144c0a483dd087f10fc1d6448191ca238a21fc4cd099e2b920a4c56b0faa12045ec87930f1a1e440a58149006206ec42281f3017e24742254281836208140b084cf099a144c14084cd099e17640d8820509d2137c1d083ad8eca067a140c56b024e139430f88510dba0d7c09f81af036a12f427e8281108a00c456f814b17b20f7423883ad094e14aa140c6330e0a24ec4aa88f71206015c2d587d50bf23032102c1b102c2133c2668513040a049409b828107ba380430f86cb0db61b4c3a48001000600c421f893d1c021b4c2b5832b0d960f743a8820d075e129c29584711ad60ec418788bd118223144aa893311b624b445989430e0a21c43068633145510fe3a88137065615ac09a813900460494289893d087e147c2908b2d17ae172a21fcb7f135a1c1421f865a965b147c290885d17ba172a4d6cb7f0e0a24e44a988bb10ea0c3c21e80d28e93133426782811c021b4c0d884e507ba1d443658205026e0cac2b581250a2626b438287030c1a18cc3c68adf165a0ee43a44b2d9c021b4c2b583dd041a0ebc0a584a7110214ac4a984711ad624ac4568a2a95bf17e40a585ab04cb09944414add80e20b6c15749ad965a25023ddc50b09790e863738295075215ac35c86c717d90a061028135027204dc0138023024a06c40b084cf099a05cc14081930f76176433183a10bd2133c320862f09ee1e0c2e584bd0cd6142a1d0c5d90d9e0cac2b586e7134e1f5440f8813074206ec0a7888112a622ec1dc830e874315ac19586cf074226b418788c1118624cc48788b311123b9c0a543a18ad60cac367835706b2190c13483a115ba108401883b10e93052c3a4830e8f770a040c9820502e601a409b81350272009c01181250362058426784d10a26187c36586db0da60cac2b584e907422f5c3dd835904d22b74018814b1102254c45d830f07722f6256ec50d01791eee2b5832b0a262b7412c82550f762b7c18788c3121e22240a5803117bb143405b47bb8faa1eec2464adf887e0ecc56f85f709412f6644588db128622044a9892b17b12b762b5832b0a262b740a588811116254c46d892b1176250c18789ad17b31f5454a87590e092f5e2ea84bc87430e8425e4add8062000c56e856b06560edc1828bd695bb1f0c2898add05620afc16281f3054209d416b82a90d6e2dce45b86af1683236c49b4281840a05cc0348137026a04e401181250362058426784cd127a176436586db0da60cac14081a30ad60eac1d389ad061e23044618933121e22cc444814b029e00c40dd81c11baa2b7605e84250ba60e824d6c43f08522b72140c6d3065617a43ea85fd127a01a40d186090eb20e9c5fb420589a208141408028927b01a41d781a2850313442668ae70311089e000814a840b13342688069031206c42678c470c5a098470085d9075e068c105820d040a0b6c1dc81e505de26420f2c78507a506c60b084cf09a213341408c8b03ca0d7c0968189031617e449e89a71a6a06c4014862d077238042ec881d135a06cc1e941b18bd603a40d8822695cf17ac27c8ae6927b133426881610502322c0f2835f025a06242f5818f099e129c49e85d912d31b6c3f1493d8cc61cb469a893d12d1079614084cf099a079470085d90bd21f543318d35127a0ebc4b4c6e7007a1e944abc03d01ea13c42e985110f69079626684cf12d20a0430f86d30dba07943968956954b248454ec95511ed255e3ea86b90bd21d642fb89570c0633a433086c705ee2f0416f85c292af17dc3ac8d35097a108c2e9850b0f2233ba2e1c51f1676338462a85cb077e074c0dc41e5899a0f742678957099a34d4316828109a202040f28a9d0051079655284f109fa0a0404084cd07ba198c36986cb099e25a4645851309ca04942e181e508e235ac1d8815116821ec444f840b0a221adc2248b7301fe375a5a0ce4d05ee054c3618c0883cb13342678969154a170c096812f024a13c414080810da61b2c64584e50bd633840f285d31c9a1acc5a0852904212dce47a88f712a6255445d8921061e0c8c4ee4b418bd613f428985f90446155407888f511ee11bc4a98955076222ec490830f064627742854b339afe034a595c06702392a9669a8dbe953b268c27c802300d6144c29485bf0bba17ac0c484711ad6010c40782d700fa22bc464895510ee034c06681f714f303fc12e49a381d203ac6b549698db6121c700493d869e0d143734823919202da407c3b10e83) (ReplayFast.packedGroup 6 0x524048837b06ea137c05f81b10c66140c35b8141089234843cb83f5116d06c627284cf09be0dd4596809102920dec1bf80bf0362170c69088b1129622143ba880b8ad6049c018832d02951dd6267836919ca199c2688d35162229fc337c7bb1675170e26f8375012205240a084499a6a213413e815c8363144c02181ff00da040c065887f10ee236c4aa893711fe22bc162850303610b16081851306d2339427b852905c21cb41778d210bba17ac2f489f3112e2a3a05fc09106ea137c0a484d10a2600e405f8141186102fe1bd885106ba010c0ff80bf024e059c0b0c893126621ec6d740bf988e213453f806b05b6034c43b8955115e2b741d883b504fa14da048cb2d06ea05241ae86cf025605841c28373012202fc162814d06520c34164c8c1126622cc617414d8376216c2b5814c858b05245968161070a0dcc04880bf04220dd409586cf06ba144c27282c50c661adc28182c906521e5c15d830d1bbe19d2164c48d059215642aa80ff0be20972164c8f511ee254c4aa88bb12420c3419189e4858b05245968161070a0dcc04880bf06ea04ac27484df06ba25e446088c31266243c4598889058a15ac195803102950b161b4814906e60e1427484df1a6a2c44617848d058e1dd43dd85210b8502fe10884e909be134401c807310ba03cc22e82e31bf20a8412f8029017e112413681dd06ae075a05fc2c9058a1c6c13486b706520edc5ed409186ea04ac3678b2d09be05241ae896d028202fc08185030122216c57a832916ca21b2048c96d0292137c1ba8141017e024421bc4f10a2216bc29441538d9e0c34188832306520ec4246841e812325b427285130292137c1ba8141017e040c2748d350256133404888970a06054a209c3b108260c420a9c6cf06ba054c191830d117a255447b81b18d6e15620a9c15d0d6e3062048c96d0292137c1ba8161028202fc281810306e61b3c1ae815306520aec048866f13fd054e27285130292137c1ba8b2d02c225b40a080bf0206140c4b984cd14920dcc09586cf09d20d74246815306220ec41868a4706461bdc2c6841f149e305c5254153820604ac45e88c112aa24cc44788f7109e155c0d885f1101502fe01c896d029205841b9838506ea04ac59684e909be0d7426884e5017e13f427884ad086e029408c80af0542097c1368153005110de0eb8039008604ac3678513086e0c3445e8955111e23dc0b3805703ea14ac4d9c25d090b1774294443786460ca40ae80271322112205fc1d7007218cc36780bf023237e41508d3904be12141948797086d26462428990817f00e405b8023017e12f40ae8df90cde0afa4b6c375025605241ae8c3712da15ac5e8496d986e040c036836906ea04ac3678b2d02920d7469a896d0376216c194830d118224cc4378c0d097925b62748d35186e040c0368375008605240b08373070a04ac3678b2d09be0d7428984e51cb213f40168979117a2304462896d12aa24cc46d889704ae095444788f7109e21bc4a1816d0aae004c04b85f70b1a165430889b30faa2a3c1f986fe92f31b3c186831106460ca41d8848d058e106a4b6c8bd11822554499888f11ee213c0b68557002616344bc409182560c344f38a1b12da23040488933109e06c261bc84502bd30be0378dba984f045441b8b4b84be0a82524c5030206292443182b91695307e6ca80ca981b13f4016809697bb255443b80cc82c30dd426f81490282144c0a4835d06ea2cb45ee812b0d9e34d46068160983332741d1815319322f8c37b86fb0b1a32846518c9f182f1b9c4134c0d91ca0ee4604c8b11e4a0c420b0c6cf03ae01cc42e8a25016a13f442282b10c661adc33b8161123d2f7636784b097b30a1414a838a96ff0da43dd802719c21b6c72f4b2d86ea137c0f181488f4f121c3d34ae58a060da20f1c3a303410166021806d00b2078a54ec5130d6e1552515c0ff020a26b603980b893230afc15048e386d22df2163c2c1058e0a820a6c85b03ba00c40a6437582920e041c4838706ea13a426f835d0a2613940ba88e3132234d40c589ad020a07ec1dc82db15ba35fc0674a1f8b9a08a24d6c5f90a26148435b82dd135a0424472855d153a22ba4d6c5f9009a188412f8a9f054208a44cb82f713a9238e0a48381070e0d74471818b132315ac09487bd065623044618933121e22cc444814b00062ce2471c14907020e1c28984e50bf2238c27e88450212155c47a8953115a23960378b3891c705241ba84df034634d472c47498bd233943c187e2874300dc1d0472d85c21ae43e486ae8dbb00dc53f41e581d203c4014862d07720b7431e89910366079232dc1e5132112c60ff804302560ee403882db0622034c6ac88bc890b0d2c162826c887f0b0c16482a0874323240f980bc84d71ae42fe855c836301b4242416192a622ec04141498362133c266826b0bb2214409481490032006c36982630d960f74015816109a2144c2b583a1075a0d7c5ec814a875b0a540318193074e00e40848123143d0e862b580190036098c1ee806307421d643ea835f0312068c123820b007200fc1d643a1807e0d645f7426b8292018c00d80190362133c26884cd04d61b4c21787611c0217a4258862f09ee1e0c29487e3033e0a0610d818884d706c42b583a10502052400c801b064206c418e826b07520d6c1de83b1099a)) (q (ReplayFast.packedGroup 6 0x1b943178cfd17dd2a7e195856b0252382c0828adf120200040018612875b15ac03f875509a213340c485eb041a24f40d183ad1a7518ae36886470f960d843918ecf0f7905e603f875509d2137c26884cd025a34d44cd84691a660e0c0c585f91782148454f8ae5106e048c18182fb0c5618844eb81790452173c15c869095cb04242fc8d3514da08a42e68a4f15ca12f254fc5f91a6a04b4026862113ae2a7c1144bc185be17e40828d3b0bba2f0453682f505d134ee2fc85290b6613e411489d7005134ce03f84cd09a213a44cd835d0eaa1b4432385130f961c8c4a68933126234624cdcd35025a1d540c4818b031e17ac57385f90ee200a431089d70452173425e465b85ba0ee432d899a9a6318b468e8075005134b61b881a29a5700c46124d2791ee34964aa886a9a4704a46794cff820a17e40d1893d052a04845364cf38da20d841dc8c0915b933be01c8641153d318e2ea8510806704ac019815c98bf0c8c62f834e953b17e454e4c218baa17344f7815d16e7070c1a7466d8bf208a461043bb86ca15cc3aa8b72838f0edc1dd81c70cda09ea62fc3b70615315636c8c4715ba0ec41da833d0a6d06ce060813b03660c82401c34f0f5a200c621c61f0e3130e662386d91341034608280d0983f307c2ac4c258572026260cc10503ee032a561c7a90f6a1d5c2fb86030ee630640e28251158530663ab85f70c06305e3b98a6c981b18ec3dd4bdb8d660ac43484395858e10721c7c38f050e0e525ecc027026a04e467f862e97a31ed43884a239a3a18ba43ac32308351b5636a878a823700c403681030ad61d54272811b0086049c2b985a71202240c4a98955111a21d4441874502d203340a581f505ae0cb41de848d08d9046e0818849026e0834523811b034624f41d38a2296e730945b2c3af0ee12cb627e81bb012d2bd61b0812b008607fc2b980cb1c2205c2523cc4706460cb41de8d7493cb3cbc49d487f8dc61592427cc4707921b84190474989421092234c663074a1dc2224c1bf012d0e360ff8dae858b09bc1768295071906063d684a11081052615b896081230aa4138867480ff024436984cf099a01fc3208ce509ee06040a4875d0c7a1f3c335414983021adc26684cf0122052403f837b058a190428984e50d8a17dc3a48ced0bba17cc43f850300710606267807f0122190426f86d3029213342728181109d079659d802883030dec16e838113ca0b1428986b90bee079203fc0910292133c266851309ca0604224851f148e0e1c1b989790d72137c23485030d8a015c47b895512422bd403f8c99164e00f257ac5030bee190436989d5033e327c3178ce70a220aec2e98aa888d313342678091148e137c0a483870da62cb431e846915e92cb62678091148e137c2248149070e1b4c39b8b6515eb2bd44f2c4fd13c92bd622484cf0122133452389790bee190427484df0d7205241b98385070e0604268851309ca155447a8953115a30bc16387b5165a1f3457a86908f9b1f343634b6584560842596c0910302133c28984cd148e25e42fb84e50d72155447a8953115a30bc3da84df02920dcc1c3802511b22bd60cf8aa894930c8c38b4a478302024426784cd0a260b1439686b7135f01bc16e8b73167121fe35b85f7148d1cb603782dd167222bc4aa892d0d5e1ae458742c58da61f0c3e482c4889306040488149099e133428984e500da040c224838712f2010c35c85f70aba23d4309c95310ea232a224c18102060244369814906ba133c266851309ca0b8430985030d6e156447a895312561cb4357875d0f8618f21e5c3b905590e7e4a9892a830302443698149099e1344266887f0a3e14840398c370d6e06041c3837312f21b1426f8641007217dc2f989d50c5e00a40cf803d153e1e9467087950efa33aa0c0c87f186e1adc03985210a3e02443698149099e13442668a490eba18f43e784e90c8200e40c084490a1a1c546b487ad07660e7c01483cb135d0e7e1cf8ce106a60a0c1c58d2483031b0c17b830317b20602524c87f186e1adc29080910da6133c3e486c50bee190401c85f319da275472887e2948f0b740f2484f8eba286a2c5c58b11790796357884f0aa90606079818103c9286e3d48d6892e70bdc363487f81221b4c26784cd10fe25e435c89730d8a17dc32089e70b7616f42ee89d50cd618ba4f3c0390a5213c425e49798da61d743ea863c92e7133c04886d302920e141c384cd0bee25cc2ee85e90c7a198c4bc8297108a27960a0803c92f31ae416f86c705d22efa4b9c5f70d720b7c29485b309ee180c46c899713aa25b617b82e89167190425e487f81221b4c0a4835d099e133428986130d6e190401c887f0c7a1d742fb87c90d8a33b425e88898bba2f5243fc2e10a261f0c357892d12aa22bc2e1484f926a1dd648788fc8c271b4c31d807107722ce445788b112aa252c49688bf0e5a1d743d4863d0e221f0c1918d190c260c2a2e1c3b915b911263208375807212f2162c75d0c79076e3da844a817f1b3c1948da48123052426784df06ea2cb4048837b06fe02fc1fa82c50282147c0a4837b09d2134469a8a7f10b6076c3ba80eb0576144428186b705ba2e9c38d8b16858b06ec289804303fe01b408180cb10fe21d443b88db12a6255449b8869115e0b142818af50062025a1fac14103ad06c60218e8c817f) (q (ReplayFast.packedGroup 6 0x1fd43da886b0a16077c4ab85d70c5218043e684ee90d7015c61b851f0a42133403f836509be15cc22b86d10fea21ac3238b7c98030da4290851f0046005c0128079181a30025ecc48d039e0efc20f4bcf979e0c325bec48d0f6a15cc1b483650256255c68e81cf077e107c542c347033d255e3688d690e2e1d4419187271d9e0c32435c48d0f6a34d41a7885b181a255c20f83bf1a391fd6095849488af078c22b4495985e0edc60444578c762d1c33687b300d206841d3871886930efc0dc42c58c8e1ae40bcc7c50d51057e3c287e680af01fc32384d1099a144c272817909be13a4320815f0a3e0b1435b80570a060d241058747031622fc54188b30a22174c5eb85cd08ae008c07980ff022a156436188f511ee254c4aa892b10d6399404f87c30f8a12347264457841606240c98383184e097424a852b08ae1fd2541c20b00322df40c44a2b891a11ca47ec02301e522fe16b86ad00de22b615c8815950a24da3fac6c309511d1e35b86d10c8e1f2c1b08731125e24d44a5890f129223f439587230b2a15521a4c2c500ae140c35b815f0a3e05e432084df00fe191c26884cd0a2613942fc8109153a23d44a9892b115a39943e5821b069214442578bd70b9a1d1c0df89ef0fea2b023a3c12d02ba0fbe617834e8693190401e88150585015e16286b702be05e403f86d10c8e134428984e500e600e41a4820b10ba03cc16b86ad125e24d4496894b121e25544a488bf11fa22bc1f7818b02521d1c27e855500ae17c4295825d03ba0c9c6c44747817202dc158874703b90fbe01c86d10c8e1f2c1b0872b0e4616542aa84fd007a02dc0948d4703b90d260bc8cef0072057c16285210a3e190427484df099e134426685f904520d241f78135025a04e45ec8d1d0b961df449e8d68916f020472643ef843601cc0148189150603fc517434982be14840bc8cef045217e401c8073058a1adc274807f09a2144c27287cb06c21cc449a890f11fa2a742ae84fd14561c6c4ea8c2b02ea00a2162c15f0a42147c0bc864109d2137c03f84cf09a2133428984e506920b1445b820b0312062c0c983ef07062df46068c27145e009403c8c019a3a1594317866716752df61058017007e19f45a0c11505c603ca517c02901e6097c171867c916f148428f86d10a2617e408488b704360b0c0c48d35007a0d7460684fd0aae23d44a988ad117630bc62f87b502ba03d40e98d1c858b190400c8139181a0b1245bc6470a262394386c8b7168220f21f7c12911c50d26320803916f90b1609a8c1d17b10b0e696818882bf05e403f84d1099a144c272815f0b5e16ec2ee85eb0bd20b0c1a486b7058a040c03685030a22156401e88f712aa21ac69542c58a261334268807f02f2057c2de85bf0bba17ac2f482c306921adc27482c503160fbc254852b1c9a38fc3d6870d064e2fb45fa858d17e10fbe36086c30a56046417b825d08e60c140ee434989d2137c2728c37020601b41a4818b0062279c359889707de13f42ac88f712aa21ac04b81bb038a123412e49e78952279a1f7c3490206190425e8019007e062433e81930d7e1d5c2fb8c168693040c3e582e1145e0954128889710c6047417a8b9b069212a454783ef163d2e2e32386b10d5a1f1435989e78f5214ac72642c585be1f2c1b083b907a630041628b8a858701fc28984e50bf2041416186b70aba23d448ec9531256123a161c15f0bba04142fc85bf0b7616bc26882c3023e34ec4bd812d1a6a01f401442c380fe13a40af85dd020a17a448e81790f5217e42df85bd0b5e137c2668845007a0b0c22586bf0242299c538871d19fd057e0bc864100fe191c28984e50a5213c401e8cf31a7a08340af86b713ce040c03685030ab223d447b895312aa24ac456886b1cca1ab404f87c305ae1234407847293cf05e432089e69a8319f40c44ac38d861c6c08c80b882bf139403f84df02f2190429484f1007a34f467984f70b6613a4289815f020601b456185f10c061ea427786970d660ac42ae8dc511e92b0e0368103007a00c4106864103262b0c2778697112e0bf436382b10a5609740dd8d3f812a3714434415f82be14a269ec52909e216cc2e385f904520dd469dc105037e34ce08f81eb13dd33ce0bc852909e200f40948cf300fd28be17083610f9628bc1628a1682bf13c40af4cfd8d721d5c2fb8ce8983b199c2e54bef85f6048a56fc80f084112a635c85f7095127a638c832302890b0e08281f3058607040f683b7060a04844f4491d8d7217f43e28ced123a29c2508c2df1421245e4a58916953f144c471c3610da220fc497894b117e020a462cf2511ad222e2e78d68875b1ea4277417980fe1b4432384e50eaa05e42b5832b0c560eb41ae84690f7a22f4462895511b6251c48189430e46382c38187c30f8a1e34295883b0be216aa1d6c07f0eaa05e4315832b0ad604a427484df0da2191c26884cd0a2613941d6821b031200640118a9f03261dc4471803102962204441888b12a6255446d892b1176240c4a187bd0b56169c38185f10bee1c7c3c6852b0d521acc42048e38ad6217447180f30d6e18cc16b86ad040a08544974a9f8ad624f40d183a717dd0eb603f875502f218ac195856b09d2137c26784cd0a2613941d6802702722a7c0c9877115be14a42f48cd5183a1c7c6644adf865615ac3aa85c509ee) (ReplayFast.packedGroup 6 0xf2627b85290b7a19aa0a0c15f0d6e015c03f864709a2144c272857302821b343198755079215ac15589011206254c4aa892b128a24ec73282c50d5a366c37f87c30f960b5c1ae8797077a020423743c98c66148435b86470a2634d422d8a7f0a060ae433b891f1242254c4aa892b128a23dc73282c5107a366c54e87c306ba14ac4d141418a3e148403f857309d2137c0af8057099e13442668641026211440a087cb08ae1e0c3f3414189a2015c0af851f0a4201fc22884cf0c8204c427484df099a19ac2b983c90f06115c3e2819b042214ac0a0847088af1adc67186c3052a067a228c6d9007a0d0c22d85110ba603d20afc05700fe133c26884cd09ca057c22887470f3e13a421484568dc30bd408e44298ad61f2c3aa86cd026e311c32385131a3224bc496894b12aa252448288af0e46382c56e835d08520ec40c48321032617ac12486e10ee21f9c63448479a6a266c1be84691782062a3cfc07f099a1344267805702be11443a38755026e311c42485eb15ce08340348529005216cc69a822919fd1d1e09b863b026213dc16f85290bba17ac2f4884903121f2c1be82ef177a2f0c2c68bb688a3057c03f86470a26010c2b984510d9a1d543a387cb06ce07fc1708723129a253c499890f10f622546a480d28e8f057c03f857308a2137c3aa804300ae1344266851309ca115c09382ab1202254c446816d06ba046c61b445782be015c62384d11a6a213401484f90a5216fc03e8c3688a301fc2b9815f0086015c26784cd0a2618ec09884f700e20b7c29485dd0bd617a442384df09d21144093819b1716279c497892d1296255444888af02da0abc1ae83b108e20f342954451909a1b646238343134221f429b845d08a22ee45bb8b910bee0fb43d48bba82bf015c623807f0c8e133c26884cd0a42057c09b81e50f960da422b86cd0eaa129c2b5866d007219bc2348cd50fce1e0c370862e8cdf015c09b84d1099a0624071820b127a0424531466d8f96191c289802901d234640c4892f06ba252c4a48722894f01fc3aa84e900ae04dc2908c4709a2133469a845b133620dc2348ae50315115e6238513180200a468c82dd00720c7c1c7c92d00de35ea0f2c21b1091057e02b807f0c8e134426684e506d215cc0af875508ae39f46cd87c50f960d741fc81e50a1634e469b81270556240c4aa8883097a00ac00c8a4702950796290851f188e014c0f281270ad60aac523890312aa220c0a5802b006225720f2c5210a3e014c6238d35071e079222bc7550ae60da462386470a2625344a78933121e24c448482ab1a6a2134014883d058a0e3c33783f98cce1b841e4879f07771f443c5438f8dc62b82155c56b0b4d057e03f836909d2137c290851f00ae133c26884cd0db23004098866702be0d741b388a705561ecc6b484a70e2d0aae36c8c4700a6159419083c70b95057e33386d90ae60da422b815f0f6630346b48717094e34d20afc6d90ae6311c02985650052172c69a803f02be1f2c3f381411851057e1038c47078e0c845a083f8829b254c4a24059853a067a02bc07f0c8e144c27286d100ae04ac1b2814d0d6e057c02182ab0a06040c036874700b2156460f88f503ea254c49588bb1cca0b1435683110f8614ac16b8cf8855701fc02b8365029a15cc2748647099a0aac3aa8d9b129a24cc48c8de3077611a44e942ab82be01fc02b8365029a15cc27484df099a144c1c7866d0a5217742f585e90556211e3e581ff16110aae15581dd091a097408c86c309521eb472642ab891e0adc03882df076e24dc02e82aa8cdb133402b807f06ca053426f857302be0e3c01c84e90d6e13442e385c109e213e401e8ac3027e2744014438f83c62d220afc07f00ae13940958365029a15cc27484df0d6e1b4432384cd0a26057c2818747117e0e3c6cd894d128e24cc4aa893111f622f473282c5153a0c443e1852b042233e21c7c5130c8e1adc28187470a42147c2b9812b06ca1b441c78211092a123433685110baa173412e80ff022a156436188f5198e335c4a9859b128a1c9a336c03d0282302a1c7c12b06ca19042b986d10c8e144c3368a9d11ea254c495894511760b14393830d0f561d44191871882bf01fc02b84e506ca05342b986b70c8e1344289807302be1d546cd894d129e24cc4878931121239943568b7d0f960b5c42e8d0c82bf01fc02b812b06ca053401c80730a4215cc27484df0d6e134426685130c8233bc336885d02be077405a871b13a2308c471821101e60b940a081971321057e1b28647108e1f2c1c783b31852057c5fe4847842203cc16b86ad056e0edc49b805d054d19b60f1866c829b01fc02b83650c8e13342898c37029a010c081806d09be15cc4238d9b129a24cc43d88ca908f144c0958365020601640368af50ae6211c3da848d10d614a42ee85eb0bd2279c44b8a2904ba050442d486b8c76040c27b84f1007a1a5c43181411451211e368849480b307dc02c46898026211c16f8bdc829b01fc02b812b0a26238c03f805706ca21ac368812b0ae6191c6cd894712aa22f4186832909ca1d544a7890f12122df40a6831107620c8c3de8d3506d2148424681530836227c344840f0be633f25bec5f90b5121ae03f80570256144c47184cd099e300402b807f06ca148426f857308ae0da42748c3702561b4432384d10422)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b42287c8c90a1d22562f185e90c7922463318772911b1b4c6b4487d80de02720f1c0390db2336c36e89db00be078c0eb47958f2a1aec33c47a38f461ecc2e5487b908a00f2406c06f07722032337c06f076e0ad404a866f061d21be012807914451ca60e2806f076e0ad4187809d0cdf2304267c93310dd130e0e1843d8212026a1fac0471ac100be02b8527005d0f6603882df00c60aa415b81dc82f31ad40bc433787620cc60388740862b07dc0b541e58eae1f1439441418faa0a42031c0b7017601ac1588dc2805f015c0a08c470db2133c43d806309e2148c32084af0b5e178c2f4851100e600bc3ae83dd0e2a18f418a8b3100be00a2017c4f100ae148c2d7851100e617a42f585e30b7e16f42dc86b709fa1924255851309ca15bc26188e711d6254c4a588f5125e375c2aa8731005e03fc2fc87cb05ae215c29583311ad601a41fa406390f6133c0a080570c9212ac28984e500c615b42f184c311ce23b44a98933119a224c19b875d07b20e0409b86d9188e0c7419e803d0c8212f40f28d6887b300f432086d9008e161c6b0813d06ba1c5425e8d69067a079601c878d057607140f2433787b2018a0f2cc47063a0c8419183b107fd018e0a081e50c8221ec02b84bd00c612fc35b83368863190436c8d6883cb133c320803d08621eb425e851309ca015c32484ab0ade130c475894b125e21ec0a086d9002a00ac00c8039038a19bc0f287cb1cc910c60a0887b0a26139402b8649095615bc261803d0c8223b4499894d11d6252c49788e712a623342b786d90c9212f438b8d69002a00ac00c803906460cf43a882bb038a19bc0f287cb0e4a1ac4218843d07f521ee26781410db2015c31d87a90cda35a2435c75d1ad1133e0a086d910d6133a337c8ed1266224c47389531102311c02381271ac205141ae832306390e2e6238381026e36141c58188866f00f432086d9188e12f400a80190cde0e040c4820b063a0cdc0d1466f8ae22c9c66344cf988e015c26785e30a46170427b84f90b0e19bc09b8d850051133e43d80570852133a43dc057094f198425386c690d7015c32484ab0a2613942b784c311d6252c49782c48e8f311c3a348579b0a0792423c6d9107b18ec50d482390ae004a3cfc95512411d2e1bd83dc8e8f0dec1e383208e37245c30c470d9256254c48f86c1856e19d2287c03702b913be255856f0a1e357c2614455840e0972213c073006e208a1d6c03714490e2e074802886eb192425586d10eae1f142b787211ade130a165c3b306be0c22148c38707b905061ba86d302820a4433086c10d861c6c3ae828d052a0c0c32087151ad21eac3d683531a6a00f4278851100e6056405a429186ea1b4c02b86410522178c29184f709e219bc25e429186ea13bc3ae80570c82050436982cb0cde109c27883190a46144438a8d690b7e17742f585e900e61eb41d6863d07ba38fc14482910536017c033862706a603cc0148455071604b2213c05706ea1b4c277875d059619bc45943ad80ae1d7416586d309da2cc414c83ad0c7a17644bc87c3084e196a337c01b00c60eb427644ef80ae19040a083750da610a433786b70bee015c21489d50c9212ac28984e50ada178c261852311d6170427b84f91296161c317892f1b0a2cc4017806705ba0b5c10d80f28853177429185b30c050eb632e864d0c5d050602b8d090c760dd402b83ad0282178c29184f709e213bc349803d0f521ed435c85f7064e27545fa88d904d22cc414d83528283015c1d686d3085213c429185e90cde1d740a0466f80ae133e267866d8cc619ae03484ec885318ec02b84290eba1ea4165868e8853015c1d6863b0d7217dc3358428899f015c2148571099e01a4598466b897a3334031859109da198c67444d184d20e9c1a942cb89ee0b2c2f48522899f18f42ec85e9070e148c2e287e287930b5c236437580ae0f241ba84cd8cc21b0c253c297097d0dd6289805709ca1924255856f098623ac4a5892f005e0b5c73287cb0f860b144768933129a239c4a988f507b21adc368837509fa13c42aa8523198e17e42f5859b0a5635ac1ae872686eb190464e850306e90f2602b8d0900ae0eb41e443d98bc60f621d6c5dd0a4616cc27b84f10c060eb2228c327038a00c40a244298d7217dc66b43c98a26139402b8649095615bc26188eb129624bc4748955115e20f416287a9079213c44228523185e17a445b43c98a26139402b8649095615bc26188eb129624bc16287a9107a00f427784f70a4617a44f3893d0281057e6c2821b1a8105063d4874a82370ebc0cf407f8c8e01c43868b3880af01fc26784d1099a139402b815f0282114427483c908ae129c21484a7099e015c26684d100fe057c0a084510792115c26f8137188e144c1bc884902362b9c01c8028894f01fc2678057099a13440af814108a20f2422b875509d204dc42344578c8204c2228c057028204dc0af8c4700fe191c26784d1099a144c28f81e50f961cc4497894b129211443668755094e19b4391856b00720d7433744518f961cc44968955115e190409886d9188e19ac3c485371a260cf20a0c15f00ae01fc26784d10a2613940a0857308a21d5422b82ab123a240237fc35d08b707d423844578a2634d453f806b0ae6191c24782df125e24b44a58955129222bc6cd82a9056e2fca228c6410262) (ReplayFast.packedGroup 6 0x3243678d3b0c661adc4bf8329076e1e5c15b8d0d0cea191c48f8dc712260044156497f9a5a00dc4e888c912fe0f0c1e8801d0082014403882df0a362b8405b80bd01fe0ac407d4ae19a761adc4e8897f07860f4402a80510a3626c416f80710192136c13c812b0082007469688c9006e13f40168ce310960ac443c8ae10169347e3568dcf125926c616f899512da271a4bfcd2d119234ec35b863301921b3c3238d1f00e20b7c28d848f00fe24bc49a892d0e3636f46ce800d12fe271c06683310d8a041404081c7136134ee1ea8d2d80de2ddc15c850319c718cc4e886b70cee247c6e382a905be338a68fc9d119c701446714d1590be06e2689c8791c1e05a2686c3c309b60f4413c8051025601c43a08d099e020c3a671cce307a10eee1e083ba99f318cc15c8cf899ff01cc4e9cd85043624524e8ccff006e2ddc31980c90d9e139c28a89d31372011402389d099ff2ddc15c863301921b3c67cc5030956192435b8913123e19da679c6b310712746096804c91df13f407f80ba89630d7c25848db842e0d223f0c8f107d203323e0c3871b0a086c014818900f216042e5438d895619245988b38819321645bb87c1071a01bc15c80c911de309c46d87e11801236e06487550f8223bc3668b77071a0ae40378633109a1e5c4e883d10c36189446d8da309fa34d425c49d1802a014416f82a91162246c10a8eb113a11f861c6806f16ee0ae406487c111de309c32387e117e618946cd83d1129a01447718dc2984f191c3e582dd1cfa309c1544ce38c36342a593c4fd0971236e48f89231b8e085415688db0e0103265bb838d0f820f0c26d83d104f2010402880c916ee2c9c66c40c9857201bc16d81ff055222d46de8103019133763d4871699b718ec3e582dd055e22c448d81e50e4a1ea43a8871098d32b2404c4c5f86f20c8262ac52b04b930c632387cb1a42309c73e4c298ea21c92613c05d12a1235646a844e820307dc08080c88f8321643e0827d09560e344268b77184e192c57286cd0c66373c38d89471162366c60e835d11cd309e1c68b77109a1f0413e885119160e0429b80470ae230744588a0b09ce14542624c1f8c661e4435a8674983b0ec40378ec0982f1dac0644c0b83f205aa2f2cdf5107d16162f28584980701e453f4c0186f21dba3e0c7c110b12ff63d48362964f34d4319838d0f2e2c9a5eecd35096d2f3e27e809c978307fc0644b2792a6371c48f8b271b451f063e0838d1a6a342c25b863106d213f43cb82719b4609c44a94bbb8f2e368a3e0c7c110b12ede2de85bf079d2e46037809d171737241564b779a6a341a5b7c7c30e412da648f814d0e4d2d263e28720968301b41da82b505b602546e482a491a339544684b3180ba14e2593c4fd096d2c261b381f91b36253c0f3816a8f831b3432584ab1a6a342c25b863106d213f43cb87c095eb342c3188dce95cf0f0c1e84ae58ade23ba570c0ff01992b0e1cf86ac866b0cd419f82a08f831f046d14aa78b921f8a54ec6bd0cc92a0e7718330948f01cc48a47c19226247a3dcc7c10b6a1ee21c6c037071a010436e8073008a28be1e88a258c3612ea50dc461154e187425c48ef8ada15cc20a84dc871b286c1ea88ef10b218cc01b884d096e12ec28784fd08c2143430d861f0f2e1adc28d84db07a219cc2b68415123e248c0a68b21042a2744588857d071a33724e8c7550c8e2742511c1ff15fd286e32488ef07aa23ac505892f05be1b7a4f3c84d066a0e8c18e49db856e0242477c84d188e232c68d83d510b218cc01b84b70a1e13f43cb84e70d6e145459b88ef0ce5274e27385151291274636687270e020d74191831c87ab21141ea49a38d9e0ca46c444498212112222fc53708be0c724d0c851109a01bc4a98cd904fa0b7470e853692a701bc15a89530559267e0958365061925662b68d288e9b19243a684c692ab04a46be495387620ed44a5c37b1531252632484ab04fe131a499c7cb126523be47789268a1f213413e850e92670d9c395490f8f1a0ffa46dc3b1064614da0f1c1ff11d905f601c8c47007a30e442688bd014e00a40f1817c91a7236c4694013921e004a454c90f115123be48788ee8c3324cc30c493b9266300a498c9331261212e4a5884a920b252c48248859296221248dc94b129124664aa8b689223255449d488392aa220a421c9531085228648888a09137256444d461992321862429c91b0c31004e42980129097212c00948439086004a4cdc2b103e601bc154495f882a1382486c3c309c3138402b84e28b5b257c48685ac9323086c517415782ae090a0e3c3b9038d104e20983bc92bb0054541480d85722032437c07b10dd13be32584ee8367311c0d9494582522f3a495c5731a291e9669a87a4857b139c15e41e58c8e0792490cc5f068524762e18c5482ab18ec0aa448f8a36123a45dc047117505e63238178859704ac1654917933e311a484c32b148d196e32d8c46847f311c11f452d895614b247dc12f16dd1f661d387d891db011c68f44cb8956132a264c4ab099123ae0228d96898b12ac262474782761d1a190cc470641239e6238d748637311c18d431d988e0c72465c037186122ae1af88aa863f0ee418f48bd9a6a276a3f0cc470fc109b612f826c84eb098413a4537988e14da3cac2b70f2922ee09583650aea05b2457c2b700e2)) (q (ReplayFast.packedGroup 6 0x31ec6358c690c3e190445d86cf19f131ee0b38665057201bc10d80c9006206fc6fd8c7a9b6f372404a4c7b9b6e19246db84ab019206fc0b38665057201bc10d8031046a020463d8095013a03fc27e80f909720b5c318861f0c820aa445d86cf166131ee15c806f10d239546e382a9055a0b5c1d88c2908da376c1c3466582ce01bc10d80c9006208d444f83691ba619246ef8d07003235c46ec82d705ca03fc0c985150d7a31ec2b68dff09fa208c15886910c4619943b38c798ad6139c63c4dff8d7a112c15882a91162282c6fbc4e71a5137d604087d1078211ca63dc2810ade139c63d4ddf843637d46834dd382ce086c68684eb0c9e36dc6838dd9032700fc08a811303260a826dbc1671a1a086c6fb48bb877a317a0b3c0c9024e00c40b38211117631ac25580471bc603e407f850300de0ae44218869013131ae10880c90062343430d82b918d312ec6b88dd905ae03fc281882291770324093803100de22ec593c4ab1ba522ee11a889f02ce084404080c91a76341c6b88dd905ae03fc0378369024e00c445d81bb096a13f441182b108420ec41de82af1e022c9a45dc06f06d200c425a84fd1046025c158886910da371c44282af028a0ec4191841c904701bc63445858062377c04b41678192049c01881bf1bfe12ac02386491176378c0b38015002e31ac07b4167808e12ac06481270062378c2c280ff01f207d425d86310c8201bc0b388230d9a14e22c2c0310b0922ee02381bf024e00c41b48db70bf612ec2ba8887112600640a2816d11760c8c1ae83bd11cd37fe686861b019212ec01a819a9bfb048c16083030d2137ee6ec8d7101fe0b5c564cac9012937de30d84bb1beb00d46ec8d7105c6048a6f6c641097535c600a801701f908d66b88ded046937c61bd83bd1b7537be28684b69bdb1ad428a86c509ce31fa6f5c14506461c522bdc6490a2a15ec36f4d4b85ae1f146a54de7877a0cf46f2c6d90a6d3666319867282cf011c093803109560ae403785fb0026221c44988b5028a059c156832306ba0ec41838d989bc70b5c15c806f0026378645a82a89bbf051c6eec88510d9376e36888530c6212ea6ebc2b900de3642635c0ff0b0b0ae4037884310d202522bdcdf30a5908d611a82110af601cc0f981dd10ba376405a457b846a084424685850f4e35c46eb8d851bb6376448a802300f601e414085810af6172c0ef825d17aa145427386e318d5376e28a85f709ce095c63e4dd7819200c46b8806f1bad376600a80171229375e25581271ba7011c6e5c9191b8b23a46dfc6490a2a15c429642358b0a36fc69e823507a934f61de885118bd08d603780c9037e00c42c28dbf043636140948d3d110e133c11a8915002e00c43718448846b03242c28031037e01bc0948d3d110e133c07f8235012d36fe2c28d71019236dc1ea4dbb90a20c826dccc590ab936de0938031037e17ec44381451a7a0c8c6d6c37b1b3f0ef46ccc851063534f60a2832306561ed431d8d3c98530ef41bc846c964f1b441b288748dc70da459345fb806201bc6c345859ae217ec24682111b3e0ef4614837918be215c23886e30b0930a63e286470aea36646d287b50c760cf436c831b06c60d746144da58ea61b343904d9f9ae215bc6b886470da236645a44b2d90ce2cb434b4d99929a24c428a82c49b2f0cf436c87169b2b0c8c20f4d8f8c7635a2524ca49028917ee6b886470bf5361e2558127008e24ea2fdc7c501922b942fd87571b12363c480814d169207943658d869b270ef419e831a9b1f139c2d44d899cfa15ac4a78e5d0b4935c669d8d0d00a2191c3e2861b1ae21ad46c482111b0601bc15c8d9105ae363a6c4cd710d6a343402884dd0ada193c312861b1a7636240644d91902a1aaa6c7c0fd1b1b005c25d4d898f8a191c2fd8d75169239f40f28d878da20cf41ae83bd063535d63ab894f029a39744b185a5101215ac3c6808e9ae3343402884dd0ada193c312861b1a761f1432380c91aea0ef46b887571cfa15ac4a78e5d1af9317e09b8c5e9afb17dc2d24d7580a234ec68684dd0c4635d432786250c3603243688211091a15b43e286470eae2d246b0894d128e24c47718b63122235f26c1c07310ba24526bfc323029535f6094832b0ad61ef4381830f06ba1e341d8846d05ae1aac4cd8d7b8d661a426bac56d0c9e189430d80c91ace35d26bcc019097535d61de8d630d9a35c63da833d06c60c6c1b587729acf15b406486d11ac7191c2fd87571692253c72e85a50ad635863da808e9abf3c4433b4d5d89fa02da0b8c12b008605c26acc6270099355e10880f889831b4400584c106223556767872a9aa7371c61744958da204ac1b284949a9f0ebc3b94b498eae2d22064c0c910b1353603882df0d5a387c0694d4b8d6a1aaa6a4c41504f21372140cd85070e0a026a3c6250e2d228e20f84250762228a6a1c7d50d3135061e184da9a7b1b4c38b4d3b87863432604cc09066134b624483a508e1343602883d0898b0114273851709892cf63cb8329025618cc367891f12463434725821505962cf43804d0d8f2e0ca431986cf123e248c7258215061a1c041ae87510976187c328417183fe05c2671c56d1265305e0928d6302592b860238571099127465b189471b3505c66b8817092ff305c44943bb8f420eea43ac311061a0ec443a40c993a2) (q (ReplayFast.packedGroup 6 0x59e2fc85a4800b0324027832d17d2059c31987970382001423d81f9008e049c35b8239028a00ac25b84fd0ce6247c4938e3b115207b211cc881110638ec45281ed846a08f42a78238800b07b4064804f065a2fa400281670c661e5c3248047024e070428a86b70d82247c4918e3b073e22142658e65028a15b43e1802b144a2cd20b3c0c9009e07040b341ed97d2192402384ab0192013c0e0832d0aea059c6e888e90a2a132a0b3c12707aa00c42fd8165910e0512002cbe90c9203240b386cf008e12ac02781c10a2a2a5c0f483d500721e5c31985391b9e2a4c00288e903da132c2e4821902ca21545814a97865a2a5c1abc3a706ad2fa6064804f1a1a186c1968cf9038204240938031028a221c26782b500de02523f2c36717d11f7e16e8b9b18ce0bdc17347118fca16f43ef4347868e1c4263ec60d0ced31e672e8926989b05344804af19b0a082c6c14a93807237ba4d7cc47026e346a462c1bf006215ac0a3472d89fa12d233dc6d106c20c422c5c56b0295059e0238166887b06fc15c8503087913064628310888b0da41ea84bb02eb00d46ec8d7105ea048a0b3c35f0cf635943de404f82ce013c22284c102ea082c63c864107461cb4324851509ce1adc06481290da62bc463f86c509421eb43ae8c4d0e2210ec219842d064639942c583088e5b11142608c79074605d46c2820b1b06059c027851509ce2bc44d784a1189a10ec39649af8f921ae44d74a878cbe1b1a1d1c6d307020e8a4dcc7cf0fa6172a303c7c90d6a2a4a0baca870c8235bc260844502ce013c28a86b706c6181c3ae8d6709ce17e44dc8c7d18fe346c410817502ee0f72543cd6f098211140b3804f150e032229cc1290d9e0cac29c87af02892a1e28a810f0702214409b8321188e0c7468d840508060ae40df8a86821f1454319864909561b3c29c871b021e24bc3de8e6508861b7a6b7c16707aa359e06485150212139c51e806503460a540914c7982ce145463c80c88983013c0b384c10f96192428a8e65125e282c6b344c1809e1f2c0b386490a2a35bc6d2892f141615bc2604da58a2a20fa260c7b506d2132c6948d9706c20ee42604d6f82ce15bc02781670a2a1f2c3248e7d1ade359a6c4c76903452b2e16e806f05722b2a6bacdc90139359e5728df69ac31744114444582ce15c42224cdb85ba1b7a303c6b70f921b142fe8cc1192a32e42ef85cd0c0d11160b380c9088a013a63dc7ad10d71b4c43548ed839e1152222c6490a2a14b44788a0b1c0e24bc28a864903d734641fa844511d9066632485150a5a37cc732416782ce01440cc820b1b0613742b68d0d0c9e1894311861b009e34ec3e58647019207ac5edc6b715270b746eb41eb806207ac44f806f15262fa46b14a9395262f6c6134be986ba0d841d14a938f962fa473e41eb8d7231ec6b0419999b6059c02884dd0ada343430d8d3b0c8e013c064819903d50d8e27e8503007212e20f5c6b706ce1f2c54981eb126639f439286d10f5a0d8a549c0ff10ba00c454941999a76013c1b3805109ba15b4686864f0c4a186c3e581990191336e02884dd0ada343431286230c3634ec323804f01920f5403782dd00620d9c66d889f1ac61b34499894d12623b8c5648bdb0551358e0378d671ac620fc29f8ac89acf0b740378d63107e2b2435985310d220ac44114d638f9624bc496891b1b3a1c9459c83638ea20cf41b14cdb86ce049c35c8c7b0f6a1c5c4ab833c98f71f2c6d28be9929a24c4564c2dd0fe107ae1b3894d129e24c40f3816b03ea03e416b87f083331ae42fb8d7503c9059e02884dd0ada343431386250c36013c69d86470192059c0f581991592060e0398d1b03062452564c0310a0604244e941998192186c312856d02ce193c3e583d5033200c40df889f0bf20e945f48137067a14dc18e806f07620d7466d41eb8192013c69d86471a1a186c312805109ba15b40b3862703d62b240bb8d1a959303fc01881bf05ba01bc15c8ac897d304a4368836114921cac0a688809527140c4e9c2dd0de30ae441143a58eaa36221d1c137067a0c720f5c05109ba013c69d86471a1a186c312856d02ce15fc32786270c460f540cc889f074607ac0c180d5005200d46fe41eb8bf203241ea81bf1a1a186c02880fd1ae201e425c82dd0a1608a40f58a9287470f5417a812300c2341a0ccc56d0192359c6b181370d9a1ed419e8363063a0e943b941678f9607e41b3816b03ce253c49987250d9a1b443a8833d0e29013e0b3804f042221746c18d850332014211ac6490a2a131a027c16700e6013c4e980c9009e374c0cc81f511da224c6b68dbe833331ec07c82d71bbd013e0b380391ba612ac63d8073009e361410d80fd05ae192435b85151bda18cc68f86cb0d9e22ea027c0c902ce04340888dd318f61adc28a804f19f2190431c86c3197e06641d383af17d21bc465e404f82ce374c28a8c7b0d6e032408681110072286c03982350f5a1e843d8804f0442036c25d86210c7200a43618053065606641d38be8809f08d40b38c7b1ba61eb46ef82d70a2a1adc064810d022201cc07e801f009e33e431c8df90d860e9c1d1890917d1377e2b8857a9bb7189431183ba9ba7343430d816719f300e425d4c7b82ce0f52635c099012e0ac40dd886698d31b444894665824e051a0b3c0c90062059c10d86650572) (ReplayFast.packedGroup 6 0xbbc3e582e1176a23543f3835d078923563e5864705c20bbc41f8bb5125e1c4448d889f1cfa358a452c005009e07fc02188d305c22294449876b1b4d2296002804f03fe001402180c9024e22921e2c3c50641234e28d800491a304a41dc83610da2355433d41d5924a221a027c1d507aa013c048800483ab001408188d1000a075428e84e71479234602780c9038a001401880ff0581013e00281d5009e0b7c467c6490dbe24bc50588ea86c736741b1472d82522462027c3d5000a040c002806d019200c40ea851d008a1924255804f1ace23ac246820d11d223c448c83e90252033416b8c288d2701c416f82b705510b0603682b51b6e1c320eac1d5000a024400281d5009e10541e8861b01920f54018806d0206071416081d5119e0012309c1f312c10d8e03682df1da50b06396809683ab0b040278d49082a0f4431288bb0da2186c26e857f0af22b9432380050192146c1b186b70c2600e450d82df09721ab4286892f12362d246ed85cb026a01d40ea88da8c27040c0188612858303241ea8031009e10541e884eb000a146c08188d105821a4c16f82e9142523460648005009e105426e857f07aa146c469848d006235241e8862511761b4409486230c362b9446888d510d20e7c4cf48d591aa0f524d8c0171a0d2356081851b00da191c4cf892f126a24b446a8dbd1b9e0034066499f8c8e0b14356889f1af52356323891b1e4a2d2444f8b2c91a7040c0df811f0bf227b46b08a548e8f21443a348d185be0012467c8691b8e1c32452c16910ab15b45728d409097073c68a470d80da0b7c71e409185be0adc048404f800a0b7c02744db8ad637b20dcc323065a379202dc50d016606e42e5404f800a013c26d82b10122016a37fcc7d0d59024635b851b00e20aa46e38d9d123e24b4356860d012219dc378c79708bd136e02d804f0d6e001428d807105be0adc1548b591632367417b892d1bbe0ba402a870c80b71bc401c804f000a146c02182df1096000c02d8c19019a077407f84db0562000c35b80050a360aa46ce892d0d5a1c34306801d1aba25c226dc0050a36010c42580030de20b7c02d8c19019a03fc0ee8039009e345c6ef8a2e80b7000c02786b7000a146c02180c9024e21e443b8dbd1c1e367449a880f0dbe1ab435786450f86136c2b6873d00b605b424686fe9097001437882df0072013c03886b7000a146c02180c9024e05d408281dd000a032409380430a361adc0ba80ff10aa007468b80b7056213f415488b11b8e212c48f86110ced215635b80050a36010c06481270e1a24bc42584ab1362265413983d08e1b001436f848f15cd1bc60278005019200c408185030c251a26308884282eb03340ba8dbd0c2a24d4356461385be1bc2009c013116917260388174809f013c1ea80c9038a00c4002804307aa040c036851b0b920f54081806d056a0252027c00507aa040c03680c90062146c0218127009e25dc344404f800a0f5408f848d009e06ec06480310d260014081806d0a36010c16f8613019a1ed443b84211b3a203a349c3d502060ac443182df006a1b8c4114613800a040c03680c90062146c02182df019a21e444286130b17049c2c5461386460cac1de841a809f00141ea80c90062010c093804f05be17ee255810300da146c0bac0cd109621e2027c00507aa0324018810302ea013a2e4c61310d105d603682b11a7d013e00283d5020601b4064803106d2146c16f80cd10ee349404b84fd0dc6005401a83d1112e188c3494005809e03240ba81c50009160e15b85831a2114e66ce88d4888b0adc68882dd1b3a111222fc64106c5111649686de800b0014220c64119f105d6002864102ea33e21fec3b1064105d602781750576032401885030bf60ff221ec6d1133d10e607f81091aad0ff60ba8503009e0aec0648031000a01bc5c8809d07620edc4368e550db2317c44289270d6e19e41f083fc880301bc15a8c2f055a0ec436c8c5e87f7348403782b51ae905d60ba843d009e03241ea81c50062001431d844482eb10f402780c907aa0714018806f02ea0fec10d8211024e042404a8ddd028908f609b831c82eb10f402780c907aa071401880050c7605d4108823c82eb0324002804f064e1b6419184bb0032117c0ba43fd824e0512002c04f000a10043cb86330b921c3457880c9065a1adc42a8675123e24a41cf814d11a614e432485150dbe399421c844107f9215620082b7009d1c3642e82111b0603e435b805105ae1c3436f45c9880218cc0278797000a032401881c50a060aec2e485fb876a2e422e4c5030422172472a89271b45172615d81c50062027c04e80ff001e00240088de301f107b60f688b08a7334ec02884dd0c8e1b346714401887a013c06483d5038a00c41b48401088b348403788b51caa1cb404e443d809e0ad41ea4401800a08441fdc04f07aa0ad406481c500620da411ec239097507b6442814e800b013c0f6847b000a03240e0832d047a1e5c15b8401119a233c72584cf087a26bc09489a2847b013c0f6847b0192070419683d5006204241da806f056a025446883fa847301bc6fd41ed800a07b432484ab009e03240e0832d04721e5c31982b70d6e19d448f89291226234c36586cf07fe0ec462f4239843611120f6c0051b0a013c06481c1065a34ec26e856d0ad61d540a788831206)))) (q (q (ReplayFast.packedGroup 6 0x1b2c191878d01e9082608c8e831202223c5b188c902df0d3c095885909ca190418985a916fa17dc10484a10f5a1b440b7841e86271d4438c87150f5a1d5c3694119807a21140958859005e139427e816d02d601040048043008e07d40398d8309be245407e85f901fe02b405782d70d6e157c47a8dc7055e0ec41db834f08360eac0d0411784f2243203ac4e300e601ac05e80390146045c08c80750ada0f74189820d096e21240c4812907060e1c1b882570ade37e4270805709d2191416f851b05d22e943c38baf1182151c1a0c9310d590c4e1ee856d01fe02f416d83130a2e01142b780cd10ee367456e83b107720e046dd4313817a00e408c8117121a138430d864f0a3612e403f8313048e062203ac119022e138c05180ff00e6009403580bd00721ad403a837305b613141a083e28b8700e405e86b509c6009403983e3897a18c430d861f0c8213843a782790d9a1d5438289391b8e2b742e183fc86830d0430d86430c7213841f18d2304f10d0625c805709d20d042fd44c5898a0df628b80450fc10d06691831385b60f8c1be826d05da0d0419c83130eaa11a41da8b8886e701d408c811700721ad405e84b706e612f23c3c35d06f219f43688de904d91de63c4847086e7139431886410c8618e4276867d00ae17ec48486cd0eaa27943824075807212dc271807305be02f401c86b509c601dc03a8073022e01ac07f812706e613943bc88790086389a3bcc043024e3c947078a0b120a05a40b684c50b46169c0fa835d0be217dc3a8852b033e0e9c3bc831d10a21d5436c477986ba0d943ea83c3121a11c434c883b0ca215f42bb878713461ec42e54373808607fc16d897f06e5138e01c8db3017b00e400f80230ef202f453f819b0072007c0928023035e1db427284bd0c821de405e813b0f1e015c30d84e314fe1ad4468885d1b06090c05b48d187ba07fc1b98e831202169c2d187550afa030457b852f15f922664498d6d09891e3e01c84bd0c7219ac3b643f5941624bc66d40bd817a04940d78039097a19043bc835f0106230c0f383f50f1d02f609281af007212f4320877906be020c46181e7017a1e3a041c6cf01051e3e00f877907ba06bc092837318160eb205ec01f007212f430d876d00ae138c2b186410d9e06bc3bc835f00460cac3de86b5027e23044a281a91dc60ee46ea80bc8ef300e425e86410c621db40d78137025a1b3c195877900ae17ec35a89650eaa392c49c87048ef300e425e8641025a04dc19586cf035e04941dc830f11862ca43bc81bb007212f4320832b0d6a053a3bcc039097a18e43b68023016e019c276476580ae17ea3a5c7cb0c8e23422d6c0670242159e14c84ec89ff0b8406743dd8ada15cc2b8890c86e707fc02181688457221443c41af835e30da111c36504031b4439341fd9ba21b3c3a541af807206bc25b84bd00ae01a431c84ec8393148c02b40b9807202e4517863909710676017845e8337066c14d819c835f1adc1ee8023003e00e402783d7145e07240d7821109ca008c00f80690342066c25e829d14fe00f430d861f09da08040fe84e0835f07240d780390046013c51783dd003e0f5c35b851b1966179c1118243048e02da0e4c04f07ba007c1eb8a3d05ae15ec26f8039004628bc27286b7097a186c30f864109c2158c0e4851b1b06245408882e50bf237e40fe85890402176c53f86b5199907f62fc857d03fa18243ac83af19d10806323875506ca2df46268d9a83fb0dcc3ea87650ca1072600f83dd07ae28f416b857b007212f430d84e10c82187c30e8631009e137c0118a2f0d6e009c4e38b01192a32ac28084ff0ace1ad453f8e0d0392360c2fc8d1f1972191c2ed86090faa08aa0e4c2d703ee08040fe81d7017a2adc15881c9113216b43c78675123e0e7c6e386af14061de46204a3d8072008c0278a2f003e1adc07e851b05be2ec2517c66101712896295825b116717dc65c40b98d860bf418180b887bb00e41ee88b293a30dc42498d6a8ec715bc3b1499f86ba35aa4a0c9d10f790f760bb83dd0eaa04dc368812d0c8e00e435a8125186e0cac3198205127225044898b29000e052a3b1c6490a2a34a21eec03907ba12da35ac56b11650f76272801f121a00e435a83dd0cc60ebc3b186e711650f761c383dd0f86146c4cf46b5803e2434336838702820f743e187db090e1ad23b1c069003e24340a0876309d9286e0dd814e933f19242848a0b125e0b7c35846b58046007c1c3803911b6086c32486b501fa03cc28980ff10ba1ae425b84e504d6258647a839f0d511ad632484ab026e009c01c82d712c200141ea84b90a261ad4318861b0c3a383468f496185ae086c272864900721ae428a86ab125e24d45058775046a010400480471b2206241588139026a254c4d680ff04d621724a9c50d08c2172a46dc3c311ab014427048a58a3a14246f986ae8cb71f0c32d85bf154d1cb661789528bf70f0c13c841509c50bbe177828505d50f4600283c5009e03241e883d50a3a011425582e1006201b426e88771b3a1cb442885fb070204dc40783208bf700c402282e1024e17ea26ec06d1ab50f4600283c5009e2b942628a0b125e36921e2c3c5000a013c06483d5006207140818b40878b22940648005009e234c6a48855082a0f4430d862300fe04dc275862509ba15fc1ea807f0062) (ReplayFast.packedGroup 6 0x1d4403185f10b5224046e383af00d2198c3b8801509da09e40d086e7049620cc39a8739017f01bc4d08b3908e235ac1d882d7055d018e1d780690cc61dc400a84ed04f2068439c872f09a602fc12382430492018c0fa80cb042211540a881b2836f2d8c6a841b3988e322c54c83cf0f1234843178dc70c620da448f85031775032e021806d0206146c065887910ee383c6ce816902562682031c3af00d2198c3b8801509da09e40d080bf0492090c12381f50e721cbc2bb857d1a6a03740db851b0366217c031884d1532213c23182df12a6284c5d785491749018e021812b02d2224c7718925186e18cc35b806309fa19cc33b83370f1a1e5c1588420836706cc36784b0836f07d4465821100e60eb41af80b509fa21140b582b10c661adc6af41518d9e0d7c6a88d6502d502fe1d780690cc61dc400a84ed04f2068439a87390dce09ec06e80bf1b06010c0a880ff04aa06dc16b820908e20ec4152c51b048301c470b4209875e01a43318771002a13b413c81a101ba09ec6c187350e7207fc28d8ae3160a10d457641519b06075c12e852b094607fc16d851b05d62b4205fc3af00d2198c3b8801509da09e40d087350e721cbc37380dd017e128c104837304ba06ec0a8815907c60c7434a86cf02560ca46b582e31de6040c3374209822a0bd40dbcd6b03fe05c6170851b15a102fe1d780690cc61dc400a84ed04f2068439a87390e5e134c3738d3504f602fc0b88255023a08241af81b708e235ac17282a11bf20d2c136839108160b52104c84d14fe0c7406b8275066906de367812b06520b2a0b8c37302e209740a88159063a0ca4164820882e314ac414839706be0cfc6238a9914fe09040db8170817f0ebc03486630ee20054276827903421ce439784d30dce34d413d80dd06a20dcc1f1825d0a5620a405f8c47109a2a6453f831d036e0cfc12081718c5e1e241e740bf8d9e02fc1d988c102e23b8c07c891505ae01ac15a82a487c705440ac831d06522f4c5e6853d14310dce250885b04b90d461d780690cc61dc4276827903421cd439c872f0afa134c69a827b04aa04741a88c8b0d9e04ac1b983690722098413a862f01ae19a45bf802887230a84163834b04d90dce037880d082611c21a8c11d01fe198c3b8873909da134c13c8d3504f60d446fc827900de0ad439688b51caa12f427e802d01310d4613a80d714fe1b3c3fa42718a0609c216ac6c31c990b2e1db830f11823b8c617833110b909ee26a805f09d9090625683690a061e5c15d82d5169d0826367812b061e0b2c59f41438bf2041452a40dd8cc6037200ac663002a0376335805681ab01cc1d68d61016d005600a85f10cc61d442728069075e16a4276890116420354413881d105e050c28d8cb719661a7435b80dd0082015426e8845087e112a06ec51b19661adc1b4869d09c2037431184eb14a61a44081843e828717c427287510b5224040a68dc7075e01a4331805111b6138432387710c4a189c0a186a706ba082449e812d01ea30e41f78d1a8413092c12b8189004624520a1c19f0342088c12988bc81ab03543b9851b11b503761b480ff09c2188c347869109fa2114158855711ea371c730882281ab1ae465986c7052a0bdc3b98bad05be236a00ac6630cd603542fa85f70bf2198c02b8143075e00543b8864101ba314c104881b104a32dc65a835114a61524649827b07e60fb41f88ab517ce2d5412082fd0d1609a416a427b8eee1e644ad84810f9609ea1a8c777048e094457f8ab508760fcc3cc827b0902256a104c66300d20ebc3b8864100ae17dc2fc8cb30a8e154c6498a53095e09441048051022a138435b86230c4a13ac3d4869107c61c5a104ccb30c82082420a84e10d6e188c3d4884510c61a42104c19f114e010c45e8c110da200cc1c8801f09d6138206ec25510620dca00ac14300ae03542fb85f90eca236c00a8249144614aa00ac90d00aa010400f801d002a0ebc0348765033e0f0c46d80d50bee1d74331814300ae17e462983510bf632cc2a98a53048e094457f815d03fe1f5459a8e4d0d9e00cc2e9835d134e35ac23880dd0412101a2fdcca9075e209465a86fb17ce056455a83f306960a8417b82df17590d4664984bd0a8e0da46598503145d050e06a853b0a7a17dc2fc866300d2050c28d818b075e014446d84e10ee2186c31284eb114e17ec08a8251054222f41a883910e2e209461145fb914e29a45148825072214be1a180f4828701a41d7852f0a7614f402b85f70bf2067c20a876509c2146c30d862509d6082c578814314d203e417b85fa828717e41d780690a36198c3b8852f0a7617dc08a8251054217ec55f81c5198e0d340a18bf08bf7198c1d78069054200c43b888250e2e0c8c430834d0da204a439440d5939e198c3a884e500d20ebc2d484ed1202015c0a685fb00a2236c27087710c36189430f81a1127a04b43538d351a360d74014810903120354533461f8c8e32c42d489071c7224040a6861f033e082c353835d031200640118137097a245436884fd01fe1c8434dc69b0abd1a9e32387250e4e1f2c36888568c3f191c0c5892b04461a9c3e58c39109a0d0c5dc845d0a6d17ee28d8cb0898b0d7c05f43e384d20a821b9ccb30aa6294a104c7bf186d0466095803d09fa211408c8893111e24945b18209076e0adc18883091a5e)) (q (ReplayFast.packedGroup 6 0x373a34dcc9109323292148c7c305210c1618289aa8d2b1984363405f80be019c07b468b8aaa02342ae45d78956011c2eb467b8d7233044b98bb48cdf2ccc198464b8e5a01bc009461f8f0a1f8a2fdc323065a0cac6cf45f5803e23f2296c4b7096a00d46fc44fb8ef61f8a240c575008e192c24084fb0a5917ce47485e780de175e01881271231170e07f855a8aa717342884547842228aa297cdf919f114163a8881089f71394289800489ab0ed462f44b386f2213a258c5030dc512063258575099111b61ae835f1915118e4288e0088ab0efc425443f80e2210a0b0c16102d1104e27283d4880f04a41868311064e0ec4040847287e313f4281876c87df195421e86dc87db0c8c21e43e385be13721efc35d03110f2e62380530c5e12cc01443b38386200a0d5c7a903550e5e320802f06a3148c27884b4869713f41fd431f85ba1ab216ac0370c6619cc33b87970562232405a42cb8212360213dc7cb0e61097e35b8673154a156a12ac6cf065604a4187425189e214a211cc3690d1d06ae30d8d0e80c70bec08885030895005603480630236005206ec063002a019c08d407d927a018a00ac063127a018c331801504f6037403483af02f605fc0bb84ed09a61d942bf85790ee2224403e80ff04ae095412881ab04722bc408a834b04be035c17281930051097e03780fd1ae235ac236807900f6204c3e883b10b96175c60684fd05722e2c695423984720bd41654239823a0d2c01c82d48357198c276876511221dc40d5823904be04741a582d580ea0294014425f85ea0c0c16a82db10260c7c1b0825e863f2e045bd853b1705097e3208c470db2115c1908d9700521e0c2824239895e00e444b811d10c60b6c17a82d51026112c2818b8d16f210cc56741ab81fe19045788115069606ac6b882d7063e01bc11c82af0f5a365c45881291e4a19ea0d5c641005206ac12f434b84c22d2a0d5c06f006219043d585d7181a13f415c8099047221a46cb8dc7079501f63318069075e13b43b287710c82224400a85790afe134c0bf817b00c609ec06e807d15e2245403c807b1bb206ac12f8bd70472180419ac4a104b908e601881c50471097e03d807910de172c33386470f962f6a0d5c0250c8214ac1a581ab0c02097203ec3af0cc601a4276876511221dc400a85790afe134c0bb817f02f6018c13d80dd09ca0cd412f807d0a560b2e2368d6b0c8e146c1d887c305be0cc444e86b080fb1dc4165825d00fa00e408182db141a27cc2198a088597207c165407d85b601f41a88029188e0d844c74351814e170a12fc3af00d20bbc12f407d837600c40818b41039e01f431687e512dd01f6320802906a201f212fc6410cc614ac12e81bb04be00ac00b801b095e00e4081851b058229140ef81cf0a060d2c1c9c66909f5097e295825d0c82097c0d5802904c20a8417b851b12ea270c2a989c4835719045eb802503560d2c1a8c4f509790d2e68e85cb0c5e1f443bc425f84be00a40d584bd09ea01f405343358ea217c412c881d0b5224046e382d505de0cdc23842d59ad60b2e16d87cb0a362ed2164cd97084a108409486d11d5d08e61da806f056a0ab411c81cd916a12f472a8bce8367140c5c8417d8c821c5c3168d1d09ea00a20a1c6410be5018e0a18063031505be191843d0685032e2dd85c10b11018e0348063007a050c06586631a6a00543a884e509da134c0b7817d0eba1cbc2bb85f717aa06cc35d803d09fa0ae46738247124506ce01e850716fe06cc07a815d039a1e8a0d9c34f056a06cc46c898b0d721a2c4ea41b38d0619fc35c8b6682fb00f43208589114e16c42e086d70a2205f436881b316d60d3c164892083671ea434085f70c061fac317417d807a115c34081b282df018c01e802d002a050c065866304f6037427285af0b76179c2ed857d0a2205bc07f8103122a03e4011817d0db2279c61c83430a6e09bc1c9845c82fb0ebc448849506e505be453875102fa17dc3d48647036604ac3688223129a253c4a384cf03ce39745b1843d062204ac01e84fd02da002404b81bb07be05ba0d9c6d90a5d05f6453803d09fa1d442d48901120e053471c87250d36155a0a1cb470286032c08485f900c6198c69a801504f603743a884e5025a01a40bd85a909da241c269857f0af2190401e8e3909fa157c165891502fa06ca165c64102460bd407e81b30d6e30320d9c07b00f221bc2e585110ccd050e065806301ba00543a884e5028606cc36c89e700d206820a1c11f028615fc2ed8150828734d42fc8109023e04b40be82290a36050a0becc21007904665b989ee8197018c3318d35002a09ec06e875109ca032c2fc806909da134c01e8cef02fa21142308119036604b42bf8d310f4a22bc4588247920a16a20d9cb7d0256010c4808e830e7904663a8820916fa241c492803d09fa21140d9811906ba229c6a1872f0afa1e543d2420980e600f4230884519de17e4096857f1a3634c4114825f0f4a0adc4c580af059e0bc407b41b386be04620a8c5170285032e03180150cc61d442728069031613b401e817d108a046427e88a70eba1cbc2be85f70f4a16a463c879480c7198c00a827b01ba1d442728069075e13b4373877104f21ce439a81a100c617c4419824b0b5224046e38b210196360c021851b00e21d0416f83b101a607fc23840cb89ca) (q (ReplayFast.packedGroup 6 0xc4319878d091a0d3c68141fb86060d120d2c5130349001e03380db02460444108802109fa03fc27286b7057201bc0fd86330cee247c4938dc70eea395415482ad0ab2026435283b1000e00c448986cf129507ee01084ad00ce03fc272802f0da607ec33180dd0ada13b446d41fb80de0ae427e86b7063235a4288878d09ea19e448f89271b8e1dd4154855905ae069628a805101f9044601084ad09fa03fc35b82b913a60b7473089711b8e01743068633123e24dc30386790fe21d743c6888c81bf1454023855918b208d206dc02109fa03fc27286b705f60bfc08a85f90abe23dc692879f05721adc062809b0cee19e41f981bb037e18cc3c6878680431adc0108503034a0bec18183b28043036c0108073035e00e46d940db90ba03fc27286b70082014411a85151c7623d42fc855c804304441a2807310ba1adc01c80bd044a008406d80df03f62c0428a8050844b00a416e826105ce26620d3c039017a00a20d2c0ff0d6e140c15c81a505ae208c01889710c6600f20d2c503068a1adc033812305722d342088057192a14645d3851704222be416c82d305a212341348c5117c60e7424188dd044a080c0d381a5187e102455845178d6e0b745d344698e86236a208c6b70a0626fc07f84e50c9214542ac8c9511ea23dc01780e301ca38ec1cf879f0c66374457c8ba7098e1aa44898677088e011c36782bb1a790ece15c8b4c86ab140c35b86490a2a156447a88f71c763494263800100123092118c6b704620bec1818b2f06aa0ae408843558a36304c29380568463019c35b83450462015c609851b06aa048c0398051135200e42fc8029185602f42e680ad0452182c55085df0bb617845fd8c3518462ba438e822f186620cc60342318d6e0d144d480670a2a304c293835501c6048c5748039106e02f405684f11542072411885dd18550d5635b8115068a306c1aa825718550d562c6859b01ba30ca1a2c6610d8508b631d833d17a1082602384ab0be612020c6cc430e25061e538880714ed060e6c28a4682fb01a4082812102a105ee03481190b9a05f40bd856d1b0a045c09684e50bf234d425e803d0c6218841b487550d9a346c28185a913821a9c481417d89da34d432e84bc82f7257c30d8d3680fb361408c812d00d201f4331856d09da34d44af811700ae186c31186250c4e13ac6ac802900f612f42e682290c1614442f08827105e1a440c480f905e2063c23482a104d203d20a8c11900d2054403e86630ada13b469a895f082a045c02b861b0c4a146c25e85cd0452182c2f088271066063c4fa8a310ee208bc07a815913d9054608c806902a213b428b8d350cba12f42e682290bba176c0bd41518232015c0a8817d0452173401e417d8bb6146c0bdca5914a216445294151882a045c3aa851b14b1046608c8151023e36140338123053213b408b878505fe0bec18182f51a6a17e40c1817d163605ec5df417d9b0a0b7410d80fd00f601e434f8c5d16ce2c2c11782b9056a0a8c5608369188a2f5c0ac840d17ea333425e8ceb0df605f20c1cb57197205ee15c82b50d720da444f88410d221e2455441518232019c2fc8151024216b417a87850a360b7c5d741518232019c69a812d0bf201340a884ed053a198c4eb817b005e038c07289170eb226144cb88c9130208bc4da82dd010105ee28a89c282a334d4096804d1ab236142fc8785022e13842b68209002a1d544eb41199a6a04b42fc8119020a04246c28d5900e6013436e81510f0a045c2708729030e086c1b089a482a334d408c8105025a042402685f9139234d408c8105025a042402685f902a2060c4eb415180e636142c889cf031e05ec4c28915045a00bc4c089171191046609685f912f6063469a8119005210546c2852702a106362fc80c91482139c3c241198bf20d1408c8a6d0307198c0c684ec823317e408c8a670b22297a08cc751068a00742fc897b02321d543ab803d005e1e0c1d9818282331d441a2801d0bf225ec1aa86d3005e2c943c1818302b204621aac751068a17e43ac8a5f0dee1bbc0348a2114de063c0bd817f09da05644fb82930cae27bc1178a3510321044328835510a10d1600e8799022e1e9401e812d003a1e6408b878501921e942fc8a550a3601e403d878f002e12b41a28bd702fb12b400b801d025a14440f7834f0f6a1c5c0be86250afe13823d2c5f90eaa2d94536434593de05740e18345069e1d543b88a6c876704241d980791006070c0f789ee8f331e1427480c8876717541d989ee8f1f00dc3c2812d0bf229544bd851b00991e163c787848f2b04244dd8a41023e20da3c2c78500ae105408b8b6510b11e3e31c8d3500ae12ea3c4c29505321dc23c3c34f08491e1602b812d082a045c2fc87850f0e34d401447878bf2105408b80570f0a04b400b87870f120414536811f014a12da3c4c04d106e04245364787802e015c0968415022e17e43ab875503a21e1c0268837021229023c3c4f900ae0414520811f01460294638845f0f5218ec29486970bc6188c270478593ae26ec3aa81d08f0716b40a841fb83f607e402646bb8c6614ac24687910d76276a3bcc8510a6d1dde2ea851103ad05be4888b63064605bc21e86330eaa1b3413e87970e011cbe2a485a28e5b13945bb472980a2291a38cc51311a51c563238db08dc701c46e146a78c8e) (ReplayFast.packedGroup 6 0x1d543b288db0786326425689cb199a173428884f509e6245453f862f04221cfc1af8c1a811318cc00985030d6e19dc48f810900fa14f4012807500a2015c2b580a7002a022465089bf193e1d6437786e91226328c35088171949029e1eb818a811300942b58d350c66004c28186b70cee247c6e38e83021201f429e807500a2015c00380890eaa1d94053806b055a0aa44d083b905ae10e2053c91514fe07d4108835f02d5022600a84ad1a6a01f4012807500a2004c31986b719d227844ef8cdf0b9a134c28885c50b8213d42798a7f0c5e3834372873b12261a8467a407d8026140c012863300ae001c27286b700fa295c0848cab0ad6022433b89270eea1554052c59b0b1a005465e40898576022442d8ab680fb009403a801300ae001c1a280a105fa0ae458c8a0105ba10e203ac013004a015c00386b70a36040c019ca5701420b7c5094013804a015c003807500d601cc28d82df00661b141a2830101420bf45c78a13132a2c6408282b703ba02ec5488bab0ad6143c0c581c7008604ac01680130e8100ce03a807305be146c011806b003a00e40128057000e1adc52b8bb1020e041417786bb18ae01f405380a919562adc5ac856b0ad20adc28781cb03161b3c44d804307ae237c0198399090501f603a807305be146c01280570d6e2ec4177806b000e295c08286bb003a00e431983d91b8e017448f8937009a1abc24781dd0f861d9405d83d70562005460f86750f1a20e203ac6b7000e009403a80570e52014407b80a1014a02f403e8c9914c214f466685e101ab287c12540bd807213f429980bd12fa03b203ec007004a015c03a80510ad601f435b80f7014202940558729007218cc16a891f01b6327c2f080d481b73a0c2b588cb0d9e07d4028803908c2143406d87550eb216443b28bfb02d60d7c108845908d6287c71f40db99d227844ef85e1122600a43018ce10c8e1a843e78cf480fb00541eb807d15e102ae29e859b0b1a005453940a5804a015c03a800700a203dc050803909ca1adc4e28029017a13f4655856b05aa33dc49383d70eea0054055855481430bdc1a24075804a015c00386b70a36028c03a82d50ad602840828a508147146c01c802500ae001c35b84fd016e02e452b8549020a094c65c4075924e1dd428d84e50d6e15640828075014300942b5803900ae1adc6558345051a0a5453e81dd065a0d6c5f24075924e1dd427286b70a361564082891f1b8e00e400381d7016a0ac4371405f8a063a4a026c6330f2e1b02012c0750a2a001c27286b7099a0094050802f138a028c01c805f15e2060c02685f9043a02f450f8cb880bf145402f40a380ea028401784cd0a2a192400384e50d6e140c0528cab0146011c2b88d77002a02ae2cd8cbc8147361410580f9122a0b5c03588ad0dbd0286012807509ca1adc0508d85014615b42b780ab046a002406d89af026e0e0405287e881b718cc367838c81570fd401240a582120d52051c5150c9234a4505892f063d0286012851509ca017e59b857111e206642bd8e070886111c0b5402580ea145432484e500be00bc31980a11cca1f0c0128b37008e15c447480150146178c2c385c10391028e3198649095607f44a440258a2a1adc32484e500ea017c017863301421ab416b84cd000e361410d80f30bea005c012807b00e6072428185af0b7216f42f185110f8215bc64e40a18a2a1924255892f125a282c6948b370ada373c367885680bf133403a85150c92001c27286b700be0b5c45f86df125e282c59b8cfe80bf295c07c84390442084410d8073007217e407b805f1972007c6b081a10336370203ac5150d6e192427280a0800f139435b80070a3601d432480a18a12282c4978ea680eb001c28d81fb01fe139435b805700e20b7c5d882f505d209bc11880750ab223d41cf8b21091e033c06681630ec901d6003851b00ae07ec35b82df17620bd4174826f0462015413984e10ada037465e839b00ce048408e82ef138a13f428081af007200a451280a30142315c5ac8ab705660adc24188e110ca01d40e5402183fe13fa003c02109fa03fc27286b7000e217405289350eea38ca052c0a505ba001c42e802103f61adc3f886df0eca2fec0fc8a1f0bf22c2c0708bbe814b008400380af10ba02b405580a509fa07ec35b80db11ea23dc71d839f1c961e7c0888051044a0adc4c68a8b0cee19e401481c107ee183c1f38125061e2132112c02109fa001c06d88f51c760e7c05288f90222014402b885d0bf223dc3cf8905015e02b405581fb00ce139435b822507ae03745be826911b62fec2bb8a1f13aa06840cd802907560e9c097841b0782254a134c8f51c961d543ab86410f5a200c04082c8844b014402b8021015e02b405284fd03f61adc10d876501fa191c16b8d4b0d5602043e1815f1072108406e845d0e3e08c20afc78d1b321eb2088c06701fe139435b86490a2a037c2768d291cca1d8c331856d0521036e003885d004213f407f84e50d6e38ca003c02109fa07ec03380ff09ca1adc06d81110572001c0918211044a15642af85130a2a01440af80fd05ae208c018802d0315057e03381230bee14ac27485f1095a008c03d85110ba621041d780dd0ee215b42b9858d11aa057c5af862504d21c5a112c06f057223d447b8dc71a4a1e7c156809b013219dc33c83b107ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1dd400380710d26009417480cd09160bd40068dd108be156c2f885f9015103066ce80bd01fe040c0828039041a1a4c1ec81dd091a13c44d940a785de008617080bd000e1adc0538ba100421f2c06d81ff01ce2b5a010c2e10a261abc5e389350bd203546de852901b600842e384f103fe15140608af8814f0b8405e8513000e037432387150f960354496899d1ba2029c42c40dd8d8a0b8405e800701b607fc06e84d901c2039e2f580c10b8e14a2070cad3159a165c2c98ad9105e2b5206ec0db03fe0b8405e8007121a178c29485c709e203041f88ace81b7105408b40a785c202f428986b7014e191432380dd12be038435789351b7a036a06ec2e10ada09e406e8043024e07fc68940e18f86257c09380db10f2383c0d8835d06be118a06dc1ff008602f42898dae814f0b8405e85130d6e1ab449a8dbd01b61f2c1e180dd014d036e17086b7017a1b1400380db0ada038406a8ba30b2e164c5e4882f178503861e180a7814e257a06dc2e10d6e02f428986ad126a36f44978e0f01b60f0c06e890d12be01040938eaa81bb144c26c85e304f214a402184f109f2137427140db85c21adc05e85130d5a24bc48d80071cfa117c06a8bbd1752178c12840d58bd21f9c2e28528817b001c35b804f000a0b8428d80bd0f9603541778bb1176a1b14410881b175e167c5d940d5800e001428d804f05c21adc63f8b9f05ee0bb414586c2817b001c05e8855000a146c02780c91a92010c09381ff02c102f60038005009e0b8446740258d6e140c01240ab8bd217ac23940a983ba0972053c51b008607fc6a640a5925a123a051c0070121028644a85228113140c35b8c691d8d01f635b80b9149a153c64f4075800e0fc2019c29d0a5d009615c806f0552371c02e891f126e1bfa00ec0391359004e15c8503123e249c1cf8dc71caa05e4398883f055a1f0c1d884730102130c2954007811200cc03a81050206146c0128057000e139435b803900fa02840198075020600e404481050a36004c0128057000e1adc64a80a30a92007465c82df07b22ec402e82ef05d224dc275826f091e13846a185db02850286019807502060224082851b004a015c00386b701420b7c5d882f102922d62050c03300ea040c01c8089020a146c0128057000e139435b807d89fa32ac0528cb90aaa23d41cf8dc700fa01c416f82a90d260ac40ee80b480fb00cc03a81050206004c012801d004602a448e8693091e1234486857d17aa01f2044c03300ea0414081851b0026009402b86c5068a0c04050864105fa022403e82df00ba2c6449b82b7091e31ea044c34505fa00cc03a81030072009405081050a36015c53e81dd05be0adc58c407d80d61a4c0ee87ad15bd01d6019802500ae001c0288075068a028417e80f700e601ec281843905720b7458b8b190aa614f458d4075804a00cc02b86b700ea14f40528caa80eb00940288057000e1adc03e8cb90112140c64a80750aa613d448a4089804a015c00380750e5101f601280510066004c02b80070d6e14cc03e8c9f13aa0224053807301ee02ac03480d50756317411b80bd02ae2b0205ecc5d08f602f206ac069018b06840d18cf6817b317423f82370f5a2b04420893d119102ae012805700a2029c019807d0a661adc64f80890026081c105821304220f5c00a8cd719d2092462e80ab03021fec11d84fb19d502ae35b8c9f0026009462e847d108238fc3ce87e70aee254a053c03300fa14cc35b8c9f0112275401280510026015c084820b0422137c32084af07ae005466b8ce90492090c62e8ac1014e00a43ec8bf507d60c4a053c0e705ba2efa044c02500a2015c00386b70e52245407c810900f60ae42888b670baa0bc4168825d05a60a0c173848c80fb00cc2998519004a01440098057000e1adc03a8729122a03e4084810b00d6008c03d82d705720aa445a8e550aa600f457c8b4d00620bc4168809d05a60a0c1a681bd05ce2f8c1018de7091a0c944508c5111c2120a03ac033002601d4084824a80eb17846778229049500ce0128057000e1adc019807d0a36014403a8a6b0112245407b80a70a0602f2053ca6b00ae014404489150bc20354526408980e601ec2818553149901d6012805100ae001c1a280a105fa03e407b80730a0601d415c8211044227fc50f8a0480fb00cc009802500ae001c27286b714ae15744bb8a550d8a0d140508775104220bc415864105fa284c52e8a5b14021a8c33888530d9635a2019c02500ae001c35b807d0a3600ca03ec02500ae001c35b8051011201cc07b80a100f902262fc802500ae001c35b807d014201d46ab407d94ae02ac5304075800e0d1405082fd05720b744fd4013804a015c00384e50d6e18cc009850300ea014403e83450602028417e80f901ee01ac15c8677018a247c4938dc70eea0ab4154842b087238cc108407d80fa009403a80510026140c3198057000e139435b8089149a25f42578a610ad602ac535855f0b9a23d447b85111c961e7c2dd84f50ce6287c48a802914fe1bec375820b042204941af830c8113004c15c801300fa14f4012807500a2140c31980570d6e19dc48f8923073e22144828089014e00c406d856d07ae255446d8ac910ad036e27285a2814f022431980130a061adc33b8923120a042403e853d004a01d40288057000e139469a80a70b42) (ReplayFast.packedGroup 6 0x12e431c86c305fa0bdc15c8b510cee2c5c4c489230d461c6a085c00d02160eb2088c0bd001a148411480e100a2001c0a4816b11b6036c2bb811100e600e467c86210c7200a4361813f035229f2088c00d01c2052405e800707e2147c28889870ad60cac25a811117c105ae0a480bd0a4208a40518835105e20842f8800700a20fc428f86470da205ac32081810a2212e400b81830f961d2c63b8597194d060e00383f1017a144c35b8211117e03cc6b580ff06ba156c2038f2511f10606320800719f105e60948a9f017905ae3688647025202f428986b70c661d542b5832b040a24e449f839f1c962494356830f02c30a8c33b4149814620ac4178821000e01441f880bd0a3e1484623814902c21d542b5816b0aa601cc01c89af00520f7409e8589199105ae2b5875519350586051882f105610c20a4c051017a147c29083c301b62144328870f0291055e3208d688293001c0a48035033d052662384b70976154c30e8073079633ec3c540e1801a028c05e851f0a42014400386b7014e287c2e6855300e600e442e80e10216136c0a48c4710a200a402987cf0976334c30e86430496096412980f3160e316c05a82f108760b3c1dd41498072110408bc4db065612ec5f681118c860e9c1ac410b801a036c1e1885d017a147c01c8073000e0fc435b88590eee232c08380b5167a0afc0ca81970a5d038600680bd0a42029c50f851f0aa62174039800700a20fc435b864701c20f7408588591196041c366875506ca2da2085c3dd007201cc26d810b188e00a409e8589198d042e1b2894108810386323800d10ba01cc003805107e202f428986b7041603cc16b86ad125a1e7c08389af0c8e0b5c356892f0da20382083c2d510b1038601c84db09762734318871a814f029c00386b707e22f742b58c988153001c35b85cd0c0217441f8876d17ba06fc55840a3817a148400386b70d8a028c5ea86030b9e029c3c883f11945029e0038986814717dc36280bd0a421adc4ea80a9014603840538b150951029e05e85210d8a17dc35b89d5000e321c05480a301c218a422f8c9f03a2036c05380f78c820c6425d80ed806a046a070c64101c21b4c31740a38bee1adc3628007017a1e440518ceb0ba60fc464f40e1895233f43ee8781081e3812054c3c30c9e353c67e40a78bee1adc3628007017a028c28f845f193e144422040a393aa1d643c88ce919d6103c3db87b911b60f0c39a86db0efe1df439c8ced0c5e1f2431c86e7091234b4078846e801b02f400386b7001a1b142fb8033190e01f429485e301d901f62fb86c5017a001c35b85c50b6613c464f845f0f221edc67540338bba1e6a006c00d008602f428980070d6e01f401985f1090a13c406e80cf0a06156c47a8b2107c500ce03e800d017a00cc4b680a30a52178c00380a70d86196423a84b8814f0a5414b819f17b9028e05180dd0a06040c05386c306062842053c103053e197c44b8a4f0b3e292a051c00701ba140c0818a3b060603dc08e403380fa003405380bd000e13c421b85290152038405182f70d860a7c01940e1892e038407bc29f0d85028e05e85eb0bd202ac6b5835d0762010c05e85131506224c18a80a303ba29e404840a9817a13c429485e90bc601f400680a70ae60f741e18979166a012c09580e112da02a2070c493180902a636785eb0bd202ac6b583b106ba302203ec0bd000e1adc03a807d0152121429485e301ee02f403a807d015214a435b84850bc60384076ccd70b1e3332070c6b70b32164c66340a9801a02f400386b709e213dc63989bd019e293405482f5193e167c2c98ca1193a01941d784d7019637e44fe40cf82061db2054c6b7017a13c42dd85b30152029612b8a4c80fb01d405380bd000e1adc03e80a50b7616cc2788a4d0152095c63980c3993e166464c40a98bf208a464f40a5814e003403e80bd0d6e121429485eb014a17e40fb8b0a814b010c289852b01560ec4048c2df048101f6003809107e201f2048c1050a5603fc05e8007090a14a42f485eb0156393412e8091081901f6082810301fe02f400386b709e213e46398ba7018600e403e8af9048a02da006c0a7017a001c35b800d01c20294082820d015203b429484f107e22e9c0618af88153036c05e851302f2030449640a581b602f428980070d6e02942fb87c502f21d5c49a839f0eea258c2ad88090f22117a052c0bd000e1adc052852909e20fc463980a90ed9029606d8415017a1adc2f185e90bd6177442486d1014a2d8c6ce80cf0bf21e1466b8ced0e3e101a07bcc85190e163464040e1801a105405380bd000e038407b81070a52178c270864f0d860c0c16f8a0e820f038405e800709e20fc416f8b9c81ef029c00680e10d8a02f40038105041a03b429484f107e22e740618aee81db029c082852b041a040c07f80bd000e177407640e18d8a02f400380e101fe040c08280dd041a14ac24280ed84ba02440ee40e18d8a036c20a80bd015202946ce80dd090a14a42f185e909c2193c06785eb13a21b0c3c282970345037605e84f109f202e2067c52b041a0cdc23940a981b6191c05e85130d6e140c1b1892d11ee251c398855b0f86167c2fc8593041a14ac6b5835d04020de2006c0db0c8e1adc05e851305ae1ab449680a7018202f428986470d6e0b5c35689351b7a033c0fa892d1b3a)) (q (ReplayFast.packedGroup 6 0x321471f8e4d04ba15bc3ae87bf03b9022627380bd000e1adc2ee852309e20fc46394013801a139c05e80070d6e004c2ee85230b6613c41148603094220b441a8c8f0de231ca009c00d09ce004c02d852b09421114006405b800e1adc36285f7190d004e27380bd0a4e001c35b85f91376321c52083010d86042414f829d0189003600680890026016c04f80ad017a03c401c80af016602f407880e300e6001c35b81dd041602d416e82bf00b21b0c5d08a150a9e2efa02cc29f00b102ce01c807300a217e416e8997033605cc01440af8422066c10d40ad8026001c0068089013e00e426d807300b601441f880a3017a148428986b7016603fc072810d10ba17e42ad84e311ea23e447b80ad015e0e7c72588850f3e057c099842508420c8c0a7816b05ba37d41df83bd12a604440b7c57711b505ae56a822f172504ce24d81a281ef111c39840b38026001c0068089013e00e426d807300b601441f880a3017a144c35b80f30166020424f82e68167014403980f709c603cc16b80390336036c4d7864702521ab4497892d110a36743cf815f026606ec0598147029e000c1918e1d083904ce16b80b50562280c7308d7f083d03de0ee8334813f016c0098089001a027c012c0a3000e0fc401881bb037e009205cc3230319009625080bd0a261adc037802505720b74108825d01fe045404c886910e6371c49482ad02be19dc1d88633083e10841a682d0813f004c018805b001a0224003805107e2028c05e851f013e02e42fc84a101ee09740ef8511021604cc0a38129024e05ac16b8acb185105ae05e8513004904ce00383f1017a144c44384cf026603cc0a4c2d7004904ce03582b9013903de00680890026016c05c85f90062001c1f88acb042102e604f800700a20fc405180bd0a3e148405c8109094204cc557825d0a22082c2d883dd15722af42b585890da603da099c09f017a147c00383f1017204240ef85110216325a088c0bd0a261adc32386d10e621ab43e187cb05ae267c203410b8ad6261a05cca4b18c627ba04fc00707e202f428986b701fe027c088855a813f03fc00383f1013e221c267810a813f001c1f880ff017a027c09480310a261adc05c8559022323dc692810b8572026a05cc599028d027e35b82b9013621b443988851252027c33b86330679027e01880bd0a261adc04d886910e6371c47f8929183a156433b85990c66051c36c81250a6d016e009800707e202f428986b700b600c415d81c5017203fc04f886d10e6221447f89290ab6156433c8599029e0f845c840b98026016c0e28089017217e408481e913dd02e6009805b038a0aec018800707e202e40858111065a190425d801903720ec45c84111838a0aec018800707e2053c44384cf10f9042e009800d0112028c05e851f000e15ac26d86410db200fc01a84b50a22175418c87690ece0a84251825d0236082a05cc12908a2354c440405b80260034044800700a20fc405180bd0a261adc039803909b6016c06d89af064e02e408580b50222082c0bc8c5482230c9c2fc81c109a22a6a085c0ff10ba17e40e0855b029e03a644288f8817301cc00383f10d6e03a442e80ad0bf202e464f40e9935e0c9c09486d100e602f428982b711c60edc10d830f01e6230416b8ee3054d016e00980070072136c35b805b001a004c03980390336217405a8277033e0a5414782ce80b706ec026c441065a01340ea814e80270034044800700a20fc405e85130d6e34d442c8633002617e43c2805b0f2e19cc12f891f0212392c03988cb07de0f0c59e405b800e216431983f101d2232402d40e98bf202f428986b70212156c47b879f1d25016e02880bd0f0a0f74003885907e2028c35b88cb00b6191c3aa8b09044602044a68947124a05bc4ee405b919602f43c285f9000e0fc4051851f0a42236c2bb805b0f1a04ac00388590d9e01cc31980bd0a261adc07480ff01c603942ad88f511ee392c3cf8d510cee1f540408d6b06ba0ac443a40e9800e21643678d350d6e041c05a891f057e392c6a887d50102393441d865f0d85016e00388590d9e01cc2fc86331a6a02f428986b70ce6097c48f80ff1c96109c05a8d510102016c562823718c1016e28680730f42102c2e58ce10432016a009c01310b60442009c00d000e21643198d3507e21adc3cb8673123e371c0858c2f123e371c02880bd0a2629fc03580e901d6004c4d0410b801a001c42c86330d6e01441f887970ce6248c10a80731196195436787010eaa042a088c00d0112001c42c83f1014602f428986b70222038442e82d506e6247c0858211073e09ea070c0bd0146044400388590c6634d402883f10a3e148435b82b90cee247c6e38e4b0976186c31088d5005204cc07087b10f423382088c0d901d20dca070c4a114fe00a43678125025a162407082110faa054c1ae80be81c304b4092846d182e0c341d88d948113001c00683f1014602242e686010ba22f7425a84b70c8235142b58aac8113001c00680bd0a3e044404488cb0a222f72044c007022221643198d35017a003429082290146038441a882f07e2147c35b81490c8e1d54044807310ba075c16a80b5123e0ac46e38c69002226dc4c181c7055902263238511138202220a4c0070222216436786331a6a02f400685210452028c070882107e2147c35b810b0a22) (q (ReplayFast.packedGroup 6 0x9402f86b90f920a1417a82f305ee29dc3ef8ca516e211fc23e808d0c25004e14c86b900ea19ec5ea84f10026072402a854f00f901d603a8bd5002614f403ecced05ee2f0a03ac07505ea0bdc53b8533194901d65e38ba9060614cc50b405597460bdc648402580be009402a8b230fc61dec1b4869680bf0a6414b8295050a0b1c17c82f10065015601287110d720b742f685df0bd2016c02a82f505e20bbc5fd8dd90a2a26b45ac8a57011a325202dc6b905ba1f2402f40258e221ae416e87c9004a17b42f4805b00bf0bdc18180f907a205c40ff84e5114a036a02dc0250bd217b421187110d720b7402a82f305de2fec28a8b0118ae200421987371825015635c8bbf15ae2ec42fe80c70a360452012c4230c3e2c8c3f1877b00aa016c178802480b71ae416e8b87177e2f141da85fd0ffe12745ca40558fc61dec3c085c51646108c38882dd05320f3417b86850cb6015431783c30e66148c28a8bb3100a2eba02acb93173218bc3fc8733172d0136046847f0c2500ce1da847d05ba1f245cd8b85176e187a012c3690d21008630585af0c11004e00982f505e60bdc0c38a3880272f0c50b830305fe2f1c4038b9a801b010c5e040078b5e16cc2924001817a0004006805509d613842f18033009a09d400385290042032c1c240078002003402a84eb009a09d401980bd09c2178c012828505161b0c00980a9045201d413080070d6e147c053855300e600e442e802901e6158c12782070b12172c4dc873906fe20e409f879d0f422cf416a404d80660094000828505161b0c00980a900ea02f400684eb00aa13842f1828704c20a2400386b704de013428f80a701d603c41728553007200a42b1858900be016c574405f80b6017c2e589b90db6194461a88330876301a02fc1b502760ee45ff405b86be067c465404d845214a427880cf014900ce00985f100ea003405e85130d6e036c323803305ae1ab449a892d0eea156c02d82ef018100ce009800d000213ac02a84e1050a0a2c3618261017a09d40c283830042147c05385531a35004e0098075017a003400084eb00aa13842f1828505161b0c28986b70066013402f80ff01c603942ad8b0b177e09d447a839f00fa036c07b838280fb1adc03a80bd0a26013402f80ff0ab623dc3cf88f51c960004006805509d60a14144828b0d8613842f180130066039413a835d177e0364143819f03a234d453f86330d9e04ac0b0831080bf013435b80bd00020a14144828b0d86003402a84eb09c2178c03a8013006600941438ccd0b3a33a402d819f0342074431987710e7209d407882e50b060dca02dc00d000213ac02a84e104c202f4289817702fe346c0a48274809b1adc000828505161b0c00985990a9e2984009859f0b3217e435b80bd00020a1414586c3001a015427584e100ea178c01980c30a3e039442e82750a2216c45038cd0806714a427880c2804b02f4006800109d6015427085e3014614a4019807c802701d405e800d000213ac02a84e10bc60a1414586c3000e1adc639801317aa016a009c0bd001a0004275805509c2178c142828b0d86001c35b8c7309e214a400985530a22321c2ea85f9155601340c581c50049013635b8001050a0a2c3618007017a31cc27880130aa6321c2888c810b3632342e98c8f0bf217542d8800d09d6015427085e30a520a1c1448589033e1d743cb80e080270004142828b0d86001c35b8c73017a0034275805509c2178c2788529050e0a2400988cb033e26ba009c0bd001a0004275805509c2178c142828b0d86001c35b8c7309e214a403982870512144c00985f1143e155442e88f511ee0e7c725879f020e067c06d820b02f214ac0884013817a003400084eb00aa13842f1828505161b0c00386b718e613c42948073050e09841448c870a1a00e42fc802910ba158c0098589033e216467081070f9e2cf425087a11c99004e006800100aa01cc1308039005213ac0bb84e0801b0004142828b0d86098405e80070d6e149c273805f07e231cc27885230b5e178c2888c85007215bc2b8838b0ca60e2467b8117085d000605e8513000e1adc00686490a4e139c00980ff07e2156447a88f71c763494263800100120134612885c809b003432480bd0a26139c00980ff0d6e001c29383f10ab223d471d8d290ade15b41cf8e650dbe037c071805f0bf2022429185dd190e2bcc18184470d86197c0a04013801a017c27380bd000e004c02685f90112148c2f585dd15e629041198c4e811317e405e80070d6e16ec2d984f1045231c4643850301b9017e27380bd0852016a026c4e7017a1924044804d0be21774410852309e2017c27380bd0a4e192428980070d6e117c6bb8555008e23d41058e3b12b2027a026c08909ce02f429386490a26001c02685230b8213c403d80ad08be31c40578d2918de282c2c3892f1b0a082c38386de815f15bc2ca875d18e902b605e84f109ce192402fc05f15c202b202fc6330d6e23a43cf805f01b9013627380bd000e178c2f485eb009a027c0568571190631bc2a48a3e815b139c003818b07e215ac636409f89ce001c22f8c4b18ee2bbc637843b0ade15c43ae8140809b02f42f5825d037616ec2d780070d6e1444058877703ba136c026408989ce02f400386b714860224643854918e613c429185af0b7a178c2f485eb0a22) (ReplayFast.packedGroup 6 0x4dc06280d501c2037c064866d01b1038606286490a2a139c1bc83810ade34a4505892f107d037e06280d51a6a037c2b6856f0715037e06286490a2a03542738d2911d2282c6ce892f01be26bc41f89a081bf0314273813701aa037c0c58d351802215c2f185f9026e311c4d78837038604243ca8d6113d5037e00a80d881bb0af40c540d99b0a062c08c80d70bc2176c0c440d7823205ec11440d581aa04140c540d5818a149c064818b0b5a0542067c10502a1031600080c50db230e41a1863b06f2001c66e40c5818a032406d8c470eaa031c0678cf705be146c5d9818b02fa041417a8a58819f036c06280c9018e1d5406580cf0316042408c80d50f9629ec2ef87e70b6a08a206ac0c50192046408480db018e1d546008857038615fc6b089f0819f311c20a81371a6a00a406280c901b61d5406380cb00f601e4000806701ae033c3e582dd17920354091818a81ab045408c83690bbe287c69b40cf818a032403380db018e1d5409b8c010966215c0c5857f0af2046409181c30b96008450f8d610b9e1afc0318ab28197040c28d82df14b22ecc03386e0818f198c0c78770818b000402b8b768187193c4af40c1837e053a05ec6150d5502d62728513019102ce10785ee816304a422840af9e023542056c885029502a631f803b04d9029e59888e4814b0d3c07a40a38da61d841a340a180de2ce44d0408991b61d642b682aa80ff0c74201832080eb194419d8e00808b011402180da80ab214411e404d800230da019c001008e1cb411a4025807e0ce413640138c761b4c5e840078002001c01285130bee004c3e486b90a2a013401980750786236c5fd80550fc616d430180a30eb2029202ac007004a145435c80130a260134019807517f61f242fb805519ea180c5ea87590b9e055203ac7c90eae1c4467a4033800e009428a8513000a00542b688db075e2242012c0010142029c3e480330bee004c35c8711004a01d46788cf500ae01fa012c0a10e221ae43e48089006617dc003801301521b1c012805519821ecc290860281531ae4003864f0cbe198c46a805519821a6c2f18bd4804b028438880890c7600cc2fb80070026023c36386250c52015446a80250d1d02863e48089000e00cc028801301b61b4c46d8bfb01420f743018bd50b9e027c0008d8f002a1cd435c86c70d35029e0448033000e1d443ab86d317f6028430185cf02ad0286003803317f602241e187c90bee004c00082dd014a1b1c14582e71786265c05040a58d7200044ea805501432c8c46c40898f921d64003803300a217dc04480db17f60f740508057002a32ec662860308d2173c60a8cc3195a0d7c3c9856b191502860038bfb11b60f0c3ac85f7002602840518735150e0152051c6b90002004c4eb8cf119d21cec59186c70cb218ba050c6b90002001c00287590026222430185b50fc61a6c36386590cbe34e466a40898eb200cc2fb8013081e01d402b86b90e2233d4678807f8d8e2224145829d0a5901d62fb8cbb00ea3312019c01300fe02243ac84e70bee1ae40198c89150e321a019c6b90eb217dc019869519d102262fb84e700fe004c04486b90d8e321c0178cb8811301fc27385f7000e022432f86630d72321a044c4e70bee02243ab8cbb005e3222044c63709ce17dc369864d011200144dd862f09ee0282044c5f7005e198435c8cb880ff001c0468429000a190403f84ed0cc6195c04487570da6028c44586028147177c2ed863c80ff001c214807e813f1b4c31b875f1ad10236046803308520012019c663006502363ac84290113001403f84ed0cc21ae465e407f80d20012019c6e7053613b2003c0010066001c009869507a100ce293800700261b1c1458089006613c4680807f01b607fc00987c905c2039c1768ada8113004c026800680ff1f1c003801300661c2c16d80010d8e146c02680d505de01fc33f864f0cbe04c43a98bc880fb230c0f381b08067004c0038695006501d62ef86030b6a1812019c4b50026001c01983690a061b2401c84e90cb212e2019c013000e00cc026405f8772017a026c0010d2a0f12019c0070026000436387c905c20a2c31a864f05da2ea44c985e90e222c8c4b4862e800f001c2fb8074800f1ae403e80330c06173c010804d0112095c00387ed011a040c309879119dd02361338a76800f328c53a85330a8a32fc647800700ad022602680210066180c2e7807d04b2319412b8c51146e040c299861318ae1e440ce407d8066180c2db85b5002611f435c82db076a0f3c5c3807d187500ce2ef85dd006501f61768287094901861b4806080eb1ae403a4061823a018403384b880eb004c17082eb177d0136026888909e214a42f485f700a9013602686b90a3622ca02fc35f02561b3c260844e80b721441c08137064101563e486b919d9013621180338f921ae428d8cc0804b176c5ea401380020a6414287c905ba1ae40128033002616f42df804d05ea0bcc17b82ef14ee1f7c4f1847f04262c4c219842d186a31241e9831700aa177407580ef19da00a42a784af1921015635c82dd0f9219ec28a8bfb0e520e3c3f8404d8f920b74012803300261ae414c8295050a2f1c1e686870fbe2f2c3ff87fb17862f242ee85e10ee6016a019c02500be1ae416e87c905320a1402a8b1f178e2ea41e6830300661f7c0268a1680ab)))) (q (q (ReplayFast.packedGroup 6 0x3be6df88e900fb3674050405f81de1f54001846d00c21f0c46d82e103fe017c03e40ef8faa000c23680610e86322c367812b07720c444608ee3014101f6426827d0ef2028416e83b10a71018608387d48007000c03e8dbf0f861f5400185150c920182056c08f0ed901f63ea80030f860154083832b02521b3c32483b9061e2304498806b8a2a3462025cd8500e600ae04784e2804f015408781068007036c1e187d50f86009c46d890d05c20114025802b00a62144001835d0235000e02981ff05c2049c0d88893111e383c3b5888311ae11342278003029605141ed80ee8007000c28d80d280a7049c083835f00fa1ef2015c01f03fe049c19188ab0362383c46b844f07621de41958106804f1f3c3e987d50e761d0c0ab80db0786000405c83690ad6006c01580270c5e19a401c87bb00a500ae06d82dd005600e6367835f06561c244a2402b80a2036c0938c470642098c01483b100d601cc1578031015a22c200dc0b901b6049c0158019003600e4131814b05ba01bc4408dc711ca0ff415741578ada036c09387d5008a07fc6d58151808a3aaa08dc11b0bb1053e000852907890526195837b0bf50496092812b1be103ee03880fa828301c416f866e816b132405a84ca820f000405c410590b61d2207ac107129902e600387a9020a23040a08149029e03d436883610171053e1dc81498282001c4234141820a253400387510eba1f2c323814100aa0d9c2b9872482831b440d640b981720c2a09fcd69031a0fb436c413b91ca30da099c12703ce2ca4113816c820b24c4099883f0e322b2408280550ae61b6400387a902760ed400a822c82771acc16e8ee31b420a9c03782b1108a112a099c1050db204ca082c0070f5218ec082886b026f191c3688573126606dc4a34105800e03d43e586470da20d8408283b9020f0d843688ee3128e2d8c188800f16710416395872301321d440d540f5800e2c3a06fc6b10d5a1f0c67940c58da61d74000883c811f00044224061941624bc68c405581be26bc0838055018a071409d86d9056a01840d983b109a9018602a82b500de04ec06281c5020e023c00382dd07f6344445a805d1caa24dc04a85330a9620fc1c08060811f015415a806f02761b6406281c5020e037c42b856d011e041445888b5120a395404e809509321524197883c811f04dc06f88570ada03d409d86410db2363c047801501b616041cb8004826f04ec36c8c5f0762015415a806f026e03140e2878d07fe23346e382ac81eb015415a813b0db203140e2810701be0a6414982cd0282215c62f83c7076204fc2fb80f50f6607c454485db0c0503d61498299059a190436c80f50cbe35a207ac2b5038a112c07a86b903e22a2a0a0c29305320b3400387a90d7a0d2c225413f8ece20f209bc055056a04ec36c813706460c741bc800700aa03140dc83b10c82071408381b319b904ee02a82b5018a15ac02a832d038a053c062856b00aa07140838881110e1ebc6e384cf121601bc04e80950a8a15242d5875510a234440824133800e1d7441e4117899e044604e85450129041e06f80c5006226ba082c05518be0ec46b940f18c762ff2073c64911d5037e0008055018a02ce61b80918062071408182c080ff367448887030dc60f9419840618d5e1ab43e186450c8e1a6202dc57f01650156000806101b6139c03083a3018a15ac06d805b070201542028851026e01fc1d8851501be26bc42280bb008a03fc04840df80c234f402d82dd01b6031442881370746311c1c0874f076200c403782af1162282c442874c81a31eb40c640618002018204cc56d01bd0186062806101de227c0788071013222ec28d82e1107e24bc49a892d110a36f46ce80d10dc61d0425081108133031403080ef113e0da407380f100e2189431486d901ee211428380990d22146c35e8105195a149c29485e312bd04160788103018a03bc09b87711062206c14d836d0666225c4738a3314ca289c21a83bc8133031401880f1020613f403882b1013221a46e386e281ef227c1b482390d2e146c32382df0d660ac440a86ac80c3039c07880c5026e001c1bc83bd1bce22ec473856b081e18a407b80610832105c5b08c9b186e024c55d40f78bee15ac00388450206333c53180210846093412d847080c315ac1b482390d2e0bf40f980610206298a078c001135e03dc0788007018a227c037810509ca001428982dd107e24bc49a892d110a22a46ce8da105520ec4158810708f212842fc82ca820b26bc03780e701e2001c44f80c5006203dc32387cb020a128404b85ab022e346429d8ac8822f0b74497892d110a36746d082a902230ec41588107883a10841918a1a812f0b743e5864700de2404483839f1b8e133c68c8ac91b420aa429f853107620ac404b81bb084104163e5864700de00c47058901120e0e7c2678d19159214c422440f781e2001c07780c481eb13f428582b9172103c606281371bce15ac42b856d026e379c3668379018a242407887530bee16944808903029a2444382860d169103c642b856d026e086c1bc8de7018a24241de8081185211c416b87c30c8e39f445c83a5129a14d42a6834081df15ac3d686411b2d039e3a8875501c71b6411640e18eaa15ac366864716921f144a68947074a24c448886a90ffa1c0a06fc56f12bd035672388e8818b) (ReplayFast.packedGroup 6 0x304358835d0f8605e2005c129064e0edc684870c8013004402a800901ea00240138010801304b400886490956002c02a811f1a6a0ee41c68dcf014e003c00480710c3223a44a38cf71ab2230405a818f0c5a0c4404cc56d06ba01aa008c00b00aa047c08380db06c21d5432387cb0e4625344a38ee31b9e004459c400b80aa041c319800b01ea036c3aa809881eb041c1dc8255118235b477181868017015408383b90c6618c469a800b019212e428380f509ce148c2de85bf0bba0f4c0c585f9187903d602a80f5020d002e02a8107001603d606d875506c20ee4306811f0f9603d4391400b89ca015408383b90c6604ec00588b115ba239408cc073108a017a005c00700aa041c31984e50276227c7928a0b00161be437e818b032a142c28a811916ea32ba0cacd351b69002e1dc811f061e002c11a413b80aa041c194813b116214540ca413b80aa041c319813a832b18347928a0b1b16002c263418f820e0d842b78d9a830f239459c86490a2a0f5400484e5098d05160a28031186d061600a80450eb9060e00a882f0aa2011201ec02d0079060617282e3054105fe10d820d043e085c08181bf0bf208a4699417d8c8e1c9a0bdc1bb038a0ef420f411f8d9e041a067c18b023e033a0bcc20d168505de03681030ad6049c018832d038a162c06a85850f5e150448585a4801b040c006411b8252046c44041738266230a054c33f015105c61b484e915390566040889f083a0564210416b8f5e250c3824101808606fc332822b020105966c2899081b304b406c40bf800602fa0b1c03512b9018e181806282c30b7c152415f8c8e2d22080c06d02010576021873c82b7010c60c413d8ae62c22098c031089103be3238932817b040c21c40998c56041a048c003158d022e5f9846c81131b5c2b2407580062cd2035c0031c010196001869880c3000c32840458ae60262020c13d10fd00a601483a7056a01541ab863b038a00c41a9803f00de073420040298122049c0e280310646000c15a806f00420f0c2fb81451102221c3d78dc7099e242c04e80950a8a022461786d306f601d2010c127038a00c46c381648007000c00387db009a01ac1e180db00421b4c0208031024e01140e280010c76018415a8323028a22046e38c2f0dc61d1c09888db02de19a439a802880c301340208045038a01ac06d81270062008436983c30006001c31d8061116222142288a4908ae08fc34088f280c3013402282b500de000c00380210da630bc156837b07620c6a022c06b00421b4c00087b5008a236c39a8d8e808b000c02687c3008a0182020c0210da601ac02680030f860004032875b0ea21cd4020806111b50196010806b0006001c00081d10bee1ae45f5804d0fb6121c61788b50eea2c4469a8c0d10b200f402b84fd0a0e15542af85cb0a3603fc10c807900a22452014c7a31b1d008601480ef004100a60018759008201343e180608043000c026806b0eb2001c35c88db0e6a00840b7805100ca17dc00087db090e065405e802917aa095c2488a631936022c55d402993ae2fdc3ec815b005201ec03c85cb02af0da40a1c50b1a6d02f6001804d00d6036c3ac86b911b61cd401080410bee02f4095885b04a63bcc4ec864a8083000c2fb80070d7201ac06d804d0fb60104022890d08d21cd4010821102ae058c61682530285055e5868bd504ae094c57d89f901162a02032c0030bee001c35c8759017a01ac06d804d0fb60c8c19480650082011448684690e6a0084108885b02860c1c0b18aeb161a119412b85f501e6005c0ae4143985a2a8c5ea8257181e022c5164065809a01bc05e8003009a01ac3ac80070d721f0c000806111b61cd4010856d0bee050c0ab810f0e32259c2728246804317dc084802119d229b418180650245055e0018007000202f419487c3009a018403588db0ada014423485f70d721d641e187db0422050c087896312ce0e7c10a8a950d5e34d43fb82d700462dfc28f80fc82870ca442d848d06461e3437d841f084a0ac476588b1120a1cb42d040618d72040c030411b90861ebc3088943040902f60268003000e1f0c05e875901de268466c8dc70f26258c087c6b90bee2022077c06b11b615b4001875901b601340038031029215ac2c587af121635f205ec0030d72013400187c3017a268416f805d126e373205ec06b01b6049c00180070292013401880450f86162c440839f05be02f421f40d58b4e09940a5408d90a20dec426831c80d7000c003808d0a4e013406a8109042203fc3ed852309f2145435c86490f8603bc0358d8501e617dc16b806f0d62364449a87750d1501ae02385150c9201aa077c4e50006001c0008369011a1f6c1a840d58006145435c86490f8617dc27389610ab902360018007009e129c0018007009e023414b8566811b000c003804f0a2a1ae4026808d02062cac52b408d8006001c02785150d721f6c2fb8cb90c0602342e78143013e00d4276406b846a282c49786a880c3146c229405f80020e82001c04d0faa017c035800305c2011403681ff0a36034c7238876800701ac02f806100061f3c3ea80d50e761d0c69a80a111623c9450584c51b7e2134190805118060f3a06ac06b00be1f5446d80d51b7d017e02f806b81b6192400187c30faa028402e893700d5017e3ea800301de017a057c0af0141)) (q (ReplayFast.packedGroup 6 0xf244cd40118032000400784e7001600142898055004e00442b584ef161d0066000800f09ce002c002851300aa04a4004821b06ea000c1c38045007615ac26d83970032178c140403b80de139c018803b091a06fc084826b01d2051a022c5f7000a002402a83270052009c5ef8889021500ee3248d6b08e20b5c1d882af1162017448289370d5a1ac43f987ef0b55009e02a8327038a07b4617400f801e04b406d800b004e00dc6ac804512be15fc01d8057002a035c578403b8016009c007812d006e35644af857f0002104c67b807300aa00140c5878516ea287c2da85b707420edc1824027801e000406d800b00120da40138d0b09be13a40258081113e062c02780c701b2035c1b883830fae00ec02dc6bf1071013e05288030c4a0612025c00f00aa0ad461788b51caa062c08481c3009e026c7798466804f00041b4806f001e04b406d800b0012086c02a85f70d721f143ab805b018225340a682d71dc638e44b180ad185e043c272805709be13a43c680f9017a353c2af80d909fa018c1b883830075003e005800f0095005e6c2884509c5003e02a80db0da20004053806f0252191c0058d850012086c1b4802705ae0b9406080890eaa033c05a84e500ae13a40618017122a032c0558193001e39642858d0501cd005e26f80570046005c07b40c38ad603d205ac0090016086c06d864700aa1b4400080a700de0da401382d70182022406787550252001438c89b101ca030c05a40cf8012020402a8ddb0fa20f04022847106ba2502061c56b037e231408487af023a242c70540b5800a148428f836900aa036c36880a71b0a002410d84b50156142c2e581390af2030c0c4816303220592044c00100de0da401382d70182002c00482e305ca015406d86d1014e361410d80fd0112015c26f84e9016a245409180cb0012086c6c2891501fa02ac0c980cf001f1f5c00740cb8a0e0e4a05ac023002e01e403d80cb019d0226004800100aa036c36880a700de0da401382d7018203f404481290c8e002c002871901d6147c29080e5016a06fc08485f9023e27ac6b08a40823f17e408481bf023a136c085859d006a287c6c48a6c823b00c403781470b0a22042a18ac281fb227c3e883c10cce1b52060c00101b6191c02a86d100163614004821b0bee1ae43e287570d563644497839f0562246c4b1805b02be2024011856d008a1e3406186230f9a1a42013c05501b61b4400080a700163614004821b004e37d4060805709be03f46b8802301ef01e403d80cb01ce396207ac8c504ca382a073c50b0b9615e42b2862512bd033e0448c0d0b95032e6c2800904361f5c2bf85ef058617fa060c00b01b6191c000800900aa1b4405380270102227c10d8df501960da403781291b0a1c6406780050a42147c1b4806f00aa04a46c280090436363404480f3016a03fc2fc80c109fa04c4693855681970da402a80db0da2029c03781291b0a002410d84e50196033e2b589b101e603fc06780c1037e13f42c240cf80aa26c400285210a3e0da406d86d1014e002405584b50a16172c09c857912be030c3138163106d032e27280050a42147c1b480550252036c3688d850012086c6c680f3011202d407f81bf09ca0da403780c109fa142c09885850b9621a42ce858f077e05345b78472818306fc08584b90b0a00d40318122816b0da425a80ab0a16172a044c1390af20222055c009026a1152013c00101b60024005821b0bee1ae43e28757015623d4480896310121e3405684e500ae13a407c80bd1ae2157c27e80630d6a1b1c2d08027047102b605588f50d7217dc06d80090016086c38c82c5125e246c02d80190bea12c42e140ab829a0e7c06d80090016086c162805b00460692053c129064e024e61783b71a1100ee1c8803b0541016e32380550da2002c6c2800904361f143ab815f0e4615b41ef404f80de015415a8c2f038636da008c129064e30bc7808d8a8017002c026400f8bfe016a005c10300e20b7c005837d01cd002e00780cf01b60154368800f00ae040c28d80090022002c04084df09d2013c195875501961e243b8811d07522872027c4e909be146c00880010da2002c44f81290c8e015c16f863b009e024c02e89370d62037c3e18769030a393427582c70305024e000863b0dc60ac434886230c5206146c7404f800218ec018810305be146c27286b30d7e225c3568a13125e24d449682e9110a1dd46ce82730ab21b8c0c2809313d1009e3118044801f02b40078009009e062c2938b450f09003e02a80010012013c29380db0da2002c03685130022029c01383690a52003c2f1832b000218ec053800f0646002402a804f0a4e036c368800b0a26004444f8d4712bd029e00480550002013c29380db0da2002c28980110102227c20a84db0216006401f803509e2142c294848502fe1f5c2f18e4d0186062435f867c801f002402a8001009e149c06d86d10016144c008806d001e257c2f1814f004f13c427b80f6801f002403680550062040c00082df0a4e036c368800b0a26004444f80810c4613ac07b84fd09e2208c29482b10d221afc17480ab001e203a008c6470da20b7c018812900da1f1416287570bee1ae44978935125a364448d88850eea3674345815f0e460cc42c783070295003e32380550da204a400488b100ba3c944428937061a) (q (ReplayFast.packedGroup 6 0x5428a806f1ada25346ce802f113e1a1c34682b5055201143798b5316ba01262f181c8808b1c8434e8b6c8083002400780190d9a191c0088027090223a42558af4804f013400480190c8e00bc008800f008a13942b98755002a137c27480490096009c040876f04fa0ef41bb836b0729009e0288d3514fe01e41fc84df056a01042d78027009d01060288d3514fe01ec03c8c4709d2137c1b48057097a142c2e580410ac2134c4f3862f0d0619fc0548b5b16da060434f8b1c809f14ac3eb85ff1075012e00487550ae6003c0958365092a088c4a789471cba2d8c5be885b02a501260048045001e00641b48d350ae600543aa8057005e227c15a84bd09fa00b4343868d16b62db429f869f1045009e08481c303de27c45f78a8c8033003c43d8009005e1ea431d80110ae6009c00c848111d22d8c00a813e80330024008802f0f52009c2b9800f002a012424a80810eb6189400c88d50fae176c41d4049868603c2017c045005e139400487c50c8e1d4c2b98e7d0bee0762017c00f10f60024022802f001e229c272846700121ae43e286470ae607942fb894d126238e4355855f05ae02f2008c011186d01160078b76804f003c42c40118012040c0388043001e146c16f816101f603341d882b1056a21e41f48f25126e0b14040889f083a0c8c21e827c801f0004004802700221d54366800f0ae6104c1558901029a03ba013c001001215cc00887550d9a003c0188007024e007444f80270556030c2508096804f00242b984e50e321794077400f80020024007804500e600440138c470eaa15cc20982ab120238ec2408051108a069a022c001001200c400880270ad61d543668573024e007402282ab01aa030c4808903064612340a68883028e05ec0af889e808b00242b980110eaa007401880270ad61b3409384e50c8e1c64022835d1b3625344a7894712622ca40998911058a051c1918871010205ea022c009001e139438c86470022009c2b98755003a0ef4018856b00960c8c2c580e111021ebc040814d121639f40b387c3042211c200ec00900de00c42b58127065a071415a858b01aa045c443401180020044007804500e607cc1ea8845003a138c0ed810d097e0142022c0110f6a18ec6cb8009001e082400887b50ae6011400a84df150a0632022c00906ca003c10480110f6a18ec2b98127000a191c29089570033002431286d70b122352008c0010012003c008807307aa2114271804900a2016427640118012004436c85730062071415a806f00320114027801501da136a027c0090c76049c6f5883d1ad21ebc3e286b90eae17dc3c6896b101101160048031024e051c44387af099e242c04e872f01290066004806f006218ec09384e50e320444434886d073e221416287a9149100460048327087a230c59480b10099003e0048573024e010c007836703fe06c44498e830ed6240408387550ad6169c2d285351b5d003e00480430ae6049c00784e500221b343aa856b004e169c48089031d0605343a2816d02d20d740fa8019077a123423887c30c8e39f200cc56b065a01fa008c001001215cc00780150086049c31d80b30f6a038c1b2816d111e2d8c09f400f8002002400c80270eaa010c2b9812700e201141de83d50062003c1ae816d1126381c49d89510021003e0048071004e15ac3aa86cd0086049c018804b0646052c00786891101012e1b48d7911cd0116004817707a9009e004856b0ae60d9419581730f7900660008009008615cc093863b003205b44478e0707aa2d8c2f389510c2a185c39387510eae1ea409f401980120d741b286d907aa040c6c98031038a0b02008c6151b35003e004812702d6052a005c89f116d00260008c37000200640138011001e1924004800b0436015427385151a5223a46ce8c2f010201141c380be808b006402a800f0c92145400884e7004e34a44748d9d185e227c71d890101ba013c42c4027802204b4007800b001215b42b7828080330044096800f0c92002c004805509ce14542fb86b906ea0a040c5856d021236e4694401780f20d22008c0010022002c03980168023015409480090016086c00c800100de004400183870076031401381490d9e02042388d6b07620b5c1878f01055d0046000806f001e004428a801909ca00c402a81290c92002c004821b0da215bc27780a7002a34a4040889f11d235b45058b631a4a2534497804b01be00bc16b80f9017a019c63584ed09fa19840aa403b8ad62c3a00cc01109ca0154094800f0012002c10d80010a2a0dd40018387003200ec2b587b5013e19aa00cc009056a071402a83270052009c61783b7014e15ac6e386cb06d2233448787168023003c32480090016086c02a80050a26000403780190022020444f804500060e1c2388d6b07620b5c15788b100ba3c9449b825500c71d7406f4045801200640088081000201bc00784e700160014289864900aa15bc2778d2911d235b45b18d25129a012c02284db02160e5c27e85dd0fae178c0988a8f0d7a058a025c00f0ade015409486490012002c10d88c7128239f41ae87c308e1011600786490016001428984e70ade34a4505892f1ada253447488831b3a2d8c02a800109de1b4400c8011113e002404080310252086c022835d0dea05f43e18751080e0b5c06f4045828e06ec45188670806) (ReplayFast.packedGroup 6 0x24007800b0022001c0008dbf11d2367400189a100e6023c02f40038022002400b8013000236fc4748b63000e022c09580828003005c009800f0012002c0088007000a000400186cf015e0462003c009002e004c002856b000200e400185150031000e005800f0022001c001885106d2227c1e188db09be13a42b6801500c21c3c1bf82c7003a00440124005802e004c0078009000a00041ea80a1116222d45058dbd001a1b3c05740058016002400b8013001e00440038003000a144c2b580190786000446d889f00722144683803f006a006c39c8171003b0dbc24f805a8033002400986491b7e23c45058e07125e07aa00bc1070025001e00380138002004400580130232003c00880090026336400b801f0d9e139c2b8804700de04940198027004223a471d8b631b3a23d4480801d113e00642fc8b7d0de6168a00ec0090a2a139c02385f7005a021c73440178022003c00980170f4e34d40ab801c802f002c008812f03a6086400b401d801e002c5fd816f1a0e172c02b807b0195006600480110016003c0098cd9024a123442d8211017e0d740a940138012066c0058011002621740478612802700240cd80090016000c008800f024a00c4037801d11b615b424680230076227c00c800509ca005441d85f10b46240c441814b064605240094019801600440078003113e084424688db0f4e147c01480e50a8e35ac1df87390032180441d4029801e002c00880030012147c44f8211091a236c2b6805102de1e9c014860100322cec1df81cf17b203cc210847106460b5c158835d02663782011c00f0012002c0088211091a0494018806f003a0da446d856d0f4e17dc35c8023000a00540158695005e095c001823b18b900be007800b06d2014446d89151bb201e403d87bb003100ae005821105c6045407c4023801e002400580110422123428f8057004600a408980e50122067a014c00f0016004446d88ed04ba077c00c4023911212d200ecb270011002e00080090022008c0ff8007003a002c464804303e60f5444f851b108a02ec225814100ce1afc0908bf880470004008800b03e6104c00e88c90a36008c2fb86b900522c8447a802d11de1552014c0090022003c011851b00160b7c0f987a700e2007446480370086034c066815b03ea03fc24688fb0c2609740148d1709fa173473480191219008e004800f0022002c0f9801d19b201c409288c90102227c212842106460d3c1d8880f0d9e3422005c00f001600740158022801700440048103003a010c000851b05be058426e83b101f62c8415888f5001613940ac802d8bee1ae42ae401f801e004436987b50149002e00780090022000c000801d00da010c28d82df06d234d400f81250206032425c8507005a12140ba86b30d72002a015c07d10ed00a62308077016d007e00780110012147403681250086009c6df88e911e236741f4800900da010c16f82a9010a033200ec009003a15c400f889903c5007e008800f001200742b88029024e0dec1de88990079007600780090052214409383c3003e0074449876b004700240ff80431b510076004800f0039007e007800900220f0c0178029024e37c41bd83bd00ea052400f80230ada00f444788830b1600c4015403d80120044001804302ba05a4246845a805f00a4008800f067a00bc003875d01a100be008800f1b5900a60008028804f009c0044029986e00240088053008601c4014832b0a360b7c2b58127006204042c5848d1102046c1cf843f0ea21d6430a889f01bd00a60078011001218ec3da80a300a6146c01483d500d2067a014c0090022003c16f87b500e2049c0218031020613742e4817507d2185435c89370102018a013c4ab1b9500760d8809902a100460008c37000200740088d21116222d45058dbd004e0036004800f00de0b744288c471b7e0f0c69a83690c5e199c334800d11b6014453f807902860062006c00d0011009e00480111a4222c4442880b020e004200ec011003a041a010c0210011006600785770afa172a008c001186e003c0088019011a0d0c01386330f2e09c2013c009001e0064008885106f626844588a0b1b7e0f0c03a80610ada34d400a8d068033006400ec3290d9e0072010c4ab0c9209fc6df401d801204ac04940198002002461788b1141600446df803d001e30bc6e389630da60074191801907d60fdc5928b0f0bee1ae428240198022006200ec00f001230bc4588a0b1b7e0f0c79283b70da604ac008830906ba0184035856d002a216200ccc2f116a395415a806f08ce0272008c001001e0024037801100320524010800f10a20dec1e1807500c215b43a8801c8033002403780190bae371200cc00f0c761b4c008874706f60f0c03a8ce500ca15f42bb866900521e8c38b4011801207140938c2f064e22c444281448007000c007c001009a002432380110172001c007806f0ae604dc6188c27027a09f444f82b10209004602680090082139400780190d9a191c0088027090223a42558dcf1a6a18c46b6894d1c7623d46ce857500de145425e84fd0a0e00bc024872717e60ad415481e107620112024c6ed0de6332c0248cae808b0b5c393872106ba1f0c34e84770ab20424108402f8012006436686470022009c24088e90956373c318800f1a6a12f428380410aea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529061 : (runProg 6 (evenMask 217) (s529061,get4 s529061 0) p529061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z994 := (m.upC 19 0 [18, 3] (by decide))
  have Z998 := (m.upC 19 0 [17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [27, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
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
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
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
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h21 h34 h40 h44 h55 h76 h106
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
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
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u119 := (R u55 Z2787 55)
  have u98 := (R Z5882 u34 34)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s529061 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3281,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z742,Z4791,Z742,Z742⟩,⟨Z1526,Z5597,Z1526,Z1526⟩,Z2477⟩,⟨⟨Z249,Z3412,Z249,Z249⟩,⟨(R u20 Z1006 20),Z5070,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1622,(R Z5770 u106 106),Z1622,Z1622⟩,Z2768⟩,⟨⟨Z355,Z3725,Z355,Z355⟩,⟨(R u84 Z1226 84),Z5288,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u40 Z1938 40),Z5879,(R u40 Z1938 40),(R u40 Z1938 40)⟩,Z2968⟩,⟨⟨Z550,Z4170,Z550,Z550⟩,⟨Z1383,Z5438,Z1383,Z1383⟩,Z2234,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3298,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z770,Z4821,Z770,Z770⟩,⟨Z1550,Z5638,Z1550,Z1550⟩,(R u113 Z2510 113)⟩,⟨⟨Z275,Z3465,Z275,Z275⟩,⟨(R u84 Z1022 84),Z5123,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1648,Z5811,Z1648,Z1648⟩,(R u55 Z2804 55)⟩,⟨⟨(R Z404 u104 104),Z3811,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1287,Z5328,Z1287,Z1287⟩,Z2021,Z3020⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4422,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u84 Z1425 84),Z5469,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u44 Z2263 44),Z3188⟩⟩,⟨⟨⟨Z88,Z3316,Z88,Z88⟩,⟨(R Z803 u12 12),Z4863,(R Z803 u12 12),(R Z803 u12 12)⟩,⟨Z1568,Z5683,Z1568,Z1568⟩,(R u113 (R u98 Z2556 98) 113)⟩,⟨⟨Z300,Z3559,Z300,Z300⟩,⟨Z1117,Z5183,Z1117,Z1117⟩,⟨Z1774,Z5834,Z1774,Z1774⟩,(R (R Z2887 u104 104) u119 119)⟩,⟨⟨Z459,Z3848,Z459,Z459⟩,⟨Z1323,Z5368,Z1323,Z1323⟩,(R u40 Z2041 40),Z3043⟩,⟨⟨Z683,Z4611,Z683,Z683⟩,⟨Z1477,Z5500,Z1477,Z1477⟩,(R u109 Z2322 109),Z3210⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3334,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4885 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1592,Z5745,Z1592,Z1592⟩,(R u84 Z2673 84)⟩,⟨⟨Z334,Z3618,Z334,Z334⟩,⟨(R u55 Z1149 55),Z5233,(R u55 Z1149 55),(R u55 Z1149 55)⟩,⟨(R Z1815 u97 97),Z5858,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u113 Z2937 113)⟩,⟨⟨Z525,Z3882,Z525,Z525⟩,⟨Z1354,(R Z5400 u106 106),Z1354,Z1354⟩,(R u109 Z2121 109),Z3082⟩,⟨⟨Z714,Z4711,Z714,Z714⟩,⟨Z1507,(R Z5552 u106 106),Z1507,Z1507⟩,(R u109 Z2412 109),Z3260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3285,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z753,Z4800,Z753,Z753⟩,⟨Z1534,(R Z5618 u106 106),Z1534,Z1534⟩,(R (R Z2486 u104 104) u108 108)⟩,⟨⟨Z261,Z3418,Z261,Z261⟩,⟨(R u84 Z1010 84),Z5083,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1633,Z5780,Z1633,Z1633⟩,Z2775⟩,⟨⟨(R u40 Z368 40),Z3730,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R Z1256 u17 17),Z5302,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u98 Z1957 98),Z5886,(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z2973⟩,⟨⟨Z564,Z4279,Z564,Z564⟩,⟨Z1387,Z5451,Z1387,Z1387⟩,(R Z2238 u108 108),(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3303,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z776,Z4832,Z776,Z776⟩,⟨Z1554,Z5642,Z1554,Z1554⟩,(R u113 Z2515 113)⟩,⟨⟨Z283,Z3473,Z283,Z283⟩,⟨(R (R u21 (R Z1046 u17 17) 21) u53 53),Z5147,(R (R u21 (R Z1046 u17 17) 21) u53 53),(R (R u21 (R Z1046 u17 17) 21) u53 53)⟩,⟨Z1658,(R Z5817 u106 106),Z1658,Z1658⟩,(R u55 (R Z2808 u53 53) 55)⟩,⟨⟨(R u1 Z414 1),Z3817,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1295,(R Z5345 u106 106),Z1295,Z1295⟩,(R (R Z2027 u104 104) u119 119),Z3024⟩,⟨⟨(R u109 Z651 109),Z4454,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨(R u84 Z1435 84),Z5480,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u44 (R Z2267 u12 12) 44),Z3195⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3320,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u76 Z809 76),Z4870,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1575,Z5704,Z1575,Z1575⟩,(R u55 (R u49 Z2587 49) 55)⟩,⟨⟨Z321,Z3568,Z321,Z321⟩,⟨Z1121,Z5197,Z1121,Z1121⟩,⟨Z1789,(R Z5840 u106 106),Z1789,Z1789⟩,(R Z2892 u104 104)⟩,⟨⟨(R Z482 u12 12),Z3853,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1330,Z5372,Z1330,Z1330⟩,(R u40 Z2045 40),Z3048⟩,⟨⟨Z693,(R Z4654 u106 106),Z693,Z693⟩,⟨Z1486,Z5507,Z1486,Z1486⟩,(R u109 Z2327 109),(R u55 Z3220 55)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3372,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z920 84),Z4890,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1598,Z5751,Z1598,Z1598⟩,(R u113 Z2713 113)⟩,⟨⟨Z341,Z3644,Z341,Z341⟩,⟨(R (R Z1178 u85 85) u119 119),Z5243,(R (R Z1178 u85 85) u119 119),(R (R Z1178 u85 85) u119 119)⟩,⟨(R u98 Z1847 98),Z5863,(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z2949⟩,⟨⟨(R Z534 u12 12),Z3890,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1366,Z5409,Z1366,Z1366⟩,(R u44 Z2148 44),Z3091⟩,⟨⟨Z718,Z4756,Z718,Z718⟩,⟨Z1511,Z5562,Z1511,Z1511⟩,(R u109 Z2422 109),Z3264⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3290,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z758,Z4804,Z758,Z758⟩,⟨Z1539,Z5626,Z1539,Z1539⟩,(R u49 Z2493 49)⟩,⟨⟨Z265,Z3425,Z265,Z265⟩,⟨(R u84 Z1014 84),Z5094,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1638,Z5785,Z1638,Z1638⟩,Z2782⟩,⟨⟨Z382,Z3763,Z382,Z382⟩,⟨(R Z1261 u17 17),Z5308,(R Z1261 u17 17),(R Z1261 u17 17)⟩,(R Z1974 u104 104),Z2994⟩,⟨⟨(R u76 Z596 76),Z4322,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1391,Z5458,Z1391,Z1391⟩,(R u44 Z2245 44),Z3169⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3308,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z781,Z4851,Z781,Z781⟩,⟨Z1558,Z5646,Z1558,Z1558⟩,Z2522⟩,⟨⟨Z291,Z3521,Z291,Z291⟩,⟨Z1076,Z5161,Z1076,Z1076⟩,⟨(R u98 Z1754 98),Z5823,(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R u55 (R Z2813 u53 53) 55)⟩,⟨⟨(R u65 Z440 65),Z3822,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1314,Z5349,Z1314,Z1314⟩,(R u40 Z2033 40),Z3029⟩,⟨⟨(R u109 Z659 109),Z4523,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1447,Z5484,Z1447,Z1447⟩,(R u109 Z2314 109),Z3200⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3324,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u76 Z814 76),(R Z4876 u106 106),(R u76 Z814 76),(R u76 Z814 76)⟩,⟨Z1580,Z5721,Z1580,Z1580⟩,(R u113 Z2615 113)⟩,⟨⟨Z325,Z3603,Z325,Z325⟩,⟨(R Z1125 u85 85),Z5214,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨Z1798,(R Z5847 u106 106),Z1798,Z1798⟩,(R u49 Z2908 49)⟩,⟨⟨(R u76 Z486 76),Z3857,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1334,Z5389,Z1334,Z1334⟩,(R u40 Z2049 40),Z3052⟩,⟨⟨Z702,Z4678,Z702,Z702⟩,⟨(R Z1498 u85 85),Z5515,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R u109 Z2359 109),Z3241⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3378,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u84 Z968 84),Z4897,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1602,Z5756,Z1602,Z1602⟩,Z2752⟩,⟨⟨Z346,Z3651,Z346,Z346⟩,⟨(R u84 Z1209 84),Z5269,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u109 Z1899 109),Z5867,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2959⟩,⟨⟨Z538,Z4010,Z538,Z538⟩,⟨Z1373,Z5414,Z1373,Z1373⟩,(R u44 Z2198 44),(R Z3102 u108 108)⟩,⟨⟨Z722,Z4765,Z722,Z722⟩,⟨Z1515,Z5573,Z1515,Z1515⟩,Z2435,Z3271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3294,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z764,Z4813,Z764,Z764⟩,⟨Z1545,(R Z5633 u106 106),Z1545,Z1545⟩,(R (R u49 (R Z2505 u17 17) 49) u53 53)⟩,⟨⟨Z270,Z3451,Z270,Z270⟩,⟨(R u84 Z1018 84),(R Z5108 u106 106),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1642,(R Z5798 u106 106),Z1642,Z1642⟩,Z2786⟩,⟨⟨Z393,Z3771,Z393,Z393⟩,⟨Z1282,Z5319,Z1282,Z1282⟩,(R u55 (R u40 Z1985 40) 55),(R Z2998 u106 106)⟩,⟨⟨(R u76 Z612 76),Z4354,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u20 Z1399 20),Z5462,(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R u44 Z2253 44),Z3181⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3312,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z798 u12 12),Z4858,(R Z798 u12 12),(R Z798 u12 12)⟩,⟨Z1562,Z5658,Z1562,Z1562⟩,(R u113 (R u98 Z2551 98) 113)⟩,⟨⟨Z296,Z3527,Z296,Z296⟩,⟨(R u21 Z1086 21),(R Z5173 u106 106),(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5828,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,(R u55 (R u40 Z2848 40) 55)⟩,⟨⟨(R u65 Z447 65),Z3842,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1319,Z5364,Z1319,Z1319⟩,(R u40 Z2037 40),Z3035⟩,⟨⟨Z665,Z4558,Z665,Z665⟩,⟨(R u21 Z1458 21),Z5494,(R u21 Z1458 21),(R u21 Z1458 21)⟩,(R u109 Z2318 109),Z3206⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3328,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u76 Z822 76),Z4880,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1587,Z5729,Z1587,Z1587⟩,(R u84 Z2667 84)⟩,⟨⟨Z330,Z3610,Z330,Z330⟩,⟨(R u55 (R u21 Z1133 21) 55),Z5219,(R u55 (R u21 Z1133 21) 55),(R u55 (R u21 Z1133 21) 55)⟩,⟨Z1809,Z5854,Z1809,Z1809⟩,(R u113 Z2928 113)⟩,⟨⟨(R u76 Z497 76),Z3875,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1338,Z5393,Z1338,Z1338⟩,(R u40 Z2053 40),(R u44 Z3064 44)⟩,⟨⟨Z709,Z4699,Z709,Z709⟩,⟨Z1502,Z5527,Z1502,Z1502⟩,Z2382,Z3250⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3385,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u20 Z998 20),Z4901,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1606,(R Z5761 u106 106),Z1606,Z1606⟩,(R Z2758 u53 53)⟩,⟨⟨Z350,Z3691,Z350,Z350⟩,⟨(R u84 Z1219 84),Z5281,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u109 Z1912 109),Z5874,(R u109 Z1912 109),(R u109 Z1912 109)⟩,Z2964⟩,⟨⟨(R u76 Z544 76),(R Z4023 u106 106),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1379,Z5434,Z1379,Z1379⟩,Z2230,(R u45 Z3121 45)⟩,⟨⟨Z730,Z4781,Z730,Z730⟩,⟨Z1520,Z5579,Z1520,Z1520⟩,(R u44 (R u40 Z2453 40) 44),Z3276⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3282,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z748,Z4793,Z748,Z748⟩,⟨Z1531,Z5602,Z1531,Z1531⟩,(R (R Z2482 u104 104) u108 108)⟩,⟨⟨Z258,Z3413,Z258,Z258⟩,⟨(R u84 Z1007 84),Z5072,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1627,Z5774,Z1627,Z1627⟩,Z2770⟩,⟨⟨(R u40 Z357 40),Z3726,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u84 Z1227 84),Z5290,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u40 Z1940 40),Z5880,(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z2969⟩,⟨⟨Z551,Z4179,Z551,Z551⟩,⟨Z1384,Z5439,Z1384,Z1384⟩,Z2235,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3300,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z772,Z4823,Z772,Z772⟩,⟨Z1551,Z5639,Z1551,Z1551⟩,(R u113 Z2511 113)⟩,⟨⟨Z276,Z3469,Z276,Z276⟩,⟨(R u21 Z1025 21),Z5124,(R u21 Z1025 21),(R u21 Z1025 21)⟩,⟨Z1652,Z5812,Z1652,Z1652⟩,(R u55 Z2805 55)⟩,⟨⟨(R Z405 u104 104),Z3813,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1288,Z5329,Z1288,Z1288⟩,(R (R Z2024 u104 104) u119 119),Z3021⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R Z4443 u106 106),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5472,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R u44 (R Z2264 u12 12) 44),Z3189⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3317,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u76 Z804 76),Z4864,(R u76 Z804 76),(R u76 Z804 76)⟩,⟨Z1571,(R Z5688 u106 106),Z1571,Z1571⟩,(R u113 (R u98 Z2558 98) 113)⟩,⟨⟨Z308,Z3560,Z308,Z308⟩,⟨Z1118,Z5184,Z1118,Z1118⟩,⟨Z1786,Z5835,Z1786,Z1786⟩,(R (R Z2889 u104 104) u119 119)⟩,⟨⟨Z478,Z3849,Z478,Z478⟩,⟨Z1324,Z5369,Z1324,Z1324⟩,(R u40 Z2042 40),Z3044⟩,⟨⟨Z685,Z4630,Z685,Z685⟩,⟨Z1479,Z5502,Z1479,Z1479⟩,(R u109 Z2323 109),Z3211⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3335,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4886 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1593,Z5746,Z1593,Z1593⟩,(R u84 Z2674 84)⟩,⟨⟨Z335,Z3619,Z335,Z335⟩,⟨Z1163,Z5239,Z1163,Z1163⟩,⟨(R Z1817 u97 97),Z5859,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u113 Z2939 113)⟩,⟨⟨Z529,Z3887,Z529,Z529⟩,⟨Z1355,Z5404,Z1355,Z1355⟩,(R u109 Z2122 109),Z3083⟩,⟨⟨Z715,Z4718,Z715,Z715⟩,⟨Z1508,Z5555,Z1508,Z1508⟩,(R u109 Z2419 109),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3287,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z755,Z4801,Z755,Z755⟩,⟨Z1535,Z5619,Z1535,Z1535⟩,(R (R Z2487 u104 104) u108 108)⟩,⟨⟨Z262,Z3420,Z262,Z262⟩,⟨(R u84 Z1011 84),Z5084,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1634,Z5781,Z1634,Z1634⟩,Z2776⟩,⟨⟨(R u40 Z369 40),Z3732,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R Z1257 u17 17),Z5303,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R u98 Z1967 98),Z5888,(R u98 Z1967 98),(R u98 Z1967 98)⟩,Z2983⟩,⟨⟨(R u76 Z592 76),Z4294,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1388,Z5453,Z1388,Z1388⟩,(R Z2239 u108 108),Z3153⟩⟩,⟨⟨⟨Z35,Z3304,Z35,Z35⟩,⟨Z777,Z4833,Z777,Z777⟩,⟨Z1555,Z5643,Z1555,Z1555⟩,(R u113 Z2517 113)⟩,⟨⟨Z286,Z3509,Z286,Z286⟩,⟨(R (R u21 Z1047 21) u53 53),Z5153,(R (R u21 Z1047 21) u53 53),(R (R u21 Z1047 21) u53 53)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5819 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u55 (R Z2809 u53 53) 55)⟩,⟨⟨(R u1 Z420 1),Z3818,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1298,Z5346,Z1298,Z1298⟩,(R (R Z2028 u104 104) u119 119),Z3025⟩,⟨⟨(R u109 Z653 109),Z4474,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5481 u106 106),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R u44 (R Z2268 u12 12) 44),Z3196⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3321,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u76 Z810 76),Z4871,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1576,Z5708,Z1576,Z1576⟩,(R u49 Z2589 49)⟩,⟨⟨Z322,Z3572,Z322,Z322⟩,⟨Z1122,Z5205,Z1122,Z1122⟩,⟨Z1791,(R Z5841 u106 106),Z1791,Z1791⟩,Z2893⟩,⟨⟨(R Z483 u12 12),Z3854,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1331,Z5384,Z1331,Z1331⟩,(R u40 Z2046 40),Z3049⟩,⟨⟨Z697,(R Z4658 u106 106),Z697,Z697⟩,⟨(R Z1495 u85 85),Z5508,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u109 Z2328 109),(R u55 Z3229 55)⟩⟩,⟨⟨⟨Z194,Z3373,Z194,Z194⟩,⟨(R u84 Z923 84),Z4894,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1599,Z5753,Z1599,Z1599⟩,(R (R Z2731 u85 85) u119 119)⟩,⟨⟨Z342,Z3645,Z342,Z342⟩,⟨(R (R Z1179 u85 85) u119 119),Z5255,(R (R Z1179 u85 85) u119 119),(R (R Z1179 u85 85) u119 119)⟩,⟨(R u98 Z1848 98),Z5864,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2952⟩,⟨⟨(R Z535 u12 12),Z3892,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1368,Z5410,Z1368,Z1368⟩,(R u44 Z2152 44),(R Z3099 u108 108)⟩,⟨⟨Z719,Z4758,Z719,Z719⟩,⟨Z1512,Z5563,Z1512,Z1512⟩,(R u109 Z2423 109),Z3266⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3291,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z759,Z4805,Z759,Z759⟩,⟨Z1541,Z5628,Z1541,Z1541⟩,(R u49 Z2496 49)⟩,⟨⟨Z267,Z3427,Z267,Z267⟩,⟨(R u84 Z1015 84),Z5097,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1639,Z5790,Z1639,Z1639⟩,Z2783⟩,⟨⟨Z384,Z3765,Z384,Z384⟩,⟨Z1262,Z5309,Z1262,Z1262⟩,Z1977,(R Z2995 u106 106)⟩,⟨⟨(R u76 Z597 76),Z4334,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1392,Z5459,Z1392,Z1392⟩,(R u44 Z2247 44),Z3171⟩⟩,⟨⟨⟨(R Z61 u34 34),Z3309,(R Z61 u34 34),(R Z61 u34 34)⟩,⟨Z785,(R Z4852 u106 106),Z785,Z785⟩,⟨Z1559,Z5647,Z1559,Z1559⟩,(R u49 Z2527 49)⟩,⟨⟨Z293,Z3522,Z293,Z293⟩,⟨(R u21 Z1080 21),Z5162,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u98 Z1757 98),Z5824,(R u98 Z1757 98),(R u98 Z1757 98)⟩,Z2840⟩,⟨⟨(R u65 Z441 65),Z3823,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1315,(R Z5356 u106 106),Z1315,Z1315⟩,(R u40 Z2034 40),Z3030⟩,⟨⟨(R u109 Z660 109),(R Z4527 u106 106),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1448,Z5485,Z1448,Z1448⟩,(R u109 Z2315 109),Z3201⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3325,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u76 Z816 76),Z4877,(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1583,Z5726,Z1583,Z1583⟩,(R u113 Z2616 113)⟩,⟨⟨Z326,Z3604,Z326,Z326⟩,⟨(R Z1126 u85 85),Z5216,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨Z1799,(R Z5849 u106 106),Z1799,Z1799⟩,(R u113 Z2921 113)⟩,⟨⟨(R u76 Z488 76),Z3866,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1335,(R Z5390 u106 106),Z1335,Z1335⟩,(R u40 Z2050 40),Z3053⟩,⟨⟨Z703,Z4683,Z703,Z703⟩,⟨(R Z1499 u85 85),Z5516,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u109 Z2363 109),Z3243⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3380,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z969 84),Z4898,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1603,Z5757,Z1603,Z1603⟩,(R Z2755 u53 53)⟩,⟨⟨Z347,Z3671,Z347,Z347⟩,⟨(R u84 Z1213 84),Z5272,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u109 Z1905 109),Z5868,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2960⟩,⟨⟨(R u76 Z539 76),Z4015,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1374,Z5415,Z1374,Z1374⟩,(R u44 Z2199 44),(R Z3103 u108 108)⟩,⟨⟨Z723,Z4769,Z723,Z723⟩,⟨Z1516,Z5575,Z1516,Z1516⟩,(R u44 (R u40 Z2440 40) 44),Z3272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3295,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z767,Z4817,Z767,Z767⟩,⟨Z1547,(R Z5634 u106 106),Z1547,Z1547⟩,(R u113 Z2506 113)⟩,⟨⟨Z271,Z3452,Z271,Z271⟩,⟨(R u84 Z1019 84),Z5110,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1645,(R Z5799 u106 106),Z1645,Z1645⟩,(R u55 Z2795 55)⟩,⟨⟨(R Z401 u104 104),Z3773,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1283,Z5322,Z1283,Z1283⟩,(R u55 (R u40 Z1987 40) 55),Z2999⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4366,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u20 Z1403 20),Z5463,(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R u44 Z2254 44),Z3182⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3313,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z799 u12 12),Z4859,(R Z799 u12 12),(R Z799 u12 12)⟩,⟨Z1563,Z5659,Z1563,Z1563⟩,(R u113 Z2553 113)⟩,⟨⟨Z297,Z3553,Z297,Z297⟩,⟨Z1096,(R Z5175 u106 106),Z1096,Z1096⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),Z5829,(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,(R u40 Z2854 40)⟩,⟨⟨(R u65 Z449 65),Z3843,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1320,Z5365,Z1320,Z1320⟩,(R u40 Z2038 40),Z3037⟩,⟨⟨Z671,Z4570,Z671,Z671⟩,⟨(R u21 Z1464 21),Z5497,(R u21 Z1464 21),(R u21 Z1464 21)⟩,(R u109 Z2319 109),Z3207⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3329,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z823,Z4881,Z823,Z823⟩,⟨Z1589,(R Z5734 u106 106),Z1589,Z1589⟩,(R u84 Z2669 84)⟩,⟨⟨Z331,Z3613,Z331,Z331⟩,⟨(R u21 Z1143 21),Z5221,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R Z1812 u97 97),Z5855,(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u76 Z499 76),Z3879,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1340,Z5394,Z1340,Z1340⟩,(R u40 Z2054 40),(R u44 Z3069 44)⟩,⟨⟨Z710,Z4702,Z710,Z710⟩,⟨Z1503,Z5528,Z1503,Z1503⟩,(R u109 Z2409 109),Z3256⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3386,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z1000 20),Z4902,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1609,Z5762,Z1609,Z1609⟩,(R Z2759 u53 53)⟩,⟨⟨Z351,Z3692,Z351,Z351⟩,⟨(R u84 Z1220 84),Z5282,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z1920 u97 97),Z5875,(R Z1920 u97 97),(R Z1920 u97 97)⟩,Z2965⟩,⟨⟨(R u76 Z545 76),Z4030,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1380,Z5435,Z1380,Z1380⟩,Z2231,(R u109 Z3134 109)⟩,⟨⟨Z732,Z4784,Z732,Z732⟩,⟨Z1521,Z5584,Z1521,Z1521⟩,(R u44 Z2454 44),Z3277⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3283,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z751,Z4794,Z751,Z751⟩,⟨Z1532,Z5603,Z1532,Z1532⟩,(R (R Z2483 u104 104) u108 108)⟩,⟨⟨Z259,Z3415,Z259,Z259⟩,⟨(R u84 Z1008 84),Z5077,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1629,Z5775,Z1629,Z1629⟩,Z2772⟩,⟨⟨(R u40 Z362 40),Z3727,(R u40 Z362 40),(R u40 Z362 40)⟩,⟨Z1235,Z5291,Z1235,Z1235⟩,⟨(R Z1949 u34 34),Z5881,(R Z1949 u34 34),(R Z1949 u34 34)⟩,Z2970⟩,⟨⟨Z554,Z4234,Z554,Z554⟩,⟨Z1385,Z5443,Z1385,Z1385⟩,(R Z2236 u108 108),(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3301,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z773,Z4826,Z773,Z773⟩,⟨Z1552,Z5640,Z1552,Z1552⟩,(R u113 Z2512 113)⟩,⟨⟨Z277,Z3470,Z277,Z277⟩,⟨(R u21 (R Z1044 u17 17) 21),(R Z5131 u106 106),(R u21 (R Z1044 u17 17) 21),(R u21 (R Z1044 u17 17) 21)⟩,⟨Z1654,Z5813,Z1654,Z1654⟩,(R u55 Z2806 55)⟩,⟨⟨Z406,Z3814,Z406,Z406⟩,⟨Z1291,Z5337,Z1291,Z1291⟩,(R Z2025 u104 104),Z3022⟩,⟨⟨(R u45 Z622 45),Z4450,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u84 Z1429 84),Z5473,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u44 (R Z2265 u12 12) 44),Z3191⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3318,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z807,Z4868,Z807,Z807⟩,⟨Z1572,Z5698,Z1572,Z1572⟩,Z2575⟩,⟨⟨Z309,Z3561,Z309,Z309⟩,⟨Z1119,Z5185,Z1119,Z1119⟩,⟨Z1787,Z5836,Z1787,Z1787⟩,(R (R Z2890 u104 104) u119 119)⟩,⟨⟨(R Z480 u12 12),Z3850,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1326,Z5370,Z1326,Z1326⟩,(R u40 Z2043 40),Z3046⟩,⟨⟨Z688,Z4634,Z688,Z688⟩,⟨Z1480,Z5504,Z1480,Z1480⟩,(R u109 Z2325 109),(R u55 Z3216 55)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3337,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u20 Z895 20),(R Z4888 u106 106),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1594,Z5748,Z1594,Z1594⟩,Z2675⟩,⟨⟨Z336,Z3620,Z336,Z336⟩,⟨Z1172,Z5241,Z1172,Z1172⟩,⟨Z1818,Z5860,Z1818,Z1818⟩,Z2942⟩,⟨⟨Z531,Z3888,Z531,Z531⟩,⟨Z1357,Z5405,Z1357,Z1357⟩,(R (R Z2133 u97 97) u106 106),Z3085⟩,⟨⟨Z716,Z4752,Z716,Z716⟩,⟨Z1509,(R Z5559 u106 106),Z1509,Z1509⟩,(R u109 Z2420 109),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3288,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z756,Z4802,Z756,Z756⟩,⟨Z1536,Z5620,Z1536,Z1536⟩,(R u49 Z2490 49)⟩,⟨⟨Z263,Z3422,Z263,Z263⟩,⟨(R u84 Z1012 84),Z5085,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1635,Z5783,Z1635,Z1635⟩,Z2780⟩,⟨⟨Z380,Z3733,Z380,Z380⟩,⟨(R Z1259 u17 17),Z5304,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u98 Z1968 98),Z5889,(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z2985⟩,⟨⟨(R u76 Z593 76),Z4298,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1389,Z5455,Z1389,Z1389⟩,(R u44 Z2243 44),Z3158⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3306,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z779,Z4835,Z779,Z779⟩,⟨Z1556,Z5644,Z1556,Z1556⟩,(R u113 Z2519 113)⟩,⟨⟨Z288,Z3517,Z288,Z288⟩,⟨(R (R u21 (R Z1048 u17 17) 21) u53 53),(R Z5158 u106 106),(R (R u21 (R Z1048 u17 17) 21) u53 53),(R (R u21 (R Z1048 u17 17) 21) u53 53)⟩,⟨(R u98 Z1750 98),(R Z5820 u106 106),(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u55 (R Z2810 u53 53) 55)⟩,⟨⟨(R u65 Z434 65),Z3820,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,Z5347,Z1307,Z1307⟩,(R u40 Z2031 40),Z3026⟩,⟨⟨(R u109 Z654 109),Z4494,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R u84 Z1438 84),Z5482,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u45 Z2312 45),Z3197⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3322,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z812,Z4872,Z812,Z812⟩,⟨Z1578,Z5709,Z1578,Z1578⟩,(R u113 Z2603 113)⟩,⟨⟨Z323,Z3598,Z323,Z323⟩,⟨(R Z1123 u85 85),Z5212,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨Z1796,(R Z5843 u106 106),Z1796,Z1796⟩,(R u49 Z2895 49)⟩,⟨⟨Z484,Z3855,Z484,Z484⟩,⟨Z1332,Z5386,Z1332,Z1332⟩,(R u40 Z2047 40),Z3050⟩,⟨⟨Z698,(R Z4659 u106 106),Z698,Z698⟩,⟨Z1496,Z5513,Z1496,Z1496⟩,(R u109 Z2357 109),Z3234⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3375,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z934,Z4895,Z934,Z934⟩,⟨Z1600,(R Z5754 u106 106),Z1600,Z1600⟩,Z2734⟩,⟨⟨Z343,Z3647,Z343,Z343⟩,⟨(R Z1180 u119 119),Z5260,(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5865,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z2957⟩,⟨⟨(R Z536 u12 12),Z3995,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1370,Z5412,Z1370,Z1370⟩,Z2189,Z3100⟩,⟨⟨Z720,Z4760,Z720,Z720⟩,⟨Z1513,(R Z5568 u106 106),Z1513,Z1513⟩,(R u109 Z2424 109),Z3268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3292,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z760,Z4809,Z760,Z760⟩,⟨Z1542,Z5629,Z1542,Z1542⟩,(R u49 Z2497 49)⟩,⟨⟨Z268,Z3428,Z268,Z268⟩,⟨(R u84 Z1016 84),Z5101,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1640,Z5792,Z1640,Z1640⟩,Z2784⟩,⟨⟨Z387,Z3767,Z387,Z387⟩,⟨Z1264,Z5316,Z1264,Z1264⟩,(R u55 (R u40 Z1983 40) 55),(R Z2996 u106 106)⟩,⟨⟨(R u76 Z602 76),Z4339,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1393,Z5460,Z1393,Z1393⟩,(R u44 Z2248 44),Z3173⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3310,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z787,Z4854,Z787,Z787⟩,⟨Z1560,Z5649,Z1560,Z1560⟩,(R u113 Z2549 113)⟩,⟨⟨Z294,Z3524,Z294,Z294⟩,⟨(R u21 Z1084 21),Z5166,(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),Z5826,(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,(R u55 Z2842 55)⟩,⟨⟨(R u65 Z443 65),Z3824,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1317,Z5359,Z1317,Z1317⟩,(R u40 Z2035 40),Z3031⟩,⟨⟨(R u109 Z663 109),Z4534,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u21 Z1449 21),Z5487,(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R u109 Z2316 109),Z3202⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3326,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u76 Z820 76),Z4878,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1584,Z5727,Z1584,Z1584⟩,(R u113 Z2617 113)⟩,⟨⟨Z328,Z3608,Z328,Z328⟩,⟨Z1128,Z5217,Z1128,Z1128⟩,⟨Z1800,(R Z5851 u106 106),Z1800,Z1800⟩,(R u113 Z2924 113)⟩,⟨⟨Z491,Z3868,Z491,Z491⟩,⟨Z1336,Z5391,Z1336,Z1336⟩,(R u40 Z2051 40),(R u44 Z3055 44)⟩,⟨⟨Z705,Z4694,Z705,Z705⟩,⟨Z1500,Z5519,Z1500,Z1500⟩,(R u109 Z2364 109),Z3244⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3382,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z988,Z4899,Z988,Z988⟩,⟨Z1604,Z5758,Z1604,Z1604⟩,(R Z2756 u53 53)⟩,⟨⟨Z348,Z3689,Z348,Z348⟩,⟨(R u84 Z1214 84),Z5275,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R u109 Z1906 109),Z5870,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2961⟩,⟨⟨(R u76 Z541 76),Z4018,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1377,Z5416,Z1377,Z1377⟩,Z2209,(R Z3104 u108 108)⟩,⟨⟨Z724,Z4776,Z724,Z724⟩,⟨Z1518,Z5577,Z1518,Z1518⟩,(R u44 (R u40 Z2446 40) 44),Z3273⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3296,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z768,Z4818,Z768,Z768⟩,⟨Z1548,(R Z5635 u106 106),Z1548,Z1548⟩,(R u113 Z2507 113)⟩,⟨⟨Z272,Z3456,Z272,Z272⟩,⟨(R u84 Z1020 84),(R Z5120 u106 106),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1646,Z5803,Z1646,Z1646⟩,(R u55 Z2796 55)⟩,⟨⟨(R Z402 u104 104),Z3774,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1285,Z5324,Z1285,Z1285⟩,(R u55 Z1996 55),Z3005⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4367,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u20 Z1405 20),Z5464,(R u20 Z1405 20),(R u20 Z1405 20)⟩,(R u44 Z2256 44),Z3185⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3314,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z800 u12 12),Z4860,(R Z800 u12 12),(R Z800 u12 12)⟩,⟨Z1564,Z5667,Z1564,Z1564⟩,(R u113 (R u98 Z2554 98) 113)⟩,⟨⟨Z298,Z3555,Z298,Z298⟩,⟨Z1102,Z5178,Z1102,Z1102⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),Z5832,(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,Z2877⟩,⟨⟨(R u65 Z452 65),Z3845,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1321,(R Z5366 u106 106),Z1321,Z1321⟩,(R u40 Z2039 40),Z3038⟩,⟨⟨Z676,Z4606,Z676,Z676⟩,⟨Z1474,Z5498,Z1474,Z1474⟩,(R u109 Z2320 109),Z3208⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3330,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z827,Z4882,Z827,Z827⟩,⟨Z1590,Z5743,Z1590,Z1590⟩,(R u84 Z2670 84)⟩,⟨⟨Z332,Z3614,Z332,Z332⟩,⟨(R u55 (R u21 Z1144 21) 55),Z5224,(R u55 (R u21 Z1144 21) 55),(R u55 (R u21 Z1144 21) 55)⟩,⟨(R Z1813 u97 97),Z5856,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z510 u106 106),Z3880,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1341,(R Z5397 u106 106),Z1341,Z1341⟩,(R u40 Z2055 40),Z3079⟩,⟨⟨Z711,Z4706,Z711,Z711⟩,⟨Z1505,(R Z5535 u106 106),Z1505,Z1505⟩,(R u109 Z2410 109),(R Z3258 u119 119)⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3388,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u20 Z1001 20),Z5058,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1610,Z5763,Z1610,Z1610⟩,Z2760⟩,⟨⟨Z352,Z3694,Z352,Z352⟩,⟨(R u84 Z1221 84),(R Z5285 u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1924,Z5876,Z1924,Z1924⟩,Z2966⟩,⟨⟨(R u76 Z546 76),Z4034,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1381,(R Z5436 u106 106),Z1381,Z1381⟩,Z2232,(R u109 Z3139 109)⟩,⟨⟨Z735,Z4788,Z735,Z735⟩,⟨Z1522,Z5592,Z1522,Z1522⟩,(R u40 Z2455 40),Z3278⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3284,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z752,Z4796,Z752,Z752⟩,⟨Z1533,Z5604,Z1533,Z1533⟩,(R Z2484 u108 108)⟩,⟨⟨Z260,Z3417,Z260,Z260⟩,⟨(R u84 Z1009 84),Z5080,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1630,Z5779,Z1630,Z1630⟩,Z2774⟩,⟨⟨(R u40 Z363 40),Z3729,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨Z1236,(R Z5294 u106 106),Z1236,Z1236⟩,⟨(R u98 Z1956 98),Z5883,(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z2971⟩,⟨⟨Z557,Z4270,Z557,Z557⟩,⟨Z1386,Z5450,Z1386,Z1386⟩,(R Z2237 u108 108),(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3302,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z774,(R Z4831 u106 106),Z774,Z774⟩,⟨Z1553,Z5641,Z1553,Z1553⟩,(R u113 Z2514 113)⟩,⟨⟨Z282,Z3471,Z282,Z282⟩,⟨(R (R u21 (R Z1045 u17 17) 21) u53 53),Z5143,(R (R u21 (R Z1045 u17 17) 21) u53 53),(R (R u21 (R Z1045 u17 17) 21) u53 53)⟩,⟨Z1655,Z5815,Z1655,Z1655⟩,(R u55 Z2807 55)⟩,⟨⟨(R u1 Z408 1),Z3816,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1294,Z5341,Z1294,Z1294⟩,(R (R Z2026 u104 104) u119 119),Z3023⟩,⟨⟨(R u45 Z634 45),Z4451,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5477,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R u44 (R Z2266 u12 12) 44),Z3193⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3319,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u76 Z808 76),(R Z4869 u106 106),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1573,Z5700,Z1573,Z1573⟩,(R u55 (R u49 Z2586 49) 55)⟩,⟨⟨Z320,Z3564,Z320,Z320⟩,⟨Z1120,Z5189,Z1120,Z1120⟩,⟨Z1788,(R Z5839 u106 106),Z1788,Z1788⟩,(R (R Z2891 u104 104) u119 119)⟩,⟨⟨(R Z481 u12 12),Z3852,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1327,Z5371,Z1327,Z1327⟩,(R u40 Z2044 40),Z3047⟩,⟨⟨Z692,Z4635,Z692,Z692⟩,⟨Z1485,Z5505,Z1485,Z1485⟩,(R u109 Z2326 109),Z3218⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3341,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u20 Z897 20),Z4889,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1595,Z5749,Z1595,Z1595⟩,(R u113 Z2712 113)⟩,⟨⟨Z340,Z3642,Z340,Z340⟩,⟨(R (R Z1177 u85 85) u119 119),Z5242,(R (R Z1177 u85 85) u119 119),(R (R Z1177 u85 85) u119 119)⟩,⟨(R u44 (R u40 Z1823 40) 44),Z5861,(R u44 (R u40 Z1823 40) 44),(R u44 (R u40 Z1823 40) 44)⟩,Z2946⟩,⟨⟨(R Z533 u12 12),Z3889,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1360,Z5408,Z1360,Z1360⟩,(R u44 Z2139 44),Z3089⟩,⟨⟨Z717,Z4754,Z717,Z717⟩,⟨Z1510,Z5560,Z1510,Z1510⟩,(R u109 Z2421 109),(R Z3263 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3289,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z757,Z4803,Z757,Z757⟩,⟨Z1537,Z5622,Z1537,Z1537⟩,(R u49 Z2492 49)⟩,⟨⟨Z264,Z3424,Z264,Z264⟩,⟨(R u84 Z1013 84),Z5091,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1636,Z5784,Z1636,Z1636⟩,Z2781⟩,⟨⟨Z381,Z3756,Z381,Z381⟩,⟨(R Z1260 u17 17),Z5305,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u98 Z1969 98),Z5890,(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R Z2993 u106 106)⟩,⟨⟨(R u76 Z594 76),Z4318,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1390,Z5456,Z1390,Z1390⟩,(R u44 Z2244 44),Z3163⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3307,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z780,Z4837,Z780,Z780⟩,⟨Z1557,Z5645,Z1557,Z1557⟩,(R u113 (R Z2521 u97 97) 113)⟩,⟨⟨Z289,Z3519,Z289,Z289⟩,⟨(R (R u21 (R Z1049 u17 17) 21) u53 53),Z5160,(R (R u21 (R Z1049 u17 17) 21) u53 53),(R (R u21 (R Z1049 u17 17) 21) u53 53)⟩,⟨(R u98 Z1751 98),(R Z5821 u106 106),(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R u55 (R Z2811 u53 53) 55)⟩,⟨⟨(R u65 Z437 65),Z3821,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1309,Z5348,Z1309,Z1309⟩,(R u40 Z2032 40),Z3028⟩,⟨⟨(R u109 Z657 109),Z4498,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5483,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R u109 Z2313 109),Z3199⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3323,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z813,Z4873,Z813,Z813⟩,⟨Z1579,Z5712,Z1579,Z1579⟩,(R u113 Z2604 113)⟩,⟨⟨Z324,Z3602,Z324,Z324⟩,⟨(R Z1124 u85 85),Z5213,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z1797,(R Z5844 u106 106),Z1797,Z1797⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z485 u12 12),Z3856,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1333,Z5388,Z1333,Z1333⟩,(R u40 Z2048 40),Z3051⟩,⟨⟨Z700,Z4674,Z700,Z700⟩,⟨(R Z1497 u85 85),(R Z5514 u106 106),(R Z1497 u85 85),(R Z1497 u85 85)⟩,(R u109 Z2358 109),Z3238⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3376,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u84 Z967 84),Z4896,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1601,Z5755,Z1601,Z1601⟩,Z2748⟩,⟨⟨Z345,Z3649,Z345,Z345⟩,⟨(R (R Z1181 u85 85) u119 119),Z5268,(R (R Z1181 u85 85) u119 119),(R (R Z1181 u85 85) u119 119)⟩,⟨Z1871,Z5866,Z1871,Z1871⟩,Z2958⟩,⟨⟨(R Z537 u12 12),Z3998,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1371,Z5413,Z1371,Z1371⟩,(R u44 Z2197 44),(R Z3101 u108 108)⟩,⟨⟨Z721,Z4763,Z721,Z721⟩,⟨Z1514,(R Z5569 u106 106),Z1514,Z1514⟩,Z2433,Z3269⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3293,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z762,Z4812,Z762,Z762⟩,⟨Z1544,(R Z5632 u106 106),Z1544,Z1544⟩,(R u49 Z2502 49)⟩,⟨⟨Z269,Z3430,Z269,Z269⟩,⟨(R u84 Z1017 84),Z5107,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1641,(R Z5797 u106 106),Z1641,Z1641⟩,Z2785⟩,⟨⟨Z390,Z3769,Z390,Z390⟩,⟨Z1273,Z5318,Z1273,Z1273⟩,(R u40 Z1984 40),(R Z2997 u106 106)⟩,⟨⟨(R u76 Z603 76),Z4350,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u20 Z1396 20),Z5461,(R u20 Z1396 20),(R u20 Z1396 20)⟩,(R u44 Z2250 44),Z3176⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3311,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z791,Z4855,Z791,Z791⟩,⟨Z1561,(R Z5656 u106 106),Z1561,Z1561⟩,(R u113 Z2550 113)⟩,⟨⟨Z295,Z3525,Z295,Z295⟩,⟨(R u21 Z1085 21),Z5168,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),Z5827,(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,(R u55 (R u40 Z2843 40) 55)⟩,⟨⟨(R u65 Z446 65),Z3825,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1318,Z5363,Z1318,Z1318⟩,(R u40 Z2036 40),Z3032⟩,⟨⟨(R u109 Z664 109),Z4543,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u21 Z1452 21),(R Z5493 u106 106),(R u21 Z1452 21),(R u21 Z1452 21)⟩,(R u109 Z2317 109),Z3205⟩⟩,⟨⟨⟨Z141,Z3327,Z141,Z141⟩,⟨(R u76 Z821 76),Z4879,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1586,Z5728,Z1586,Z1586⟩,(R u84 Z2664 84)⟩,⟨⟨Z329,Z3609,Z329,Z329⟩,⟨Z1129,Z5218,Z1129,Z1129⟩,⟨Z1808,Z5853,Z1808,Z1808⟩,(R u113 Z2927 113)⟩,⟨⟨(R u76 Z496 76),Z3874,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1337,Z5392,Z1337,Z1337⟩,(R u40 Z2052 40),(R u44 Z3058 44)⟩,⟨⟨Z708,Z4698,Z708,Z708⟩,⟨Z1501,(R Z5525 u106 106),Z1501,Z1501⟩,(R Z2381 u106 106),Z3247⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3384,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u20 Z994 20),Z4900,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1605,Z5760,Z1605,Z1605⟩,(R Z2757 u53 53)⟩,⟨⟨Z349,Z3690,Z349,Z349⟩,⟨(R u84 Z1215 84),(R Z5278 u106 106),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u109 Z1911 109),Z5873,(R u109 Z1911 109),(R u109 Z1911 109)⟩,Z2962⟩,⟨⟨(R u76 Z542 76),Z4019,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1378,Z5425,Z1378,Z1378⟩,Z2229,(R u45 Z3108 45)⟩,⟨⟨Z729,Z4779,Z729,Z729⟩,⟨Z1519,Z5578,Z1519,Z1519⟩,(R u44 (R u40 Z2452 40) 44),Z3274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3297,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z769,(R Z4819 u106 106),Z769,Z769⟩,⟨Z1549,(R Z5636 u106 106),Z1549,Z1549⟩,(R u113 Z2508 113)⟩,⟨⟨Z273,Z3460,Z273,Z273⟩,⟨(R u84 Z1021 84),Z5122,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1647,Z5807,Z1647,Z1647⟩,(R u55 Z2797 55)⟩,⟨⟨(R Z403 u104 104),Z3810,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1286,Z5326,Z1286,Z1286⟩,Z2016,Z3018⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4402,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u84 Z1422 84),Z5465,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u44 Z2259 44),Z3186⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3315,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z802 u12 12),Z4862,(R Z802 u12 12),(R Z802 u12 12)⟩,⟨Z1565,Z5676,Z1565,Z1565⟩,(R u113 Z2555 113)⟩,⟨⟨Z299,Z3557,Z299,Z299⟩,⟨Z1116,Z5179,Z1116,Z1116⟩,⟨Z1765,Z5833,Z1765,Z1765⟩,Z2881⟩,⟨⟨Z455,Z3847,Z455,Z455⟩,⟨Z1322,Z5367,Z1322,Z1322⟩,(R u40 Z2040 40),Z3041⟩,⟨⟨Z682,Z4607,Z682,Z682⟩,⟨Z1476,Z5499,Z1476,Z1476⟩,(R u109 Z2321 109),Z3209⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3331,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4884 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1591,Z5744,Z1591,Z1591⟩,(R u84 Z2672 84)⟩,⟨⟨Z333,Z3615,Z333,Z333⟩,⟨(R u55 (R u21 Z1145 21) 55),Z5230,(R u55 (R u21 Z1145 21) 55),(R u55 (R u21 Z1145 21) 55)⟩,⟨(R Z1814 u97 97),Z5857,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u113 Z2934 113)⟩,⟨⟨Z512,Z3881,Z512,Z512⟩,⟨Z1353,(R Z5399 u106 106),Z1353,Z1353⟩,(R u40 Z2056 40),Z3080⟩,⟨⟨Z713,Z4710,Z713,Z713⟩,⟨Z1506,Z5546,Z1506,Z1506⟩,(R u109 Z2411 109),(R Z3259 u119 119)⟩⟩,⟨⟨⟨Z247,Z3390,Z247,Z247⟩,⟨(R u20 Z1003 20),Z5062,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1616,Z5764,Z1616,Z1616⟩,Z2763⟩,⟨⟨Z353,Z3696,Z353,Z353⟩,⟨(R u84 Z1225 84),Z5286,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u40 Z1927 40),Z5877,(R u40 Z1927 40),(R u40 Z1927 40)⟩,Z2967⟩,⟨⟨(R u76 Z548 76),Z4159,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1382,Z5437,Z1382,Z1382⟩,Z2233,(R u109 Z3141 109)⟩,⟨⟨Z741,Z4790,Z741,Z741⟩,⟨Z1525,Z5594,Z1525,Z1525⟩,Z2471,Z3280⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529061 ok529061)
