import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s486340 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889558125) (lf 57349) (lf 57349)) (node (lf 8412526040113556504708) (lf 1116992774085738550) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862567457) (lf 9372026949020989390894) (lf 70922862567457) (lf 70922862567457)) (lf 123709890961569)) (node (node (lf 7527046286980976582788) (lf 70926889525313) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1071953480082833550) (lf 8265006115321614434320) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 121510062301325) (lf 8855337980866691924032) (lf 121510062301325) (lf 121510062301325)) (lf 893035)) (node (node (lf 1728659) (lf 3440927) (lf 1728659) (lf 1728659)) (node (lf 135802505322675) (lf 7084333437505344225310) (lf 135802505322675) (lf 135802505322675)) (node (lf 123709085573321) (lf 9298239990318203011150) (lf 123709085573321) (lf 123709085573321)) (lf 70926084202605)) (node (node (lf 121508719763613) (lf 3260771) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100906021045) (lf 8855446056262632734764) (lf 139100906021045) (lf 139100906021045)) (lf 16711885001) (lf 69827109511223))) (node (node (node (lf 106501) (lf 139104664527069) (lf 106501) (lf 106501)) (node (lf 1908901) (lf 1117015863829921888) (lf 1908901) (lf 1908901)) (node (lf 9445602264933327044768) (lf 8855446060660679245876) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 942181)) (node (node (lf 113810124972175) (lf 141304358969569) (lf 113810124972175) (lf 113810124972175)) (node (lf 8855301943827497320592) (lf 8855364976076177129488) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14027448523) (lf 8855446067257749012544) (lf 14027448523) (lf 14027448523)) (lf 110016824868412175078228012)) (node (node (lf 1302675) (lf 3309875) (lf 1302675) (lf 1302675)) (node (lf 1581241) (lf 7527172388865490616350) (lf 1581241) (lf 1581241)) (node (lf 8855378520966094717072) (lf 9150666047623862812768) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 132507057660081)) (node (node (lf 10805829787) (lf 3457393) (lf 10805829787) (lf 10805829787)) (node (lf 9298023808193998979228) (lf 7379535394676855488558) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 2056395) (lf 140204444672183))) (node (node (node (lf 122891) (lf 115457138711704186097745982) (lf 122891) (lf 122891)) (node (lf 4094009357) (lf 6420241635954756255760) (lf 4094009357) (lf 4094009357)) (node (lf 126458200178888) (lf 1135007169977679926) (lf 126458200178888) (lf 126458200178888)) (lf 1876069)) (node (node (lf 44532435656717) (lf 9482770504547611443392) (lf 44532435656717) (lf 44532435656717)) (node (lf 33538661834773) (lf 6420241642551826022428) (lf 33538661834773) (lf 33538661834773)) (node (lf 8781650092566125297806) (lf 8265069196502723313736) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9298226494919463764140)) (node (node (lf 10805747849) (lf 3178821) (lf 10805747849) (lf 10805747849)) (node (lf 1126004373065261234) (lf 7600842279266732589100) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14967054551) (lf 1769560) (lf 14967054551) (lf 14967054551)) (lf 16443662515)) (node (node (lf 53328528793629) (lf 3449251) (lf 53328528793629) (lf 53328528793629)) (node (lf 96114251527134608856891422) (lf 9150449847353957941294) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 6510338127) (lf 113643749955258445950943320))) (node (node (node (lf 81000834017453136398098436) (lf 9408965512754617893054) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1433647) (lf 9371729694952907980816) (lf 1433647) (lf 1433647)) (node (lf 5302231115) (lf 8855301948771138011194) (lf 5302231115) (lf 5302231115)) (lf 16040911015)) (node (node (lf 114909770817673) (lf 3293453) (lf 114909770817673) (lf 114909770817673)) (node (lf 134702859460773) (lf 8855301932278463594524) (lf 134702859460773) (lf 134702859460773)) (node (lf 53331750395921) (lf 1117004865827668044) (lf 53331750395921) (lf 53331750395921)) (lf 140203907735783)) (node (node (lf 18143888187405) (lf 3178841) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723839311901) (lf 7600923344060025405484) (lf 68723839311901) (lf 68723839311901)) (lf 66526963769417) (lf 139104933028083)) (node (node (lf 106113677910161) (lf 1080953530431176720) (lf 106113677910161) (lf 106113677910161)) (node (lf 105015911243935) (lf 9371873826633658515502) (lf 105015911243935) (lf 105015911243935)) (lf 53332690018385) (lf 9445854497302812360888)))) (node (node (node (node (lf 155655) (lf 68727329366077) (lf 155655) (lf 155655)) (node (lf 466993) (lf 1008911880586788928) (lf 466993) (lf 466993)) (node (lf 96718788228421268019740704) (lf 819754093865517108) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 141302345441489)) (node (node (lf 25840603766799) (lf 70926620958785) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583834161) (lf 9371810759746200797200) (lf 7583834161) (lf 7583834161)) (node (lf 990906280989769868) (lf 8855355995265201438784) (lf 990906280989769868) (lf 990906280989769868)) (lf 15906726091)) (node (node (lf 46732801187861) (lf 3277089) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 9150368773764572102686) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709085573265) (lf 1144031961552699476) (lf 123709085573265) (lf 123709085573265)) (lf 111225898279995991999184976)) (node (node (lf 121508719730829) (lf 3195245) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557138589) (lf 9298276000423524368428) (lf 106115557138589) (lf 106115557138589)) (lf 1007691) (lf 65428660084791))) (node (node (node (lf 10000375941) (lf 9445872513900345131228) (lf 10000375941) (lf 10000375941)) (node (lf 1515657) (lf 5829873768000938803216) (lf 1515657) (lf 1515657)) (node (lf 6778691657) (lf 864791189650931766) (lf 6778691657) (lf 6778691657)) (lf 1594336947366314084)) (node (node (lf 113811198697611) (lf 141304224751857) (lf 113811198697611) (lf 113811198697611)) (node (lf 11289920815357227335731) (lf 1143993478645710864) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 16040730831) (lf 9150666030031676768320) (lf 16040730831) (lf 16040730831)) (lf 139104127639757)) (node (node (lf 1761439) (lf 3277117) (lf 1761439) (lf 1761439)) (node (lf 34638710399027) (lf 9150512888952648220702) (lf 34638710399027) (lf 34638710399027)) (node (lf 5839167571) (lf 9372063005305799114848) (lf 5839167571) (lf 5839167571)) (lf 9445818464107210014896)) (node (node (lf 12819112095) (lf 3228021) (lf 12819112095) (lf 12819112095)) (node (lf 35738356244511) (lf 7896044228741662457902) (lf 35738356244511) (lf 35738356244511)) (lf 6510321749) (lf 140204310421687))) (node (node (node (lf 10403045515) (lf 141304358953199) (lf 10403045515) (lf 10403045515)) (node (lf 103915728511117) (lf 8264916043329066860560) (lf 103915728511117) (lf 103915728511117)) (node (lf 15436792014) (lf 9150548930943806783542) (lf 15436792014) (lf 15436792014)) (lf 15906709733)) (node (node (lf 79724190736521) (lf 3219847) (lf 79724190736521) (lf 79724190736521)) (node (lf 103916265447603) (lf 7084333436405832597532) (lf 103916265447603) (lf 103916265447603)) (node (lf 62127843434573) (lf 8855446071655795523656) (lf 62127843434573) (lf 62127843434573)) (lf 69826572574799)) (node (node (lf 2080612379) (lf 3293509) (lf 2080612379) (lf 2080612379)) (node (lf 1126004372998078618) (lf 9371729710346070769708) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16577716439) (lf 2015350) (lf 16577716439) (lf 16577716439)) (lf 16846315699)) (node (node (lf 53328528777233) (lf 3416479) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691405495) (lf 7600959373956556062766) (lf 106115691405495) (lf 106115691405495)) (lf 6375989279) (lf 136905775554793))) (node (node (node (lf 86321394720901) (lf 70927023841377) (lf 86321394720901) (lf 86321394720901)) (node (lf 7449600047) (lf 819734302656217104) (lf 7449600047) (lf 7449600047)) (node (lf 15772278987) (lf 8855337977568157040698) (lf 15772278987) (lf 15772278987)) (lf 8121032777)) (node (node (lf 7674638247921714299016) (lf 3260687) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 9002857885867424759972) (lf 900805693018800156) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62127843385361) (lf 9150666036628746534988) (lf 62127843385361) (lf 62127843385361)) (lf 140203773485263)) (node (node (lf 85837127663781805736230924) (lf 3293529) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570745373) (lf 8855301941074556616748) (lf 68723570745373) (lf 68723570745373)) (lf 12691900403601495457864) (lf 136905641205941)) (node (node (lf 15100813469) (lf 864785697394393132) (lf 15100813469) (lf 15100813469)) (node (lf 140200551833775) (lf 1116988373153251374) (lf 140200551833775) (lf 140200551833775)) (lf 70925010280481) (lf 9445854496202495295672)))) (node (node (node (node (lf 1204357) (lf 141304224768189) (lf 1204357) (lf 1204357)) (node (lf 860169) (lf 1080976071694614604) (lf 860169) (lf 860169)) (node (lf 141300197744817) (lf 8855274923874838855732) (lf 141300197744817) (lf 141300197744817)) (lf 9445746397716005191888)) (node (node (lf 81604190059559036492267526) (lf 116061638510497148659564608) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11879702673) (lf 918813494458548240) (lf 11879702673) (lf 11879702673)) (node (lf 1062970472298815628) (lf 8855365002464456196160) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 1941613)) (node (node (lf 10182981059645083369476) (lf 3244331) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362543157) (lf 7896026205547059920926) (lf 4362543157) (lf 4362543157)) (node (lf 114912724066449) (lf 1117024657037197396) (lf 114912724066449) (lf 114912724066449)) (lf 141303419363565)) (node (node (lf 8117414155484147122316) (lf 3162479) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139100905971885) (lf 7527091332868290822190) (lf 139100905971885) (lf 139100905971885)) (lf 1810635) (lf 113039213253971786519461942))) (node (node (node (lf 4899086345) (lf 9445872510601273245884) (lf 4899086345) (lf 4899086345)) (node (lf 3959808045) (lf 7526974222785304559632) (lf 3959808045) (lf 3959808045)) (node (lf 1459221259950292996) (lf 918834385179476022) (lf 1459221259950292996) (lf 1459221259950292996)) (lf 1876131)) (node (node (lf 927837190414786698) (lf 141304224555201) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 102816619602099) (lf 9298167898639304491024) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405666967695) (lf 9372062987713613070400) (lf 131405666967695) (lf 131405666967695)) (lf 139104396091597)) (node (node (lf 1319061) (lf 3244351) (lf 1319061) (lf 1319061)) (node (lf 105016045559987) (lf 9150666011339979096094) (lf 105016045559987) (lf 105016045559987)) (node (lf 7852466261) (lf 1146892) (lf 7852466261) (lf 7852466261)) (lf 9445818463007429755056)) (node (node (lf 10671579279) (lf 3211639) (lf 10671579279) (lf 10671579279)) (node (lf 34638576148527) (lf 9297996778346138517550) (lf 34638576148527) (lf 34638576148527)) (lf 15101305037) (lf 9150697582724241866934))) (node (node (node (lf 42333143965709) (lf 140204578889919) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304812884133) (lf 7084333429808762830864) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564335817) (lf 9150593966940080570422) (lf 14564335817) (lf 14564335817)) (lf 16443547813)) (node (node (lf 97317584773263) (lf 3293443) (lf 97317584773263) (lf 97317584773263)) (node (lf 103915996995733) (lf 9371729701549977747484) (lf 103915996995733) (lf 103915996995733)) (node (lf 44535523123217) (lf 9298239987019668127816) (lf 44535523123217) (lf 44535523123217)) (lf 110621361578709332567834702)) (node (node (lf 10537361555) (lf 3490127) (lf 10537361555) (lf 10537361555)) (node (lf 33539064504365) (lf 7896026213243641315372) (lf 33539064504365) (lf 33539064504365)) (lf 53332287348821) (lf 68727597867093)) (node (node (lf 10625756950164884652048) (lf 3506559) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691372719) (lf 8265060175009817395246) (lf 106115691372719) (lf 106115691372719)) (lf 15101321375) (lf 136905775325369))) (node (node (node (lf 112710479126669) (lf 70927023808577) (lf 112710479126669) (lf 112710479126669)) (node (lf 131404458762415) (lf 7379535378184181071888) (lf 131404458762415) (lf 131404458762415)) (node (lf 7315529805) (lf 8855364999165921312826) (lf 7315529805) (lf 7315529805)) (lf 16175145189)) (node (node (lf 1204243) (lf 3178773) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 8855364982673246896156) (lf 1499191) (lf 1499191)) (node (lf 101553901283135817486237712) (lf 9372062994310682837068) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 140203773255855)) (node (node (lf 86322065875085) (lf 3408225) (lf 86322065875085) (lf 86322065875085)) (node (lf 95509714816837451367415836) (lf 8265042159511796252716) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 136904298930391) (lf 1117027414004498612)) (node (node (lf 15100813457) (lf 864786796906020910) (lf 15100813457) (lf 15100813457)) (node (lf 9371810785588751548574) (lf 9150548926545760272430) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 106390194929471084095471648) (lf 16980599027)))) (node (node (node (node (lf 1335443) (lf 141304224719069) (lf 1335443) (lf 1335443)) (node (lf 1368201) (lf 123156241842260) (lf 1368201) (lf 1368201)) (node (lf 7121298999747529801888) (lf 9371810779537410097204) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 9445746397715736690848)) (node (node (lf 81605370723245044590043142) (lf 141304359002353) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 16174686381) (lf 9150503874056812068880) (lf 16174686381) (lf 16174686381)) (node (lf 12322920488879407095882) (lf 1080969471202066496) (lf 12322920488879407095882) (lf 12322920488879407095882)) (lf 110016824881924623630630988)) (node (node (lf 10537312389) (lf 3162419) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 8855301933377975222302) (lf 16711622839) (lf 16711622839)) (node (lf 123709085524113) (lf 8855446079352376918102) (lf 123709085524113) (lf 123709085524113)) (lf 132507191877809)) (node (node (lf 10551960966121102983182) (lf 3285391) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 9298023808194401697964) (lf 9150404811357684154414) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 2056415) (lf 140204444672243))) (node (node (node (lf 1646729) (lf 70927023726655) (lf 1646729) (lf 1646729)) (node (lf 10994736881380318609418) (lf 6715326490739862650896) (lf 10994736881380318609418) (lf 10994736881380318609418)) (node (lf 14430101705) (lf 963870381587464246) (lf 14430101705) (lf 14430101705)) (lf 1990891)) (node (node (lf 18143082831885) (lf 9482770506747171700960) (lf 18143082831885) (lf 18143082831885)) (node (lf 8929043885775664726162) (lf 9372026932528314974224) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16040845519) (lf 8855355999663247949896) (lf 16040845519) (lf 16040845519)) (lf 9298240007368016167116)) (node (node (lf 1515681) (lf 3375425) (lf 1515681) (lf 1515681)) (node (lf 138001394393267) (lf 9372080983420424912926) (lf 138001394393267) (lf 138001394393267)) (node (lf 1761367) (lf 1458226) (lf 1761367) (lf 1761367)) (lf 7986896947)) (node (node (lf 122608365592719) (lf 3309943) (lf 122608365592719) (lf 122608365592719)) (node (lf 34638307647519) (lf 7600923345159537033262) (lf 34638307647519) (lf 34638307647519)) (lf 14832738461) (lf 70926621139061))) (node (node (node (lf 81000833945388945089052676) (lf 9445881521099734106302) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062952877965025444) (lf 8264925050528321617936) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14564270217) (lf 7379562422871689527354) (lf 14564270217) (lf 14564270217)) (lf 16577798375)) (node (node (lf 114908697043081) (lf 3178765) (lf 114908697043081) (lf 114908697043081)) (node (lf 103916265447573) (lf 837755298235498524) (lf 103916265447573) (lf 103916265447573)) (node (lf 53331750395977) (lf 8855365009061525962828) (lf 53331750395977) (lf 53331750395977)) (lf 110621361578709332299202606)) (node (node (lf 12550627475) (lf 3244369) (lf 12550627475) (lf 12550627475)) (node (lf 35738221977645) (lf 8855274919476792344620) (lf 35738221977645) (lf 35738221977645)) (lf 66526963769431) (lf 112434676557187077582258228)) (node (node (lf 123705863954589) (lf 783715955024183312) (lf 123705863954589) (lf 123705863954589)) (node (lf 140200686117039) (lf 8265069182209072152622) (lf 140200686117039) (lf 140200686117039)) (lf 17114587343) (lf 136905641238745))) (node (node (node (lf 7526974222789667537028) (lf 70926889590897) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131403384938639) (lf 8855274904083629555728) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323595) (lf 9150593969139103825978) (lf 130306155323595) (lf 130306155323595)) (lf 16712016073)) (node (node (lf 12013707411) (lf 3293461) (lf 12013707411) (lf 12013707411)) (node (lf 12819308727) (lf 7084324430306089467934) (lf 12819308727) (lf 12819308727)) (node (lf 114912858317001) (lf 8855446074954330406990) (lf 114912858317001) (lf 114912858317001)) (lf 9372026984762365821102)) (node (node (lf 103914654638229) (lf 3539297) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557187741) (lf 8855355984270085161004) (lf 106115557187741) (lf 106115557187741)) (lf 16711885015) (lf 69827109511283)) (node (node (lf 1368227) (lf 100066497560630) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 9298167915131978907694) (lf 1581121) (lf 1581121)) (lf 141302345490641) (lf 17114816747))))) (node (node (node (node (node (lf 90117) (lf 70926889558077) (lf 90117) (lf 90117)) (node (lf 12282355879) (lf 900822190994817082) (lf 12282355879) (lf 12282355879)) (node (lf 96716463925156082222497824) (lf 9298276001523035996206) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 141302345474257)) (node (node (lf 1171471) (lf 70926889394241) (lf 1171471) (lf 1171471)) (node (lf 1071961176731410574) (lf 8855301925681393827856) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 130306155323533) (lf 9371846814931498893376) (lf 130306155323533) (lf 130306155323533)) (lf 909419)) (node (node (lf 12013756563) (lf 3522847) (lf 12013756563) (lf 12013756563)) (node (lf 12282388647) (lf 783713202218582046) (lf 12282388647) (lf 12282388647)) (node (lf 132505178595529) (lf 9372026966613175435342) (lf 132505178595529) (lf 132505178595529)) (lf 62129856946257)) (node (node (lf 103914386137229) (lf 3309923) (lf 103914386137229) (lf 103914386137229)) (node (lf 103916399599773) (lf 9298167914032467279916) (lf 103916399599773) (lf 103916399599773)) (lf 1117015867454570696) (lf 66528440148023))) (node (node (node (lf 172037) (lf 139104664527037) (lf 172037) (lf 172037)) (node (lf 1515697) (lf 1135030262339436640) (lf 1515697) (lf 1515697)) (node (lf 9445602263833815416992) (lf 9371954894725486215220) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 876647)) (node (node (lf 113811198713999) (lf 141304358969537) (lf 113811198713999) (lf 113811198713999)) (node (lf 1466419) (lf 9150512881256066826256) (lf 1466419) (lf 1466419)) (node (lf 131405666967755) (lf 9150593972437638709312) (lf 131405666967755) (lf 131405666967755)) (lf 139104396091627)) (node (node (lf 1499283) (lf 3326259) (lf 1499283) (lf 1499283)) (node (lf 16711688377) (lf 8265042151815214858270) (lf 16711688377) (lf 16711688377)) (node (lf 8855446076609906966672) (lf 9298240000213807661152) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 141303419314385)) (node (node (lf 88521357615247) (lf 3482023) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564735) (lf 7527109347266800336942) (lf 1564735) (lf 1564735)) (lf 1663131) (lf 136905775440087))) (node (node (node (lf 9597722763) (lf 115457138711701987074490430) (lf 9597722763) (lf 9597722763)) (node (lf 7315365933) (lf 7084324422609508073488) (lf 7315365933) (lf 7315365933)) (node (lf 14362984648) (lf 1144014369366638646) (lf 14362984648) (lf 14362984648)) (lf 7852630117)) (node (node (lf 82209907356971112272592904) (lf 9482761497348356702400) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 64325524299827) (lf 7084324429206577840156) (lf 64325524299827) (lf 64325524299827)) (node (lf 1712209) (lf 8855365006862502707272) (lf 1712209) (lf 1712209)) (lf 9298240007367613317292)) (node (node (lf 14563942549) (lf 3195205) (lf 14563942549) (lf 14563942549)) (node (lf 9224227824150620029082) (lf 8264925065921484406828) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16577667287) (lf 1933420) (lf 16577667287) (lf 16577667287)) (lf 16846348531)) (node (node (lf 35736342749201) (lf 3187075) (lf 35736342749201) (lf 35736342749201)) (node (lf 96114251527134608856825886) (lf 9298023799943902789678) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 6510338079) (lf 113643749955258445145505848))) (node (node (node (lf 86321394720907) (lf 2105473) (lf 86321394720907) (lf 86321394720907)) (node (lf 7449485359) (lf 810727103401459728) (lf 7449485359) (lf 7449485359)) (node (lf 13893214411) (lf 9298023806540972556346) (lf 13893214411) (lf 13893214411)) (lf 2023655)) (node (node (lf 114910844690577) (lf 3326221) (lf 114910844690577) (lf 114910844690577)) (node (lf 134702859460757) (lf 9150449837458353291292) (lf 134702859460757) (lf 134702859460757)) (node (lf 62127843418129) (lf 8855401037858544992332) (lf 62127843418129) (lf 62127843418129)) (lf 140203907735759)) (node (node (lf 33537319477269) (lf 3211609) (lf 33537319477269) (lf 33537319477269)) (node (lf 33538661785629) (lf 864785692092792876) (lf 33538661785629) (lf 33538661785629)) (lf 103972048137830297584173128) (lf 139104664576181)) (node (node (lf 123705863954577) (lf 864780749122306076) (lf 123705863954577) (lf 123705863954577)) (node (lf 140200551866543) (lf 963865983540953134) (lf 140200551866543) (lf 140200551866543)) (lf 53332555800657) (lf 9445854497302812229816)))) (node (node (node (node (lf 155659) (lf 114852675792889672658419804) (lf 155659) (lf 155659)) (node (lf 860209) (lf 927851485340483656) (lf 860209) (lf 860209)) (node (lf 106115691421857) (lf 7896026217641687826484) (lf 106115691421857) (lf 106115691421857)) (lf 123709622460577)) (node (node (lf 43432789811215) (lf 70926084087873) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703057) (lf 7527172381168909221904) (lf 7583703057) (lf 7583703057)) (node (lf 1062963875027697804) (lf 9150503900445091135552) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16846282987)) (node (node (lf 10182836931262867980292) (lf 3326241) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16577454263) (lf 9297942726354516951070) (lf 16577454263) (lf 16577454263)) (node (lf 132505178595473) (lf 1080987063388209236) (lf 132505178595473) (lf 132505178595473)) (lf 111225898279995991999184944)) (node (node (lf 8117288054694580748428) (lf 3244397) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139101174472885) (lf 9372062976718496792620) (lf 139101174472885) (lf 139101174472885)) (lf 1007643) (lf 69826975031351))) (node (node (node (lf 11074117765) (lf 9445872513900345131196) (lf 11074117765) (lf 11074117765)) (node (lf 1908921) (lf 6420169578360718196752) (lf 1908921) (lf 1908921)) (node (lf 6778691661) (lf 7896071254737473241142) (lf 6778691661) (lf 6778691661)) (lf 1892581)) (node (node (lf 113811198828687) (lf 141304224751841) (lf 113811198828687) (lf 113811198828687)) (node (lf 11289920813158069854226) (lf 8265105194513416765456) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 14027448463) (lf 9298239982621621616704) (lf 14027448463) (lf 14027448463)) (lf 139104127639725)) (node (node (lf 1761463) (lf 3326269) (lf 1761463) (lf 1761463)) (node (lf 4228358203) (lf 1080950779504394270) (lf 4228358203) (lf 4228358203)) (node (lf 14430134419) (lf 9372081019704308629600) (lf 14430134419) (lf 14430134419)) (lf 8892402629997261095088)) (node (node (lf 14966595743) (lf 3277173) (lf 14966595743) (lf 14966595743)) (node (lf 35738356211759) (lf 8264979110216524578862) (lf 35738356211759) (lf 35738356211759)) (lf 6510321741) (lf 9372063017957968363734))) (node (node (node (lf 13624270987) (lf 141304358953151) (lf 13624270987) (lf 13624270987)) (node (lf 130304812916909) (lf 8855211853688846254096) (lf 130304812916909) (lf 130304812916909)) (node (lf 1646665) (lf 9298122883533751631926) (lf 1646665) (lf 1646665)) (lf 16443580645)) (node (node (lf 88520417992845) (lf 3252619) (lf 88520417992845) (lf 88520417992845)) (node (lf 101716973740181) (lf 8264925057125391384604) (lf 101716973740181) (lf 101716973740181)) (node (lf 44535523155985) (lf 9150593976835685220424) (lf 44535523155985) (lf 44535523155985)) (lf 69826438324303)) (node (node (lf 2080595979) (lf 3342661) (lf 2080595979) (lf 2080595979)) (node (lf 1548349) (lf 6715425585324827770924) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 2097280) (lf 1827031) (lf 1827031)) (lf 16309182643)) (node (node (lf 53330676293661) (lf 3359103) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691405487) (lf 8265042160611307880494) (lf 106115691405487) (lf 106115691405487)) (lf 15101321431) (lf 136905775554777))) (node (node (node (lf 95117487743109) (lf 70927023841345) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449468943) (lf 7896026197850478526480) (lf 7449468943) (lf 7449468943)) (node (lf 13893197963) (lf 918836584202731578) (lf 13893197963) (lf 13893197963)) (lf 16175145191)) (node (node (lf 7674638256168252850316) (lf 3293455) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857885867424759956) (lf 9371846795140289593372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62128917192721) (lf 9298239989218691383372) (lf 62128917192721) (lf 62128917192721)) (lf 140203773485231)) (node (node (lf 88521223397525) (lf 3342681) (lf 88521223397525) (lf 88521223397525)) (node (lf 95507501207548606221221916) (lf 9150449846254446313516) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 12691900407449987498056) (lf 1135043461982863588)) (node (node (lf 123705863938193) (lf 1080958479508570156) (lf 123705863938193) (lf 123705863938193)) (node (lf 140200551833759) (lf 1135002771931168814) (lf 140200551833759) (lf 140200551833759)) (lf 70925010214945) (lf 8523849851)))) (node (node (node (node (lf 1335429) (lf 139105067245805) (lf 1335429) (lf 1335429)) (node (lf 1368229) (lf 1117004868713644108) (lf 1368229) (lf 1368229)) (node (lf 141300197744801) (lf 9297996781644673400884) (lf 141300197744801) (lf 141300197744801)) (lf 8302034753247350751392)) (node (node (lf 81605370651179753903570950) (lf 116061638510497148122693696) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 16174686383) (lf 7896125277042280857616) (lf 16174686383) (lf 16174686383)) (node (lf 1695823) (lf 9150512907644345892928) (lf 1695823) (lf 1695823)) (lf 68727060930637)) (node (node (lf 83418980840616371454885892) (lf 3260715) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416639157) (lf 8855256897381701435422) (lf 12416639157) (lf 12416639157)) (node (lf 132506252353741) (lf 1135039055815114836) (lf 132506252353741) (lf 132506252353741)) (lf 132507192107217)) (node (node (lf 1302559) (lf 3211631) (lf 1302559) (lf 1302559)) (node (lf 139100905971869) (lf 819750795330633774) (lf 139100905971869) (lf 139100905971869)) (lf 2056413) (lf 113038991888536552793096246))) (node (node (node (lf 13490004101) (lf 2089087) (lf 13490004101) (lf 13490004101)) (node (lf 1342104577880981514) (lf 8264843985735028801552) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1459221260487163908) (lf 7896125297933001785398) (lf 1459221260487163908) (lf 1459221260487163908)) (lf 1925351)) (node (node (lf 927837191354318991) (lf 141303956250849) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 133603213631667) (lf 9371954874934276915216) (lf 133603213631667) (lf 133603213631667)) (node (lf 16040714443) (lf 9372081002112122585152) (lf 16040714443) (lf 16040714443)) (lf 139104127590605)) (node (node (lf 1220745) (lf 3277119) (lf 1220745) (lf 1220745)) (node (lf 105016045559963) (lf 9372026940224896368670) (lf 105016045559963) (lf 105016045559963)) (node (lf 5973385237) (lf 1163278) (lf 5973385237) (lf 5973385237)) (lf 1990771)) (node (node (lf 12819095707) (lf 3228023) (lf 12819095707) (lf 12819095707)) (node (lf 34638576148511) (lf 9371783754641110941742) (lf 34638576148511) (lf 34638576148511)) (lf 16980386013) (lf 9372063017957162926262))) (node (node (node (lf 42334217707533) (lf 140204310388959) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739076749) (lf 7527055287578597376016) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638077641) (lf 9298167919530025418806) (lf 15638077641) (lf 15638077641)) (lf 1099008067021611172)) (node (node (lf 114909770817679) (lf 3318163) (lf 114909770817679) (lf 114909770817679)) (node (lf 134702859460787) (lf 819740899725983772) (lf 134702859460787) (lf 134702859460787)) (node (lf 62128917192783) (lf 9372026963314640552008) (lf 62128917192783) (lf 62128917192783)) (lf 110621361578709332567834670)) (node (node (lf 12550643867) (lf 3539279) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860085) (lf 8855256905078282829868) (lf 68723570860085) (lf 68723570860085)) (lf 48934106603593) (lf 68727597867061)) (node (node (lf 10625756967207516225564) (lf 3178881) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115691372703) (lf 8855355985369596788782) (lf 106115691372703) (lf 106115691372703)) (lf 14967038159) (lf 141303956283625))) (node (node (node (lf 112711552868493) (lf 70927023743073) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403519221903) (lf 7600896307069098344464) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436448781) (lf 1008908577555513402) (lf 5436448781) (lf 5436448781)) (lf 15638241481)) (node (node (lf 3422724115) (lf 3195157) (lf 3422724115) (lf 3422724115)) (node (lf 65425170161715) (lf 8855446047466539712540) (lf 65425170161715) (lf 65425170161715)) (node (lf 101553901350691461298487312) (lf 1008919572671791182) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 9372026984762366017742)) (node (node (lf 103914386186389) (lf 3440993) (lf 103914386186389) (lf 103914386186389)) (node (lf 95509714830349899516968988) (lf 8855337969871575646252) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 15101272279) (lf 1135041812513980596)) (node (node (lf 15101075617) (lf 918829992434565166) (lf 15101075617) (lf 15101075617)) (node (lf 9371810785588751483038) (lf 9371909855430677545006) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 106390194929471083827036192) (lf 16980599019)))) (node (node (node (node (lf 89070240874628) (lf 141304224719037) (lf 89070240874628) (lf 89070240874628)) (node (lf 1908903) (lf 136350381572180) (lf 1908903) (lf 1908903)) (node (lf 9445602264933595545776) (lf 8855355988668131672116) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 9445746396616225063072)) (node (node (lf 81605370723245044522893318) (lf 141304359002337) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12953460881) (lf 927820693713305616) (lf 12953460881) (lf 12953460881)) (node (lf 12322848423588720623630) (lf 1116998268757901376) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 110016824881924623630630956)) (node (node (lf 12147990677) (lf 3195187) (lf 12147990677) (lf 12147990677)) (node (lf 12953526453) (lf 9150449838557864919070) (lf 12953526453) (lf 12953526453)) (node (lf 132505178546321) (lf 9150593984532266614870) (lf 132505178546321) (lf 132505178546321)) (lf 132507057856721)) (node (node (lf 86441664369572614550798350) (lf 3309935) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 9298023808194401697948) (lf 9297978763947629002798) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1826971) (lf 136905775538359))) (node (node (node (lf 1138699) (lf 69826975227967) (lf 1138699) (lf 1138699)) (node (lf 1342130966965354506) (lf 7526983229984559317008) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 15503843529) (lf 1008906378532257846) (lf 15503843529) (lf 15503843529)) (lf 1925283)) (node (node (lf 44531361898509) (lf 9482770506747171700928) (lf 44531361898509) (lf 44531361898509)) (node (lf 8929061900174174208146) (lf 9298275985030361579536) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14966972559) (lf 9371864833728054919240) (lf 14966972559) (lf 14966972559)) (lf 9298240007368016167084)) (node (node (lf 1777825) (lf 3408193) (lf 1777825) (lf 1777825)) (node (lf 105015911276699) (lf 6862972516317008347180) (lf 105015911276699) (lf 105015911276699)) (node (lf 12618104422856315822162) (lf 1540156) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 16577896691)) (node (node (lf 8191210140627843104910) (lf 3342711) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823216672799) (lf 864786791604420654) (lf 69823216672799) (lf 69823216672799)) (lf 16980353181) (lf 66528440393817))) (node (node (node (lf 81000834017446539126980612) (lf 9445881521099733975230) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062946280693858444) (lf 8855220860888101011472) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 128107668971721) (lf 7527136375461634375738) (lf 128107668971721) (lf 128107668971721)) (lf 1908967)) (node (node (lf 97317584773261) (lf 3195149) (lf 97317584773261) (lf 97317584773261)) (node (lf 134702859493557) (lf 7896044218846057807900) (lf 134702859493557) (lf 134702859493557)) (node (lf 62127843418185) (lf 9150512914241415659596) (lf 62127843418185) (lf 62127843418185)) (lf 110621361574202983892762670)) (node (node (lf 12550627467) (lf 3260753) (lf 12550627467) (lf 12550627467)) (node (lf 35738221977629) (lf 9297996777246626889772) (lf 35738221977629) (lf 35738221977629)) (lf 53332287332425) (lf 112434528969722038816768052)) (node (node (lf 10805829777) (lf 819744752043212816) (lf 10805829777) (lf 10805829777)) (node (lf 140200686117023) (lf 8855364992568851546158) (lf 140200686117023) (lf 140200686117023)) (lf 14966972575) (lf 136905641107641))) (node (node (node (lf 7527046280383705464964) (lf 70926889590881) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131404458745999) (lf 9150422809263519252496) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724082829) (lf 9372026955618059157562) (lf 114912724082829) (lf 114912724082829)) (lf 9150666052579048063176)) (node (node (lf 14161191059) (lf 3326229) (lf 14161191059) (lf 14161191059)) (node (lf 135802505339063) (lf 8855211861385427648542) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085573325) (lf 9150593980134220103758) (lf 123709085573325) (lf 123709085573325)) (lf 9372026984762097385646)) (node (node (lf 121506840682645) (lf 3162467) (lf 121506840682645) (lf 121506840682645)) (node (lf 139101174472891) (lf 9150503889449974857772) (lf 139101174472891) (lf 139101174472891)) (lf 136904298930377) (lf 66528440377431)) (node (node (lf 1466531) (lf 963870386754863158) (lf 1466531) (lf 1466531)) (node (lf 35738356260897) (lf 9371954891426951331886) (lf 35738356260897) (lf 35738356260897)) (lf 123710025113761) (lf 17114816699))))) (node (node (node (node (node (lf 155653) (lf 70926889492541) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 1008908582051905594) (lf 15503581351) (lf 15503581351)) (node (lf 96718788228421268288241696) (lf 9372062977818008420398) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 123709890896033)) (node (node (lf 17043571204103) (lf 70926621089889) (lf 17043571204103) (lf 17043571204103)) (node (lf 8781505959783715618958) (lf 9150449830861283524624) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629901) (lf 7600977398250670227520) (lf 130306960629901) (lf 130306960629901)) (lf 16040960235)) (node (node (lf 14161436819) (lf 3211553) (lf 14161436819) (lf 14161436819)) (node (lf 16577388723) (lf 8264925058224903012382) (lf 16577388723) (lf 16577388723)) (node (lf 114912858284177) (lf 9372062995410194464846) (lf 114912858284177) (lf 114912858284177)) (lf 70926084202577)) (node (node (lf 121506572181645) (lf 3342691) (lf 121506572181645) (lf 121506572181645)) (node (lf 139100906021037) (lf 9298239971626505338924) (lf 139100906021037) (lf 139100906021037)) (lf 778333) (lf 69826975260759))) (node (node (node (lf 9463472261) (lf 139104664395965) (lf 9463472261) (lf 9463472261)) (node (lf 1450121) (lf 1144037461594194016) (lf 1450121) (lf 1450121)) (node (lf 5704884297) (lf 9372062981116543303732) (lf 5704884297) (lf 5704884297)) (lf 942183)) (node (node (lf 96217938911371) (lf 141304358904033) (lf 96217938911371) (lf 96217938911371)) (node (lf 32439284441139) (lf 1080943082922999824) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858300559) (lf 9298167925027583557696) (lf 114912858300559) (lf 114912858300559)) (lf 132507057873101)) (node (node (lf 1761427) (lf 3178813) (lf 1761427) (lf 1761427)) (node (lf 2039993) (lf 8855337962174994251806) (lf 2039993) (lf 2039993)) (node (lf 8855446076609906933904) (lf 9372026976508780085344) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 141303419117745)) (node (node (lf 105014166282395) (lf 3178869) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738356244535) (lf 7600896323561772761134) (lf 35738356244535) (lf 35738356244535)) (lf 2056347) (lf 136905775308983))) (node (node (node (lf 10403029131) (lf 141304358985975) (lf 10403029131) (lf 10403029131)) (node (lf 7315234829) (lf 7379472327789397770256) (lf 7315234829) (lf 7315234829)) (node (lf 15436726472) (lf 8265105215404137693238) (lf 15436726472) (lf 15436726472)) (lf 893029)) (node (node (lf 82209907429036952849072140) (lf 3162371) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 64324987412501) (lf 8855211860285916020764) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535523156041) (lf 1080973869248577608) (lf 44535523156041) (lf 44535523156041)) (lf 1957999)) (node (node (lf 14563942537) (lf 3227973) (lf 14563942537) (lf 14563942537)) (node (lf 1126004373065261210) (lf 8855220876281263800364) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1777879) (lf 1949806) (lf 1777879) (lf 1777879)) (lf 16577880275)) (node (node (lf 53328528793617) (lf 3219847) (lf 53328528793617) (lf 53328528793617)) (node (lf 96114251527134608588390430) (lf 9371810776238875213870) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 6376054815) (lf 113643749955257345633878072))) (node (node (node (lf 95117487743115) (lf 70927023841401) (lf 95117487743115) (lf 95117487743115)) (node (lf 7449468967) (lf 8264952072126085890064) (lf 7449468967) (lf 7449468967)) (node (lf 15772262603) (lf 9371810782835944980538) (lf 15772262603) (lf 15772262603)) (lf 1892519)) (node (node (lf 6493974569610265067656) (lf 3162383) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 134702322458773) (lf 9371810766343270563868) (lf 134702322458773) (lf 134702322458773)) (node (lf 62128917192777) (lf 8855446073854818779212) (lf 62128917192777) (lf 62128917192777)) (lf 140203907735727)) (node (node (lf 33537319477261) (lf 3227993) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570810925) (lf 7896071249239915102252) (lf 68723570810925) (lf 68723570810925)) (lf 12691792317210438565960) (lf 139104933028069)) (node (node (lf 123708011454623) (lf 1008895937198424092) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200551866527) (lf 1008901980485746734) (lf 140200551866527) (lf 140200551866527)) (lf 70925010280529) (lf 9187586568371679461560)))) (node (node (node (node (lf 1161938600137375748) (lf 114852675792889672121417788) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 466953) (lf 1008916278633300040) (lf 466953) (lf 466953)) (node (lf 141300197744829) (lf 7527109350565335220276) (lf 141300197744829) (lf 141300197744829)) (lf 141302345441441)) (node (node (lf 43433863553039) (lf 116061638510497148659695712) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702701) (lf 8265042144118633463824) (lf 11879702701) (lf 11879702701)) (node (lf 8707854109071898132620) (lf 9371864829330008408128) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040943819)) (node (node (lf 10182981046450943836164) (lf 3162411) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651925158) (lf 9371729702649489375262) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709085556937) (lf 1117015860944044116) (lf 123709085556937) (lf 123709085556937)) (lf 111225898279995991998988336)) (node (node (lf 8117414157133615939732) (lf 3309933) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139101174472877) (lf 7084360467899201519662) (lf 139101174472877) (lf 139101174472877)) (lf 1827037) (lf 113039213253971786519593046))) (node (node (node (lf 11074183301) (lf 9445872513900345000124) (lf 11074183301) (lf 11074183301)) (node (lf 1908873) (lf 6715317483540607893520) (lf 1908873) (lf 1908873)) (node (lf 1459221260487196744) (lf 8265006136212335362102) (lf 1459221260487196744) (lf 1459221260487196744)) (lf 1925349)) (node (node (lf 783713206245908618) (lf 141304224751809) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 11289920815357093109778) (lf 8855446040869469945872) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 131406606508239) (lf 9372026958916594040896) (lf 131406606508239) (lf 131406606508239)) (lf 130307900154029)) (node (node (lf 14429905055) (lf 3162431) (lf 14429905055) (lf 14429905055)) (node (lf 4094124083) (lf 8855446048566051340318) (lf 4094124083) (lf 4094124083)) (node (lf 16309182611) (lf 9372063014101892137072) (lf 16309182611) (lf 16309182611)) (lf 9445818464107209818288)) (node (node (lf 105014166282383) (lf 3309941) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356211743) (lf 8855274920576303972398) (lf 35738356211743) (lf 35738356211743)) (lf 8389402717) (lf 9372063017957968363702))) (node (node (node (lf 1155085) (lf 141304358887615) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 9150359758868735950864) (lf 130304007577741) (lf 130304007577741)) (node (lf 5973352521) (lf 9371909859828724056118) (lf 5973352521) (lf 5973352521)) (lf 16443613413)) (node (node (lf 97316511015053) (lf 3260675) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702591025331) (lf 8855220867485170778140) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750412361) (lf 9298167929425630068808) (lf 53331750412361) (lf 53331750412361)) (lf 69826438291535)) (node (node (lf 3959676955) (lf 3424585) (lf 3959676955) (lf 3959676955)) (node (lf 35738222026805) (lf 7084360466799689891884) (lf 35738222026805) (lf 35738222026805)) (lf 2023639) (lf 2007157)) (node (node (lf 53330676293649) (lf 3383707) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691405471) (lf 8855337970971087274030) (lf 106115691405471) (lf 106115691405471)) (lf 15101321423) (lf 141303956299993))) (node (node (node (lf 112709673787525) (lf 70927023808625) (lf 112709673787525) (lf 112709673787525)) (node (lf 61027123585039) (lf 8264961079325340647440) (lf 61027123585039) (lf 61027123585039)) (node (lf 1053955576194228362) (lf 8855355991966666555450) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 16712016103)) (node (node (lf 7674638256168252850312) (lf 3326223) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 9002839869819446395028) (lf 8855355975473992138780) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 101553901350691461298487368) (lf 9372026965513663807564) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 140203773452495)) (node (node (lf 88521223397517) (lf 3318163) (lf 88521223397517) (lf 88521223397517)) (node (lf 95509714830349899919687724) (lf 9298023798844391161900) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 12691900407449987481672) (lf 9298276040563618513076)) (node (node (lf 123708011454621) (lf 819750800632234030) (lf 123708011454621) (lf 123708011454621)) (node (lf 140200551768223) (lf 1144009971320127534) (lf 140200551768223) (lf 140200551768223)) (lf 106390194929471084095537232) (lf 8523833403)))) (node (node (node (node (lf 1204363) (lf 139105067180221) (lf 1204363) (lf 1204363)) (node (lf 1450151) (lf 1008919577168183374) (lf 1450151) (lf 1450151)) (node (lf 106115557105825) (lf 864790090139303988) (lf 106115557105825) (lf 106115557105825)) (lf 9445746397716005191840)) (node (node (lf 81605370723237347941498886) (lf 116061638510494949099438144) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12953460909) (lf 8265060158517142978576) (lf 12953460909) (lf 12953460909)) (node (lf 61029271347279) (lf 9298086860234290741312) (lf 61029271347279) (lf 61029271347279)) (lf 68727060930605)) (node (node (lf 10182981059645553156100) (lf 3309867) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12953526455) (lf 7379562407478526738462) (lf 12953526455) (lf 12953526455)) (node (lf 132505178579089) (lf 1144046255204073556) (lf 132505178579089) (lf 132505178579089)) (lf 132507192107185)) (node (node (lf 34636831121423) (lf 3244399) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100905906333) (lf 7896026214343152943150) (lf 139100905906333) (lf 139100905906333)) (lf 1810587) (lf 113039213253971785714155574))) (node (node (node (lf 1187977) (lf 70927023792239) (lf 1187977) (lf 1187977)) (node (lf 1342130966965370924) (lf 8855139796094808195088) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1459221260487196676) (lf 8855355989767643299894) (lf 1459221260487196676) (lf 1459221260487196676)) (lf 1990887)) (node (node (lf 927837191354310794) (lf 141303956250817) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 6863008549520194945170) (lf 9150666003643397701648) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 13893197967) (lf 918844280784126024) (lf 13893197967) (lf 13893197967)) (lf 130307497500845)) (node (node (lf 1515669) (lf 3326271) (lf 1515669) (lf 1515669)) (node (lf 138001528627387) (lf 9298275992726942973982) (lf 138001528627387) (lf 138001528627387)) (node (lf 64327403610133) (lf 1212436) (lf 64327403610133) (lf 64327403610133)) (lf 7986913395)) (node (node (lf 105014032031887) (lf 3252619) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705591) (lf 7379562416274619760686) (lf 69823216705591) (lf 69823216705591)) (lf 15101304989) (lf 9372058511608756486326))) (node (node (node (lf 42334217805837) (lf 140204310388927) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304812884109) (lf 7600842263873569800208) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027399305) (lf 9371954895824997842998) (lf 14027399305) (lf 14027399305)) (lf 1892455)) (node (node (lf 114910844559503) (lf 3350935) (lf 114910844559503) (lf 114910844559503)) (node (lf 134702322573477) (lf 7896026204447548293148) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750412305) (lf 9372062992111659581512) (lf 53331750412305) (lf 53331750412305)) (lf 110620845065368920025317422)) (node (node (lf 10671579275) (lf 3178833) (lf 10671579275) (lf 10671579275)) (node (lf 68723570860077) (lf 7084387488397454164012) (lf 68723570860077) (lf 68723570860077)) (lf 66526426882133) (lf 112434676557187077582389332)) (node (node (lf 10625756967207516209168) (lf 3211649) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 140200686117047) (lf 9371864819434403758126) (lf 140200686117047) (lf 140200686117047)) (lf 17114587351) (lf 141303956283609))) (node (node (node (lf 112710479093893) (lf 70927023743041) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015105872015) (lf 837748701165731856) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928820162573) (lf 1135009369000935482) (lf 59928820162573) (lf 59928820162573)) (lf 16712081641)) (node (node (lf 1220755) (lf 3227925) (lf 1220755) (lf 1220755)) (node (lf 105015777091763) (lf 9372026939125384740892) (lf 105015777091763) (lf 105015777091763)) (node (lf 101553901350691461298454544) (lf 1080977167783460942) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 9372026984762366017710)) (node (node (lf 103914386186381) (lf 3473761) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187765) (lf 7600977387255553949740) (lf 106115557187765) (lf 106115557187765)) (lf 136903762043081) (lf 1135043461982748852)) (node (node (lf 8265006124671624773776) (lf 1008901984982138926) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9371810785588483047582) (lf 8855446057362144362542) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 106390194929469984315408416) (lf 16980598971)))) (node (node (node (node (lf 1089541) (lf 141304224653501) (lf 1089541) (lf 1089541)) (node (lf 1450149) (lf 1008923975214694486) (lf 1450149) (lf 1450149)) (node (lf 9445602264933595545760) (lf 1008905279020630068) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 843877)) (node (node (lf 113809185431691) (lf 141304359002305) (lf 113809185431691) (lf 113809185431691)) (node (lf 16174817457) (lf 7896134284241535614992) (lf 16174817457) (lf 16174817457)) (node (lf 100949364644900102929465358) (lf 1144019866924777536) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 110016382146554406048989228)) (node (node (lf 12147925125) (lf 3227955) (lf 12147925125) (lf 12147925125)) (node (lf 1515701) (lf 9298023791147809767454) (lf 1515701) (lf 1515701)) (node (lf 8855446076609906966728) (lf 9371954913417183887446) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 141303419347153)) (node (node (lf 10551960982613844549646) (lf 3342703) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 9298023808194401632412) (lf 9371765740242601426990) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 2056403) (lf 140204444672231))) (node (node (node (lf 1006739467) (lf 115457138711704186634747966) (lf 1006739467) (lf 1006739467)) (node (lf 1342130966965370890) (lf 8264852992934283558928) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 15503909065) (lf 1080963973643927606) (lf 15503909065) (lf 15503909065)) (lf 1990819)) (node (node (lf 44532435656719) (lf 9482770506747171569856) (lf 44532435656719) (lf 44532435656719)) (node (lf 8929061901273685835922) (lf 9372062961325334003728) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16040714383) (lf 927851480038883400) (lf 16040714383) (lf 16040714383)) (lf 8855504637150434525356)) (node (node (lf 1777801) (lf 3440961) (lf 1777801) (lf 1777801)) (node (lf 138001528610995) (lf 7084333445201925619756) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564384979) (lf 1556542) (lf 14564384979) (lf 14564384979)) (lf 16846332147)) (node (node (lf 1318945) (lf 3375481) (lf 1318945) (lf 1318945)) (node (lf 96111964126363120197550110) (lf 8265006131814288850990) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1135030266232406172) (lf 70926621139033))) (node (node (node (lf 81000834017453136398098442) (lf 9445881521099197104318) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1062952877965025420) (lf 9150368766067990708240) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1044953874766045320) (lf 864793388674187322) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 16577847527)) (node (node (lf 114909770817677) (lf 3244301) (lf 114909770817677) (lf 114909770817677)) (node (lf 134702591025301) (lf 864776895999770652) (lf 134702591025301) (lf 134702591025301)) (node (lf 44535388905489) (lf 1008918473160163404) (lf 44535388905489) (lf 44535388905489)) (lf 140203907735787)) (node (node (lf 6862900449933387776138) (lf 3293521) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738221912093) (lf 7379562415175108132908) (lf 35738221912093) (lf 35738221912093)) (lf 66526963769429) (lf 112434676543674628493180980)) (node (node (lf 12953329823) (lf 89619862028304) (lf 12953329823) (lf 12953329823)) (node (lf 105015911309487) (lf 9150512897748741242926) (lf 105015911309487) (lf 105015911309487)) (lf 17114587295) (lf 141303956185305))) (node (node (node (lf 7527046286980976582794) (lf 70926889590849) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 855780697969049742) (lf 7527136352371890192400) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130305886871693) (lf 7527172407557188288576) (lf 130305886871693) (lf 130305886871693)) (lf 1925227)) (node (node (lf 1269907) (lf 3391773) (lf 1269907) (lf 1269907)) (node (lf 105015642841255) (lf 9297933719155262193694) (lf 105015642841255) (lf 105015642841255)) (node (lf 132505178595533) (lf 9371954909019137376334) (lf 132505178595533) (lf 132505178595533)) (lf 9372022478413690945710)) (node (node (lf 103914654638221) (lf 3195235) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916399665325) (lf 8265069181109560524844) (lf 103916399665325) (lf 103916399665325)) (lf 15101272265) (lf 69827109511271)) (node (node (lf 12148121765) (lf 1008906383028650038) (lf 12148121765) (lf 12148121765)) (node (lf 70922862583869) (lf 9150666020136072118318) (lf 70922862583869) (lf 70922862583869)) (lf 123709890961617) (lf 9372081034555501134010))))) (node (node (node (node (node (lf 90119) (lf 68727329366109) (lf 90119) (lf 90119)) (node (lf 1035927981531652258) (lf 1080966176089964602) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 96718788228421268288176160) (lf 9372080992216517935150) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 141302345474209)) (node (node (lf 43431850270727) (lf 70926621089857) (lf 43431850270727) (lf 43431850270727)) (node (lf 1071961176664227982) (lf 9298023783451228373008) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1062970472298815690) (lf 8265060184905422045248) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 16846266603)) (node (node (lf 1220629) (lf 3244321) (lf 1220629) (lf 1220629)) (node (lf 12819292327) (lf 8855220868584682405918) (lf 12819292327) (lf 12819292327)) (node (lf 132506252353743) (lf 1080981565829988436) (lf 132506252353743) (lf 132506252353743)) (lf 70926084186193)) (node (node (lf 121508719730837) (lf 3178861) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100906021021) (lf 9372026947921477763116) (lf 139100906021021) (lf 139100906021021)) (lf 778267) (lf 69826975260727))) (node (node (node (lf 10000343173) (lf 139104127525053) (lf 10000343173) (lf 10000343173)) (node (lf 1908913) (lf 1117024659922944112) (lf 1908913) (lf 1908913)) (node (lf 6778626121) (lf 8264979114614571089974) (lf 6778626121) (lf 6778626121)) (lf 942187)) (node (node (lf 113810124955787) (lf 141304358772929) (lf 113810124955787) (lf 113810124955787)) (node (lf 63225610018867) (lf 1116971880478834704) (lf 63225610018867) (lf 63225610018867)) (node (lf 14966989007) (lf 9371954901322555981888) (lf 14966989007) (lf 14966989007)) (lf 132507057873069)) (node (node (lf 1499295) (lf 3195197) (lf 1499295) (lf 1499295)) (node (lf 1531963) (lf 8855355976573503766558) (lf 1531963) (lf 1531963)) (node (lf 8855446076609772716176) (lf 9298276029010826690656) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 9445818464107210014928)) (node (node (lf 10805829775) (lf 3195253) (lf 10805829775) (lf 10805829775)) (node (lf 35738356244527) (lf 837765193840148526) (lf 35738356244527) (lf 35738356244527)) (lf 9224371956932425629850) (lf 140204310421719))) (node (node (node (lf 13624254603) (lf 141304358985919) (lf 13624254603) (lf 13624254603)) (node (lf 59927477723149) (lf 7527046280379342618640) (lf 59927477723149) (lf 59927477723149)) (node (lf 15436792008) (lf 8855401025763917086774) (lf 15436792008) (lf 15436792008)) (lf 958565)) (node (node (lf 82209907429036952849055752) (lf 3187075) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 64325524299797) (lf 6862972507520915324956) (lf 64325524299797) (lf 64325524299797)) (node (lf 53331750412365) (lf 8855401035659521736776) (lf 53331750412365) (lf 53331750412365)) (lf 69826572574823)) (node (node (lf 972878685320413320) (lf 3260741) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1126003273486450842) (lf 9297942734051098345516) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1761491) (lf 1998964) (lf 1761491) (lf 1761491)) (lf 16577880243)) (node (node (lf 35736342732817) (lf 3391869) (lf 35736342732817) (lf 35736342732817)) (node (lf 96114251522628260181950494) (lf 7527172397661583638574) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 8523604047) (lf 141303956300021))) (node (node (node (lf 112709673787531) (lf 70927023841393) (lf 112709673787531) (lf 112709673787531)) (node (lf 4228243471) (lf 6863008529720864587792) (lf 4228243471) (lf 4228243471)) (node (lf 13758980235) (lf 8265042167208377647162) (lf 13758980235) (lf 13758980235)) (lf 8121098345)) (node (node (lf 7674566190327676371080) (lf 3211535) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 6936804533563976614036) (lf 7527172387765978988572) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750363153) (lf 9150593979034708475980) (lf 53331750363153) (lf 53331750363153)) (lf 132507191861423)) (node (node (lf 33537050976269) (lf 3277145) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810909) (lf 8265006130714777223212) (lf 68723570810909) (lf 68723570810909)) (lf 12691900407449987498068) (lf 139104933028021)) (node (node (lf 10805813393) (lf 1008895937332641822) (lf 10805813393) (lf 10805813393)) (node (lf 105015642808479) (lf 1080959575597416494) (lf 105015642808479) (lf 105015642808479)) (lf 53332287299617) (lf 9445854497302006923448)))) (node (node (node (node (lf 1138821) (lf 141304224768245) (lf 1138821) (lf 1138821)) (node (lf 860217) (lf 1008918477656555596) (lf 860217) (lf 860217)) (node (lf 106115691323553) (lf 837768492375031860) (lf 106115691323553) (lf 106115691323553)) (lf 141302345375905)) (node (node (lf 43433863667727) (lf 116061638510497148659695680) (lf 43433863667727) (lf 43433863667727)) (node (lf 12953460911) (lf 8855337954478412857360) (lf 12953460911) (lf 12953460911)) (node (lf 1062970472097464460) (lf 8265069192104676802624) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1126030764565946570)) (node (node (lf 10182981059645553156114) (lf 3195179) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 8120639543) (lf 6863008537417445982238) (lf 8120639543) (lf 8120639543)) (node (lf 132505178579145) (lf 1135030259721961556) (lf 132505178579145) (lf 132505178579145)) (lf 111225898279995991730552880)) (node (node (lf 8117414157133615939724) (lf 3342701) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139101174472861) (lf 9371756733043346669614) (lf 139101174472861) (lf 139101174472861)) (lf 1810643) (lf 113039213253971786519593014))) (node (node (node (lf 1179963994031587335) (lf 9445872513899808129212) (lf 1179963994031587335) (lf 1179963994031587335)) (node (lf 8560118009300832780424) (lf 6862891436130552741904) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 1459212463857270788) (lf 9371810780636921724982) (lf 1459212463857270788) (lf 1459212463857270788)) (lf 1990885)) (node (node (lf 927828394321764490) (lf 141304224686305) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11289920815357227327506) (lf 9150593946049359642640) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 122609573945487) (lf 9298276011418640646208) (lf 122609573945487) (lf 122609573945487)) (lf 132507057823949)) (node (node (lf 117659959279762) (lf 3211583) (lf 117659959279762) (lf 117659959279762)) (node (lf 4228341811) (lf 9150593953745941037086) (lf 4228341811) (lf 4228341811)) (node (lf 133055269986450) (lf 9372081028500401651824) (lf 133055269986450) (lf 133055269986450)) (lf 9445818464106941382832)) (node (node (lf 122606352326799) (lf 3162487) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738356146207) (lf 9150422825756193669166) (lf 35738356146207) (lf 35738356146207)) (lf 6510321693) (lf 9372063017957968232630))) (node (node (node (lf 24740957921293) (lf 140204578889967) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915460010125) (lf 6862972500923845558288) (lf 103915460010125) (lf 103915460010125)) (node (lf 12101532535098593320968) (lf 8855446061760190873654) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 15906676901)) (node (node (lf 114908697059469) (lf 3285391) (lf 114908697059469) (lf 114908697059469)) (node (lf 103915996995749) (lf 9297942725255005323292) (lf 103915996995749) (lf 103915996995749)) (node (lf 62127843434569) (lf 9371954905720602493000) (lf 62127843434569) (lf 62127843434569)) (lf 69826438094895)) (node (node (lf 10671595675) (lf 3359055) (lf 10671595675) (lf 10671595675)) (node (lf 35738222026797) (lf 7084369473998944649260) (lf 35738222026797) (lf 35738222026797)) (lf 1777753) (lf 66528306159669)) (node (node (lf 10625612834976808796176) (lf 3408255) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 140200686117051) (lf 9371846805035894243374) (lf 140200686117051) (lf 140200686117051)) (lf 17114603743) (lf 141303956299961))) (node (node (node (lf 95118293082253) (lf 70927023808609) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015240155279) (lf 7084387473004291375120) (lf 105015240155279) (lf 105015240155279)) (node (lf 1679437) (lf 8265069188806141919290) (lf 1679437) (lf 1679437)) (lf 15638257865)) (node (node (lf 7674638256168252833928) (lf 3457297) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9002857885867424645268) (lf 9371864809538799108124) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 101553310987325458780586000) (lf 9298276018015710412876) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 140203773452463)) (node (node (lf 103914654638235) (lf 3375457) (lf 103914654638235) (lf 103914654638235)) (node (lf 95509714830349899919622172) (lf 9371810775139363586092) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 123709622509769) (lf 1135043461982863540)) (node (node (lf 12953329809) (lf 837765199141748782) (lf 12953329809) (lf 12953329809)) (node (lf 7084410014100092207262) (lf 8855401021365870575662) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 106390194929471084095537184) (lf 17114833147)))) (node (node (node (node (lf 1335435) (lf 141304224719085) (lf 1335435) (lf 1335435)) (node (lf 1515687) (lf 1117005968225271886) (lf 1515687) (lf 1515687)) (node (lf 141300197728417) (lf 9298023803242437673012) (lf 141300197728417) (lf 141300197728417)) (lf 9445746397716005126304)) (node (node (lf 81605370723245044590043146) (lf 141304359002361) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 11879686289) (lf 8855355968876922372112) (lf 11879686289) (lf 11879686289)) (node (lf 61028331806735) (lf 1008911876090396736) (lf 61028331806735) (lf 61028331806735)) (lf 62129722466349)) (node (node (lf 10537312403) (lf 3326251) (lf 10537312403) (lf 10537312403)) (node (lf 1515703) (lf 8265006123018195828766) (lf 1515703) (lf 1515703)) (node (lf 132506252353737) (lf 1144050653250650196) (lf 132506252353737) (lf 132506252353737)) (lf 141303419363537)) (node (node (lf 10551816850933027127310) (lf 3260783) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 7084401006900703232156) (lf 8264961095818015064110) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1827019) (lf 113039213249465437307715638))) (node (node (node (lf 13490069641) (lf 70927023792191) (lf 13490069641) (lf 13490069641)) (node (lf 1342130966160048138) (lf 6420178585559972954128) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 11953940565911115726852) (lf 8855364996966898057270) (lf 11953940565911115726852) (lf 11953940565911115726852)) (lf 1892515)) (node (node (lf 1187857) (lf 141303956119745) (lf 1187857) (lf 1187857)) (node (lf 8929061901273753084066) (lf 9298239956233342550032) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 131405532717199) (lf 8265060189303468556360) (lf 131405532717199) (lf 131405532717199)) (lf 139104127393965)) (node (node (lf 1777813) (lf 3350935) (lf 1777813) (lf 1777813)) (node (lf 103916399648923) (lf 9372062969021915398174) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852433429) (lf 1310752) (lf 7852433429) (lf 7852433429)) (lf 7852679219)) (node (node (lf 12819095695) (lf 3277175) (lf 12819095695) (lf 12819095695)) (node (lf 69823216705567) (lf 7527136368864564609070) (lf 69823216705567) (lf 69823216705567)) (lf 16980353229) (lf 2039929))) (node (node (node (lf 80999653353768227677749252) (lf 9445881521099734106334) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 846773498580074636) (lf 783705505637187600) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 15638143177) (lf 9372026953419035902006) (lf 15638143177) (lf 15638143177)) (lf 7986864231)) (node (node (lf 88520417976457) (lf 3424519) (lf 88520417976457) (lf 88520417976457)) (node (lf 134702322573461) (lf 8855256896282189807644) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843434513) (lf 8265069198701746569292) (lf 62127843434513) (lf 62127843434513)) (lf 110621361578709332567638062)) (node (node (lf 12550660251) (lf 3211601) (lf 12550660251) (lf 12550660251)) (node (lf 68723570860061) (lf 837764094328520748) (lf 68723570860061) (lf 68723570860061)) (lf 53332287348809) (lf 112434676557187077582389300)) (node (node (lf 10805829789) (lf 3277185) (lf 10805829789) (lf 10805829789)) (node (lf 106115691307167) (lf 927837186387722286) (lf 106115691307167) (lf 106115691307167)) (lf 14967038111) (lf 141303956283577))) (node (node (node (lf 6346382602072256233604) (lf 70927023611969) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131404458746023) (lf 8264979093723850162192) (lf 131404458746023) (lf 131404458746023)) (node (lf 7315496973) (lf 8855446063959214129210) (lf 7315496973) (lf 7315496973)) (lf 16175145161)) (node (node (lf 10403094675) (lf 3277077) (lf 10403094675) (lf 10403094675)) (node (lf 12416639155) (lf 9372062967922403770396) (lf 12416639155) (lf 12416639155)) (node (lf 101553901350691461164236816) (lf 1117005965339295822) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 8855513644349823500462)) (node (node (lf 88521223348365) (lf 3514795) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557187757) (lf 8265060173910305767468) (lf 106115557187757) (lf 106115557187757)) (lf 14564384969) (lf 2023543)) (node (node (lf 1351843) (lf 837769597188259894) (lf 1351843) (lf 1351843)) (node (lf 9371806279240076607646) (lf 9150593962542034059310) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 123710025179345) (lf 17114816755)))) (node (node (node (node (lf 1409392645) (lf 141304224522429) (lf 1409392645) (lf 1409392645)) (node (lf 1515685) (lf 1080987066810892384) (lf 1515685) (lf 1515685)) (node (lf 9445602264933595480224) (lf 1080962874132299828) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 876645)) (node (node (lf 96217938927759) (lf 141304358969585) (lf 96217938927759) (lf 96217938927759)) (node (lf 16174686353) (lf 8265069165716397735952) (lf 16174686353) (lf 16174686353)) (node (lf 12322920488879339945998) (lf 9371909865326282195008) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 110016824881924623630434348)) (node (node (lf 810733704834072708) (lf 3277107) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16711622837) (lf 9371810767442782191646) (lf 16711622837) (lf 16711622837)) (node (lf 8265082710607389065360) (lf 9372026971011221946454) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 141303419347121)) (node (node (lf 10551960982613777399822) (lf 3375473) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9298010295745849426076) (lf 7084387489496965791790) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1728667) (lf 140204444672215))) (node (node (node (lf 106507) (lf 115457138711704186634616894) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 9150296708473952649232) (lf 1417261) (lf 1417261)) (node (lf 15503909071) (lf 1116992771199762486) (lf 15503909071) (lf 15503909071)) (lf 1089999768121016482)) (node (node (lf 44531361882121) (lf 9482770506746634698944) (lf 44531361882121) (lf 44531361882121)) (node (lf 1482805) (lf 6420178592157042720796) (lf 1482805) (lf 1482805)) (node (lf 131406606491791) (lf 7896134315027861192776) (lf 131406606491791) (lf 131406606491791)) (lf 9298240007368015970476)) (node (node (lf 1777849) (lf 3547567) (lf 1777849) (lf 1777849)) (node (lf 855787295844221082) (lf 7527055302971760164908) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14564384979) (lf 1704016) (lf 14564384979) (lf 14564384979)) (lf 16443662547)) (node (node (lf 35736342749213) (lf 3424633) (lf 35736342749213) (lf 35736342749213)) (node (lf 96114251527134608856891438) (lf 8855301942174068244526) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 6510338135) (lf 70926621122649))) (node (node (node (lf 81000834017453136196747268) (lf 9445881518900173848766) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1062952877763625100) (lf 9297942718657935556624) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1663051) (lf 8265006138411358617658) (lf 1663051) (lf 1663051)) (lf 1958119)) (node (node (lf 114910844559501) (lf 3260685) (lf 114910844559501) (lf 114910844559501)) (node (lf 103915996881045) (lf 8265006121918684200988) (lf 103915996881045) (lf 103915996881045)) (node (lf 62128917192781) (lf 1080976068271833164) (lf 62128917192781) (lf 62128917192781)) (lf 132507192090799)) (node (node (lf 1286173) (lf 3359063) (lf 1286173) (lf 1286173)) (node (lf 68723839311917) (lf 7527136367765052981292) (lf 68723839311917) (lf 68723839311917)) (lf 66526426865737) (lf 112434676557187076642734132)) (node (node (lf 15100813471) (lf 1008895936393117712) (lf 15100813471) (lf 15100813471)) (node (lf 140200551866551) (lf 9298086850338686091310) (lf 140200551866551) (lf 140200551866551)) (lf 1843297) (lf 9445854497302812360920))) (node (node (node (lf 7527046286980775231620) (lf 70926889525345) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1071961176731410598) (lf 7600923328666862616592) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 130306960662733) (lf 8265042170506912530496) (lf 130306960662733) (lf 130306960662733)) (lf 7449976939)) (node (node (lf 1466515) (lf 3359007) (lf 1466515) (lf 1466515)) (node (lf 12819292339) (lf 6862972508620426952734) (lf 12819292339) (lf 12819292339)) (node (lf 114912858316945) (lf 9150666037728258162766) (lf 114912858316945) (lf 114912858316945)) (lf 1974385)) (node (node (lf 121506840682637) (lf 3228003) (lf 121506840682637) (lf 121506840682637)) (node (lf 103916399665309) (lf 8855364991469339918380) (lf 103916399665309) (lf 103916399665309)) (lf 16711950553) (lf 69827109511255)) (node (node (lf 12148056197) (lf 1080963977066709046) (lf 12148056197) (lf 12148056197)) (node (lf 70922862583841) (lf 9298239972726016966702) (lf 70922862583841) (lf 70922862583841)) (lf 141302345474265) (lf 2072701))))))
set_option maxRecDepth 524288 in
private def p486340 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14b60ac852d0b4d03ae075822501cd1afe361862d0d7d1016008801500ed08262028209080d1ece052801a8f5f010c00d42b585fe0ad238bc7af0c6a1eca379c7170de5198e3318d489c93191423b8e489d63118c2ec85a69d5f04c409a84189d5b164c2c6885d0cba216a755c7410ed93aa6110822704b107ee0fd810302a60aea73ecd391cfa0ae2753c8711a5a21dc6904871911221c46924c1f811602245ed4c1d983e222c60e4ea5939a23fa03fc07f1a613a8e48c89c312493a8630f8e9f807e08ea74ec8371d370bcc3c7453f8a7e1cfc2974e99852a108a687c8811a1d0f361e68d3c9b7b36f435c4e97820604142d3476b8ed61dcc18f87e69d2b07ec3a0863e9193025447388c9121e08da749c8d512453a462b18e8f928627144b1440d881a34f2426c84d1a893a363da8940935326d44d44e8b9cd21d6a232c46508c61bca744c6f31a8937d66fa89189d0f235448b4e858c9a208c171876c9d033a046274e83889a3892740c7a11a4139fe2e78e2a9cfb0f7c15d4e7b921e39e64e289929cef16dc3b54e7583f634e2717ce2f1a7139ce2498d649ce327144974e6f8aa230f26f0c8351a49197e32f8d4482e305c469847e39a7a378469c47df8fbe08ac3f14e6592aa0afc7324e6d9192258c2b640af815e34ca735c7551cd3251c4cc89aa81f303e469c4e67843211742234df18b6218442cb848c8e5b07ec3a08df08e4f1cb411387269c2b38544bd4e6585561ed646389188e8f1d1c3da41a5834a34da731c9431192258c2b44e618cbe1c4434286f49cbf26bc4e189409cbb26d448e4183830634c2474c8e91cb726644994e598006395e340824304753956001868104860cb46f28e539c9e08ea728cde31361233e46789129c9f24744da89108a9315246994e4d848a08da6d4c6831b5115263318549097611220bcc1791a6d36360fd8d8c9c970cb411d4e49848a1a72723c0050e6e0b0c1554e458d02390e122823a9c8334e41808de09c7b38f41cd4e339c661d5a71fc6ff0bbe13da71ec39902be08fc02e4e3b84d208f271cc2e310361dba168c1fb01f21d1c16882b89c6f1cec3e387ac9c6b09ac36a4e338abe1d72718c0f903f60b4415d83370672169a717c0431b2138b625e84488197032c6994e2b8b621842714c80504861a82713c5e90ad5389629886470859388e39a87bb0f1903ee39a8dc3136223244be80fa9b871cd46e14e2182be05e402e82471a75387e381867f0da138760018e1b8d0608da470c96d11c122fe3418241046d207640e8417117d38663408003046e1a7470bc90d1c2b270c4c34e138bca25a638384ec91a7234c4b44daf9b5e25ea708c8bf1a9523064608d4a9c1f010c065817700f103ee3218dec81ef03ec07b85a69b2307ec6c847138e26350a3e5c7cb1a8138364e188e49c171eec39a856912c2258c46388c9135e269c3c6861d0eb521364268d3c9c1334ec1688d38826f04dc6a04e0791aa25aa285c50b01d938163c68df30db523ae475896d1335380e3a38d389c03190c6fe4dff8e2e34fa6fec69d0d3208fc3ff83a09b930cb46e44ddf83f603e46ef4dfb864e08f23dac3010f6937e62f3856c9bef1ed46a44dc9800a37226fac9c3134937ce4d989b51329372639b8dc89be303e416883310575374e32e8dd29bdf142c69f4ded8d0218a26f5c805111d37a639a86431bcf23244be86289bcb001439c82ae9bc7271448d4de181f207ec16883310569377e3a382bc9bbb23646edc9c3121937661358b3c9baf0cb46d44dd591a623aa6e9c8550df9374616081109b9f090402d4dcd81e60b0419482ac9b970ca41544dc985860ab26e3c29701d137164e288e69b871eec3c94dc1847e08da6dfc5e50f7a158a6dec6390ed536ee4e2890e9b6b18841d0839d057e0c9c1988db49b73188408ac32d0559043e08a8005021d104e2098d368f9b1f346a44db78d0a1c4435d4db5855a34e26d9c2c5022136c614f80e89b5f270c4aa4dad9b5a36bc67d8887191d36be442888b192536b667f8cf9111232426d5c2b51a7136a6120823a9b4f369c6a243f587ea34f26d3c6850e221be26d2c76b1a8d18363068d368287050c69a4da3859a0b541174da187fa200c1b64d9f865e0aba6cec44b0926366e29c84429b3300846bb84771b2f252c02f88e391aa238a6cac65d09621c4c37b471d8c9a1c7440b86ba9b2705840864d9181f2006a6c7c71d1a8536363a3863e9b17112c33180211aee350c6c48d470c8e357a6c4c73b0c9a18fa6c3c01d005210cc2998d349b0b18742194d83804614cc2194d818582042a6bfc6830c511e463c886250f2935f66a1881d1a7535ee25e865f088935e632a86571a8a12f42224d77804211dc32284309aeb187431186a09ae7188431386a09ae30b5c07c82b89adf0bfc07f812e9adb1cd407880ff01ea34e469a82c505e60aaa6b5c6470a6211cc2164d698d0609a419582410469359e33f87031a99033e06785229acb1a0c13486da9ac71cdc3144d618896114421685311a81357e22584511a8214c42194d5d895602c26adc42d086214cc00e8d3502ee01da6acc3fb032a0f0a6abc0d3034e02ba6aac327065234e418280ff0579354e134832b04690186123816700bb017400180608133065404bc097000e02626a8c46f08ee148c6a7c0cf1a61353632284710d31) (ReplayFast.packedGroup 6 0x130c6d845098a1234fa06bcd3701ae34c2070cd3f01c234da282c5051a7d01ce0398d3080cb0194698451b8a3634fa06ecd371a7e03746984d4f9a66353c69f40d99a62036469f406780ce34c204ec09d1a650fc61f88d3c87ef0fdc69e418f809a0d2c0de818e868b0d2c1d1834486930e8c1518348867f0a8c1d1834b067d0646083804d069606420c6c34b020e06f40c6434387460d2c15183428d1f1a44362868e8ddb1bb46a246e38dc6351225bcd45096e34ca25fcd45097e34ca259c4b31a891bc63788d44815702ac69946e78dce351225cc4b91a89130604186c509861302050c0a11a65029e0538d328147028c69944a99a8a12a469f44bd9a8a12f469944a59a66129469f44a1894234fa255cd3f095634ca253c4a71a7d12ee25d8d32895f34fc2578d32816302c469942bd857a34e215bc2b71a710fce1f98d3c9b4f352c6d38d428deb1bd46a246f98df2351237ec6fd1a891bee37d8d44816702cc69947178e2e352209bc1371a691e6e3cd8d488f431e846a447a98f5235221f5c3eb1a790c363bb83a305460c32158c2b11a710f261e48d3c87bf0f7c69e42b3856634e217dcd4905f634f217cc2f91a790bfe69e82ff1a710c266a483091a790f9e1f38d3c87bb0f7469e43e987d234f21e8c3d11a7922ee45d8d4a9af735146bd8d32819334cc0648d30835b34f469b81ad1a6512d625a8d3284f734f46a2827b1a6512c66a28d33096234fa173c2a30696041c17342ed820e1d3415182ec828f06f42a78107028d0bae151834b0e9a041c1754257809a0d2c12b44119a96104469e47259a961c9469f471f9a961c7c6a1440f9a6e103c69e44159a76105469b42739a8a09cc69940d19a6e034469942719a7a09c46a247199a8a1c6469f47219a861c8469f40db9a6e036c69840e39a6e038c69f40d59a7e035469940cd9a62033469940df9a62037c69f426f9a7a09bc69948bd917a352a3b6c76d1a8d1dce3b98d468eeb1dd46a3476f8ede351a6dbcd4b1a8a36dc6a1439d873a34ea1cdc39b1a750e661cc8d3a8d771aec6a146c18d82350a6dacd3b1b6a34f2355c6ab1a851a9e3538d428d6f1adc6a14dc78106130c0268dc680df01bc69842499a76092469842519a7609446a1424b9a86092c69d424d9a860934698424f9a76093c69842539a62094c6a1425584aa350a12cc691069609623b1c7631a8d0b3e69c82cf1a750b5e69c8d3505ae351a169cd3b1a8e0b4c69c4da39a8e368c69c42cb9a6a0b2c69c42e985461d341a582e887030e0469d4391872234ea1c9c3931a750e261c48d3a85df0d2c083874d05dd0dfe1bf8d3a85c7351c69d82e31a690b6669a82d91a750b7e69d82df1a690df61be8d3a8237046c69a41d783ae34da0f4c1e91a6d06960d28d3c82ef34dc69a81771a6104c669a81311a6d032e69b80cb1a61079e0f38d3682fb34ec698817d1a6d05e669d81791a69050e69b81431a81181669f86051a6d183e6a58d370c1e34fa305cd371a7e182c6a040d39a6e34cc0698d3e9aaf34dc6998d571a7d1f962a7874d0eee1f92329c74d0d22194a22ec54f09861172292c5251a7d160e2c18d408cb319646a4465d9a8a19746a446618cc2351239dcd470e763522182c3051a91380e7018d4890ab352469e88551a8915362a68d48861734f41858d488f97351c3e58d488a87150c6a043379a760cdc69c42c99a760b2469c42f785ee34e2180cd491a7a0c0469c43319a7634e41988d3c9c13382469a40f981f234d26b7cd3d1ade34e237bc6f71a891ae635c8d428d7f1afc6a146bd8d7a350a291c5231a7d033e6998d31019e34fa6a8cd331aa234fa290c5211a7d356e6988d5b1a6d1a963528d428d5b1ab46a146a98d52350a27ec4fd1a7d13ee27d8d3e89ff13fc69f44f989f234fa289c5131a7d145628a8d3e8d5f1abc6a144859a6212146a1447f9a8611fc69f44799a7e11e46a146b58d6a350a359c6b31a8514462888d3e891b013434884c309191246026869109861242036c06d1a6111f66a1847d1a6111ee698847b1a7d121e34884c3090d120e6a18d31090634fa287c50f1a7d14362868d3e84bf1a44026834b04bd097602686910696097242fc8630d8a1ddc1d1885e9b2b350c6998d491a7e36546a24d559aaa352215dc74100260044193832b05760b4c69d4ee18cae3b7e41d8d649dbb196c2234edb840609fa17ec65710761b4a17ac2fd05ea08ba76cc261015b02b46994ed781e60b1447d8ec902253b5618982ee91f703cc39b82c50555150e2a18d4891ab235447d4ed3857e0b1415c4ed180120442182c3051a713b3e5828b07110a2c22766c3eb10b616940dd48b99172352a765c04104793b263da88f0867b34e419e8d3c85730ae469c4ec78cae387a4b4c47112d13b1635787309c6f38dc6a443a1874234ea761c12703e938a63408e289d830c1c17c822e9d7f19fc38086989beb1cdc07982c50eba37d415647ad8f5a35221e7c3cf1a791eae3d58d489d7b19fc38088050d351ec63d88d489d7712a422e4eb98d0208d275bc2bb1a713ad632b8d7e9d671ce431446f39a8a1bcc6a543e187c234f271ac3f9077d0f2e1e58d3c9c3b0bdc181822e91971a0432b87031c690e7e1cf8d3a90a335244288d3c918f25ec4bf88c7119625044888e1d08651b0e33986770d79095669d82551a61)) (q (ReplayFast.packedGroup 6 0x35244228d4a909f35144278d48808b0114698404b809634ca024c0491a65011e0238d30867334ec19c8d38867734f419d8d38866734f41998d3a866b34f419a8d3a8dcb1b946a246ef8dde35121f6c3ed1a790f8e1f18d3c814b029469940a9815234ca3d3c7a71a911e7e3cf8d488ae315c46a045738ae635022b7c56f1a8114f629e8d408fd3153c3a688630fd11f8643187770e9a1f823f3c8630eee153c3f348a19142352a455c8ab1a9522ce4598d4a8f471e8c6a447a58f4a35223cec79d1a911f7e2a7874d0eee218c3ef45798af235023ccc7991a9115ee2bd8d408aeb15d46a04d719a7234d46b88d468e7b1cf46a3473f8e7e351a3b3c7671a8d1f466a087d11a911f3e6a487cf1a950b7669a82dd1a8d0b6e69d82db1a8d0b366a382cd1a711f5e6a387d71a951f6e6a387db1a810b866a382e11a750b966a382e51a690b5669c82d51a8d00b60168d34805700ac698427f87461b1413f427d8746020c13e472f90c61b14261872e850b1b1404183a305090a06362808305010a0e36283a301060a0a0bdcd3502f634da0b6cd3702da34c20b5cd3702d634d20b8c1711a6905ce69a81731a75061669a81851a6105be69d816f1a6d0e0e1c18d3a830334ec0c08d3682ff34dc0bf8d30831334ec0c48d30830f34d40c38d3a82eb34ec0ba8d308233046469a406380c634c244bc8971a9522be4578d4a913322646a548119a7620446a5482d90c61d341a5882c901f352c4078d469027351c4098d429043350c4108d468ec31d846a34387870e34ea40dcd3b1a96206c6a348259a8e209469d48279a76209c6a14395872a34ea411cd3b1a86208c6a348159a7620546a14385870a34ea040c0811a6101f603e8d3080ef01dc698407b80f634c238ecd471a96350c38e8d3e820b041469c4103820634e207ac0f51a6903fe07f8d38872f0e5c69d47718ee2351a08fc11f1a6906ee0de8083074606ea0c5c107009a06f40c5457d8afa35022bfc57f1a8104e609c8d36826b04d469a413f827e350209dcd37027635022c0c5811a8115de2bb8d40823b047469a4117822e34d2181c3031a710c1e1838d3c84f3351413c8d3284ef34f413b8d448fa7352c3e98d468fb335043ec8d468f93351c3e48d48828334d40a08d36828b34dc0a28d40804b0094698413d827a3502099c1331a69009e0138d3488a7114c69f45018a0234fa28cc5191a7d115e22b8d4088b7350422d8d3e8a2f145c69f4d879a86351c6c48d488e8b1d146a447438e8635223a4c7491a711d2e3a58d388e83351c3a08d388dc31b846a246a38d46350a358c6b11a851ca643186c50d221ca2393c8630d22130c36287268e63218c26186910e61140e2818d3e8a0f141c69f471b9a861c6c69f47658eca351a3b4c7691a8d192e3258d468ca319446a3464d9a8e19346a146498c92350a327c64f1a8501e603c8d30830734d40c18d3a80e301c469844819a7e1204698406980d234c203ac0751a61357e6c38d30805334d40148d3080d701ac69840439a66010c69847159a8a1c546a1484d909a352a251cd45094634fa36fc6df1a891b7636e8d448e2735143898d3e8a8b15146a0445988b2350222ac4551a7d11466af8d3e868f35042288d3e850f0e8c04186c5050d0a8e151834b068d0d06151834b07460d026bccd791a6509d669e82751a6535766998d5d1a7d1cae34886c509861caa12dc04d0d22096a414c8630d221d34414482b90c60d2c3a6869110551bae3758d448dd31ba46a2468d8d1a3512344c6891a851a1e3438d428d171a2c6a246859a8a1a146a14d619ac234fa6c5cd3f1b163522211c863069606f421143d387a634f21c6c38d1a750dde1bb8d3a8843218c0de83a3084122d645a8d4a916f22dc6a5438b871634ea1bac3751a750f6e1ed8d3c8837218c1d1834b083507760ee8d3683cb079469b43d587aa34f2453c8a71a95228e4518d4a86f70dec69d4419837a0e8c1a58418883b218c0de83a30696107220fc86307460d2c0de841e871f0e3c69d41f383e634da0f6c1ed1a6d102e69d8d37081634f21bcc3791a750f5e1eb8d3c913b22746a548b19162352a456c8ad1a950f661ec8d3c83eb07d469b45278a4e34fa28ec51d1a7d147e28f8d3e9187230c6a548499a9635144248d48903f352c40f8d3a913f227c6a5460d9a9618346a048a99152352a20bcd4b1a6e105c69d47239a961c8c69f47c79a9635243e38d46902f352c6a188171a8d1f566a58d410faa351a40ccd4b1032351a3eecd4b0fba3502425cd3d1a96212c6a447cd9a961f346a047119a9635143888d428827352c2098d3c881b352c2068d3a9afb35f46a54d8f9a96363c69f4dff9a9637fc6a246099a9635043048d3e87df0fbc69e40b5816a34ca429cd4510a635220d5c1ab1a6d06e669e81b91a6517ee69b85fb1a7d06be69b81af1a6515062a08d40895b35142568d3e8bf3352c2fc8d3e8bef35042fb8d3e891701342618691091520c6431874d06961a44418482f90c61a441a5882e891f0134348848e89130134261848883d707ac69b409f813e34ca0f0c1e11a6d076e0ed8d3683df07bc69b41f183e234da072c083009a06f407240ed837a130c04180ec81df013426181bd01dd03ae0de804d0986020c07540e78106130c02681bd01cd03a604184c3009a03a26d8c083009a) (ReplayFast.packedGroup 6 0x2d9c0f881371de6058402e81d511b6271448245c38d5e27a477986af0b862d842698b69053e00d4077813a90c716dc24645c39de22d8c2d485df03ce2dac35780b708de27a424984631dea3b5405080a31db62be459e801d0912122c2dc85b715862db443181c1029221ec3a886ff0d4a10ec38885c31b0d3b5601a80e71b623b5277ac6af13d23bce033806d00353bc62ef81e71cfa160a76dc09d00353b3673e8e8083cf1abc01a8ecd0afe16045b38b5d09ca2da414f8edb03ce03bc0384edb9d9a15fc5b3858116ba13945b486af053e13345b08ac30276351e01a81c101da351a766ce7d16ca3b345ae855316c53b3635780351d5f19e422e4e7d8d5e00d42858b611cfa2d9c26684d316ba2da433b845d0aed39f62b985b10b96184c0f846af94861abc2858b6109aa134426b874d96ce2d745b48edb0ae51abe5218b650e9a2d9c27384d509d62d745b08b6908c639f42c08b631d5e1abc06080bb091216e40fa80ab1d9a06b2757c4bd0dc602f47578d368d5f290c3a68b6709aa2d842738b5d09d62da421d8b651cfa2d8c2c08b6b08c627a477884850d5e1ac43528b6d0c7e21ec3a8873f0e7a1cec45e87830bb23ac45a784c110c201240da83e901593bc6231846f090e191433f858d0b721a74260898b008626d403b8945003a10c2776c46309111d363a68a431dda2d8426884d716ba3b6c5b44eef8cee1172776c74d0b62173430981310e9a14cc5b14eeb8e7e1c223a6c5b1148615f42bf8b5d09a213a45b08b690b9a1d34774c61702753b9e31a8da49dcb137c2be8b669dc72d7c76d8b6909be138c5b38a431d5607c276dc67712f300e422e45ef91662d8c2af8b6a8a17142c226843916b9142e285857316cd142e2858a4309ce15dc5ae450b8ba63b6c01a85ef0bce2d9c30985b30b6216d47548b63053e142c077809d00fe14cc01445ef9db600d42bb857316ba2d9c26c84e516be2da414f850b01de02840388af903822b0a2e1c5c30cae00fc134868300b6066c46c8903138624fc4c889790da220d42f74edb8a8a10e45ae81f11cc22d9a76acb6716d2137c5af84eb1486118c2728b5d006e3b5422e867908722dac2ac8b649dab2da45b384df16be13945ae858102862dac5b18537110a230c2db8487102d3b361348b3c9d8b25b44c64ec3902e22ea261c67109853b062f6897313822534227470d89f613f438684f916ba2d9c23185a70e7e2d8c2ad8ebb8a6e04da757c53702851c365b48b670fe21fdc5b6887f1c211c2639e85a684171c24105870c9d5b03d401487ae9d572da45af8ea90992136c2d98b6116ba1734309857c8df71f0c4b989c1137d1be637d86330df13aa65b48b5f16da1a4c35f4e9996c610945af4e978aaa2d8a74acb5d0abe2d8a740cb651cfb15445b14e618ab62d8a71ecb690c6618ac425879d0e0a1c045b586bd110a1c9627d8b66811b197c24b808d0cbe125c332866316de20d4367872505022cf2046c65f0cca023452185150a3638765af8b5d084a2d8a046c08d01162cf457c8293050a0fb26dec153070e16ec0c64d4781422be269ec983086234e64b689489a6f2dac5b28b6f0efe197439d87aa90c72dac5b18b6d0ea2193435d87778c7236923a6cb6b16ca2d8c45788a516da2dbc3a8877f0e761eac3158da48d8b0a6414a88c28577351c15d8d3887471b141d18eda86973b0c69b42f59a7a0bd469c410786961d340838ed4837b387469c408390c606f43bb80831d9907ee0fd8d38856b34f415a8d389a8339f469e453f9a8e14fc6a04d4590c60e8c7564d439a8e36f46a146c38d86350a69ac863037a0d2c74c46918d220d2c7544d3386960e8c7578d349a633b0469e44c390c6130c76247b38f6634ca3d7cd330f5e34c269fcd471d5634e2202c4051a61153e6a2854f1d751bce3798d3e9a7738f469d4d499d02352271bcd391d2a351a6c6cd391b1a352207bc0f71a69352e6a38e371a9538c669a8d3b1c6234e2720cd3b1a6a34f47208d4885a334d469c8d4905a234ea396cd351a7634e46a3872d1a7938be6a28d431cc2352a716cd331a6a38bc6984df19a8a38b469945498a9235223b5c77710c6351c2a7876a809b153c02686910986218c6f8446588ca351273fc8630a9e130c73f4e859d2e34e2715c54f10c6130c7154e779cee351a3a3cd491a7a1d1c69c4e399a6a34ec6a58e391a8d399e69a8d3b1a8e3a146a14e218986153c7334e0f9a6a388469b450b837a020c2854ddf9a6a34e46ef8d48903b352c69d8d43103a34da6c8cd351b2234e2700cd371a6a34c47078d329ba734f46a48dd31a8937f66fe8d3a9b13380469d47e39a761f8c69a461b8a9e06f443184c30c35077e0ef8d3683b3076469b41e383c634da0d4cd37035234f20dbcd3d036e34ca0d3cd37034e34ca30bc863098606f430b46118a9e218c26186108c2b218c0de854f0c2918660de854f10c6130c30c485b90c61ddc1d1885a8c27153c0de84c30c25180e69f86031a95181e6a586071a6d18066a086011a6d17fe6a085ff1a9517f66a085fd1a7d22964528d4a9137226c6a5485990c61b141d1877710b1218636283a30eee218242ec8630d8a0e8c42e485790c61b143bb885687cb0f9469e41b1836234ca0d9c1b31a7906d669e81b51a6506860d08d36834734dc0d18d32908f352c4238d3c908b))) (q (q (ReplayFast.packedGroup 6 0x4945b08b6f018e1b245b48d8f0a1e146c04086cb0d9a206c1c981e70c862d344c3874f0933270c4bd862888bf063c0c6811900f508461088af884f304945b08b6f018e1b245b486cf167a0a4c33b81a516ce21a443788350e522db45b586a313d2160419287e91b0e2d8c3d186ec818f06945b38b6f024a2d8401a89e9018e21cc434886f16d22db45b5850f0a3619dc521808104f2160419281d70fd21f9c57c87610eca1974045863f0dbe02ca13cc5e90b01031e0d28b67006a37fc46082790a22290c2c080c7038a2be40948e80818f00d40d282790a22290c6ff8e11024a1be45b78b61018e075c57c808b04f608461db8b550fea0e1c105c1530689031e01a81a504f237fc5b4851114860a2c70885b716ce04945b08b6f0b8e2b0c2d785f112de25d44e689a3129e23bc4d0820b0e1e0844063848f08be126213cc1a5006a37fc0928b6916ce2d845b785c716be148c2d5827901ba17c44ba89a3134211dc1054279824a00d46ff81a50a4600dc37c829111822dbc24e8ac304f2053c0a98af916aa0edc13d8581064a03940a38170893b069401a8dff16ce2dbc09281c115f2049c0948b4f16ca1e2c32e8e890c7237da13cc125006a37fc0d28523006e1be414888c10cf205444f4849d15f21604192814702360464100822f04ee065413c449d824a00d46ff81a50a461be45af8b6116de171c04f849d12ee274426281bb0bae197c22445ef81ea006a262c12516c2171c1f088410fda2d5224ec46112a212620d2c12516c22dbc2e38035034a183c2fc85ef0a1a145c28c8b5f1d522da4521808108c222ac364828b16d61be4333870f133e27344a789cb093a022c57c814f03760f9c26288428bdf00d40d2860916de04945b08b5d0e4a1b242f78b68834b00d40d28b690a26145c70e495f8c2a07a23e1c1250cc61102040ca4301022d7a3a6c3250fd106965b7812516c200d436481a50a1a1c9609285c38cbe11121d8c1250cbe11020d2c1250dfe2d845b786c910ce2db42d9886d16d600d45af8b631c3a146433c857b064a1f9c32e8e890fe61a1441784770a66067e0c1807c82a318ac3168e88824b00d40a88b69024a067c5b7887316ce13ec2808e1c833f0694092815116d200d42ec87ef033e170c5b388850e9a2dac18c87a110ae216c3f084b10de20fac33c8b3d15f2387404484ff14850696092815116d200d45b68ea910fe1c920cfcb4f0bb22d8c092815116d200d43f785c316ce22145b5874d034a217442d86f10f3e2cf45b283b1077215445aa8af902ae067c09d41a5824a1fbc2e181a50f8638742db88290d651f0e5b18531024a05445b48b67110a1c362c08b6a834b04940a88b690fde170c5b3888516d617645b189e9034a1abc38088571c7a1e7c31f8b650d5215442c08e1c834b18e43e18ac30fde1764092815116d200d44428b6b0f32215c378895f09fe16dc3868a43105a0ccc0e481a507dd257e0a8803516be387435e850508ee01f23e1c7ef169e2d8c09285bb0b862d9c3a6882d070e0e4c5aa8b4d054a14dc3f1474d824a05445b4888516d61fbc2ec8b6313d21d943b086af10ae1e7c3e586ed8aa22d92357c6ed0dd218fa2e1cb63006a13ec2808b5f084a2d7229dc2a51699067e42e81bb09610206561805100fb01f40078080824b2d8c0928b5d033e054401a855b0abe2d9c2e18b6a824b067c0a880350a0213e42828b671d52290c5b185510aba2d945b585f513d214d43b38761103604ac5a681250a7517d609481310b7f071457c419f82a22da401a860916ce067c27c85050aee16045af8a4316ca2dac2d585bf0cce17b44b989c1137e17d45a786af027517d618787830f85067e01a86090bea067c37dc5430b05067e0cf8b65006a18245b3813b02522be40e28a4309fe38720cfc0350c1205442fa88c111861fbc2ec8b6b02762d9c2df8783169e1abc52184ff16be16ac2f6896f139a23fc09b812715f207045618dbd033e065443084b0833f049c57c8b55029a21341f48dd9033d1abe0e2812715f117d63ea85f39d762d8a2e2c9850c51170e27d88ab1d5116162fa85850be514ee16082b88a530b145a6450b8df617b2262c781169d079e5b58b670dfe00d45b7886f1b1e22f433f86430ffe1a6a0a8c0350a062d7427e8e98806b05445af8035098a2d747718ee50afa050c2c08b6916ce2d8c33b84e114860a7c29b84710c9a079c39788170a15079e01a852916c205442628b5d1dc6050c5b1853716be079c7728b690b021b8c69b44c5806a05445af84d909ba1312294c03502a22d7c26384cb098b2d9c0f88a42806b00d42628b66806b05445af89e90bce131c27084df09b217ac5b08a4316d22d7401a829f0b0203bc0768d4716c62b0c0348edb022e14dc23888170c9a142e6d286390d8113160a88e1d02a23aac01c8eef0af9079e0a88b5f0a162d8426384c9098a1d320a8ce7d16ca079c09081510b8a2be20a8ce7d16ca170c0a88b6716c614a42bf8b6b0afa2d7433486af03e216c40f38123169e0c3c3c187170a76173c4af8617139a26f43e1415183ce1abc74b8ecd0b7201c40a8818b022d3b3656181c102422be274bc13b0b87170c7668b668b87079c73e8b650d5e00d42d881f10c26173c5b780f50246051c5a783250f161c5a0f3ce7d16ca079c5b58e970d5e02dc23789e90b86) (ReplayFast.packedGroup 6 0x311c275845e8937212c62688a90526312c39587eb107e273c4e489c705462032232c0c508c630cc270845f94d6113e01b845c87bb076c2e684c10b2211a423186111866212c45588b31bee312c623862f07771a4c35c430f861e179c62285cd0c261644260428b887610e425d828b061e076c2f38c45036e04bc30c80f50f9e00e40a3430f876217ac2be8c44851710e425e80c5096a10ec225830f07621c141068c4704de034414c828b14d62d4402180531866013c24485b915a90ec63e6884b0e2d0c3e0d681db0f6e0c3c137820d026235bc3e388fb0a6a248c7038568861f06b41458049013a010c535830f10961794382820d188a311c73f82991866014c5a8430f8e8e37dc1fa83f70e860a8c205428b835a02b4068820d109609e620983f4841b1c143978c4683b71ec438b8c490e761efc42540c58cf219dc38b8c470e0a212a061c68304d20cbc11e40a58d0a1a1c42e408196c602940618b67010203145b5855d0aed031604080c316ce0294018808d0f3e15d433c85e902721f9a040c0c316ce02945b18b650aa21c3401a80a516c6030c5b38b650aa200c404689e9110a21ec5b48b6d027604dc287851b0fde14dc5218081038a16ec6de8af916aa17740938121029e03145a7818d0e760e4c29d82bc81870294061857c818b00c4046885b0f060fac5a740c3814a00d428685171d5216cc28c8081011a173c4af8030814b00c40468125014a030c5b583250af21e7c3f3866d0889030e0528b5d16c600c42af857316ce221470e8b6916ba2d8c2af813b0f6e00d4289851516ce160c52181290b7d00c604680311136225c5b38b6b018a030a0d2c6291c2a1a82061c12501862d840ed8973138226fc0d28b4f1b3a04ac5b241db824a00d4046803111362d845b385c10bda16a45b141a5811a00c444b8b6b061e22645b486670be61f12061c035018500c601a81a50062030e1a38b5c806300d40d2860916ce04945b085c116da16b42f689731382253406188c316d619a40ed8a430062113a0edc0350a2a3a620d2c0c316d6023401a81a516ce2294754850d1d2906960618b6b018b15745b140c3811a22845b380c316ba160474080c316ba00d404688a1113e3aa42c08325007214445218b67018a051c2fa40c581862d7401a808d1142227c75485810cf20c943cf87e516da2da42888a4305162d9c2d6812516c217042f8896f12e225d44e689c91346253c4e388ef018a04a40fa40c5806a290c0928b6102be075c57c808b015e126c062803b0b123664405414b80be04666ee823681872d8c04688a116ce156c75d87d4814b0494221408d823202945ae81a516ce04945b08b6f0b8e00d40618b6b0cd215840468b630b52142c1068ec0811b2dbc0928b61006a069406188c11bfe1b3c59e80a516ce2dac0468781169e20ec1f38af9038a290c28a8e1c818702945ae812516c2030c6ce8b64818702945ae81a502962d9a046c0a5034a2dbc0928b61006a030c0ed8525023237fc13c883b035a02342224279806a06945b3812516c22dbc2e380c303ae2b0c2d780a5023217c44b989c1137e2d7413c8b6b0cd215840a187c10a6e2d8a13cc0a516ba06945b38e610f9904660528b5d034a2d9c5b7886f04f22dac0a587c2818702945ae81a516ce2dbc06187c307620464437814b16d50ec657c812516c200d459e808f01a602ca08cc0a501861f0c0d28b6f024a2d8401a811916d214944608e110a3a1b2406e87a30b6e1bcc232848f0d09046613083b1018602940d28b6f024a2d8401a86ff1bfe363c36581190a3e07d423783bb07e20c9c11a8917126e263c34e869f0c861ffc3e388bc877702943e18b5d034a2d9c3d2830107ba2dac45e8b550ac20cb40a1881b072614a21d8c0a501861f0c57c8b6f0776117a061caf9014a2dbc061883b07760ec422fc12b169d030e13c8af9024a2d8422f81191486022c059827908be04640618a42823300d408c80dc88bf09e40528b5d034a2d9c01a83b11bfe052c4604279814a2d740d28b6716de21bc41a8b6b0762052e730857882332dbc0928b61006a1b245b485151b1e11dc5af40c395f202945ae81a516ce04945b08b6f006a022c13d8835018639842c240c3806a049405281a5016e14945b78b61011609ec41a8d8f0d961bfc5ae803104c2171c4b78975139a268c47f88ef0336030c0a580c7846e245c49b898f1c9102960d28b67024a2d845b785c7006a031c3648b690a1e146c5af8a43010216ac13c80a5107604642f881d712de2be44e6808b11fe0672108ce87046d04665b780c7014a20ec01a812516c21b245b4851b14861b3c59e81a516ce071457c83e7169e1e2c0948b64814b06945b38035024a2d845b780c70d922da428d8a43014a04640e28af9036e02340f3c129089104660528279034a2d9c01a812516c22dbc06386c916d2143c5af85ab0a36020452185c70be2075c4b78af9139a022c47f89cb0336162c41f40a5807200d40928b6116de031c3648b6904f2363c287851b0102290c3678b3d052606945b380a511521f343e787c716da202408c81d715f20eec1d18b4e823327a40e2814715f2046408b818301721eca052c035024a2d845b780c70d922da413c850f0a3602043678b3d0526069445e85bb0422053c0eb81e708be0a0c05241e7834a09e445e8b6b006a)) (q (ReplayFast.packedGroup 6 0x21743e388a3112e14c41cd811d003601e405c89dc823710ec21c811b1cea380c6b880f91bbe37dc3d882b90ff619e418f85af0fd2212c29d811d1b2116be08d84390876380c14445ad9bb625022d5c0291c5a364423584c0869b11cc1a6417b934e27144ea416b853a1cba08bc4390a02141425081f5022e05ec0b585a98a5e169a2c5c717064a16122c4c52f0b7a169a2bac5311935046e08d843b087203d40978131026a04dc2ed85e9080215d42c283e507b616241968c5e8b13186428045858e2e37dc33c87e90e7515d620085e90bb60ca420e8575037612ac25e86191072317c65387fb068515d62f4859502ae185462f411b823604da2afc6ff0da90c3e1308327047e08d2174c6470eb5046e2ba830f087210ec26f84c501ea04bc2af884b1bee18e4317832d036604c43e782a30586161462e8c0f02360ba40fe8ad906ba2d5a2c2c8ad116a22dc63985e709f21ae44048c748abf10e407a8131025e15d43e7830f0876137c16184c50652157c1fd8c5d114622b445a88b71a6637dc639821d052a18e431785e705d21aec27c8c1118261a4c6064575861e10e421d84df058613143d887170c7a1764425832901ea04bc09883fb0abe15d425581bb02aa006c08e8c0e8aeb179c63988a718b9157e0ab8342861f10e421d853109bd031621d8439061e031426f453b82b60d12294c4710e0630d2285c4631dda03dc014801a89bf1cec3e387b083b72484088814192da23e2062c1410072076c06284df1c06142c09b855108ba156433c8c3e8a2b2334006450b8896102226fc141061e076c062843b087237dc3d885d91092212c44f85810aa230f426f84eb186229a423184c104d2028c5c944e18982029a0a0c141089613842048e0289c300e40ed843b08721ec433c845d0b01131642287431bed12766be86b8893711ac25d80490b4d101e2608048828300e4187814103b610ec21c84070b9a15f422e85310cf219dc3398c3f0f621c5c61e86390e86212444d870318821ae43a984630b62302407b84c11dda04743d74407987614c409b430f88960c3c203873b1c061196204813688bf0a7c39744098c8e14dc01188fb1d1a10ca203c30f087610e4144434d804210c2187c1db087610e4187820d0f610c3e0ed85e5061e1cec3df8c510cf21d32187c43b08720c3c38b8df70cf215ec3a6873a861f0c3c39d8799069a15f21eec999128d0eee0be807c86c30eec371872706c21b021ddc6b908e21c1c4008cea86c31b8c14c872e869f0954360434d8f7e14c461f430f83b610ec21c87b1041a15ea145c29f052602b2106c67912f105060ed843b087218f46fb87b10bb219e4106828b13fa15ec30c89f90a66050422e428b8bca1602106c1f90c6218ec424884b1142227c44b826913fa27fc4f6870309d609fc35d829713b5076e062843b0872140427c8503095612a4253834703b60a2c106863d03f209ac6fb89ed050e212a106c347051608343238531061e380c6fb87b110961f3c44b88a304da0d34168802318623104228869312821afc4e1823f0082243470d434d8a620d341638c0918820bbc40481fd0d7d0d3607c82b91852310408d836115a50c3e1a3828b041a14c461d83470a62114c22a844b0ab20c3c1a682c3109609b41a78d7d0d7e092c1288283040e2e643e7822e869f14c41a787b1112e30c43498c40869f14c43cc8c3e869b1cdc32383470a6237dc31c862f05d619fc1a686c71ac6260c4bd896d138625244d28d610d261d521a6c53118850c3e39b86470eb626944d589c3133224644a382ab000a10ca145c34708a60a2a175c647068e14c422586b90d7a1ffc3aa89a51356270c4cc8919128e362c2198dc904a90a2e3df85310e9a30fa106c5311879076e39d8df70f621edc3e381db10ba1fbc3fc820d041f193435c41db8f8e1edc0ed820d8e0239bc6a441db8f8e08346c389fd04d6076a106c7c70f6e09ac0ed8b971a920f641f18c2d184e220462988230ece1aac1a7834d1695076e2a88c3d1726222c1ec8c28818b10e40ed80c50a02140c25584a9094e31146238873111621fc6268c2b18961fbc42e83d9061d03160ed843913f610ec062820d0bca31142e68e2b0c2230cc2c98c390a621cec6fb885d0dd211c46c3420d818a076c21c843b041e0834144c5810f61083e2c08716841b1d0c2ec885d1be21bc41338b9483b710ec21c820d0f621c5c624873b109621240ed82eb0516311c2ec820f1856227414442eb91320a22145cc4511360a2662587511871076e0ed8346841f137c2758c3314d6118c26080a301422e541d78b10841b1f1c3e681db887214c461c40c5887610e406284b910aa1c5c3a38df7189a19e4399873b03b608343e7820f188a17842f388430826272c61589cd127208241618c0b05d20bac0fe8b5106ba046c56a420f8e7621546268717116e22ac4598c2b1896311c3f58289107a272c4e68939133e0a2c2d88613080e1024404820f0e150a2e6238c4b0c5e18e41dd8c32841b17943f48c450646184461585b310d6312a0edc7b7076215ec3238c450bd621dc4348c2b08160b0c3ab89a5065a270c48c82a8818b0a2c21c80c503b60ec4382820d188e0a4c187c26b1729076e21c828b061e031421d81db07ba31142f185e10bca212c20987471bee1d0c23284c10b36176c1fa83f10936) (q (ReplayFast.packedGroup 6 0x1b7e1258251045d1b6613382328d9f1a042df46cd8b62184a363c03f0185048e04d801305e210ec21c849308961b1c113822d043619dc339812306160c1409384090262138419786cb0d9a11bc23986cf01da02f413e81950daf099c51b46cf897a1ebc0218269074618ec4f784c50d721fd41a046cd8bce1cdc2498e251282250c4e189c5121a24644ab82af09de002c05e80c309791b2e2f384711c4a250c4e2895709da13bc38180bd1be11b1e4bc809a8b17250c2c584f0898b00a426246698c8e19a2355c26d0e0a20e4351c6d70c461b62336c0291b2119a61a685ab0ccf008c318c5370865119617884648beb0c2c00945f385be093c10045f189e217b605e814289bf0934129822e898b060c12a807e81ef1c142f584f4818b1034460409b826e004c178844b08120c12009c0f7087610e404d87b11c06031439d80f30022004c2f6844b05b1075e225854e8137031401980f7087610e404d873b09be1f2c6fb84c50a6617640098011087217c415f82b90582075a0eec15f0219075e09783ab03ae07740d4885d0ff61fbc1cd45f18bb210ec21c812f0756077c0ee81a9034e21742d087f9098218fc2818769183a305204dc0f70b0214d42f985f1018a004400982bd01ee0ae40ff831f05de0cc419384390bda00cc00e8493098a09a4341812f0756064c0d380410b7e243c48889c5136a239c47a8ed1013517ce07b80c50022004c2f687b708961cdc2a745f181ee031400880130bda1edc22587330a9d17b61628e031da5178e39b82c50eb5047612a86be818b03dc21d84390896047407f80c50e2e37dc3db87330e761786162854e8b7f0104133823c8a9f14dc01186471d1610ca29dc9b5128903162ec8833023a03fc00c801501e203dc062843b0872124c22580390242153c09d853b0f6219e426283b50f8e117429980230a0213e428284ab0b7e044408682a50582057c03c81f5081621743fc87fb1b0e11dc63545bf91e223dc4e189991322251c219861d0c3e09ac36d453b823a03fc07880f7089614ea2c4c5e5082d161649b899c8a9f047407f80f101ee10ec21c844b07561ec429dc73b076b0b1416cc5370046191c088843302ab0f7447b411d81ee10ec21c812f023a006c0aa850b07561ec438b8e0310aa0f9427c850305b10eae01c858105130c940a34155887204bc053811d032600e407b80c5087604ec0eb81a903be07740aa8df70e661cec70182c50a6a03cc01d849304ce0a2415683b5074a3272144c91b124227144b688e711f2026c000811082ab055423585db01ee031414487430e76380c3a287990a6a169c29d84a910921bc42f287bf17ee0eac651453b8bb60f9442e85031186191c3ff881f065237d2144c83302aa11ac2ed843b08721ec426283e509f20a2415e87fb10ba225c2c44289851203da262c6790a9d0a2605382670076124c22586830186243c4888533004627144da8993128a361436d411d887200e409780f7087639d431e81f91bee1ec42c08325028e069c0d481a104ce0cbc08d89ef050e1bc208dc7fb069103de21d84390926112c08d82d101ee047407a812f026e04c42f38289098a137c270850b003618f41978df70f62228450281570691142e2ed80a702aa06ea270c5e7005211cc0608d6b080f13bc2c5894287cb176c23584e0851310e408e80f5026e03dc09885e7025e176c01c8135087618641ff85851d5e1ec43a1873b10ba1efc6f88ca3017a108414d8aae823b03dc21d8439023a1ec433c8979087210ec144811d887210ec1f280f70236124c22586390c5e18f439d8745023a1e6442588550e0a14ec22b81430c8e17ac2d78407100211c475f89690b162622203c50b090a101a2d7c34d08e60bae17589428b1727144ab453b9096215429887bf0e0a14ec33b8d108a7714c43df870508ba08943978d108a17060c12a86bd08be01f2203c5d908c63ac4203850a823b10e438b811d0b010bae4e2895709d9056e2e68612823b10e438b867912f203de08d82d1018a10ec21c850109f2141428184ab0952129c25083470a760f9408e801701ee1d1416c858b081a384440f85a702aa056c1f842d9868e1cec29887330c5e18e43cc884b0f7e0bac3808d1081ef10e421d80c5023613e428284ab0952129c1a3853b07ca0474007801508a60b446fb87b110960b6407b8183023d0f963a188511bed047621c843b018a046c27c8505095612a425383470a76114c08e8df70f62212c1f282d985c60b643f443e5887210ec062811b09f2141425584a9094e0d1c29d811d1bee212c3d882d10b5e03dc08bc18300f103de1a384a1094e114c25585050a02045c1f2817908160e6c19287e9104a03dc08f43e5817217a453b82a514c9045e1a384a7095212ac2828501079e0f941f1826b022e02e42f48a588b5f10e421d80c5023613e428284ab0952129c1a3853b023a37dc425850105a2112c0088013005216fc4e189411b1635dc31685af07ca04ba2d7c5af0baf208c3b945bf805224342df82a5026202e42f48a648b7f00f42e0411d85a21cec32385bf003a00a4228803d1282270c486811d0b5e171e19385c18d0609ac11e45bf8c7a17ba2d7c3470a6200a42d781308a770b4407a812f026206ec2d28155029e055c29d863d0e76006c2988029023a16be05c8a75054a298a29dcdf70f62) (ReplayFast.packedGroup 6 0xce43a586c3066e12142d347eb82c201623d5c3090c8e10e421d8df1089604dc0118537086625044e188e5092603fc3a8c12f032604ec05e86ab84ce025a2fac3eb07ce1bd2184c4390876004c39a8df108960c243dd85310bc20ed601c813108ba02f4113867901da2a9a184c44b05f704dc07983b485d719e43f2822908b9026e101827d04460c32009c43b0872124c009809b05d6140427c85050a0612ac254845508a612841a3830508960bec17885f50ff21aac184468f9036105c461440f82fa051c0c1430984da010419780c3121e24444e289b5132624bc48e89451aca0efc1e38d770c4a0fe40c98195055e07d4079817685f717d43a887010c8a1cec13583090f420bec23b87ea86131eac1f48bfd17de15645fa42fb84d6010417d83090e021cec3d0883d0d1e19443b2822f108217a44348877081e32aa420cbf51a460f444358ca0907b349468f85511a291a3e380867f0d1e17a443487f3047e090c1dd47f3846e385c34d468f8e022fd450f83d10c7e3284347886b0fe51fae6768ce517a621dc1e88c888ea31c0413686ab0fd517d6182826b00820bc418586ab065e030c2fa890f0f8e205c4e288c3125e38d22fac6830d560cbc061890f122227144da8993125e247436d83bf078e18941fc83fd07fe064c15781f501e605e2175c01305d60c122c5c6851b0d0a2e145872e85d717d42c584bd05d6026c21d84390926112c35587508ed339ec3514751807e030c4878911138a26d44c989451aca18741a646ab8e7620cc41c87688b17004c18582eb0176026c00982f1087610e4249844b08e6162c33c87c70f96388422e85e5044a00dc277895512b2270c4da8991128a1aac6bb86851b0e099c13e89d88b171cec24987ab1066162c13687510e0635dc406c6a30f472504374c9c31321162e39d87ab08e602ec24987a30dd21bc44068d770e0e162a406c4730e7619346c3826713e639dc77642eb80260bac18547f38fe6348a2f9c043019605b403c42eb908210e404d873b0f8e20f42f984bd101a1c0c25a8493089611c432287c505d6121c73b867312f10bae6748ce30aaa1564175842c8f8b19dc3e2872a908320f42f984bd101a12ec25a85e50e4e20e43818471108233b47158d24907b17cc25e880d0e0619fc02184b501361cec21d84390926112c3e584710c8a1eac419883d090e16e413486a3132a266c4c889b512da270c4a2895d130e10c4278869d003a02dc11f8076907b10e4009809b0be612f425a84bb0086203422b87cb0e7610ec3d58841108a210c2388703092620f42ef8269065e2f4c63683a3051e0d0440d88c2907b20cc22582691079210e3958293053e049c056484188e21c0c393885d0b261fec243832f18d92036009830b0876026c39d864d0be612ec25e801305e210e4249844b04d20cbc40688250f8e207a41fce79123520f635187c309d9209634188390e0a1794351899b1326265c4b689c513322574487893309da13d411a83c7077e11bc05b81c3047e0ff41dd480d8e760cbc32684570f961eac406881f902e3692406c705014a21746c387fb140e27bc405c2930e5d17ce2f985f48ff31cec3e3884b0f551f16112845c8e8b0a4c14045f38136004c178843b0872124c22585f30e8a1f143a847ed8b9a38aa3f5c6a31326271448787cf80820cbc2e047c58e0619fc136873b092611c432287c50f8e1eac41985d90d4613044ca899b132211ac4da896d138625144ae898709da13c434e85e7016e08fc6ad47c58bca1aac4b487c393361f064b6895c8ea31cec3268041065e030c4878911138a26d44c9891d0d561f1c40b87ab0eda20cc15f8d650c4a0aa23a2c5f3013610ec21c849309721e8c3a88e2b0f461794225874512d225544e1890d0f630cbc36747458f461794342874504ce361c22e8e2113ea089413e476184ce2fd23a8c5f30ea211c43b089788f471cec3e388490f551da63e387aa8ec3026c39d843b087219e433b86730f562124357870714211d462f9809b087610e44bc87458d0a1cec326863f03f2089c33c867704fa1eac42787508be7026c39d8013087610e4249844b0f961eac41985d90be609b426085a10b4611a4231846b10ba1d1423886450cfe1c0c3518995133626444da896d138625144ae8987086213c434e801d016e08fc03d474584da193440b8d87065e0d2436081f90e8a27ba2f9c73b0f961eac25988490dc61ba4378884f0be61d4424385b1024e04ec13381951d9d1d463268d870ea20cbc13386bb13de0d0441145f38be6193435e87519b0e09541978267068227ba3a7c4df0d7917ce238870704ce2f4a091c8230d7d026e00984930136048c27c8505095612a42f983048e8b0a3414245f38a62191c178844b081217cc3a78021086625044e1891911ca0c2c136874d0e8a05e23a7c2f10812060c0bb830b04da1d3419483fb032a246c73883bc8be714c4323844b0be6008401e84331282270c48680c306151d3639b82c31b951d1e3df87548e8b065405c80968be71cdc22582f10812191c2298455005201f403c823f0076005c1358683046e24444da891d128a11440028e47055e0954127832f0ca60c2417d85f28e171a0c39445f38be61c2a394c03f1bad1c964888e5d055d1c3e24984ef09da02f438184bc8e1b010c03d470b849208ba376cd7d1b6d))))) (q (q (q (ReplayFast.packedGroup 6 0x4dc0118537086e25044a389c31332246447289ab01ce0b6420485e30f721e0c3c0884d1a11039e6b68750813710e421d8df101ce00f405d809b0ff2004c18486850c9a38dc39c84b30972124c22581d107be0bc4355821904520c3438446ab887210ec25c84b30d0a0c243fc809b01ce37c405d803d03a20f7c17880130c9a38dc39c849308961aac384c01f01e614cc239842f1282250c4a289c3138a26d448c895711ba0aac15784ef057e0b0419385e71046102c69d46ab887210ec25c84b30d0a0c243fc809b01ce37c405d803d03a20f7c3268e370026117410d822b06190f7e00f864d089604bc00c8039104214cc22e84730cee10bc35d8945047e26d446e805a83a310ec34283090c9a38dc2258493087237c43fc809b01ce074409386aa83a3064c00f803d017603cc34281a907be179c0b0846f03a2241c48489b5133223d44ad88df021613d402b82c10dfe1b5e11f81228d5700e400983090d0a10ec3268e3705e610e46f880e701361fe405d853308ba089c0748a6886271ef471340e78072039c18982f905e2026c3fc801306121a1421d864d1c6e1ce43268e3701e6112c299845d0cee051c35582ab055e0afc1608327104609540be839e8d57008c079891f124226644b6894711f210bc088846f058217d6411820e8627039c04d83090d0a10ec3268e37002610e418b830d04363882073c09b0ff20c24342843b0c9a38dc25984b9087237c400980e7062604bc07e80190b2606141f586e30dce095415183f6862706a40a7c03908ba08ac0a340e78c9a38dc079873905e60c4c097803908ba00e4326822b0cf219dc0a381850342077c775863f13f628042ac89fc81370c24342843b0c9a38dc3fc80130e7212cc25c84391be2124c225845908ae008c04d8473017600f40a782f101ce0be4183813b07cf03cc0b0805911b2236c4e189c51232255c15582af09de0afc16083270bd6208c20686df0731039e093813b017611cc0ca80e702c228ec51485b91dd9053e6f886850c9a38dc2398023017600f422c80f30896053c1ef812f027600642c08161104201643ba88dd057e26d447a810a87bf00f405d81930352058402c88d911b6270c4e288e512ae025c27884ef04c21bfc2f5884d0de9053e05d864d1c6e0bcc0a7813b032a039c51c414f8c9a38dc179813b0176039c0b081bb029e28b21a1c63d0a59026e22b845906121a1421d864d1c6e1fe407980130e7212cc25c84391be2124c225834301360be418384df07ce0fac00c85810a5a14fc31e873d0b4e011400d802b1a621c5413886f50d7a0f7c03a815c8033006407e81010e1218fa1f5c64d1042121436043e785f20c1c26f82f10d0a0fac1f381a90bea38bc05e86ff0e2a17ac69884f503ee00ac732820081371a143268e3701360c5c09d830d017a065410a820301da1b5a189c64d1c6e006407e8101065e18fc157873d123e169c4cc8821090a244c360823f02ff010436c409b85e21a143268e370e7205fc31f81f904ce0cbc04d830d13de0c641898157067e142e411876c82ff1cf439f850b034205fa285c193092602f419782af1236271447386aa8687115c22c87f906121a1425984b9087610e41a1813f0b0214b439f850b036603f4097452d8c9a38dc31f8da50ee207dc17388228a171934342863d0e7a169c4108485030a1b04373820709bd0d0e18486850876193471b84b3097210e46f8801305e615f409d81950a16006407e81210c7e0cbc587873d068614b44118485031216f2285c0bd025e06ec2858157112e0cbc4fb48978c9a006c1978c2714ce17ac03588171b6d05fe2d38821090a05fc30085bc90d33bac31f47f986121a1421d84391be2124c3fc80bb007a04dc01084730c9a112c01c813108ba179c33b84ef12ae271446d805b00b208fc0b2885190461aea3fcc439087637c425c84b3061204dc342864d0ff218fc01c868508ba089c33b81850262179c05e861301da277a3fcc0f500521a1431e873d0e7e006c0b880450b4e208424281850b7a04c430c8710830b2084242820e82e305c40c285a68b13057c02c4309887210ec6f8849308960c242c487f905b30bfc16c48419cea210216cc6470a6e008c21989411386239473a8d6f01fe064c0d480bd0082024c00482d910830afc16383311b551fe62c48309096612e421c843b1be2004c17f864708961f8c3fc8473004202ec01e834d128a26d446e8dce8ff31cd434281370f761fe23d5c74b0a5d0cf673a833d0e920af22c4c0130e6a10e421d8df10926112c3d588410f761624427c5310c8e11cc01080bb007a0d344a18945128e27144da899912ae23744d584ef00b2016c3ad87550bca179c0af823f057e0d9c3ff8845882e0e82421c67906321f922c4c53100261eec17886470e6a124c22588430046153c21982bf058e25044a1894704aa270c4e2899911ca24b44b189ab0eaa1ffc1338845032a05f41d085890ad9211604b80bd02fa0e841cf83f9064e0ef2421c0130f7600e4093813108ba02f40ca82270cf203b451f48418c8e10e421d8df10926112c09b80230a6e10cc4a089c311ca20f609d80bd032a1aaa3d5c30900261cd434284b3097210e421d8df10f561eec29887f9017600e422e82270cf203a455347f98a6239d422580ff076a153c01c82bf058e3b4c22e8dab04aa) (ReplayFast.packedGroup 6 0x112c17c8473017600f42af81b3025e0c5c09d82f1060e0f9a0d9c0bb0bb606cc0d484c102c203ac2c88463031628c217cc45708b20ed417d80e70136004c21d84390926112c17c812f062e16042be813b017a157c44b84c1085611a41a14897817a16342cd85d907a2117e38285eb106a349422f8ab28abf195c33f870308e219142788daf1d650f4605e8817117222f438f840d07a203b40b1818d04d628aa215c0bd060e124c26085a108d2118c235801b005634c421588970c9a137c29688990d8110ae4198835082222f4460881705260a7c238826b14a50be622b8459076a0bec07380130e72026c32b843b0872124c0c985db07ca06a426080bd0b4211a4231842b05f20c1c341826b039e025c320864511da137c49b86bd133a157a215c1a9017a064c39c8657027e16042be842b0c7a073c322852c885702f439c801b005610ac44b864d0a5a22643ba86c105ce095244cc81710461d8c2f588570582308a215c1930cae20cc41a889908561e2c3c0826b17e122661eb88c1117a0a4c3958816885709ac0e78b9308562e421dac01301360ed417d48978cae19fc3228ec71d6621164ca86cb936a25fa1dac0f309260bcc39c8ee1132a26d448e8d9e85f7039c04d84390926112c09b81310bce0bec25d803908ba089c33c86770ce60ed42398021018203bc2778959136a251421786cb0aaa2aac3668a928d9711cc54c8aaf08cb16c477643b58bce03d401487af0c7a0ed423286130b663692232ca1d0aaa28621dac63b0bce288451386130e06061217dc4390262179c04d8013017a00e422e82270cf219dc07682fb0b9a17645558aaf0efe2aca17dc0bd0bce13042c8846908c6184c55687030e0a0b6640b820e81cf004c39c809b0cae112c32380e705e2102416c87bb0a6235fc098897d0bce39b216cc44b08ca039a0e7c26b1afe025c6e2897c81cf004c39c844b05f61eec2f0844b092610e4009809b05f614c43dd80f5007204c4097845d09c20f9433c83b5003606dc1798a00818b03fc3a08e75057a0ae40978157059a0b4c0a383450351026e0e780ff05b2039c062809b087210ec6f8844b0a6611c43228023086625044a189c3138a24344ab86cb108a12e417f484581fe04bc25c81a8839f0b642258439087637c404d80c501ce004c39c81cf05e221123fcc01b0c7e01143fc484f8c7a3bac022801a908b03cc249853308e2191401184331282250c4a289c3138a26d448c895711ba0abc15586cb1c260c9c15f82c11036105c1cd815f02fa02ec41ec03d00b11fe634585a68ea302f42f381470756088c0768aae86131ce4179832f0e4a1b3a0e7c0e7018a026c21c843b1be2004c249844b0a6611c43228023086625044a189c3138a24344ab86cb1c260c240d4884d0826073c1f88261064e1a04765430d9386243411b42d98872112c00980c501ce026c321830d00721eec21d8df1092614d422582d908ba089c10d867904fa1c3e1338be8861b14d43dd873501e60b142f189a5134e270c4e2891912c60ab447d832705e20bcc6fc81a9061a15b42f28412861b0fbc37883f081cf031404d8439087637c422580e7061a10de2388e750e8235c407c82ff09721c3c487430d81ce031404d8439087637c4225830d017600f423a84931aee00844a18945138a26d44ab88dd1c261b2c02d8e0f047e091c171881b10890c36186801301ce031404d8439087637c422582f1086d05de15f817705c510de07a8471086e250c387c9c512ae04c4365c5e70e1d10de32287390862001472a8183086d0c36062809b087210ec225830d1be110de014811f008210da186c0f5025e04c40c985e7008202f424984710c8a0c3438740e7818a026c21c843b1be2004c249844b0e6a1eec07341cf909a09e20bbc32d0551039e32184710d9614c4712884f02ee25044a18947138627144cc890d12ae26ac70987550eb61ffc40482bf082e0e841cd823f064e1a04020823a818b026c21c843b1be2124c22584710c8a039c09b80230862250c4a289c5136a255c46e80c5017600f402c806109e213bc0b086ff0e0e177c3ea868e818b026c238844b0c8a10e421d801301ce04dc01184311282270c4868df1039e0bc406282ff0e7f03fc25cc7411cea1a042df832706560b4c75b40c588e219140118431128a26d44c58943138a255c4a089c312321ce407982af05560c9c15f82c10c8a11c43408309018a102c0be839b1bfa1c1c40d41cf889610e421d80130136039c09b84b91be21cfc73a874101fe04bc0e782bd0276055c0dd473f88e219140118431128627144ab894113862434238868100820c2409d80c50486392a062c493017a1c3c27885df0bd61bfc3ea884d0189073e04d84710896191421c843b026e008c2188943138a24144ab8df1092604bc0c981a90b0215f405e870f09e217ac37f884d11820fe42068163039d0c2617983088e7b0b8c40d8e390e1318bc3ba46ab9cea1d046b844378d020afc17182ab04860cb472940e7813610e421d8df10896039c09b84710c8a008c218894113862394178840909260b64249883c87bf04ec04cc0bd01310866476821908610c364aa8959138626d447289450126000421843098c8a0cbc3678911136a24744a28de50861086649b894a83a30c9c15e40e7813610e421d8df10026112c32284710926)) (q (ReplayFast.packedGroup 6 0x8c06282f105fe0c0c41d8edf10c20a1c4ca8bf317f626d42ac89b3128a1e3c3108432833f1a0c07f87411cea195c16b8d711d6e0bfc1938edf1cf616fa04ac657012a19fc3228eb3130625fc4b689b5129224446bb8d83029f0104135823d046e0cb411f819e812b026c04a8533004603cc32b8683008209ac0a7890f122227144da899311ea1b6c4198835102e38446e8840c8137195c02083b50185025607a8131013602e401e87390cae1a0c13582eb121e27144c988e70db6025404b8833106a00240c98817025e384420682f10e490bae34182370e161b5a04dc0f50cae1a0c020826b01361b6c4c989c5121e053e11e8237065a1b5a04dc833106a205c10786bf1c2222e41268253064634c4117812f0c760f5c103401985f6026c17c870300261f1400c87bb0a620bac68840198896124c17c809b07ca191423882fb0032004c32b8439086e14cc0a7842d1282270c4c88e1f107606a46b743e580320be4009809b0872124c22584bb108e20ec7638995136a251423442fb81360be4009849308960f9417d864508e210c40118136916f118c243858d09810bee17d894087cb12ec04d82f90032004c249844b08ae1914234894107ca16ae4e1873512f63ad2234c64508e235dc21880230b550f9623887030cfe195c4a08943128a270c4e289b51322255c4c58e1f093613b46b388330faa177c3ff88b9117a0a7439542f98032026c009843b0872124c17c88b708d20f943a8c7350c8e236a1f2c013116e10e421d809b00320be423487bb01fe39d4249844b1ade176c1f281a90072130400d859109c2184c3a8446981fe193471b846904d613042e685db0bb235bc097883b06060a1c5f98bfb0aa22fb245bc01905f2004c04d8657087610e4249844b116e1cd432388cd04da04dc0118537086625041efc9c311ca0f7a46dc83b0cae3ad44228d64919b191c2498d6f0276073e0c980bd039d22de07f864d1c6e11a413584c10bb617646b7812f10760c0c09d8287032a2c32412c94b11c6016a334c9b513661e3a303c993007e2714487823c85f3004c04d8439003212ec249844b05f219a44a089c313223b8442342f98026026c21c8019108e20ec07f84bb1cea195c21d84930896193471b867d0d0e0be430380230a6635941348995132626d44e28945121e10bc23784730f5e00cc15d845d018a08d433b82f1047e209440b86be908f06dc6b746078e8203fc73a865709260b5c2d58d711d6e00fc17f832710763594134899d1d0e08f217cc64d003210ec71b84bb096a026c009843908ae181c3268e370d0e1d0444e80490362160409d8da505f2205a3fec8470ff9181e2c08606916b270c4d748ad91c2017a454c9c312f635fa453c8210ee5228e1e388a19cb6265a303c8210c0d22763a085a99d0a16a211cc67f1196090c020826b065a2674743823891330ccc1cd48978e7236943b987b7057e1e4c72882aa8eef1f546d247258e160cb43924763938624b2356c64d10460b8c2c087748c0f19343bb4585808606d40ba833302b9157e341849a8a5b0b040b182ab1d92042a24dc6570e0a117e41a86d085f3185c17c442b8ff621821f3c40b07e50846108899c822b0b0408a43d18d0e126a1dac9170b0a3b7a186c4131c210bee4e18991119507a6698812e83671a0c135823681ef015c46c868304d60c32073cdb11b8e1af200cc0e70026026c21d84390926112c17d8023076a06cc25a84bb068603dc0a7801912f214cc011844b08e610bc4a189c512ae193404d8013092619e433b83d10bbe13b438288170c0e3bb46a14019892610e421d801301ce0bec1da81b3096a12ec225809b00460d0c07b814f036e010c06580ad007214cc04d8013087610e422e86790cee0f440f981e9003204bc1f48ec30e0a20d468a40198c9a00442028079090a1ab400c43d187a2104c40b88c287a31c14173c7bd0bca348207bc44b00460d0c079845908ae0b9c09d80c1007e03da173c2e702750d0e32b867f08e2191469e8eb285cf15f43268043036e0be43ea88170eee205c3ea864d027e36943ba863d068600641f5825504a60b9a1a1c043036e006c097802b060e34c426f826f019a104438f82a085f31c142f588350516287c69288570d0e1fdc31f41b3876a0bec01180e70136004c249844b036614cc0a782f908e602ec01e842f0abe25044a18945138627144da890d12ae2374278805900b61c140af8167047e104c40b85c707390be61da80e705f606cc4bc809b029e004c33c867705f217342ec8343082623021a1c7050bca378217cc6770a66026c009843b09821684234846305f21c0c2388cde85f319dc33c822b0a5a1b0c1078255102e1d8c16087bd106a215c61241b385f603cc07380130136124c22581b3017600f42af813b01ef1934239802302c2016446d88dd138a26d44ab88f501ee1f5440b8775057e042a0d9c13b0896004c04d80e705f60ed422c81b30022005407e84570872124c05e855f0c9a0d0c260858d0b32176417c83e70b9a117c3ea83d087cf19342c0857d0856205c3bb83e6885717ac41a8d291a3a1e0c62a43e78c9a205c35d88bd0e3e1034076818d00ed0d0e2d0859108d2118c17c807b0d7a0a7c07642f9817a09541268163031a0cb415180ed145d06ce22b8459076a0bec01180e700261ce404d84390926) (q (ReplayFast.packedGroup 6 0x1dca5c8c6830c9a20ec134823d1222250c3ca8791102e1edc3b64b6f8c9a197c3428e3696db046402d4b6985fe0af25b2c41303e91f8e3a4885a86a7284439a86470fc60b2c01f824113f614c43dd85c30cae1a0c24c86cb134a24443ad875506a608ea4e0ce8713751f8e4fd86471382366c39a85c30cae03144d88dc31c460bc441d87e296c724bc1e34b61864e00fc7224b5f9cbe1e3a5aec2ff0fc52d5e40b8d3e96a31efc3af4b4d8cba2d32236c47908d92d3e237805e969b1a146c64b4b846625fc130826713092c462cc859b06892c3e0fd818e95f300fc340805f15b3377411d4ad595561d52569c8e312952b0e3238021086a252c1ee88e313561d6c3aa836506ce017a555c93f13612a4e32384351cd21d7253ac8350f1929ae01e832b0482099c02b8ddd046529a66c7852494cf3a1c2e24a6588de1482531c0b700ad28fe73184329477098437c4a39909a37fc37c4a2f8c8e0312516cd39131928a6404875493af26044eb44f98a8613e2513c04708d92806135823f00821a0c5004a1d93161a7250cc3dd135614ec4c588091ae61d72165c2cb1423198c2a6844093f3125c2268cbc90931a1432e871110923a22165c2cb0d5604ac22146c9919e239a165c9fb0b86195c4cc86470e6a14c43dd82cb0cfe20243aa849913490b2e4fd87bb0a621cd432385c30576110c22286350cb627e416587e5106a33dc24b86c91b1e3442500c6cb122208da4fdc545088527e632b85390f1a27be06289b093db11c474149e98d0a1c444268e8893bb010c057483184f602ca415c8310b2620aa4edc27b109a369a4e8c6450e6a23e2165c0f905960c5c15c49cf8dfa0a4c74447eb81821faa4e6cd930275272e70180f9007e1a0c1808e411c1209a46fd8978860300fc12083010475272605c8130935f1cdc16189ae938f35dc33f89c59a7223424e1c92506d5270618282d0937f20243ae49bd8cfe1b6a4dac7071a9926ce31185be86030c9c19583011bbd26be4018756934f18a448f499981f2382436b474d85e61d324cbc0ff12f1260e402898292db015c4b680589307231c4c1836f06e60c9c15f897893070ff417f496d847e11bc35e4937864e1b3c1984935926e24d2495c9371255242e49b890a801b25b40064629933218a228ac9990a2926064cc899692cb26d44b248f5936a23d24a1c9b5136524fe4e289a6924f27144a14903938a249a479c9c511e523164e188c491fb24fc481402f938200ba46bc9c911f918a64c0862891a3260c314402f91ae00ba006c8d100192316462800c934708fc12a803f0c3e08da4d0c663133f111c009844890d3012c434495b92b6230a3cac6570f292336466825482ef05dc16b44b98f6212e2041c5dd010526463268d429197125c465498988e235424afc64d12bd244e3a0891288bf195c22f4841858a21022c5c65d0b150ad607f82b4930b1a146ca497f8d06354a4bec6811c9121c64438870929b11346b547859c062532081c1030f090af673a82bc92f739d46d542b79cea0ada15cce7505710aee0148e2c84030cbc15d41f783ee0802103c1f9040d25e673a8eb692ef197c6f8494d8cba0c044a649759cea3adc15c832705e20efa4b9c7fb10b525c63a082cd0fb61dc24b7c4710c8a008c21849698e72384445c840d0f6e0bcc3c942d98e220b624afc823069d257612180410d02392a16cc68505b11b5e0c186d692b732ac6528885195d25461fe83be929f169c022852c929b21543d649498cee1cc22fac6850be9251e33c87e6928b20cc43a8ea6925b02e402b411581e60452491c73b1b4924762db882e9237091474f4919906e1e3a48bc03f00bd244e16985d6921f204c41085a68aef15dc423463d8c7a006a434c017009221a246fc99911bd01760b280c100b924362f38564920f270c4bd8dec920b100409d48ff9cb210c247cc9c512fa37b2477c24302f9074607f87411cea010425c85c105fe074222fc67f0e02117a476c32711cf01042e047958f7a20d43ca44f9909613e2472c32d0b81140e0798502919b08fc19686830475231e73a82b9057a0afc19383708f0b39d43c243b186020ec23bfce7510c235023bdc163027510ee3bd877f087618a2422c741103f193440f45d78c9a175a3c3c9c513111e16180833b05791c964ca86cb8d9618a236bc029023d045e0218029022d19663228d7708ee252476286988ab300a4700452d805205c403c4505834e07d2281c1631b0113e6185871688d320d433f86450e023acc21dc8450da110e6079852c886f164430843e58dd2261a1dac6730cb218fa089c2c102ce044a17dc2c102ce007c08541e9836e07a217cc5eb0275025640b88b88033095409140138926112c009801909f2141428184ab09520d1c04a87bb0a620be40cf80ff0c8e1cd41358eb511b6231c17f82430fc621042a742f98c8e0d1c29887bb0cae112c0cf867f1ac6260c4bd897f12da270c4da8949134a24446bb85e3029d067e1a385310f76112c323873504d63ad44bd88c7138608fc4d286bf0ffe1d52062c9c512fa35fa04ac019002612a41a384a708a6115425585030a0a13e4280843b0872124c2258095018a19140cf8533004610cc4a089c3132224344bd867f0cae01041358eb51dbe08dc36d86d505fe1e143c386971865031632b864d1c6e09ac343819f0a66) (ReplayFast.packedGroup 6 0x36bc3f588dd11ea3134079810c8fd7058400f8db10fd6363a6d8c6330c561ae435d846f047e017a6d7c6350c5636ae29985370eed369e6ee805682bb06dc07e8049066605bc0ae4a698c1e034c5344d9f857e0e626cac8f7047e237c02b4b6d807e2db26c8c53b131625f26c5c0230a6e3b5a6c2c26104f6360e41a8c529b030cc46bfc2d31ae31d044bc4d6d8c861a62006c26104f619fc122803f001a245411b4d6b8e0e25f26b1c2451ac300fc1084d5b801e02ba6a9c01f0fd711cc3f54d5186620bfc1f74d498f721cd43c64d4785a61d043b94d438f86126a6a0c6ff1a7b11bc0914d3b8c9a369269bc64d10463b9a517c161021526e671185351372234c2b342b7859635ec5088657106a28bc38082b7035a34c400f803f048a084413080b3016e034c23a805b11c226344be42b79af628bc3808445088614e432d86350c56284416582b713f5084634182110da50ade41a86570bd2347453a8e230f2a1ce416982f106620ada68ec7bd137222d446989d30ace223429a87ff0ed528be2228635145e31361988b6981fe2da2517cd7b142211142218633145e196c31a862b059627ec39c81ad08161a0c29c88350cae1ef453a8c4d136e26c44c088cf1bc624fc68e4d318086032c0574d1d81e60b1429a88fb0eb20ab42f182f10ffe0c9c1f782610da634264d186ff0d7528be29c865b0c6a18ac66f8a2f1046338e1698772945f20d432b87b90e6a1e3451789b099bf14e41658739197e27ea44bc823112d32fe32b85e90f7a29d44dc88d30ace14d4626c8230ed5310632288ff1c5120c60d688309417120c03e48ff8c8a261c4c58ddb0a7623fa2f7c5b3105d107620e8223083d0b2e1658a1086d319fc32284710e06359c1b4869c859704dc0d2c2cb189a366c0d28c410b860bcc19487390cae20ec1368797137624d46ac813084731a143888e88834b170c11c8a0b01ea195c6cd82cb0e7206940148c4d0bde01041968683088a110c2e086330c6e152c2a389110036250c3658047008a29d4322890f1b1e120c1074a0b8472069461542398472170a4e2c27b138908e62268d9b1882125c65f8547089a366c6208497197e03d424b8a0b034a00a462685ef0596152c1358239088a006c5e4864d0c66199402380450502243c14682930d75310607a81a50052310265ec6370f5d1dc63db877098eb06b40594c739ca21e5a0d2c1a5026d31ae2d68d76982b173c30a42dd925a04c20d2ca11034a111432f82cb189a008416e44118e3e1aea16ec2410e16245409888e1125906960d28d9b05961ce462685ef1af235ec222862b0c6a199432d82dd0c8a19fc60a42dd85ba0b9439c870b1222250c72e8a7502ee205c17882f31b4a06dc3db878d026620cc117826f08220fd20d2c2cb0e7231342f784450c5618d432a865f0cb61dcc3b887ff18d6191423b82470cfe0692496c03d02ca24b2635c817064b0c943f34a758f7a29d262ac03d02be05e405c805898a71c043694c45988a15aa628c7ff1d7e206a626ca11189a0b2c39c85ef0c8a1a0407a82e30596111432a865f120e171446c89871d0e1b5c3228681007e091423b802112fa030c11d805f0d421c04193815f0ffe10341cd4c4d8bde208c32682e3088a18d43b94c1d84c23072625cdbb11cd31261718772988f16dc4144c458bd204c2621c131182300f405c8c10987f0c6c20d4951907225424e2c1b7016923e609a822e8bdf17bc2e1481190220cd23fec907130d17be2f78a108f9f1a0c36a88f9132517be3fe85ef0c861a0c16587370cae1f3c39288ca8f9f271461f45ef8d06271401482cb0e6e191c3e7832d1422195c2e28e8711ce17ba620c7af0c6e11123e7c9c50c8e1ff41658737142209540c186830596195c06285c513263a1c61f849711ce1f3c24d83271afa10341ce4c3f805217be02184450c6e17ba61ec0c1026130ee152875a938b170c34187fd05961cdc222865513f6191c4e2894c9863299c4ae47fd98621ff401482cb0b86284407a89fb088a366c31b87af0f76195c34086430e6e14c448388f90d9626944d889110eb6370c15288e698631ff416587370c8e30c419685c30d06284432b86cb0b8a244474988e70e9a30aa61cce4f055930c62418255022e111431586330caa198c32f86bd0d06031413586ff1b1e264c41a86d28ffb27ec61882cb0e6e170c508865718710cd619a87fc9873190c23b80210a62241c619c941086930c601f82cb004228444fd8c2d8c8e1cdc6cd87bb0a62170c3418657018a18a424c85c5136226ac4a08e871b86388c3aa875b086a20d43ff82a508de363c35f823f047530ae6a78043185306dc05747478c8620043a341179a9e045a613c6ff117526d640089b4984b177c2b24c2384c202c260ec0b701653056533870a9827191c16187370eba26944d587b507ba37242194c11832a0242607c5ad086530360b981870b4d24663dc8918972b065409843538c1e1492165cb9505960d4c23b864501f21d0416b897916c21a041228ddb130e1114350862b0ffe1dca605c2471012190c01084770a621a84604ca2d08692fc632b883b04d2388c4e0823694cb1bfc5324bef8a8e2e662a585a6914f19344534b9594220d4c5b780f905ae1d044bc832705961aac178864d007e1a0c4fd8d9b17221cb4120823b1222250c3ca8b93902e)))) (q (q (ReplayFast.packedGroup 6 0x10c6a7848314d2148403c86ff1ab61a0c0588193035a09841fe88390402373a20fca1900c2003403a82cb1386010c6a78483185635340578dd70a42147c13483fb03621bfc3908d8f1b6220e420f8ad913c61cec6aa86831b9d2b86079832918512b6641d83fb083e046457249c38596007c50c8061001a01d43418241007e270c0db80c9122a238402b805f016e11bc059852104c21bfc6c78211106a2842064c03f04821ca4064823a938709a4165801f048200fc6b489b9122a11bc4708057016e148437f8d8f10720842385c16702c63532030c0611af50326193874116d101864e1804300c202bc034c129088501864e18d4d0192003432680cd0e1639d407f87af00da01ac0348061102e1b04319844480c301d41fd82cb02c601823bbc5330eed286632a844493870324165802300ea11cc0b389b880c3107403049b99ad200fc12089b88193003416581b70e161d0407f82ff05720c744e180431a9a02bc064814713f5270e385800d0e822da4193868300ea090401f8ad913851c2e165802300ea1c2c6a68a1911e2140a50cc075065a0b2c16080f30f6a0ab439c8a108e1701d43858ddd1385276e3268b92938701d41208dc680c31c140308ae085f3179417c414181fe0ae2030c72f0cd61112006c14100ea0b2c16389c3004614dc6a6864308ee091c50c8434800f091c0b3801f00c2017c05b800b000e003405949c3828235340a089db00ea29a41658d7b02ce14dc06982c71a620ff44e14d3182ce06b412080b304c21a0c01f823718a7314c48849db9af634c416585370c8e008c0a080751a9a11cc4ed8d689b2f059c0874d31828206b469882cb0a6e191c011807508e6059c1208435007e365a6e3c0750596059c00f803f08e6017a6d8c5b50319358e4a588d5021d3476195803f1a39354e6c786b898a723d408749c39ad20cac1208ddb1385050603a82cb02c60b1c50889fb0e6a14d43dd810f028226b41744b9186e23a8c1564ad38cfe20e46294a65801604424edc5ad08692286169874104d2161c450897490bf09a45e28cad052609fa3f5cad308691f8e01f8d528c6f18d43f1446d807e0c9c5c843198d12012c236411990be166442c40759b8e01d46bd8a11088a110c6bc862b0a72046418c86371bc2183c069851f08de377a31bc319023228446bc80751af620ec3f58d4c863304642218539088a18ac5088d7900ea35ec6e383191afa29a41a78db11a8d0d3e319862b08de11cc1a74319888a18ac6e38d63023201d46e38d7b14221114221831901a614e46bc863714ca36c218cc5390c5635e438286371ac504662218539088a18ac5088d791af6371c03a81190632276c6f08d4f1bb220ec1658db108de147c2ef83330c11378629c84711bbf36c46ecc81b1a8d36c616585371bbd276e6bd89db02310c6603a8d7b142235e42228119088614e432d86350c560b2c4fd883b063104662218539088a18cc3158a111af235ec6e38075059637646be8daf02320954360846f1bc104661658d7d1b5e18cc315802302c237b46c7868304d200fc35d8db1047e04626f6c53908e637866a38ddf90760b2c0118647086a250445a8e2313f5376622184450cb618d43158a1102ba35ea6e3cdc71421093e127822e9b9f373c1e14dd7832602ba6e8c60f0a09276e23b82cb004601d40b089da9b9f228436943e58cfe1c0441c869d07ca1b4a6e5c5cf10b91e8e3d186d4802f005c2c549a78e720cbc34089a71851371e03a82f30e7235e416580f31af6110c41d85390f2e26c46f18dc5865e30a26b9c61d0d39358e4118d4696a3190c4008b508fc71f8c7444d4d834e34c269fc71111753476340823a98531ce417982ae983b1cec18282b6981320e43f5c7010fd52e6639b82c50b8a23540854b4f8dfe1c041a948fb8e6a0bcc63988fa94c7238453149db8cfe09a401f8245029526e66ee805e90231f542c147fd8b6a184a3f5c2691ac51ece17882f3056d1e5611f8b6c8c6f20ec6a489b71302161e134868305f914ae10889150dfe23845a78520866b09145b643338f7626e218cc5e90f7a1c044dc8d1d14ea1e5439c82f1056f03fc16982b882bb27ec29c82cb19be32fc07f873510460b4c69f82b906321f9a03ac15d008601d4614419d8c6a18cc4084075888a28446bc8d7b02ba01d434082b7081a0b2c6a7870300461914238819d1b5e10d44a0853b120e262c39a87390d3a0b4c19881b5847e0e620cec6450d021ffc40d8d4d0e6a1ff20cbc4831b1e1afa03ac15d04aa0adc6be8043081a1114221862b0c6618d431b86c1066a121423e8197015e02c40dc81b507c2169c1ce852b00ea1eca0cbc06d00e2006c1ce852b06662e620aec15d08ee19143f581ad0596007c15b8d7b088a19fc01f8245181236bc21a89411296376c4718237183a016a0c0c1970b0e06720aec2b70fd629a423989db0d0600fc6be81ad0596007c2068a11088a110c6bc86330c6a36bc19a89fb0a96151c626815d089a03cc39c842f1282252c6ed87b50932238c67180b7016602bc130804b1346169c0c08db499c7016c02c823f02be36d2604c6450ffe206c350853718111fae3f584770c8a0b2c0b0801f142211146bc862b0c6a00fc122805f11b22384483898d1ae61cd439c87ff19c536f639c84988fd700fc15b8d7d0596058400f84450c6a) (ReplayFast.packedGroup 6 0x177c6ec80bd1c6a11c4203896e9c6b1104716c7d5102e389e6f68ddc9bb311043ea8e270c9a205c6ec8e2d1b4a1dd43998741057e03cc17982ab123e26047704e2d8882389c40b864d0faa248a713c6090bbe11c44b7892712ae13b43818dd89c4303fc5344e1d818211cc2774e1b86ee1aea70ac0290c861a6434e8809047e060c03b4e139bf220ec7634dfb845203b2220c57d0c1237ec2498007092e197c2b984409c1f1cdc1628e0781e60ab26fdcdfb1bbd3806023804507ca23ea6fdc7511bf1358635c86c10dfe08fc1348d609bf3150c4d049998e0611c427946678896191c1a68667133137c601184329bdb18ac7734de185a61d043b74ddf8cbe37762a2899e9bb335ec2b789769b8f14cc0118e63085d1aa63b986a90c7d124620b81f4891712442c8848a9b67012c02488690b4e12343434d7392ca15aa6b8c58d0b2e121a6aac5631d1e10ba16fc261047907de11786df05be07da514c643145134fe298875a9a6314c47488e249a1314c4748894c99bf1ff40ec420d841a16023c6c73510761e3265fc53911f515362a689a098e7260436a4c498d0a1bfc2c34c2d91a626b25ebcddb0d9d2e663da89a50eb50a1e00982869727152c47d4b4f84ce2b86020823685cf1c1c39882e694d7353c057490b909a10346be8d3e91f7197c4cf489782be043a295c6830db50186042821f00c114764118c4888871a1474443018e520c02143c6630a9a112210fc287042a0a0a0aec4450cca27ec04280e1000e09b41658533050e2f5a070c8fb0596008c0038497010a09b40708a1113f620ec22285330c5618cc332815d043e120c2908d8f0e4204641428bec843f021441d852a82bb02141658023000e02dc28e816714d5038644b8007010a09b41658a1113f603fc41d8443088a14cc2a586350cca03841438a5717da242c430812d06720af2070c4450cb6199431a862b08860214508883b112e03fc4fd82cb0046001c24b826d016e2e4c08c87bd02ba03840718b4f050a087c3f38c04912f021416588fb112e284441d82f30e722b846cd8c7291f7195c5084897859603cc0428a1110760bcc2228d9b11f618ac31a8896969f08bc0de82c90571147e079802317310d4e39b86ca81b3088c0a34085800e0b2c50889fb088a18d404280d9004614cc1a9864513f223c44a089d3086a11bc23b87d701ba2d3c28f85df0c1e201441a87bd111927e66ed88ab8cfe01041358243046d1f5e0b1810d021e140c07882bf05fe0ae21a9c2cb13f614cc06c8085088a196c33286350c6618ac221854b1422366c32b800706a609ac241851d0a3e14843908d8f106a1f5c0d488ab0502242e581808b17ad22ae135828114ad1f5e2ef8615066616cc3b5451d8906001c13582cb0a66366c05b80dd01be058c0ea8d8f0d721474140881711561eec5f443538596008c06c80851422195c00387d7016e02e41a988350a570b2c0b38007007a09ac120852b117d1f5e0b3824f807a09046d388be83ab1ef42f484010ace0754485896a81b327e44fd4085888a196c33286350c5627ec5088d9b0cae0b2c62680f30e72008c29989f9010a19fc32285c511a218a446a8d39136e10d453a846f08ee103406c85210a3e22bc4598db31b49036607980d901be0434088815f057e0b1440d876d07421f5c1274085942227ec2228635189a27e416580230e72196c6168cbf06a60214241851584aa0eea1a9cd8f06a5021666f8007007a28444fd84450cb618d462687390596008c4fc8c2d197e06a40798d9b0cae29d43de89b70a2a021c04283251651337e0038a1113f6111432d82cb004627e4616853317261ef41928aa6997f18d43158d9b000e0b2c65f8d8f1726148405c8482985b28444fd8445088618d462689f90596008c39c865b0c6618ac6cd8657000e02dc5c98cdf14ea20d406e89b7136200f44c088cf0596008c39c8657000e09ac3418c2d018a1b4c4118d08972718cc3158d7d1b1e09ac34186b90d7611bc3ca848293f30b2c29989f9000d2d8e01e867f04d6393256cc46f00f9040e701810294c70b4c1cd48bf807a09ac45f441984d6090c20c4a19863a0bba4e1c2bf058e35c2385cd730da91066381867f092e010411b8ddb1b76261c4c986d50c3a11c434e43e58a7a169a18bc2f1057903de120805680eb36ec2e34069807a08fc07b4007859601d438580071af500c61308eb8800f001c021806100ea0b2c6a680691a9e02c405781b1006211bc290851f052636c403e807900560962018c007008601a46a780b100c219146a68317143200c403a4069800e353418b804307ca098403480b487cb0184381867f059628444fd8d9b05fa1134299899512ca243218bc00700c219fc03a82cb18561c0c23882430c8a1a744fd898b089a14ec4b740c98e82368c15c8317045e19440fb403184c20fec121803107ca0854109821704b21062018c261048609fc1f2828f051a00c2006cdbb16c5001e03080750596001c23b832b048e007c57c4007800e01d403082470596007c006827b036e1a0401f80c90166298c48a400780c211dc4e18006883310640184a69878a0f0c17883270579278e160832906d5001e030867f00ea0b2c00681b7019224544708477000d270e03a82cb003e26e220fc0b7018231d2030cd7b00c2003403a82cb1432107c0af816702c6)) (q (ReplayFast.packedGroup 6 0x377c57f8bf30a0e17f42fb84070206195c42b859d0b4216943f78e630d7e191c39a8a0082070c6c30584391bbe09ac203840115fe015400c830b026e040c29b83c88207058c5dd8add07c636c462e832d02050c6e6ef84390c1609ac203840115fe015400c8bf307da2ed45db84251775015628c8509010900662038ddf0c1610e457f850717e600641eb83db07aa01541e685fd04d60e3431a86390c5e0c6c39d8e37106a0cb45d9438d9bbe10e41ea826b080e182c57f850717e600641eb83db00aa0f341c6883517660cb45b4438d87a60f6c2a187171bee1f4431586331a6a1af202ac5010a2e0e3c1c6807d017209ac03e8a2b1482015452945178d7e095413580b914be219c53045018a021afc12a826b0172296a280c38f071a01f405c8a97146a015452543d59bbe10e41358ddf080e1c0457f801907a60f6c1eb8507180220d472d431b8c5e1ae435e87f1105a0e3218ac6390ee5006600c828f1bbe10e41408205840a377200ccddf15fe2fcc2838439080e09ac00c870114b62c1c5e98c1f0a022f342128be68033377c21c826b062a2bfc5f985070c16101c18d83c907aa2c0c5308bb301720bfc19680188793377c57f8bf30a0e17dc2a2834713f6128472a43778caa377218dcddf15fe2fcc28384390bfa182c20383270792239c6ed892506360ddc091431b8c9a145c10786bf0c7234d418d87db0ed9145e19383f90ffe204c61783f706de090403e8153031a0a8c35543f782be059403e43159bbe10e41358ddf15fe2fcc28384390bfa17dc3058407062a16942cf85a30a2e0fdc05c894f10561afc12a853710062faa415c8010e022ffa28bc5a5105a0e3c1c6807d017204dc0b08a2a862b101c6ef8aff0a0e2fcc18a88010e02296c5ff851710560e3218ac4390c16101c6ef8aff0a0e2fcc18a86bf07ee02e412a8c2f864234d21fbcddf15fe141c2038a5b14be21e42bf8a5c862b377c57f8bf3087217f4305840707ee0e3418a818f017205945154bf38a1a13ec04243f7880e377c2fe8aff0a2e290452983f7105a0e3c515805500f90fde3f787f514c20fdc581c8350615145e21c860b0bfa02e403e838f031a04da18ac255105a34d43f787f5062a0fda283c5170a0e021257fc4390bfa17dc3058ddf080e09b40ca8c2f17e6046442e87fb0b3a16842d287430376327c20e8e4515fe0cbc71885371605327e0dd819507fe09b410f8b00985f101c6ef85f70afe2fcc42e87ef1c4d2fce2bf84071bbe182c21c8e6f17e6150c093871697e710e430584071bbe39bc2bf883907fe2fcc6588573024e327c3c18c2e97e710e430584071bbe39bc2bf883904da39146028573024e2fcc3c18b9c9cdf065441c83ff04da2c7c5868e459c8a0a3c10b828488470c842114e6d991215f464c84251901399628684fb000d0e2e1c5837b12f139863fd885c9cb715cc2bf87169c73124c4cc452b8fde217221ccdf91bbe101c41a857d000e13ec21c852b0f7238e408c857f1a2e33542128cf08a5714ac49988f70afa001c27d84390e82142428384a51bbe101c41a86570bfa17dc30580ff020238e408c83ff1cb63984056819304d229a2730c043009230247314e5b87fe1d041308975057e0b3416b82d31c8a058c6468c83084a043a295c4390afa001c2498ddf080e20d432b89811aca38e221cc57d000e142427d8507094a124c6ef8407106a195c2fe85f71cb6040423484391cc626dc02481b1130202b4130852a8873377c20388350afa001c72d873909f6141c25284930cae17dc30584691cc21e3c3db81370046264421c88229cc719342d3890f0d0e1ae2730c2f105e606dc2b98e55820204bc2bf80fd1ca9396e6ef84070e72195c3dc8137058a191c29b875b1152269272ac90f1321394e2258006944f16c424643e7835a0f9a251c2c31b410f061798837078230a223dc47b09461a3451341eb80fe07ac03d4e518b223ba2726c735123118c601186309c97146428482ca867b0bfc19e4e49804210c46bb864716dd0f1613383c49c8f193431f46318c8e18c208ec7ff1002200c38984830239391614784209c8326943ae4e3d8082231271cc573108d38d648f853f8c8a18a2080c1010a7d101e2038dde9bb3008c29b8dd89c27197c31686f4907b058400f883c915f0bc409743b18e6a1cdc2a183b08c1300a43044407880e04da306c7370661182607a8cbd1bb9101e45786090a6e008c2038dd9128216ac2a64407915e101c304860d1c1b38343e688f09c1b008c29b86471c1a35f43e68941086a0d3c6ee47cd8b5613e63e684f88b57191c2d54e0d858e37b60b1810e9bb3191423884349163059439e48af8faa101c3048ddd09f2151432a8ded0ffe206c40b8d670c8a19fc4c389f91b7a211a44dc8171bd91106121869c880f11043ea86090c1a101c2498ddf092e001c6fc856f1076267c6f6881b115e205c44d88b107f61c0c65649998afa001a2ffc81b1bc1101e6ef86091c6a11c43228407089618342ff85df0e0619fc6fc883b1bb23b1c165899b13261f043c389990d3a02dc06080bd047e00a402184b5090e01ea6ecc4710c8a008c6ec843510763b1c4c987871ace1ffc6d7cdaf1bb937664a086e91c250f066f1892f0781101e2038136812711c432280bd032a13bc4aa89591c1a14ec21880010006024a203c6090c1a) (q (ReplayFast.packedGroup 6 0x2832223c54d0bce02f424984970b8623ec106851f006e111a28fcaaf0f7a04ac53687811566213409481951479142653686ab05e61e044268ab2888f03b4113845c88530084323843307ba26ac49389631296238c39a8cbf0f7610a221fc74912f110a621487550eb602dc1b2836700ad10a63dd87350a62158c5618a290bbe11bc3898522884f112c0108d7716de191c228442587ba27b2203c2610d022b821e8c44b08de31021ddc4b110610d76225830e86830ed422e433f88de148a18dc33f0b4a0d02187cd770b5a2d8217ac7bb0e6a14c42b48c2d145107ae1938e57066106ce07c874105ae25e20bdc84d1c5d051622582cb089a12a2082c8030eaa26bc39a878481c3124c07040c58cae20ec13689bc80d301040d94019880e377c00c831b00d2010c0bd8df907a2124c2e684250c02032c1dd855f132636ec062851503d608fc126897f0d0606b40568261046a0cb473a84b5028a17cc00d81051cc6109c397414582f601a4212831b01960eec06285151bbe07ac3418407003237e41e884930abe264c6dd823f0086004c4bf81ad015a098411a832d0e820c3c1268253028a004415e82f50ae63b720f5c1eb018b0314213851e818b142400c83d10b9a377c1dd806908fa101c6fc84930abe1ba44e98993084a18040bd8013106a1c142ef84470ffe208c409885719a634545c384291bba10fc062889d112605b41ae8af4818b1ce432b80c4888f05ec1dd864d07a2004c35d86330c72111c2b88d3a8a3f05ec1dd864d063601a42038ddf07a210940a280cb092637e40218019047e0954129824d0d06126c4c98dbb12fe06b4056826104ea08d4117832d12e1142618d80191bbe01a421284070086109c0d3828a884f196c6ee41eb82f601a4212831b019601f40b683d10b9a180425a8eeb008607ac00883bb084e243c29e852e884f1094034831b019601f40ec8043077605ec00c8ddf080e1afc69d87d905150eee034831b084a032c30084071bbe0f442498df900321c1433f84710c8a117c4c984b50f0e121c6b3869d100a08fc1dd4425880e377c1e885cd1bf220d400c87050a12185c2d884250e4e11c46764425880e0f442e680190c2e16c42da85910b1e164c6ef8df90a120c6c0098493106a01a402187050bbe1a0c24d899b0f82147c2128aeb084e13d228fc4f315de109e05b852d00fa058c12a44259bbe101c00c87051bf220d40bd831b07a2004c28485cd0c2e16c428c849300d21a0c24d89930b66195c213842509ba379c5548733019a34ec3ec872e8a33334c68a842519d9145e3fb88131a7514262e788570b26185a151c2a3140505ee03485df080e377c00c87051bf204ec75d817a87b727bc3c7417b8c8e1cd43dc88350cae05ec3ff8803100209542d589a513a61d6c44a82bf07f20ffc1d0839902be060c19886830a3d05ee39a87b907b605ec3aa43e58b5625021e8c31b13310d8633b872e80d3006418d857d000e119423985cd0926377c20387051bf212d432b883506c215c429e806919da33a442b87b90b2616943f78e6319d611a44028de080d30c6c2be800706c210fc29e85391bbe101c00c84730e4e377c203831b1bf220d432b857d000e1734249806904c2006438285df0d0609a424d89951336250c3e08d4909e6193405b80c10c0206b405683d110d10d8618d857d000e12d46fc801908ca11cc2e6849300d2377c20387050bbe111c31586330cb6157c4cd89930dd21f046dd878713a613cc060860106c21c9c39782990d0609a436083e5035a1ffc394828b07b60124409889c86c320d4239870519da215c3f7897d06c2083a280c4730e0a16bc276861f1a8510ee01b80b0887303cc6e243ed89da014c27a43db906a1ee44464069807e377c3418069046e0904122823f080e00643828df90cae20d436989951336264c29d87c107b60f9600984931bbe37e432b840700321c142ef847309e603043008eed07ca191c39a80c487cb193441186c10c6618e422385711b490f6e18d8019000e112c2b7857b069a11243238d3680d30c6c743899d1c72377c203806900310f5e00088c887ab173426043c988e2125c5e988b717b50c6e1e4857d0032377c20c826b0c8a125c20387050636153431a865508be11a43e78993189a03fc39a8dbb09710f4e29b882d17d50f266ef84070afa00640ae85cd1ca213020e1c6bd0d7e20b4326410385261cbc10d828080d3126c6fc40558e0a340c4058be0803315f46ef8aff00aa2fcc28384390bfa17dc305810300320e3403481c304aa1afc03e86bd102a05d434483e4871b18ac6ee431b8a8a111a0e1c06904aa1af4319844680d302e401081c30d7a01a4185c161026d070e3198ddc8033377c57f805500322fcc28384070e02070c6408c89084a32620e1cddf15fe101c380860b08720c2c322826b0cfe0214249850703860e341e4842516560c6c5f343c99bbe2bfc5f98507164e0c6c5e9438d9bbe2bfc28384070e02182c21c830b03861914135867f010a124c5928bcd06370fb46ef84070ae615fc0938e5b0cae20d4696843b1a3d0c2e6ef84070e022bfc02a8bf30a0e2a3c54b84251549040e6ef8aff00aa00645f985070c16101c20081030e0239b2081caff02060c6c1858e5a8637040c6ef860b080e100457f805500322fcc41a8c8d1906109464e41038872) (ReplayFast.packedGroup 6 0x122c6bb8aed0a76013c50e41ad80ce1c0c0e082ed092e06b42388aad002606e405785d104c62a5a0dcc043009611d45138a96835b004c033852f03360a6405980b1008611d41ab8245035a06e4523855514910bb600980670e061f1455041c18026019c38181c1092e0bb20e0c01300ce1c0c1af80430162066c0e0435f8bce004c03387030382066c1ab8c7483832a840e08aa486af019c297819b053209141348a40868713b4188c55d041a33fa176caa103360a1e1358a5484c715540ef41c189aa15741068ab483370a4c297416988961c0c23881691316263429d87c11aee25bc4f68609092e17c20b4c47100ce112c381867f02d2125c0cd80431c2a25bc4a085ab050d066e381897c82d31c0c4be81690a5e0a4c111821d053a1f146b388090ffe11c4009806708961c0c33f819b1c2a25bc4a089271bb6255c27880b10cfe190c381869d047e02f40be8dfd073a0bb449b419b8cfe010c6fc88cb0cae37a44c941698cfe190c23887030d3a08fc6b3880710121ffc4da801300ce2a8466c848b038202f40be841715e237f41ce8c91033638540b48e0908ce235c243893b045a08220e0c0130e0611c466c848b00ce19fc0218e15033714dc67a40f180321f544618cf90d1e072457883890a1101c63ff801919f201c407785eb1106102c64840ef80321f540fe40718ffe00641af8355100a324463887d5079e22e2033c067092e02dc225870308e213c44aa86e911960a1a033c0ef08de02dc22587030382032c0338995133614ec3e084f70bce01b64b7860880cf019c13487030cfe0bf4143406781de070403980cb00e201b4033846f03361c0c33f826312aa255c3da87870622090c4f58ac50d3a1a7c00d816306ce18841ab80f1055a03e2188c1c104c6255437489570f0e004c077806708de066c381867f036e0a1c05a865704c23614369840d10660c4410688ba86231ffc6b6881a84c7070406580ef08de066c05b844b0e0619fc27b85df0bce17ac304864512de250429d87cd13161f546b3869d0ffe090c0fec40d1185070624580ee83370a7c297414d892602d2090c7c309e103be381812108ea03bc14b829f0381048622580cd019614bc090814d0bce37e43048023068615da0a6c70308e202dc22584f719ca256400c853b12de0692090c4710a9a1c0c066852f089619fc2948261029a0bf4090899505e614ec4b782ba829b03341d140ef816e19fc23a824501de09840108b6c81df11d42978703006e03bc1228b790026336424a8bd30a8606b4593826304ba096c20581fd1912306c188840312723a940cd814d029231b41c18aec8a871c0c294c26917a507061228b7882431c0c0908297053e2d4c0e082450199070624b8013186d048601b87030a5e27fc0098c37092e150c07780430a5201b40388d7100362b5c2aa8c4f0382048458945558d9a00622a1c70301a2032c2978475091630d2297c6770e55025e24b80968a171934169850a8a5b11cc32287030cfe091c34e451f9bde146c16545098e121dba047c08f0f3a1fec244899e811f1fec244885b10b217642ee8c95163a023c543808b12ed023e3fd848910b617642ee85cf194a147c58e8c9510b2142465586e51786023c4bb451f963a17a40ca8007075604da284c7fb10b6176464a85cf194a134c2ee8b1d10b21224069808f17861bbc4cf44898baa216c3cf4447888e2a04541887f150d111e223888b11062ada223caad11022ac21fbcab311162ae21ecc613003108b62c985950691025e136809711d61a8a0d2c09501ea00e422e82270ce619bc33c899f0b961ff430c86130b6216cc0d283d9005208b21ecc039017a03b4099422d8a9a010c3d7863d1b4a1eec2988a1a834b030423980ef14622a440b285310e7904ce10680950072004c09981a50ffa1864309873d0b6216cc22e8677132211c4518869107ed06962e58b93092e2a8c54d8555153904ce2a687bb0a622a9a04ac0950266117204ac54d001e06942f38227045a19cc33b866f0cf2267c2a585470a3e03040778473155e2a7c54a87bd0f76111c2458095102e230c2968db3091202c405785a107b204b443085088a5b16e44588a328a3f153400781a50cde267c33c8677045a089c07a85e7005214b428f80ed0f5e0aec0218a151442287c2648a0f00e22794094812b016a279c4fe81bf0f020bcc50483d9144914b605e87af142a135c50f451f8052003c07a85e7153e277c22387ae801f03d42f38013001e089c116844d141a147c01487af017a03b4546451f818203bc546400f8026179c29680c10a5e003c28f844d151914be07a85e7089a03045068a8d01d63b6a296c52f002603d42a685e700521134506801b0f5e02f454685430a5a04d43f345438ade37ec3f2451f802603d42f385430052147a2a1c013092603d42a685e701d612f425a85430a3f147c00d456f8446089c3f245438bce009c077844d08e60a5c14d84e10a0232dc5b88489048216e440c853d85c60e82297c013092603d42a685e70a3e14bc00d8029004e0304239844d151a32dc66584e101de118c24487bd053e0a6c40c88c28a5f179c009851f0a5e1134665452f801e004c07a854d0bce1ef43dd844d0a5a1ebc76d80c1151914b62358013017a2a34075806500ce32dc23882d9102e193426086c10ba618cc4cf451f889a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1134381805d092601cc493895709da179c33f86450a76262c477869c842700743818d9100e5074600e844d0c8a012c238819b0e0619fc0e38cb70bce15646bb86590a761ffc4c5869d0a5a08fc20b81790a79071e322847100ba12d4381867f090e122c2dc804300520aec0e38077047e1a744c3854d0cae36f20e3c48b003a017400780ca835b028c238819b00ba124c00e87030cfe177c0d688b30c8a1134276895512b2255c6ed853b0f0e25bc4f684311ace1a7439e83551cb106b6051805d096a06b40dcc5b1090d066e02e84bb003a1c9c0cd8e2b035b0074025870301e1066e00e85e50e4e012c381844d199105d639d863e82d311c467240a78b9a10dc1ea40a3814e007402581690e8a11c422680a282d322dc02e40a98d92247a053c05d003a012c381847101520f5426085d3014e017423880a909821c0c00e83d50ba605a468c85531a1505a600e87030ab6155c68340a980ba0074025870308c602a2078c4710153113465c40a7998e33242a88cc4814709ac5e3409d8bb221842d084c080bb00740258703010a001c136849700ba20ec04e821f17b62f8439388a5113e2f642b08bdc81431994222409d8096001c24b808504da1c0c6618bc905260a1410d872a80e711344b7405d8096284201dc5d90bb60fca00ec05d003a125c09b854d1bba18d40398c4d007603144a089931bb236ec0e84073803a377431a862b0a9a195c09b802308e2191402e84970cfe11a46de8941130e10d46ec8c510eed01b60118537058a1cdc4008a9280d719a44ca405d8832007201dc01d04da125c1ef401d8096019c0038703003a02dc05080a308e200ec134806b00da25f401f82450096001c24987030cfe261c4c6805d0dd2376c3e088e11c3e08ec279805b10660c9c2f5801f06020f9a036c06b007e091401d82690096001c00e84710146028424987030cfe191434e805d09f101ae00e8471016e032c035804b000e124c38185eb09e62554374845f1bf101ae036801d019a012c322803b04d2001c05180a100ce124c33f89870dd2126470f883300d6103405383f30c1a206a035c01d0096001c04e8471007609a405480670926261c3748e1f048601cc3e68df9097612d43ea8819101e1ce43bc8e85090e39d45bd806b003501ce4c387cd1bf21f543bc8b8900e633ba054c04b00ce001c24989870dd2387c41980cd00321ffc053840d10121f5445c872b0cd63772036c01d019a012c322803b04d2001c238806709261c0c33f869d0d3208fc12187ff081a029c419884b1d8e265403686ca814f006445e8e110fba1caa036c40d07621ce41698331073100ee0258007003a11c405b806709261c0c33f806d007626544cd89930c8a032c3e0878709e61a7434c85eb04861ffc3658df90e6a1ce4038c7d51bc100760258007003a098405484710096001c25a8df90e0619fc249803b0c8a01b44c987870d321ffc34e8243047e267449a899500ce01c44e886cb00221ccc39c8d8105a620ec28489750faa0ffc09d406d8096001c24987030cfe1b54033cd791bf100ee33f8245007e08dc6ed8e87130e2674385401d807602b4238806d0e0619fc322897d0d3a08fc12186450096001c2ed803b00321c0c6fc84b500ce2504038801d005210c46ec80a700fa121c2c981b7107609a44308a6109ce2fea053c19302ea062477581b70b0e20ec13482010f66228a038c0770e1a0624243406d807602b44c38df900cf1ba4025800709263b840db405d848a11d433f8987131a1ba46ed88e108be3b1c770823b10660c9c1f9840d00ba104a01dc043048a11d40258007014e00ec24980190e0619fc010897d130e26343748ddb11c208dc02d805f04d237e4060815f08be2d92025c70300ce004c038849700da14ec4c581ad009601b429d898b1ace1ffc33f864508e21c0c34e89410dd201c424b8df90cae05a4130819b05fa361412180ee80db01c424b804b089635dc0364071809611c4225870301e201c433f864508e21c0c2204071837201c46b341b9809611c4225870301e3262c4c6853b0f8235dc4b784f10bda1822038c4710c8a004c03387030cfe1a74038819b01e206b6058897d008503c6025801300ce04ec05e828680e31ffc025801902d2004c0338703154233e403880f1107221ec6818cff02321f2a025c1690026112c381867f035a012c24b80bb017a1f14322847103720f240e38d670d3a1ffc11f821f04860104205817d1bfa0e7417185c70b5a25ba0e3c44b1316263429d87c1068610b20dcc26b009706b40098067037214bc0cd82990162010c0258475083e09141348b3f1682289c26a8b42837306b40098703037213541888cf48373004c0338703038e33e4109847519b206e45138467015d084e009806713ba11c40dc41c7835a05a438184cb04c63394109825d05da0a2419081b719420fec0e342898072051c0d241c799420ffc0e3881b15e6230c0c1803905110bb60d6826309961c0c67281a7042509760d6826309961c0c2458ce48427004c033870313ba02bc05980c1009609142468b810b720a3412d81f504ba084c13f840a84c706b4265801300ce112c33f81b913ba02bc059803b04c209146358236837306b4033844b0e0619fc2e88cdf0c8a06e402181c10aaa069a0e0c07d00f208fc6af8a2d0d3906e632287030cfe) (ReplayFast.packedGroup 6 0x9041318c71002631a2131c04304c6055c05641ad96fe004c0d6416d82a609cc1a1841d05360fcc14a871502da09045c084e909ae0f4a1f9c1e506d212fc05943d382a609cc38a816d04822dc40098b7c86870ff40a982730e2a1a141a182950d7a18ac25e86f6868709cc38a81c3048200d414b824d150629f426484bd14fd09361268c89099612f4648424d89d2138c26b8c7d002632120e1c24d019a0a820a9c7150d0a0d0c1fe832b0386054c148828f051a0f4c1f983cf18b6138c63043f386560ff41138225091a0fcc00c836908ba11345888c58891b1354275842d89ce3244201c01319010fce65083d989d2135c63f8013191d0f4e19583fd0d0a1254537849916220f3c1b4ce2b0031054e0e1834307fa099c1138225044608540a984df052e0a5405d8a5082a7070c1a182670e2a0da40a98241017629020a9c32b04ce054c5d68a4f09d6138c26b828917460f245d2415384ce0c6c13185a50b2a01140a9807700522dbc40183d286d3070c1a1832b07fa099c38a829b167a2e7c1208b1104c616541ec41c386860ff413381c30536037c148829704822cf20e1c34307fa0da4147828d0386120c120808083871a1438a832b07fa1afc35e83cf16aa090403e85bb03861fbc2548150879f1afc3fa83450b2a070a1b4c34306560ff413380410e2a1a141138225044608541b482a114a22e7c11f84df063608cc6ed8925079e2edc028836f0ffe200c10743cf8e2a2efc11382230d6e1ad45e18b4d10fe21e45de8bc10fce00621b4c3430656099c38a841d052a0da41208b3b04c6054c560816702610da634284830d7a01f431581ed079d0d0e38a824b08060da41a1848301be0fcc35f434386d2100c342824b0e2a099c1f383430d7e1af44138e130bb20f641f9c2a1071e01f21ecc0db053617ac1ff83d886871a1438a826704960ee41b483e70686100c242842d016e036c14d83f30bd60ffc5e2885307b30f645de442d854210540ca85eb017a28dc52c83010aa90da61a184030d0a092c38a83b904ce089c1118291051e0da400c87bf0fd210b424680bd0a2a39fc2988d16885b0ee43df84830a6214541ff8c9a86d30a4438a82ed05221a1412587150772123405e851508de04c432380230a6e10d4493896302761efc2f2844d0ad90d0e201868504961c541dc8227044620cc41b865d0dea273c148828f0686121c24c87e906d202f409d436989060da21a1c0190b9a0d0c30c84a888071a1412587150772099c2018291051e10b405d848d106620dc32e89cf093200642e686111c56209c35f4499893221cc43a8a8089332ab443b8a82891b0a3c14887150d0a089c11184950932111c1b286f10dde13b45568aa113c222242638ab5152e1f843cc848c89db089c11188871116277c5578a9f0fc21e64264863f0d662a5224cc291044e088c00c87bf0fd20d7c55a86f11cfe2a8c2648a98892b2a2454186f114fe134c2648a8114fa124673f8018885b12a4216448d8d6618fa243c945090e32a44398ca2890f21bc4368ca0885b1a1438a842d08cf197c74444418b021492216c42d0a9910de39b85e0885b100c14782910d0a092c38a83b9044e088c3f087350f7210b421b844110b617742e7813108ce36b429b808b154d119e597888b166111061dc87fb0fde1afc1cc839d08de0afc0bc80210a6e2a4c4408d10886f10b45428b6b1952324c027808b15c62c6c0ec85dd1946216c43f87ef195d10b605c83ff1509100e342824b0e2a0ee4133840307be065421684a90df21bdc315865d0d761ee43f78b090bba216a216c22704461fa46ef4419865e03fc15e44038d0a092c38a83b904ce02ec1f383f30a990fde1fb8bbd110a2efa1fbc889110e2fd21f9c227044620dc3f087b914ba2ff4602829b0bb22f0442d88810fde300a1f3c65f0ded0f7e071841505410f3e1b486f687931fb400c43b98c9a21421d8ccb1051e30121b4c0130a4d0d9e11382230f7e1fa46968d29180a222c1478cb086cb0d94148828f05260fdc544436597f6298414f829b1802222c5e2435f844e088c3f487bf157a0a4460243578d7e0e1c03e435589f614340ae434380321454715848286231fec6e543018bba176c37c416d87fa05b420e8bbd0542099c066416d8656036c180816d05122fd463b82690772098c0ab8b2c8603036c176c48304bb149c009852282db036c12e816d05131c14195828704c601140ab80ad04ce296426b84e917b2004c5e5428794ee135c2748c6f0026319a131c685068a1fd43fd8e130d7505b61958b81189e31dc18d82b118420d941b18d2315e61fd40b6834484bb1c1c1218b8083731fbc417858d10b5066e70180a383d60af202ec0990261012e3088018803b007422684710146085410d872b00961c0c65c805d014619944cf85d308c613040dc819a84272c140df8bbc83a305f424841c7857e14220d6cb7309ce292a051c0a3035a066e025847100ba124c00e87030cfe191422681d113da249c29d8957131613b42788d670d3a179c404819b038e15640bc804f15cd066e00e805d092611c4381844d03a227b4493895709da179c0cd853b1316359c404841709e202dc109850483a30074226804b08e2066c02e84930e0607442998073124e14ec4ab898b09da13c42f380b704262ba41b484170a09084e1098471003a)) (q (ReplayFast.packedGroup 6 0x1a8c4c987870c8a1a6201ac215006a20e413480610e0a054c055805501820a441478293043e217c1ff81af16660ea425d870504d21a0c2a489dd0c0e0bf2060c035107209a4030815301561c141138223042a30040b586b110be301c441887d17f6301400c87e70a9902ae0a9818b006a018438282691072089c10a81c3169230045ea816b053e030442f80ab14c1070e0a9818b006a01843828839042a0a4414782931572217c6768b8707fe0ff4029851480ab089c38281c300aa0da41b280130346139c0e241c383860da41b284d5038b34941498bfa8387070c14882931572132c67641c398022f5414f84cb14c1068e5e7829319a5062e01a8227044a088c10a86df052a0a340604153806a019e08c854c80c300d439080610032019c125818b0b9e21740a985930d7e1854732821f07bd062e030803506aa019c125806100321c8401a82691072089c111812306be1fa43df80b7171633c41d880ab80a60ffc28a406780c21c8401a883907fa0cac0338291051e0a3410f8e650d7e02ac120807d02a631940b6c7f50415054e2e7852a815702341888b5480cf0cac030803504d220e40608295053610742fd81ed1416090459d8e6116910186390803504d220e4030828f052a0a6c033836517f62d24600887f180e02ac195824102a62eca055c28f082a0e3c0e48ad080cf018414d8295051e1c8401a826900ce10540c5807701560cbc0b68b42831739840a185dd0bb202cc05c8195146d02ae0308067082a00d408c829b052a0a3c390826900ee0cbc701816d14b202ac23f8483009e062c565416d8232380c0b686bf08fe120c0d1818b871207ec4bc818b01f1068e1cf8e0902c22b3443f8ace82db046470180ff071501de5d58bad149e21fc0e48bb1071e2b1a033c06105360a541478721006a09a41958077167609041764061806a20e4033806107fa0cac653807718bd01860338721006a09a441c8061194e34941ff88811a56208c1b3813a80c300d4134872100ce092c0b6821f095600d408c82690e42019c125816d0156120c01f802108de018422581a3014a21741dc87ef0c8e10c44a08ddb0186272c29b8c971a1e342a0d1c03504d21c84033824b02da0464185416d977a0ffc1ef40ab84961c8401a826910721afc0d1881510ba17742ec852301aa0a4407181951609019e390803504d205b4055832700ce04643fd8e610b3617742ec83490386148c06a829101c606541ff8b008387092c390803504d220e4341846f0906008401f823d122236ec29d892f0686380c13483bf04620bc44ba82d105a6191c29b843480cf02ac193816d04961c8401a826910721a0c1b280b70542087c0a1803f047a2444743853b133a068c2378021038610c421a844b0ab614940338e728387187432386d31046222c43f8cb283470d9405b872104b9050e2418356815705b41258721006a09a441c81c306ca02dc150821f034632b4442887f196232cc4118367028602ac2204143963e07140a183018a6e32720d1c035043e20e4390822704460ffc44588831d4e31ec69783a9074a0cbc413881510462ccc62b87e1035e02ac0d1879b0f4a0c642d441c382da092c39080350232070c180834387fe0c2c1ef4301806a1c840b6824b038617742ec8231023209a4180832f173e0c2e10f85488603380c18282bc846309a400a823107be2c040ca80b484630054148821f015d070e08c80a510ba0ee42c9859d0b421fdc3f7839d03860ffc445888302f214dc68941c3838631841978e310a6e32620e1c88510fe32bc63187a1083105b6390803510720ff419580c105220a3410f816d18ca31845aa887f0482318c24180cf0fde12bc42e416d87fa20e45888e61195a023443f82411966054e24187f5041601f2060c32b07fa09a441c8bc5173e01de5888e60806b089c1128223042a1a1438a815304e600d406a84b1130a1be437b80b30c560c0442d87fb0fde1aec35c86df052a39941fe832b18c2317c43f8c62806b054c13987150d0a089c112822302da092c1dc8035053610542f581ad038601dc3f48aaf1a4213a422e8cca80ef1c540a9827302da092c01a829b082a070c0d685eb0d0a0ee4113822300ee0d0c55740778e2a054c139816d049600d414d8415038606b42f586850772089c11180c1008601dc27484d71bf21f84665801319f501de14d822704462fd45c08a1f1a4208c43f08c770cba0dd41bc86f51842101403b87990f423b4c01441c3835a17ac34283b90f72197437b81c301820c2c5fa8b81046231dc1bd83751a461d4c610430b8d0a0ee43dc887909d20c2c0098ccc86170dec1c7828700fa0cbc3598b4c83872ab45248a5910f208c4558837b14ed00d6342816d04961c541dc815304e6070c15080d10bd60ffc01a81ad19422ef41188c5f05120f4c651887912b60e1c1858ade87a7089c11183438fc237e2144c22704461efc3f48ca2835b006430d858d0c3105b60a982730e2a0ff41a1816d0386090401a82970d6e098c22381ad19421354216426380320da473f84bf0df106b622384eb07b105b61a1815304e61c5420e829505360fcc0b681ad04c6090452485e5110a139452685811489098e0d6832b0512098c27284d314e2004c53941ad8656292c53c824104c505b614d82950656054c139871502da135427584e7035a) (q (ReplayFast.packedGroup 6 0x36c03e41e7967e2f4c122829f00f906ee0a9807700c200d434081e7037611bc2dc814b100a05e65a387ef105d052e0af817d02f200fc00f814a83cf090c03341bb82a601dc092806116822cfc0dd8b3d05360a740f68a410996148a0ddc053006a0ff4055847503171c641ef415380ee014c01a82730d0201040a983fd0316057c0558179048a007c11b891511c2082a0c5c18b02a60ff40298273006a0a3c1488061080a01540dd8159069203fa0ddc3fd073a19143ff86810082091411b8ddb130e11dc35040558ff601520c5c15307fa00d4029868104e60a3c148806103161b3c25c8b4f064e0914055807d073a1fbc623418b82a601dc01a818b048a02ac029812505220a3c377806100fa079c0dd41d988de19140118431086a112c29980190a4906ee0fa85cf06d206ea0c5c91511c2054c1fe805304e60104149828f052201dc09281d90316173c0fa815f015605e400f805700be02ec19f418b80c2062c12f420b88ee017a0c5c3fd0ff61fbc1ce818b11022d6c1d48afc83b3054c1fe8293051e01dc03085dd0a9a216c3fd87ef073a07640c5888b11022e0a0a9c28f00c2020402986ef0dd609cc149828f052201dc0928061106600d4121824502fa01f4202846f02a619140dd852503ea112c09881930bba008c21889411bb61d8c3d88a690c6e380a0ddc50d0889054e248821480ef04940308053006a0ffc03b8291051e0a4c139820b0102090c0a981ad0429054e0ca83ff024a01840a981890a4a06ec58b8b190bd222142c08b1a837717740dd85a504bf216c2a6420b848a02e4521407787fe0184029803500ee2cf410e871905420914105421d8bd606b45de4077824a0184029803505360a7403b821d1a8a1bdc33e8245007e290411b80b9049b2444003853b035d087603b8035053a071414d812500a60624291821d04be123a10ec597091d01de01a829d038a107414d812500c2054c0c48525068e00d414e81c505360494030841d02a6062402985e916862fd432f86950dee2fe431c837b071e01dc202832f0715062660a801882a712040c4807c824b018402980350dc61bc40a981250542087420a81c50951087602981530de2018401a880504860cac5a38b3b0fde20bc2ca8344824b054c02986f10dc6018401a820b048a0a6c01a8b45024a1c1c1ff80e28417037c06d81c58e0e17ac0d68bf482a7014c13384bc80c3014c01a829705320a540a98061041607141248267100a0cac10e84b10e0e2a0c655824d04631fbc48e421d842a148c1e88524841701840a9828d052a0a6414b8053006a089c10e8bbf177a27c41fb870710fe2f045e187ef041608c429185b7105e20a41c28391072a2e7c5c68ac917760cbc08481b2846312b4357885b0f31082e3298764838b01840a9829505320a5c029803504ce082c22381c509621c1c65084e7080507161058297051a071413381a3007e00d4340806102a60a5414c823f00a6001c10a844b0a4611bc12f82311a8a1bdc3228d770c5a250429d8ddb131608ec350832f1002351a12fc5a10d1a216c32e86f684630a640308297006a0a540a98215091e148a105c297051a099c0d1803500c2054c14a829900a61fbc42d865d04161bdc34682150a4616dc24742158e0e2a0c64884d51941082e25884b708ea1c1c4318c88838b00d410e825e80c3054c14682950532014c01a8061038a092440281c9178632ac1338707096107263f785ee838b0a3414a8299052e014c01a821d04be12f41338bbf14a21c1c27d81c880c300d43408153051a0a5414b823f106601845a782671b762ee4528892f01160f0c580832b049202e40ef4061851a0a5c0308153051a0a5414c8053006a071423a870704c632220e2c0350d0239940e241c9976e1a4c0288bc3072a2b220e2c0070896054c1468295053208fc02980350cbe25dc37b864508ee35dc3458c890a7612244c58c8b10f21a820e1c0f91c1225e20a9c23f006a0ff43408249007e054c1d3823b1bb6261c488853b04ce014c0d780071ad612c20d7c44b1aed068e2ee85d90165054e1fe83ff052a0a5c0e187ef072a068c0a9885a83470ff40e18385035e221c445828d03462fdc5d587a1074a2e5a0d1c3fd03860e541c287ef035e221c01a870704920a3414b85b31052068c00c87ef175e293c563848900a22e9c5d48ba30aa614345d041c3835e221c440888b07fe0a34113822317f2300c00c87e70f422e6c1d681df161506be01a83fd0d0208fc124803f018d068e1978c1c80cf09140be405380ce014a0c5c3ff16b22e141d4888315f607645c041538bba173c0fa40558fde0e72029c839006a1c0402a815305220a3c146829319da2ae45c38cad00a602ac03e415380aa20e401a801d0e02062c0d1815300fa02ac0d7826d18020a745e241af808635720d1c839006a1c0414c82691801054e0a980350e02007441c818b04d22d240298a608317035414f826d1801054e02a883904d22f52060c08d00a62a22055c3ff07fa05f2030c043016101561348839006a007438080551802144c28784fd17f6068c4fd855b17d9015641c8035003a1c04148828f05262ae465683ff00aa399427d8d0303be022c599405590720a3c01a8701052632b41ff828d170e0154122821f1a99015641c80350e020a4c1478cad1a4a220c237867f0926) (ReplayFast.packedGroup 6 0x2f4203fcc8f0992321a03dc3fd04ce00045fa8ca100df09f410b841a80c7000402a809901d2018c12a870702d1018e0008055013203a4037806319ca1c1c38280df0d7e048c3f788fb00a6209c2ea807b19cd018e238806f00aa000404c80e900c601f435f8123104e205403f87050992136c3428cc1006e1b0c22e8dde80ff33e424b86850cbe23ec0298e890baa348403dc7bf1c0101be031800100aa0264074807f005201bc23881230a6e342c2648cf280df000402a809901d200a41338ce517a21c1c38280df0dd6257c29b8cdc80c7000402a809901d205f405e80d901da01bc03180010452009403d807f01ae00dc05584210316323a074c0bb01b203a401b818b19ae33e426d8cc08317125c2e140d9955a2a7c2648a9481330364195809881b303640e2818b0e0e015412a85150d7e01f41ff80bd071e2a0204cc0d9038a062c382870700aa0a1c04c825506ad026602082670d0a124c02a83cf047e08cc48a8ddb1baa249404c81a3041e36840e4c2c70261068e18d87f5068a16544168b6e81b3062c38280130346136c0e48ccf0de203620e4c00110ea21b44338c7f199633341918421083607841bd8b23076e319a0d1c01303161c1402a81a2838b062c3828055000202ec2398a9501d200dc0d1c1a3196d062e2a688371a4a02740e440a188e2145202ac0550792028417c818b038a07263788760838b062c17c8055079234940ddc8370a99062e17c80a100aa0f242a6883703161bc40098ccf034711346ef418b8a9a0284383800100aa0f2417c815704ce20dc5fd85d910b61fdc3f786af17f21934324888110f22ef45fb83230fc1055e0fc826704fa27d2092c37b1c3503661338bca814301541e48463000220e4382826d0982176406d8c010bca0814142405581b201540508705092e04640c58cf88143153405087070d0a015406c846f024a134c267865f1bbe32fc3de80531726288442d87f70c7e34c432641259bbe17943de805319f5038e42d85d511f5028606c8ddf0bca15343de80531a41015606c800100aa1be432f84431d1218e413e821b0406028410687ad05ce377a06fc7070cbe110a06dc8390e0a349206cc369092201de2e588fb00ab20e438284971a05014e32f8035841a1112000c001006a0ffc06d80df01560494029807707f201540fa812911f501561b485cb11f500d600080df00a60364133807700aa00d4071829d05260a7c10e8bc514a205f441b812502ae2ee426a88fb177a05e62e5836882af0f240c58bbc81c71c1c0718bbf195a0a4454180bd02fa04940ab83c91942121c27385e50b0232020abc7071506324410a808b06d2174458c40e3851e071420a40df81b2010413380350d0201dc3838805048619143f940d98002010c066805304e612f4058400180a600d400080770e0e0346322897d131614ec1a6808d889635ea000c03500ee11d405d80d10d02099c122808d169e000448a8dd51885034603b80bb006a11d400f808d8d02099c19a407780a612a4029871900aa00d437c828f051a01dc1fe8243011901de01a864501a2014c38c80550df20a3414780df00ee00d40ab808d048a05e40ec894107ba376c4d586cf0f620c9c07f84b901b214dc0be839701c6068a06cc05300aa01dc01a80d101be1c6437c828f02ae05e40ec89411bb6036428684b9034617a414441a3868e03620bcc0d1006a014c38c80550df20a3c1468157011a091403b80df0306101436b82bf05c638243d88911026e26a42988b5082af0ffc098805500a61c6406880d90a1a21c401a86f90d020a3414780df00ee055c48886cf169e0c9c12281d901560f74202839d072e26ac25c87ff057e14dc3af41578a76076206cc05300aa1c6437c80d101be0b2c06c852482a70afc70382d281b3034400c803500a61a04146828f08de015403b8645004614cc21a89410a760f746ed898b13561b3c3d88b4f1c520c9c12280e3072e03640be40e3857e2d4416940d98032089406c40df8e320a4427f86f881a300d4068829b052e037c07183ff048a0202068c0d100a612a2092c24900f9034602980550e3200d411282230df205e4290828f051a0064068807d01560234121840e81a3014c02a8077006a1a04225824518d62d3a03bc71904e612c437c405580aa01862c6859304bd01560a9807700aa0984092806100a600d4133824502ae034405981a3037611d45ba8a4709aa012c5bb41bb8e3205e40f282a082f31c642914157806a01dc122805504ce054c092806100a60ffc0c481570bd61c6406a852282af2ddc5b3847505360a742914153806a01dc245815300aa098413380d50346097a0a9c077006a164c2d0848e80ef0154130812504ce010c06680b080ab04940308053006a01dc0a981bb039207b406d81790e0e12440f38243082a015415081f50dc21b742ee885b04160e741d08157044e0d2440082d2844f2f7c52f84d517f1082e2db88290e76082c4ec8a5114b218fc444876514b9082e113822503162f642688bcb08ba37e20c5c5e51bf105e6240818b100a090c0bc41ed806a014c030812500ee054c0dd81c903da062c402824704622d1a0f6c03500a60184092807702a606ec0e48707092209140f3cb41168a2d0c14f84d5148107260f681c90e0e11d40f341c98e32038c291818b039220141238b4683db)))) (q (q (ReplayFast.packedGroup 6 0x124c00b809b0e0e00740038d4d08ea091402687310a9a1ef404c82e7092233a2026c4750e0e1794110867704b62de40268b808067015403f8493000e19dc11580170e0e179400083ff035a1084650401780aa01fc2498007041a01dc34285e5013a00cc37080170a9a02845108cbf1a36175442d87f701b2391a00bc09d00ee00cc372805500fe124c00386770f7e1ef400b843b08b900ce01987bd0a9900ce03b807f0926026402a8007013a19dc22585e512ee14e40198a210b16113c55784cb1a6100ce03b805512ee14e42a4807f0926001c04e86770bca18441b485b50b6600cc32689228067112c22e8d3108e600cc01b804300f1026603f84930bca015441b8d29035a25dc2e5861106d216d46788af7013211840a485c9093e066447e8952813b01dc342807f0926119c03f809d013e12442e780a50a6234442648ce0813f027403b868500fe124c2f280551a42135c557809f01a217544bb40d18bca288406880d910b5027e00380371442197437b809f0682380c3d387a9065e04bc63c8159023503662c9859d0b421fbc3fd87f71a4e31e4401832f1c6214d468640d180ee19342c5885b0fde1fdc6d2409d80ee1a142f287bf0f7a193432e858b10a63634197809d110e21e40528a051412288c18d837a814b18441b480d8813b179450f8a07045a184203bc05500fe124c2f2800110721c1403b80a501a2198c4d0854901b621742c9861101da1efc04e40db80aa01fc3828001092601dc05280d10a9220e42f280db1a5a18441b487bf01b316cc4c840d190721ef408c8d2c814b015403f849301370834003407f80fe007404d407f80fe02940788055097a014c06c409b80fe029407881190136036400980de813701fc08c870501e203a42f2805500020344397809b01b6340c41084bb0c210346382865b0cea19e44cf80db1a0614642e98368813701fc08c80e90c9a1794000876b0e5e18d431c80db133e05e435c407f814a03c4074805500021cec4d08549013618441b485b300fe034469d820d0f3e35ec382872f0a31034600e87070e6212f40298cfe814b03a402a87b70f7a1cec2a4809b035a18441b485b50b66369469d8641003a1c1c340844d01a211c402180cb0381026e02a854901d2198c07885e50002026c25e801d04d20274397821b04fe2fec4fa80a4813b1c1400e8a1f014a036a04dc0550a92198c07880e90bca00040038cfd142a112c04d809d014b02946c340f181d201542f28001107220dc25e8d7b00a6152422580f110da21940ab8a15013602742c541578e7618442d98d0100fe1cc469d40f199f6285c1b4858b08e2336a074c0550f7e03a441c84bd00a614c467b40e981d21532076c705003a00045108d291a421e9c052872f0ce218fa074c7bf00aa1f7c06c84bd0026046406fc44d19a903662f28cfb0142341206bca150026283204ec7070e6233240098cf881371cec2f280130cee285467c83b50e0e1c14342407f8e76192c3e48da480c7065409d40558a9a20dc02a800100c6130c133807f003a1cbc24b8077013a087c04d86a50cb619d471b87b9180901fe133883700c6015432f8ddf133e152c2f287bd06d201fc5fd8d290dce014a03fc6e50dc6014c5fb406380aa000403f83610cbe3774031854c8133341459b84cb03c62af2031c00100aa01fc1b080990dca19dc03188370f7a004c0298d050996113c55e409980020154031847100fe0d84342865f00261bf404c85e50a9a02840ab80e30f7a1fdc31f864d0fbe14c438740a18b9e18442c9885a8133000402a807f06c2377a03fc00100aa018c2a6883700fe0264397826d013a086c33a8285180a2f3c3de84d900f5026602a854d00fe20dc32f86e30dce37742268267179d01fe02a800100ee170a03dc01917f5018e02a800100c601dc03d87310cee170a03dc00100aa018c03b85c300f61534000805500c601dc342865f041a01fc3de8ddc80ff20dc6788a130c7e1fdc4cf854b10b501ee225854d0002015403180770c9a1ee46ef85e5197e34c203bc01d06c20572031c0550002018c00e872f107209b410d86490cb60a145ea89f30bb20464052863f0e862172031c06300aa197c371854d106e1ee467887df1bb9018e02a80630dc61b9c0dd826717a9018e02a8001003a1cbc41c826d0c9a086c32d828517aa27cc2ec8119014a05d202ac05505f2018a037c0010642106a02ac055003201dc30885b300de01ec38387050d7e1a1410782550d72113429880bb08e6192465a844f152101ee037801900ee18442d985b5035a0154133807b03e201fc43e886b0142035c05d807d0a2a026411f868108962d3c48884710c8a14ec70c843081af164c55a8ab90912351422440a1835a00640538013013202ec52d86f115710266078851480ff33ac55b84cb09ba34040098cd080f701540d6806f03e607c46448a8301760282037c01900ee18442ca859300020ff403d826706560d145d6806f18c101de2e785cd00ed01ee38287070d0a006402a800104ce01ec13e82170cc2106c03f86110b9e1734221407f86560ff42c985950b660d14107880318c501ee19587050e0e1a1400c807b0b9a18442c985950b660d141078803176101ee38287070d0a006437c86f70b9e3514308406380aa000404c826700c60ff403d807f0836085c13e8bd90992) (ReplayFast.packedGroup 6 0xc1fc83ff07fa02ac015809f0d02029406e883705a601ac19c80a1074208fc05881f5003217ec3de808310b626dc59c88cf075e08d2058c00307fe077c00180ab002e0ffc1fc83fd00560b4c3a0814101ba0d2a050c00307fa02ac00b83ff01ba00ac03582d30e8202941fc8011070a01f420282b90696005c00c8e650f7a020c4e0893680d70ff4035409f864e026e197806b8e820b4c4cb402b800600443dc87351002190c02a853700561d541d289a5116a020a02ac00300630ffc098402b8022005c40086430e6a1ee401585370eaa26946ed86cf006100ae32188010a6e37d2001c00304ce000c02a819502760044001802b00d601540ca81310766190c40087350f7214d43aa8bd7134901560088837000600ac3dc873500d60bc4179809b01fe190c40083c3064e25ec15f8757127e2754448809f0bd204c400b80dd00561ee441b801110021cd432182bf0eae24fc4ea888f0dfe26ac1ee89a51bb6000c02a832b02fa1a045a7823f0952076403e409f8022000c01580551bbd026e07f8643100224c449987631352233c4e9875711220afc4bd8937058e0724047c5e9026d01ae00880030056015432188010e6a1ee441b8063136226ec49f89350eaa0f140ca85370261018e3dc808280ab09b402a402b800620dc008802b00d6018c047826d0e02013437480ff13a637ac45040638e8220dc00082f1014a050407f807f100a106c15e8063196206e4657408f80d600ac0018011010626dc467873e810720dc047406b8056000c41b801105e601ac041808f997e1e42041c32f05e626c44dd8de3126a30a41e280f3172901ae39c82f3106e09b432b806b0099018e3b3808f196500ae3de802b0e82018a03fc741059a0bdc0a040798032160a031c0030022018c6ef883704da01344ce89351c4100ae00887bd0c8a000c39c8ddf04da195c33f87250099000e001832f002e004401587350061015640087b9106e1c0404f804c806312ac15d800708960d1c29986311cd21d1a015c0030e820c9c07f897906560b4a001c043002e353c008802b126224cc29d8e5d119e26046ae8261009a12c4018800704861a0411e800b000630a402a864308a101560218a6b05a61d040938140809b195c569402b8056010c00b8d4f106e12ac03f402b802e353c0218261016209a42584011802e120c2a6883700aa020c6a78043013600ac11f870d002200a4179843901e6378c1e0892f03263b641df402b81a2026c0418043002e353c02a854d106e00ac134897f1d0e36ec4ce892f1dc2124c03f402b81a2026c0418043002e353c02a854d106e120c38984b1019e177c00c87bd005601e40af804d184601fe6eb83c2809b1c4c3428483125e1d8c48189d306de01fc3ff820e8057001c22580430052356c0588cbf0a66064c1308563078624d44b5401181a2005c0418d4f00aa1534241870d014200440158029009a1a1438983cf0d7a0af44bc81070c99013600b80831a9e120c38680110a9a0154050807d01a2026c41b8001023209a402686ff0d7e05b415e83a317650136134854d0cae03440418043002e015441b804d032612ac53540d1802e120c0418d4f04aa01f40af81170a9a034417984391b16247c4af812313023122068c0170106353c24182550e1a004403e809b00aa153441b8001014203440a1837906fe1c4c15c811904d20e8c5e240d1906e005c4bc839307121afc63281190e25026e00b80831a9e01542a68483064e0cbc195811704aa1c34050807d002208044bc87b90e6a191c29b82bf07261d6c35f89a50b561c4a041c0550a9a005c241826701360c9c197832b04aa02840688195106e000407f82bd05ee0c0c13e8421178a020c58040d18906037428a40a1906e005c31c862f0e821af436087b90dfe1c4c3ff8587013f275c447409b84ce01542a68837002e120c04d82f105e6027c08c80a104aa034431c862f0d7a1bfc4738e7b0b0d034607f82bd02820dd410f8bc4814b0bcc3a087b28143153404f811901360bcc178826700aa20dc00080a10e820504166841b05062f12050c54d00aa099c04d82f105e6027c32b80ff0d9220dc49989b7078635240c98539025d027e00b87130d0a153404d82f301fe0bc4241809f0d7e1af431782bd02820f3c1c0409f8082005c38986850a9a026c17982f104ce015441b8483047e09541198ddb1b7624944978d59013e1ae43ff836d057e050409882c70e81027e317864d02820afc6d0409d8d9224ca04dc0550a9a20dc13383bf1266233c473801700aa153441b8267077e24cc46784830136189c2df4055802e0ffc06e80548137010400b87130d0a24c44998943119e16fc1198623047e246432686bc8133380c0a0407f8032177c08e87bf112101de00b84aa80ab005c24183ff07fa1452026c6830656373a00bc04d002e04ea026c09b0642015403f8001009a026c115873100ee17ac1ff80170032026204dc077009a17ac1ff801700320154000842100fe001c4a480999bf225dc02988370a82328c653885b0f72145a03fc07700aa12f203bc04d0bd60ffc00b8019000220e4397822b0842329c08c8df8809b17ac1ff801700320004026842119421c146ef404d802e04fa019c0ff028225ec31c862f0249005e000805500fe124c00b809b009a06b401982e70a990136000805500fe)) (q (ReplayFast.packedGroup 6 0x5044bc82f1064e018c4db83dd119e18c4119844b04ce03b2019c01700221c4c03780c70a9a1ee439a806d0ffe038c01982f10c8e14dc56a806281c7153441b80c702120c040378011102a038c2a6410980de004440a80c70a9a20dc1ff80e30f7204ec29a87df1a2d028632380a080df031c2a6800307fa200c1638167024a01bc60b83fd106e042460c41258006059c063880307fa15343dc8837015604946578cb102131fbc0844125863e0bbc11087e082130ff441b882d0b1a16ec42d8ae4820f112c31840c78022031c036807f0e8203fc001800107fa059c20d82410102095c16a814112f20c14588883712e62b940fd81910b260d12063c06d12250046036800300221d04083898f1256031c078c24701e1041e001864508ee38a4063c06d00220b4c3a0800301fe031c1ae8978818f031c00b80ce81e303fc0b38982818f000c33f8701007e091413480c68023004403bc7350a99004600180770021028629b8e6b0c6101de4008643035e250429d8477131609146ba8906802300443dc854c80230284001801716c224444d4807700320c9c4008643003e04943aa810916c224546ed803f0d02091457c88e1130e015c237869b016e0042050c06d014226ac03b80ff024a0afc4bc80e98c6a3772050c00307ba028206fc161021d0286321801f0a6e037a03bc5350e8d01b6036807701d2000c323814301e101b6050800300da112c6bb8941116a1534083807680db028403b800308ee01b400b84a90595049640086430eba1d5c29a87b70f72006437d40a181421a140ae807681430cbc03b80a11d2626ec2a6810785e6018a076c4b1000d033e25485c280ef0cbc067807681a3191406840d9807a02e40b2896c8163197c25486f680ef000c03b803d002e02c448f88cf01b203b43428713077208fc36c40d98f6201da058c077014304fc083407781d2000c0a980770c9a0364050832f019e1b1c31986390c76244472e80b10d51036600b815300ee19342378003004203a43428713065e12c4003844b019e208c1dc823f024a2504218842f0c3a3a8406c891105e639744a182af01e60522092c01700ee1c4c34284b1019e0ee411f8003007e001c19780e91bb622d43da8233047609843118985024a30a407986ac82db19140b6415380ee054a0b6c143138d01de197807682a7005c0a980cf02d1054e32681530142033c31c851c82a7005c074832f019e01dc326816d104605a448880a11cba18e40a9877280ef000c01f82450d0201dc126823a82eb13fc288800682db000c00b80cf0d8e05a638985f482bb05a4130815c82d3028400b84b10e260f9a0aec6470006008405080170962001c225832f0e26153441b82f300c626dc4dd83dd126a10cc21883bf0a6211bc1ff801901a6148a083c10701e61534133832f05e60572083c32f020d0576098800307fe065460888e907790566555875a8143050c06780a082af04c407982fa829303a409281368287195c2a640a1800602844a08ddb0d8d04fe004810798521532050c0a101d2000c32380f18d06299c36340a19072000c00b864d104635842378021014203c421780d9020e143c0ae410782320bcc41c80e900060cbc3638269122236ec4a1892f024a1e3c1df801910e1036639d80d8814320e40018493014103c6225815c81db1b1c00140d99b4a03643b940e98e721532068c477004210d46bb85330289033e19483fd0006005c01f8241019e03444928ddb116a1ed44bf87291a3a2d2c07486230c4e20dc179874d0f1e18ac31a81770ee1034600183fd0652041c07680d1107235a41348dbb0a9a24bc17983be81db000c1208d1d1c2e03c2068c0ed020e000c120832909460ff4067803f002e04fc06889411bb622d43948b4b0c46049209fc00307fa033c09b40ed820e000c120832909460ff406780170c4e1ca44888ddb0a76261c07680f101a204da078c4771c5103460a2871301a103b600186270e5236ec49787330c4a090419484a307fa033c60482690c9a03d407889510ee603b415387ff02be0dca092c83705e61ef43c7410780060ff406782410652128c750891101e2188407a89430c821874076815f06de1ffc3b987750e761edc74e40ed800609041fe8001023e00b469980ec81e3000c12083fd000202ac17280ed84ae0202068c0210c9a1a14120843108de1ae43ff80d106dd03a60018241007e0ca400b87291a3a08cc33e871304c2099c25886f6819f090406789251bb61ed439486271b99037e23b843481b725d44bc8933064e233c11e40a1807e028406140d98f9614cc17140d182ca04c2067c16713c502c60a982e28157000461f4099857e0262052cd69014339ec6b2409f83622772035c2b906fa0af202ac2e301ea1b5a026c68104862d3a015c3050131004637f852680071534008801700060fe41ff83fd01560374015870100aa013403586450a6e1ee439a880101371d54041c5ab134901ae33f86570c8a09a42c3899513261b2c6dd87870e7208d4169823f15b237f2026c02b0cae000c1d28011074e01344ca89431c9a0c9c1fe809a8057000c1ff813100060ff401580ab07f201ac3ff8083064e0cbc53140838006005c00883ff07fa00ac052806b10fa020c4db88cf0d9e027a035c00307fe004400b806b01e60c2404fc0430962355a035c0170022) (q (ReplayFast.packedGroup 6 0x9a477089931b7616fc11e803f1d59020e01380170952009c00b84ab0106009c2498131014709ac3418241007a02e40b283d7049d027641d80a4810739d40418eac813309dc10340838106023e01380170951020e00b808f01ba020c35582ff060a20ec03d4083802e023c28f86830106120c323854d0e6a195c2d586cb1402269448886bf026e239c03487ff0a621eec1a8875e811f009c0418493011e0bfc355864705fe1aac07f833d0d06005c24180270a9a129c25087350cae1b2c500891100fa239c0b883270e962da2047c04106561704743899d1dc21532041c645004e124c00b854d095612a432b867f1156244474386cb133a1cd406282ff0d5502063a0800113b501be134868314ce08f2030c4830d79009e03082ff00020c1400b80ff1cea009c756804104ce01bc41d821f0d0604ac4cf86350262049c0ca8b0d00f638240c181c306721dfc06d8abf0bf20fe40e5821280f7099c195809d1ab101be0308063825623ea013c2cb002e018418282ff05e2112c0138cbf084e25046ed80630c721a141228d1d061e070a031c2cb084e250445a80010cbe0d1c22586f310661e443dd81b3061e2dba013c2cb002e0084030830505fe0bc407f8657107601ec3a082d7036601bc01380630a8e1eaa013c0170596018417883050042195c17f883b00f606cc1a3844b0c66267c29c830f004d01be17f8305107603fc19b803f0d0609a406d83fb0261018e00b82cb00c20bc418280210cae0bfc41d807b03660bdc181844b01fe0c3c17880210cae20ec03d845308aa0004037871d00c61b7c2cc834480f70d1c39a87bb0c8e2d7c228406385660ac441d83470002018c40b87f5108614c43dd88611a2d018e0008d8f0042114c22a86b90d7611bc23f84790dbe169c03187fb04fe00fc4dc868304d22e3c1ad80da80df1904315864d133e1cd422885391cbe1e5a031cd8f0d721aec286847f052a169c3fd8e1080c30b2c22580170d5615341a385310f76018429c80630ad101b631c80a30d09018e35580170c8e0d1c2a687bb0e6a112c07f8e7512c2259c4b18ddb07ba24fc2288e250eb61d54010846f057e1ffc75682b912f616ac31c862f023a37fc35c8809126d018635586470a9a1eec39a899f11f618d40a082bf01061d6a028c2ff10061efc082875f0fbe0262023c0bd0265005e00b82cb026e00c60d28130804f15343a086ab05ae06cc178846d05fd005e09b80ff1cea004c0238051003a113423980170d1212d423584630176006c0188a8b004e19340734017808e11cc09b844d00a2004c2a680ff002e3bb401887410d560b5c0d982ff107632ec3fd85d90efd00c6239844d0a6232d200bc017026e1134028801d092600c4270813080631d0416b88a6802f011c2398137089a014400980ff1cea00c476d806108ca005a030cc3d151501462a68137197e23ec02381310256179c35587bb089a3422023c54d026e03fc73a80291d5a19b4023803111f62e4c65f81310256003c2f386ab0ffa1cd43dd811f089a191c29882bf0aca30b43ad403187aa005e00781308023397c21a4001802200c400880010261000e32d899e800302ac0368063005620dc008800103661ee40308cb10fbe04da000c01100f601440c380ab00da018c01588370006005c000838707060204122808f023201bc0c484ad0d0a1c4c09a82cb0d7600e4063845b0c5e193c0de8140811f023c7258a89018202e40714051815601b4031802b106e0044001801701f20184572808f151202e402880e39cca3232030c0ab00da018c0158011002e0464030806f095a062407140f9815601b4031802b106e004400b8e4b011e046403784ad01c704d41658137018f1ef42f489471945023e0478ca6815700440008135084204c203dc011000234cc008813100f601b4031802b106e0044001813702ca2b943de85e91962329c3ef85b50e822c3a03dc06d00c600ac00880030232018403785990b361754195813102ca063c1a28cbf15b501be03680630056004407c885b12e610fa031c06d0022382416b80ab07fa15343dc80630fbe15d2031c011026d00ce0708ee080230044063854d0066005c031871b00de1bfc32b87b900da03fc001803f0d0609a42c389951326250c6dd878d047a14e419382bd0c6a267a037c1190f7220dc036800105ee1f8413483a31809018e2a680330232195c06387b90e6a20dc000806300f60bc43c789b7130209a41d18587180e301443f806e80f7018c2a680330cae031c39a806d01fe0044001801f007e1a0c134807b0c7218bc35c846f0c8e14dc04dc5ab186501ee15e8327047a191c53340638a9a00cc06387b90ffe018a037c7df00f5018e39a86470a6e026a019c06f018e15343dc873500da03fc0088003003e005c342871300660afc07187ff07220e04323853715261d6c23789a50d7a22d4317831700c5038e01982bf002e0044389868500de031c2a687b90e6a01b407f8003003e191c29b875b134a26ac45a83dd00c610d4178846f0d7e1ae4317806a8067005c00887130d0a01bc2a680c700da03fc001801f0066191c29b80e308de11e423f84351282376c45a806305e205044bd86350c5e1d243a58327066e1aec01f85a7047e12b411982610ded038e00b801100661c4c342854d018e01b407f80030d7e1ae411f862f007e) (ReplayFast.packedGroup 6 0x1eec03182f101f6195c03580ce80cf1eec39a86350caa197c15e897910760bc415f81590f1d018e0338003003a018a033c0110002000c00b8533005603fc73a80a50f7601c415f8ed312f618d449b80971222376c4b289870072105c34086430ad2159c27284d91b12019c34e40718006029432187bb0e6a005c299875b084a26aa035c44b0ad100e62f38566802303fc6c080170a6a1eec39a80030c860bfc420875b13560f744d2802300e6114401940038056005c07f8039018e008c29980030c6a1ccc3a080970c8e004417f88410a9e1d6c225844d134a00ce2d580ce80231d043178639018e00046be801104aa00cc23784731aa500ce06386390c5e1d040088267047e00043238041086a020c4a089ab136e376c2d58b4f04661c44311832700e100460008d7d0c8e1bb436086570f1a11bc00840038072005c2998023018e00ac07f8e75189a000407c810508de000c019871100d61bb41dc86410e6a10d44a083dd1bb622d44d5875b057e3b4c4bc82f1064e26cc3c9406b989a000407f802b0072005c011853301f20414237800300661c44063824b00d6099c178830304fa020c4db879110661bd432a8dc316dd020e1ee88cf134610d2019c0c7107600cc041823f00d601a4178891112861e42041c657000235f435d83b90c821cd44f7878c8067000437f8d8f0b0e11344ca853b085d000e082846f01f231340008d7d0072005c2998023005614e404b88fb0c5620ec13680030d761bfc6c7844d092e203421740038072025c3158539000623ec082846f01f23134000802b002e03fc11f824b04aa09440358069010606f47438455133a00ca082c0f9189a00046be8039002e14cc011802b0212195c41d8105012e18ac3608d6104a9042607c8c4d000235f401c80170a66031c01580ff0e220b6435c86bf0c92092c035826706060bdc13e87e517d104160008d7d0082195c41d826d020a1bfc6c78587042211344ca823f0a761b043208432820b1a0c35f820f047e2fc207ccc4d0072005c299802b0c661a14343826b043e025c07c88610baa2f8a07cc03900563134342821f107609ac00b853317d9025e29c899e8107007c05d8e750c7e020c11f826716da1a0c32f40838a6635f402086ed0d76125c41d826d0dfe025c3518195082e020a038c7410e6618e431a80c71c46370c41982f10dea25ec13082bf13461d6a01cc0ff00e21cd43238ddf1bba00e431a8347189a038446d4071904636043268001021100e66ef8ddd0c5618d462680011afa0412015c03900e2000401580f9003a35f41c68105820a04263a082d30faa1db2082c01d0e6a191c2d588db1282199c07040f98056377a073c7e30275030661281f4810709a43418995132623d46dd80ab046e0c9c11f8399073a0afc44b402b805600e400b844d01061eec3188941124e258c2d58cbf0ad102ae3418e3a810703fc3a082d312f201c4000881b0072113400b8023005637846a387b70c9a0074238830f197e35542ef85e7034e032c0e8402b802e14cc0388001005614dc00b4071802e03fc6c08537108e14e407f8d810e6a0bfc00b8841007201c43dc80830bca159c4b1893f05d1020e00c813b0af217ac6864071908e14e407f81b705fe360400b8841066200e42068d5107e2098413d801d10661a0c0388e0d027501c632b8e231c160ccc4db84cd09ca31ca01cc01701fe39d40388493000e112c05580c105fe0cc46c08841108e06dc04182b50a6a00e429c82c91c16051c4198835082e0fc2071c15f02c2105c0698dd081b7183c0fa40c181fe005c03884930156030406d8001000e112c01185330c8a10cc49389630ad21edc3dd85fe81b7001c2258539197e267c31a80230a66191421989410ec6191441d8657000e112c48382690b561e241698979064e0c3c1e38043032629aa060c017015600040388493000e112c07f8d7d1b1e031c0608539133e000c22a862b0c6618d433286bb00d60bdc36f40c18002023c01f8d8f1afa03043418269019314cc6e3856908de258435f8ddb1b81031e3db87bb0e82142a060c5330ad2371c4b3846f07ba18c40b440ab80e2124c1a38006811f35f412a819680e301c46ef8071197e03b404180011bfe12c400b80ff007202ac3a0807f05a602940a389790606049c20b80d30c1e1a3c047834b1ab61f4c1398383019102ae22585350f7615a44b383dd0c6102963a082b6811f00e400b80b301a6051c1d5807f06421eec6498bdd075e2ca2041c01701fe0bfc19881b704f615dc4bd803907de0b240a3840a80e3005c07f865700e20bfc1988d811082211c0db85390d06020c047840d1aa20fc413088330db637cc711408f8f7614d439a865714ea20d44db89b10666260449f86d110fe1d62041c84701fe360419e80170a8215e404187b9106a215c29b8d168107211c07f8579027a15dc19882ff12f60b241678c4d0c5e18d40db840d1aa209bc13a822f0e4619ea038c017000209a47708995132614ec6dd80270ea200ae40d8070804f12ac003844b004618c42998433085e19142378d8f1346048a00bc017004e12ac04780831c1200ac5ae802709263b844c98dbb11da009c249808316ba3824015808f1dc226544a180a505e2195c41d81b30e6a1e3c3dd8136814b023c0418e0900562d74013849301fe39d44bd83270d06))))) (q (q (q (ReplayFast.packedGroup 6 0x368c3628410809b005c1f286308073000c5b483271b5100d60218a6a805719345ab40118006005c07f801105fe01343a08b6905720c9c15f807700fa239c48888f5005637b409d402b802201343a08b69064e01f4473891111ea01dc17f80ff05720afc0318039006a120c008804d0e822da4193807d11ce3a1c4ce891112ca23d4135868300ee0bfc07f82b9057e1934001801700461f5c2a681a901ba04bc29c802b02be282c03380e1089610f42b28e370bbe1a9c12e40678cae1b5436d86ff106a019a01ac011009a1d045b4832700fa239c743899d122223d429d826b0d0601dc01c8003002e125c2a6865709361b5436d88170dfe20cc2268023085e1f5c2378413041e384445d86330d120f5401a407d809a00e45b7407780ee01f46ef408b8cc2026203ec017007201dc026807d0046006400882ff01fe1d0415c82bf00822da419d8327000609ac4738911122a23d46ea80c7011608fc09d8ddd0a8a18cc6b783eb0216064c1e683e1031a00245648acb039a0242063c01700ee1dec001408b802201343a08b69064e239c6ed8925007209ac03b82ff01fe0ae415f80410c9a000c00b837106d61ffc6d287770f96220441a8377042101f603b8003002e007c120807d002201343a080030482005c0b3807705fe03fc15c82bf16d20c9c01c864d11be24a4463836b0ffe369448287d480ef14cc00b4063802e365c001404d80ee005c00182c700220bfc2a68063009a050431a808980661eec6ee40638a9a191c00882ff01fe0144225844d13f6377c1bb8545092604ec0e7812e80a3005c00182c70c62153c4a087bb0b56377a026c0170a6e000c1638051007a013403180838f7600ca031c003068e018c051813a80a3005c00182c700720144323853700661ee43dd81971bbe1ffc2d58e408067191c29b803280a3005c01c800304a6286201cc00300a227e40018017134a031c01c407d925a04ea01cc92500720044001824300fa036c4048011007201441358b69064e239c743899d124a000c121807d01b619143ff89410cfe0bfc00b8023011210cc21a844b0d26021424980828113005c2998dae81071a8c36a88330caa195c6a5407d80a2000c12189870c8a3af2028c03901fe004419e82ff0006005c04188050486022c4928987134a03a45b482b901e2231c19382bf02be058c1b681a901ba0fe40fa813b02721814417805105aa19141fc868104862014714869b08de221c03e869104b209c41fa88550fce300c59a80891575014600180170c8614dc02840e9900a1ccc3a08e03058e190c3dc87568117376c041803900220bfc001801701fe01040f5819b13862da439987410f72022a06dc2ff01fe0ae415f8b69064e000c00b88c706da057c0b3816307f203740d480da818f19143a080c71c05020e008884d00720bfc00b80ff1bbe197c06784a90de6112c02080230c8a14cc607806c8073004400b801d01d2377c01c80730e8225045b48ddb010503a6238801d002e0296011854d1bbe11342998cbf0f7a17946aa4039803a15346ef8cbf0022213417f8003002e202432187350a6a1eec3aa89a5135a376c46980390352104c1f88083808207aa026c54d1bbe033c254844b0851004600b8003009a059c0528537058e358c0088017009a007c0018167014a14dc323808300b300f405d84730fd60162052c017000601340b3801f007a004405280bb08e6016446e853b1bbe113472440a5802e000c026816700222dbc01e824700f63662033c60f04b901360088ddf00ce00445b780a50006005c026807280cf153403387bb0e6a005c00182c7014a03a44d583dd089a18c2074c53505d1029600880a51bbd031e16387350a6e26fa052c0a50022033c00b85330c8a008c001844b086601360268940818b114406740a58a9a00440008003002e120c16c82c70e6a019c3dd808b8a9e01ee22580ce80cf00446ef404d9bb60132030c68500c1015e1a389fa805704ec299810e802309b40008003002e0cac473821f1d0e36ec4ce892f0a9a20ec770858700f6125c37f860f0056015c008813a80af20ec001832b000203fc0c981a103560f0c1fc805708560d143fa8e1080af20ec5d982bd0e922182015c32b11ce3a1c4ce8ee1092e20ec03d8dbb125e2454470821f008209b417883c7077e022c0158a4f01ba007c0b380f6805720ec588842b056229845c780dd06b20d6c00f80568023000c19588e71d0e26742a68ee1107601ec32b89111286087c13680ff025e14e42a58e230e820af42158b9d161a022c53083ad03de2f12001c54d00ce2504001802b0c861cd40088377120d019e008806701d23132033c01100ce377a038c13b00d702e441e40678056004400b863108961d44031c49313f500ae00880ff05a6360400087d510361422008c0030056005c008853300c6019c193893704ce1a044888e871b7614ec4a1899d125e01ac3a080a50c3a195c03880ce814b1ecc05280cf0896008c3228432814b000441d80c505fa0f1c24986ff032a183c34787b70f221e3c6cd862100e3112c6f8406b8a761cd432186cb0cae020a033c0ff0022005c2998d7f0006190c03380970f76018c03882f100d603ec4b3865707ba020e08380ce80e31cd400b80ff12f60afc019c75b134a075c019406b802203fc00b85331afe000c3218067012e) (ReplayFast.packedGroup 6 0x8e448d8d4d034a00d2096c2c50a6a2e64707412b8006191c0024127826e15341bb800305e600141978e0f1d2626ec48f89810232377c41d8ee10f2e36742044125804211dc4688d39086901de03b8067003a12ac61540778c8a19fc32b80030e7230c2033c6450cfe195c0108077048e302c09288d9128235dc16e8066824b376c6de81b3007e07aa03bc4770042191433f865700ee14c421a89411b7a000a03bc4770042191433f86570e5a0b8c39c8dbd0c52271c36588d91282261c4db8067122210d403b803d01b6171c2a9839b01c6103208fc0f30ffe208c0b3832d058209045c8411d84ea09bc117411b8bca140208cc737000903ae22685e71c39011e09880eb008d031e47a80c6822f177c2f3830c8217191c39a87bb129a14c4745410987aa164404c4107835209e2028cd791af620ec028410592ca15b207fc64d10460ee403786c081f737bc28d808480f3191c3ab875d0f6e14c403c40d9906a195c3de80e30f1e14e417880f5026204bc0b285e901b210040c988df1212074a07cc71b0e26147c28381310f7a02e42f48325155d03de0a7800281e3007470640ef807e0baa026c243009903a64e6813680b3008402c40e38cae29d206dcc55030500ae32f802a80c31c4c03040c782ae000a061c40704f5029e05380188157206c077409f8176107a04ec471069d02660ad80188127124c0c5409188ca13ea045c7fd00310206183808a80ff129418c407d8b8e09ac3b44077904611dc3228c5080df13f4287808480db10046648c7f053a108a031cd8f09390016002854c809b1a04322847111fe1a72008c0230a05002632882e10ed90016008800501e60c24004403980f610ca004c009000a03cc008832f1852247c1ee804d0071017600c8810809b02344b74039802200046ff84b101da112c3228023086210cc4c48533003100364a08432800b0024002813680130cbc00886450cae19fc39c8e351852002c0374005800a0cbc3118011001203444a087b51852002c00880d11282376c7214009800a0bcc32a832f028a025c0088131007200d400681950f620c2413380410efa244448a8dbb001225946ea892f01220ef40e6856a806b12a447d80011d5a353c01a863b013e04b4015811b13ed0036179832f002204c40ca87b104ce0032002c32f00221ce432281450d02269c48386cb000a002c4a0891101a210c43d8823b08de11c412181168073179c0d28d7b0596124c049402b89521bca008c001102e00e448f802b00ba018c008873905e60132031c32f00bb00ac0008844805700ac01c89b700021edc3e3883b0cae000c028c7391d3500ae01c89b7123e0004388868505b211bc32f8b6f065e15346ef802b0e720bcc0a280971bca01443db87910f2620cc30e8e2f1d12098424984bd0952086402e40518002205c5b7832f0a9a0bcc01c891f0e7201360e382a88073233c00088170c9a00e46db8b6f047e1a1400087110cbe0cbc0bf84bd10921bdc0268261001608ca026c2f30e72197c1978c291d2626ec0bf84bd197e3a2437b883304c21e5c31182348073000c00080111076195c39c82f300720cbc1798739119e26c46f182af0016030a01cc7970f1e025c3db889a8057000440b864d000603cc614873b0f8e1db415f82ad00061ce439980628023000400840258db61b544198c26802f059c07140118f8e1cec40f4003802200ac01c8067002e000c07f8e750a9a1ebc012804d1a9a014403f814680a30b1c3dd87350a9d01362a680110056019c02880170a6601340018493097a0cac7708995132623d46dd80ab12fe002c08883630219019e225844d00ad0146028874116d20cec03f801100ce211c29c80ff036e00ac00b80390a66010c73a854d16de152c2a387af0d060094036814712c6353406585650ad212d405685df0f6e1ef448783e3079622f2036c2ff00a21d040a082bf16d20c9c00881b70056005c01c8533008601340018dbb11e61f5c08880cb00160b7c0564051802203fc17f80170072000c73a805102820c7417781ff0f5d014601587331c0601b4226805080cf00444238539036e00ac00180170c8a019c1ee89ab00ee1ccc3a08e03058e0bd44048e3280ef00440db8067129623544a08ddb0d020bfc01580170a6601340018b690282090c19382bf14ca08ea033c011007200ac00b8073095600d201cc039002e000c0b3802b009a14cc239844d085e252c4718241122d00e6033803f0071019e120800280af12ac0034039802e000c0b3802b002203fc02b82ff108e06dc29c853300da050415f810f11e2376c01c806680db000c00b86350e661d0470182c70111019e258827b00da374c51c80b3016e07540694057802e000c0b3801100ae36642558e5280af015c15f801700060b1c040405780ae1532031c0010f8e207a02bc0170006059c015801100c6195c6bc84b10896015c6cc8b6e80c7000c008806309260274258406380c6005c0018167005614cc629897e80c70044003844b002e000c015805716de0044003844b002e000c0b38d9880af14d4214404d8046005a015cddf002237742a2862b0c66196c332884700020134255801d00ae04f40154057802201342498545108e1d442a6404d8022151442380011bba199432d86330c56153400380570896116400e804d005700643ea88170056)) (q (ReplayFast.packedGroup 6 0xc2a687390cae007c225853300a2191c08f86410076244429d8943085e038c23780970c661ae201dc0030a9a1ce432b801f089614cc0288647023e19042298001134603fc01ac6390ed5004601a8137006a00040428089002100d600080850022153432b80030e7200740208683006a09ac24980f3015209540228ddd0c5618cc3328075081a35f435d86c10dfe1c7c23e86d5050200ec26040758002021400880350006153439c865701e6007405480451bba196c319862b04aa0104341849309361c1441a899500fa1b2c3238106808b007412a802304d60214299844d008a10346be805100ee191c4ca807480ef397447a81dd1b6901d600e8d7d0d06124c36a86db0dfe20cc1dc8e110d120f52028c8a9001901162f28705014e2f2c0818cc88023004409b8045002200d400080850a9a124c001805100cb0104341865700061ce400080770c8a14fc0c1840d0b8a26ac74380690b8e08fc1ce839710360afc3dd8d3e80a3195c2344045802200d40008085094e12842a6802901ea124c00d8051026d006e24186830a9a195c0018739011e363c19688e712221b2c3208647102e065c35c86330c761a1c4cf801b0a8e011403285a70c060972028c26b0d06195c001883500a21b6c1968c4b1325004600080850926000c2a687390cae04242a280750c8a19fc08c853f0d9623dc4d58911132a004413586d500d21bfc34a80ab058a01e2008c003002204ea03ac0030a9a1ce401a804100ea023c08a8e4f11c901d6341826b02123774319854d0cae000c39c8001010a124c41a8075010504262a681090cfe195c00187390002021424986450a66008c36588d11222265469c843504d61b5434b80688233195c0008085092611a4001410980061ce401a8001010a124c1358109011e02a608a832d01510426341865700061ce441a805100eb1b6c41f8114806b00d409b80350002021403a808982620424007407580ea00d400080850a9a019c2a6865700061ce401e80010d0602243dd85310c8e16ac36589a512221d6c3aa88bf00d2171c15f87ff081a06d2044c26b0d06363c001854d0e72129c25084930002205c04482e3081a028c29c8547023213ec3018e6302e6226208cc6571c22230c41987b71c09028e326802104d61a0c0008131133e02e4319806301fe11bc3ca40898d06000c39480a3018e244203ac03500020214249854d00ce153441a865700061a0c13580510db639ec39440358002021401a801d0a9a022408c80e91c5900ee4c98075007503a629b85ab01d104666ee865b0c6618ac001854d0e72002c32b826b0d06007c079803d0926000441a849b0e0a01f44ca821111ea08fc08382c5145e04ea083c01d10460ee4360810302d6118c01d84c08113000c01a801d000202142a687390016195c13580bb003e03cc01e849300ba35f420680718a661a0c239844d16da10bc11f894112961ed445488e30b1236d202ec6570e7209ac341801f01e600f441a849b0f7a179438289951336264c108894311ea1f046dd83ed01c61e3c4738553011100d600080850926000c2a687390cae00d42a281070cfe01c408c805c81d323c400f800301e603a208cc6430a6e0492038c54d00020214249845f1336238423b8070820f377431980190006153439c80010016020c6c7840d1afa02ac46182c50f6e00ca041c26b0d06153432b80030e72000441a86db132636ec034823f01fe1ee41628032806b153432b801f000603cc0008085092600d4041867f16c609ac4888e8711ea267422f86db0daa103441986ff0a66037c162881b1c22364c3074083806a0004042803d092609ac04186830a9a195c00f8001000601446c7840d1afa041c15f82c5023211bc5f98e1110660f8c36d839b0732266c0af823f115904663268315041d041e0288d7d0002363c29986830cae000c39c80f301be23c43748ddb116a1ed42d586db055603bc419878b17e625a206fc01f000b00140014083806a00040418084818b09ac341854d0cae000c39c80f3106a1ef436d89951326250c47a8dbb0f1e239c044c2a50221020e135854d0006124c0288d7d010618b431c8089057e0b143b94089810618cc4cf85470d0e124c2a6826b00a235f4000840d1b1e14cc34180030e72129c250803d018a022403485c701de08fc5f984ff08fe0e742d38bbb17ca295c0e6816e8107124c2a6826b00a235f4000840d1b1e1a0c00f800301060b1407f820f047e11bc5f984ff16da02e40a581a903e9020e299826b0d06000c2a68739018a01a411f80830e39031632b80030e7203cc00089111d0e397447a899d0556037c36d82f11066041a028c6830cae000c39c8001106a1b6c4ca899312861b2c6dd80e30c8e268c04b863301fd00d62a680030e72002e07982c1065a30e445f400581e60442000c12b024e000c08c80050a9a0bcc3dd80010cae20ec1ed400180060cbc001854d197e0bcc01a8de5025a0314743854d000600d4614800b05e637940938cbf000a1eec0008dff095201444a088b51b861e443118833147608f2096c003000a049c298812b0f76113451f40c58006153417980351bca0014093812b129614c4219844d00a304ac00180c5000900d600180050232049c095854d0f7604b465f865f05e6000448f8e93119e26ec6e187910c4620cc2df8051097a) (q (ReplayFast.packedGroup 6 0x46a004c00b003a000c2a68739000a00040db800d008600446ee80230c5618d432d8017002611646a680b5003200940788015102e1f542eb800905b6047200cc00d000a00040db8017002627740668043016a353400885450032002c2a68705106a0d842f58d251a320fa42c08c4f0f06348200bc0111bba196c31a86330c560034005801d0046000c2a68739000a00040db800701c212d425d8017004a005412a8d7d013a06743608485004e169c08086470135009e00080fd0b09009629b88171b55005e021801d0d06195c39c855f0516265472e86cb022a191c12a83b88023002c00e800d089a153432b80030e72000400281b7004614cc02886470022004c6a689dd006e117432d8677012e24344b089670f6a0f7408a842f04aa34f2008c00b003a000c2a687390cae008c006844d0a6601443238005008603cc3418001036e001c07084bb0022205c00a8255081a01dc4ac8995002e179c01280b7015a098436a86db0dfe20cc09185551c21009627a8d4109dd005e12a817d019636d428a891f08de0f742174015800603cc16081db0229004622685e50abe1ef40828994801b00442a680e90022377432d86650c6a18cc31580030a9a1ce4005801d0d0600340008005036e047c00a801308b2175c16d82e10dbe047411786bb053e02ca00ac54d001600743418011002a038424d8e2c802b266c47080e68023000c2a6873900160074341800d003e00fc0798657000214cc239844d00a210bc32389411296047c6ed87b5118a238c46a87e30816338c0088237047a268c02783271b3e043a008c00b017e00042058005036e09841328011013e00bc009893d120208240c08b14802322d4374800b0d0615340008005036e126c00b80150299003607982c10e520cb461c400b8a9a195c0018739000a000402b84ab0896114c22a8347185605b401080350c9a002c008827504de003400dc13503ee00b4117400d801603d4002805708960d1c001854d0e7200042558c2b02da195c010803500fe00fc34181b704821ca448889151286238400b8d8f102e04c40068165016e017c057846f0092097410786030bf218cc34385a70a8e267a00bc65700061ce40028001036e20d43de80e30f1e14e44574011801603d4002805708960d1c001854d0e7200042558c2b02da195c010803500fe11542298683036e02cc05a80b701a605d406a80fb0092003441182e30246083c12886390d0e07a44538bee801b00fc00182410e5205946d3400b800a015c22583470006153439c8001095630ac0b68657004200d401f8683036e03cc299811f00a2002c0598261001a00ec00b810d11e223dc6ed83dd004d003607982c10e52393c6dc400b816e034c0ba80fb02c21afc6ca810c800b006c09b801b1bba18d4319862b0016001400e854d0cae000c39c826b0d06125c008844b0152008c12a800d1afa36ac04e86bb085e1bfc3d1400d8016001400e80030a9a1ce4054825500363774319801108ae195c020826b0d06125c225849b0e0a20d44ca807d0a7618c44af83b9104611bc0b5839d001a02f40be401b8036004401880048037002c002801d0006153439c80a904aa03cc32b826b0d06125c008844b0002008c29980510c8e208c00d840d00ee26541068024803714cc0118005092e0312005c00b000a02ec00e826b0d06125c008844b0a9a377432b8473004218ac3198b6d047e090400686ff0e0a35f435d400d8d06048436a400b800a0044023854d0cae000c39c800501760074020826b092e0004079805d001610346be801f00e100160028137001a19fc00280010006153439c865700ce191413586cb00ca26546c1400d800a03d400680290906018c32680451b1e205c35c86330d12267c2a5801a80c7120c008854d0cae1a0c00280010006191c1a9819f122203ec07b4045801a120c008845508a601041358683000a0004001864d008a233447380f7065a03ec09140458a9a20d432b80030e721a0c4888e871286267407186d3012e1bfc3198665026a1d3a006c54d0cae000c39c801104d61a0c002844b0002008401a864d001a205c022840d0146152c2a380690e3a018c11f846f13922db2034c2e30c721a1c34488a70b4e303444c4045800609043948911122a238449680c6806b14c43238050801b1534008802100061ce4229804104d60014000864d001a00d437f80451286038c04b8635026a1f9c733404585c6208c020826b0006237448880ef00d2171c237823f01b60e7a01ac8350cae1a0c3698211132a08fc4a1804501fd003601080030a9a1ce4341800500021ca407c89111286011406c400580220d1c00880050cfe112c001854d0cae191401185331b7a0032002c0050022112c00080030a9a114c39c8657004614cc0548051011e0954320864701fe208c01a400580060044225854d0e7205b41a3826b0d06007c01e80030022112c2a687390cae14cc00580510c82191c08f803b1b1e01bc488853b11ea10bc002846f057e018c3198639012e1db43db80c880df0004001854d0e72002c008803d04d600ec2068d8f0cae007c225853300a2191c08f85c7134603bc1cc846f057e10bc0aa80de8077000c2a687390cae007c225853300a2191c08f86410d06000441a803b0dfe01bc3698211132a08fc4a186c1008b038c31980968077) (ReplayFast.packedGroup 5 0x1a140008081019e114c22a80b1003a09c4030864f11f1007600c80050012000404080cf08a6115409a84de8033002409b80030e720064002801d011a32fc01287bb004d00b63dd85e50fbe06b404a8cca804f00fc00280010a6211cc6988ac30bbe179c2f2884d0e222072012c009003230f4012401d8032009c3dd80bb007e000c39c8005000200844a6853108e611340858647003a252c49383dd057e016447189631356057c02d8755197e08fc3ff8dbf081a0e82013c01901760096001801900121134239801d10460014000865f004a213438882d9081a27a40488e10804b001465f8003089a11cc00e82e30f7a17942848053092613bc6b98958803b008401f8241065a016c46c88dd1bb614ec750834c8033001434280010e26006413d80b08037234c2b140198036191c01085310f76001438980030e72000406784a90cbe32fc228844313d225041ee8833003222d44d58c3b0f21006e00280090c9a1c4c342801d0772092c00280010102033c229845500350076002868500020074426802a803b000c19680198f7a001438980090d0a000406784a90cbe114c22a80b1088609c41f18131064a02e40728a7a801300140048dde8017010c25e89c48013002c2268003001200463dd84368013002400580030e720014342864d0022045412a895f0dda11bc052401180161134002891f12420f744698cbf0a66008c2178dbf08de0b62005c009000a000400584b11855002e00580410012120c002871300061ce4342864d0bea018408a832d047e247c467823304c202c2004c009000a377a004c00300120044162810a8023000c39c811f0012007c00280010a6611cc226842f1296249c47189630fc632fc6df884d0e22104c08b88bb0f6e158a004c0050012377a006c003058a1ce40008921135a383c2f1875d065a1edc3dc87ff03f90026004800b8f76000c1628739006500260028713007e007c00187390d0a0004326811f0d761ae411f853308de0024217894b11c6016c02f80b7001605841dd400b803e00fc0018739023e001434287130c9a1aec11f86b908de14cc004842f1296238c02f816700b6250407980011c7a01ac06784a90cbe114c043840b0a1a27a41928dac8013001403d4007835a01b2002c009026e00240058005001a001c00981a51a99001e002800d001203d40148cbd133e152c005801d089a3ab40218003000e04c400780990aaa164c2ca84c5065a0a8a006c00b001200c4005844d08e6002400e86830a9a000400281b7000e038425d800d0022103400bc131002b003c2aa808b164231f40df8ae68023000c39489150f8203ac098400d889a)))) (q (q (ReplayFast.packedGroup 4 0x21346ff881b081a22ea009c009000203740d4817d08160302008c023000e19142998005007100260028ddf00260014000803f000e0024046824504f6004425e809e802700240038013017600f42268010802709140034011804211dc4128d76801315340048007000a000406784a9197e112c6bb8941124e376c4b1801314721ef46224009802200242a64011800e001400081b704f612c407682450166112c01f80d302c23662004c0050006033c004844b0021004e0038005000209140614009800e001400180cf197e112c299847701a2252c47188d500d600246e387b70f7a37fc307868e8013007c0798112800f153400280010032002c0038009026d001e004801d089a001c0098017005a04c200bc009003204d412a80050002242c37686490fc9004e003801d000a32fc00182c30f76113439c8005000214c43238c130eb61ffc40189ad109a1c4408b801a800f193400e8009003200143428b930026170c003825512be04c43768369001d004e002865f0012000400989e9026206b404a400780060064196800511f6151c32f8b930c9a00742268009005203d434280010b86024c2598007030a213c3fc8a03004a0b640bd846f07c20f2c00b40258bca012c06b4007800a113400486ff0e2217940038130803b006400287130012) (ReplayFast.packedGroup 3 0x33c2548b9311f6197c2a38cbf08962574488853b1cba25940988313109a37fc01581510c7218ec34587f902e2180c24080111b921142008c8190b7900360028ddf0002004400680bd035202dc0048007000a000c2998471089a01cc0528941124e376c4b18cbf12ba30940e8400d8022000c39c8007000a0004299864508e211340398941124e34e40528ddb12ae21344ae840d001a124c02980130ffe206c3dd80a0802722ec71f88bc801b0004002884d09de13c42ef86ff022e003440d4011800603cc0038005000214cc01180111282252c4938ddb11aa258c4ae8cbf019e112c0098565022215a42f482c50f6e)) (q (ReplayFast.packedGroup 2 0x4c3dd85310fca005c4268dff005610340a886390c76230430187f8802f17a43a38c2d0ac5004e006800900aa0046008844d000e11c4322800500060cb400680010d022574121804d188223fc48a86a10dfe21343e087ff0262045c05e81a5012613ba008c009000a11ec00386450006003401480f50002) (q (ReplayFast.packedGroup 1 0x113409881a50596003c0d6840d02520052001c011001a04c4004800508f604d401480f500061ce40038001172623ec32f8547019e12a465f844b08a6) (ReplayFast.packedGroup 0 0x4002800900161534006813700060044006800511f62e4c003800108e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok486340 : (runProg 6 (evenMask 217) (s486340,get4 s486340 0) p486340).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [3, 51] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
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
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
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
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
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
  have Z5377 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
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
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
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
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [34] [] 0 0 (by decide))
  have Z5884 := (m.poolC false [39] [] 0 0 (by decide))
  have Z5885 := (m.poolC false [43] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [53] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [54] [] 0 0 (by decide))
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h11 h21 h34 h35 h76 h106
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := Z989
  have u84 := Z990
  have u85 := (R u21 Z1023 21)
  have u98 := (R u34 Z1712 34)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u75 := (R Z5876 u11 11)
  have u99 := (R Z5883 u35 35)
  have u67 := (R u99 (R u75 (R u65 Z129 65) 75) 99)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s486340 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3169,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z934,Z4458,Z934,Z934⟩,⟨Z1622,Z5505,Z1622,Z1622⟩,Z2474⟩,⟨⟨Z299,Z3279,Z299,Z299⟩,⟨(R Z1178 u85 85),Z4854,(R Z1178 u85 85),(R Z1178 u85 85)⟩,⟨Z1965,Z5713,Z1965,Z1965⟩,(R u49 (R u21 Z2688 21) 49)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3463,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨Z1380,Z5211,Z1380,Z1380⟩,⟨Z2061,Z5833,Z2061,Z2061⟩,Z2842⟩,⟨⟨Z713,Z3771,Z713,Z713⟩,⟨Z1533,Z5408,Z1533,Z1533⟩,(R u76 Z2288 76),Z3006⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3201,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u84 Z1015 84),Z4698,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1657,Z5577,Z1657,Z1657⟩,(R u49 Z2492 49)⟩,⟨⟨Z335,Z3296,Z335,Z335⟩,⟨Z1232,Z4879,Z1232,Z1232⟩,⟨(R u99 Z2004 99),Z5743,(R u99 Z2004 99),(R u99 Z2004 99)⟩,Z2759⟩,⟨⟨(R u76 (R u75 Z539 75) 76),Z3560,(R u76 (R u75 Z539 75) 76),(R u76 (R u75 Z539 75) 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5268,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2079,Z5863,Z2079,Z2079⟩,Z2882⟩,⟨⟨(R u75 Z751 75),Z3829,(R u75 Z751 75),(R u75 Z751 75)⟩,⟨Z1552,Z5444,Z1552,Z1552⟩,(R u109 Z2325 109),Z3032⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3235,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u21 Z1084 21),Z4784,(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨(R u99 (R Z1812 u97 97) 99),(R Z5636 u106 106),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,Z2522⟩,⟨⟨Z368,Z3315,Z368,Z368⟩,⟨Z1294,Z5073,Z1294,Z1294⟩,⟨Z2027,Z5763,Z2027,Z2027⟩,Z2785⟩,⟨⟨(R u76 Z602 76),Z3632,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R Z1495 u85 85),Z5319,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u99 Z2220 99),Z5885,(R u99 Z2220 99),(R u99 Z2220 99)⟩,(R u113 Z2928 113)⟩,⟨⟨Z781,Z3861,Z781,Z781⟩,⟨Z1576,Z5461,Z1576,Z1576⟩,(R u45 Z2384 45),Z3073⟩⟩,⟨⟨⟨Z273,Z3263,Z273,Z273⟩,⟨Z1129,Z4812,Z1129,Z1129⟩,⟨(R u45 Z1873 45),Z5659,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u113 Z2614 113)⟩,⟨⟨Z397,Z3378,Z397,Z397⟩,⟨Z1332,Z5144,Z1332,Z1332⟩,⟨Z2045,(R Z5799 u106 106),Z2045,Z2045⟩,Z2818⟩,⟨⟨Z682,Z3725,Z682,Z682⟩,⟨Z1516,Z5365,Z1516,Z1516⟩,Z2259,Z2973⟩,⟨⟨Z811,Z4034,Z811,Z811⟩,⟨Z1593,Z5487,Z1593,Z1593⟩,Z2440,Z3100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3176,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z1000 20),Z4534,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1631,(R Z5514 u106 106),Z1631,Z1631⟩,Z2478⟩,⟨⟨Z308,Z3283,Z308,Z308⟩,⟨(R u20 Z1200 20),Z4858,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R Z1972 u98 98),Z5721,(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R u113 Z2713 113)⟩,⟨⟨Z478,Z3472,Z478,Z478⟩,⟨Z1385,Z5219,Z1385,Z1385⟩,⟨Z2065,(R Z5842 u106 106),Z2065,Z2065⟩,Z2861⟩,⟨⟨Z717,Z3811,Z717,Z717⟩,⟨Z1538,Z5415,Z1538,Z1538⟩,(R u45 Z2309 45),Z3015⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3205,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1019 84),Z4751,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u34 Z1726 34),(R Z5601 u106 106),(R u34 Z1726 34),(R u34 Z1726 34)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨⟨Z342,Z3301,Z342,Z342⟩,⟨(R Z1257 u17 17),(R Z4888 u106 106),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R u99 Z2009 99),Z5747,(R u99 Z2009 99),(R u99 Z2009 99)⟩,Z2768⟩,⟨⟨(R u76 (R u75 Z545 75) 76),Z3602,(R u76 (R u75 Z545 75) 76),(R u76 (R u75 Z545 75) 76)⟩,⟨Z1448,Z5289,Z1448,Z1448⟩,⟨(R u45 Z2084 45),Z5867,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2888⟩,⟨⟨(R u75 Z756 75),Z3845,(R u75 Z756 75),(R u75 Z756 75)⟩,⟨Z1556,Z5448,Z1556,Z1556⟩,(R u45 Z2330 45),Z3038⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3242,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1116,Z4794,Z1116,Z1116⟩,⟨(R u99 (R (R Z1817 u67 67) u97 97) 99),Z5640,(R u99 (R (R Z1817 u67 67) u97 97) 99),(R u99 (R (R Z1817 u67 67) u97 97) 99)⟩,(R u113 Z2549 113)⟩,⟨⟨Z380,Z3320,Z380,Z380⟩,⟨Z1315,Z5091,Z1315,Z1315⟩,⟨Z2033,Z5779,Z2033,Z2033⟩,Z2795⟩,⟨⟨(R u45 Z622 45),Z3639,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1499 u85 85),Z5326,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u99 Z2232 99),Z5889,(R u99 Z2232 99),(R u99 Z2232 99)⟩,(R u113 Z2937 113)⟩,⟨⟨Z792,Z3875,Z792,Z792⟩,⟨Z1580,Z5465,Z1580,Z1580⟩,(R u45 Z2397 45),Z3080⟩⟩,⟨⟨⟨Z284,Z3267,Z284,Z284⟩,⟨(R u21 Z1144 21),(R Z4831 u106 106),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u109 Z1911 109),Z5668,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u20 Z2648 20)⟩,⟨⟨Z402,Z3386,Z402,Z402⟩,⟨Z1336,(R Z5150 u106 106),Z1336,Z1336⟩,⟨Z2049,Z5811,Z2049,Z2049⟩,Z2827⟩,⟨⟨Z697,Z3730,Z697,Z697⟩,⟨Z1520,Z5369,Z1520,Z1520⟩,(R Z2266 u12 12),Z2987⟩,⟨⟨(R u76 Z816 76),Z4270,(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1597,(R Z5491 u106 106),Z1597,Z1597⟩,Z2454,Z3104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3188,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1005 20),Z4606,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1641,Z5528,Z1641,Z1641⟩,Z2482⟩,⟨⟨Z321,Z3287,Z321,Z321⟩,⟨(R u84 Z1214 84),(R Z4869 u106 106),(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R Z1976 u98 98),Z5728,(R Z1976 u98 98),(R Z1976 u98 98)⟩,Z2734⟩,⟨⟨(R Z483 u12 12),Z3521,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u20 Z1405 20),Z5241,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2069,(R Z5847 u106 106),Z2069,Z2069⟩,Z2868⟩,⟨⟨Z722,Z3818,Z722,Z722⟩,⟨Z1544,Z5434,Z1544,Z1544⟩,(R u109 Z2315 109),Z3022⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3210,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u21 Z1025 21),Z4759,(R u21 Z1025 21),(R u21 Z1025 21)⟩,⟨(R u34 (R Z1735 u33 33) 34),(R Z5618 u106 106),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,(R u113 Z2510 113)⟩,⟨⟨(R Z349 u67 67),Z3306,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1262,Z4896,Z1262,Z1262⟩,⟨Z2013,Z5751,Z2013,Z2013⟩,Z2774⟩,⟨⟨(R u76 (R u75 Z592 75) 76),Z3609,(R u76 (R u75 Z592 75) 76),(R u76 (R u75 Z592 75) 76)⟩,⟨Z1474,Z5307,Z1474,Z1474⟩,⟨(R u34 Z2150 34),Z5873,(R u34 Z2150 34),(R u34 Z2150 34)⟩,Z2892⟩,⟨⟨(R u75 Z761 75),Z3852,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1564,Z5452,Z1564,Z1564⟩,(R u109 Z2357 109),Z3049⟩⟩,⟨⟨⟨Z262,Z3250,Z262,Z262⟩,⟨Z1120,Z4802,Z1120,Z1120⟩,⟨(R u99 Z1849 99),Z5644,(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R u113 Z2557 113)⟩,⟨⟨Z387,Z3325,Z387,Z387⟩,⟨Z1320,Z5101,Z1320,Z1320⟩,⟨Z2037,Z5784,Z2037,Z2037⟩,Z2808⟩,⟨⟨(R u109 Z651 109),Z3686,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1505,Z5346,Z1505,Z1505⟩,Z2243,Z2958⟩,⟨⟨(R Z799 u12 12),Z3885,(R Z799 u12 12),(R Z799 u12 12)⟩,⟨Z1584,Z5476,Z1584,Z1584⟩,(R u109 Z2412 109),Z3088⟩⟩,⟨⟨⟨Z288,Z3271,Z288,Z288⟩,⟨Z1164,Z4839,Z1164,Z1164⟩,⟨(R u34 Z1936 34),Z5683,(R u34 Z1936 34),(R u34 Z1936 34)⟩,(R u84 Z2667 84)⟩,⟨⟨Z406,Z3412,Z406,Z406⟩,⟨Z1341,Z5168,Z1341,Z1341⟩,⟨Z2053,Z5815,Z2053,Z2053⟩,Z2833⟩,⟨⟨Z702,Z3759,Z702,Z702⟩,⟨Z1525,Z5377,Z1525,Z1525⟩,Z2274,(R Z2996 u106 106)⟩,⟨⟨(R u76 Z821 76),Z4326,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1602,Z5496,Z1602,Z1602⟩,Z2459,(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3196,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1010 84),(R Z4654 u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1653,Z5541,Z1653,Z1653⟩,Z2486⟩,⟨⟨Z325,Z3292,Z325,Z325⟩,⟨(R u84 Z1221 84),Z4873,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z1998 u35 35),(R Z5734 u106 106),(R Z1998 u35 35),(R Z1998 u35 35)⟩,Z2755⟩,⟨⟨(R u76 Z496 76),Z3553,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u84 Z1429 84),Z5264,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2074,Z5853,Z2074,Z2074⟩,Z2876⟩,⟨⟨(R Z746 u11 11),Z3823,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1548,Z5440,Z1548,Z1548⟩,(R u109 Z2320 109),Z3026⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3220,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u21 Z1047 21),Z4771,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u99 Z1796 99),(R Z5632 u106 106),(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R u113 Z2515 113)⟩,⟨⟨Z355,Z3311,Z355,Z355⟩,⟨Z1285,Z4900,Z1285,Z1285⟩,⟨(R u99 Z2020 99),Z5757,(R u99 Z2020 99),(R u99 Z2020 99)⟩,Z2781⟩,⟨⟨(R u76 (R u75 Z597 75) 76),Z3614,(R u76 (R u75 Z597 75) 76),(R u76 (R u75 Z597 75) 76)⟩,⟨Z1480,Z5312,Z1480,Z1480⟩,⟨Z2189,Z5879,Z2189,Z2189⟩,(R u49 Z2908 49)⟩,⟨⟨Z770,Z3856,Z770,Z770⟩,⟨Z1570,Z5456,Z1570,Z1570⟩,(R u109 Z2364 109),Z3053⟩⟩,⟨⟨⟨Z269,Z3259,Z269,Z269⟩,⟨(R Z1124 u85 85),Z4808,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u99 Z1853 99),Z5653,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u113 Z2603 113)⟩,⟨⟨Z392,Z3372,Z392,Z392⟩,⟨Z1326,(R Z5131 u106 106),Z1326,Z1326⟩,⟨Z2041,Z5792,Z2041,Z2041⟩,Z2812⟩,⟨⟨(R u109 Z663 109),Z3691,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1511,Z5359,Z1511,Z1511⟩,Z2248,Z2969⟩,⟨⟨Z807,Z3990,Z807,Z807⟩,⟨Z1588,Z5483,Z1588,Z1588⟩,(R u109 Z2422 109),Z3092⟩⟩,⟨⟨⟨Z295,Z3275,Z295,Z295⟩,⟨Z1174,Z4845,Z1174,Z1174⟩,⟨Z1953,Z5699,Z1953,Z1953⟩,(R u84 Z2674 84)⟩,⟨⟨(R u65 Z440 65),Z3418,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u75 Z1373 75),Z5197,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2057,Z5828,Z2057,Z2057⟩,Z2837⟩,⟨⟨Z709,Z3764,Z709,Z709⟩,⟨Z1529,Z5386,Z1529,Z1529⟩,(R u76 Z2278 76),Z3000⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4442 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,Z5501,Z1606,Z1606⟩,Z2469,(R u109 Z3145 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3171,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z967 84),Z4474,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1627,Z5506,Z1627,Z1627⟩,Z2475⟩,⟨⟨Z300,Z3280,Z300,Z300⟩,⟨(R Z1179 u85 85),Z4855,(R Z1179 u85 85),(R Z1179 u85 85)⟩,⟨Z1966,Z5716,Z1966,Z1966⟩,(R u49 (R u21 Z2694 21) 49)⟩,⟨⟨(R u65 Z449 65),Z3467,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u75 Z1381 75),(R Z5215 u106 106),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2062,Z5834,Z2062,Z2062⟩,Z2843⟩,⟨⟨Z714,Z3773,Z714,Z714⟩,⟨Z1534,Z5410,Z1534,Z1534⟩,(R Z2289 u106 106),Z3009⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3202,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u84 Z1016 84),Z4702,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1658,Z5580,Z1658,Z1658⟩,(R u49 Z2495 49)⟩,⟨⟨Z336,Z3297,Z336,Z336⟩,⟨Z1235,Z4880,Z1235,Z1235⟩,⟨Z2006,Z5744,Z2006,Z2006⟩,Z2762⟩,⟨⟨(R u76 (R u75 Z541 75) 76),Z3561,(R u76 (R u75 Z541 75) 76),(R u76 (R u75 Z541 75) 76)⟩,⟨(R u84 Z1438 84),Z5272,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2080,Z5864,Z2080,Z2080⟩,Z2883⟩,⟨⟨Z752,Z3830,Z752,Z752⟩,⟨Z1553,Z5445,Z1553,Z1553⟩,(R u109 Z2326 109),Z3033⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3236,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u21 Z1085 21),Z4788,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u99 (R (R Z1813 u67 67) u97 97) 99),(R Z5637 u106 106),(R u99 (R (R Z1813 u67 67) u97 97) 99),(R u99 (R (R Z1813 u67 67) u97 97) 99)⟩,(R u49 Z2527 49)⟩,⟨⟨Z375,Z3316,Z375,Z375⟩,⟨Z1295,Z5077,Z1295,Z1295⟩,⟨Z2030,Z5764,Z2030,Z2030⟩,Z2786⟩,⟨⟨(R u76 Z604 76),Z3633,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1496,Z5322,Z1496,Z1496⟩,⟨(R u99 Z2223 99),Z5886,(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R u113 Z2930 113)⟩,⟨⟨Z785,Z3866,Z785,Z785⟩,⟨Z1577,Z5462,Z1577,Z1577⟩,(R u45 Z2386 45),Z3077⟩⟩,⟨⟨⟨Z275,Z3264,Z275,Z275⟩,⟨(R u21 Z1133 21),(R Z4819 u106 106),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u109 Z1899 109),Z5661,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u113 (R u99 Z2615 99) 113)⟩,⟨⟨Z399,Z3380,Z399,Z399⟩,⟨Z1333,Z5145,Z1333,Z1333⟩,⟨Z2046,Z5803,Z2046,Z2046⟩,Z2821⟩,⟨⟨Z683,Z3726,Z683,Z683⟩,⟨Z1517,(R Z5366 u106 106),Z1517,Z1517⟩,Z2263,Z2979⟩,⟨⟨Z812,Z4146,Z812,Z812⟩,⟨Z1594,(R Z5488 u106 106),Z1594,Z1594⟩,Z2446,Z3101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3179,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z1002 20),Z4558,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1635,Z5515,Z1635,Z1635⟩,Z2479⟩,⟨⟨Z309,Z3284,Z309,Z309⟩,⟨(R u20 Z1201 20),Z4859,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R Z1973 u98 98),Z5722,(R Z1973 u98 98),(R Z1973 u98 98)⟩,(R u113 Z2718 113)⟩,⟨⟨(R Z480 u12 12),Z3475,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u75 Z1386 75),Z5220,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2066,(R Z5843 u106 106),Z2066,Z2066⟩,Z2862⟩,⟨⟨Z719,Z3813,Z719,Z719⟩,⟨Z1539,Z5416,Z1539,Z1539⟩,(R u45 Z2311 45),Z3018⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3206,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1020 84),Z4753,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u34 Z1729 34),Z5602,(R u34 Z1729 34),(R u34 Z1729 34)⟩,(R u113 Z2506 113)⟩,⟨⟨Z346,Z3302,Z346,Z346⟩,⟨(R Z1259 u17 17),Z4889,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u99 Z2010 99),Z5748,(R u99 Z2010 99),(R u99 Z2010 99)⟩,Z2769⟩,⟨⟨(R u76 (R u75 Z548 75) 76),Z3604,(R u76 (R u75 Z548 75) 76),(R u76 (R u75 Z548 75) 76)⟩,⟨(R u21 Z1449 21),(R Z5294 u106 106),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u109 Z2122 109),Z5868,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2889⟩,⟨⟨(R u75 Z757 75),Z3847,(R u75 Z757 75),(R u75 Z757 75)⟩,⟨Z1558,Z5449,Z1558,Z1558⟩,(R u45 Z2331 45),Z3046⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3244,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1117,Z4795,Z1117,Z1117⟩,⟨Z1818,Z5641,Z1818,Z1818⟩,(R u113 Z2550 113)⟩,⟨⟨Z381,Z3322,Z381,Z381⟩,⟨Z1317,Z5097,Z1317,Z1317⟩,⟨Z2034,Z5780,Z2034,Z2034⟩,Z2801⟩,⟨⟨(R u45 Z633 45),Z3641,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1500,Z5327,Z1500,Z1500⟩,⟨(R u99 (R u75 Z2233 75) 99),Z5890,(R u99 (R u75 Z2233 75) 99),(R u99 (R u75 Z2233 75) 99)⟩,(R u113 Z2939 113)⟩,⟨⟨Z793,Z3880,Z793,Z793⟩,⟨Z1581,Z5468,Z1581,Z1581⟩,(R u109 Z2409 109),Z3081⟩⟩,⟨⟨⟨Z285,Z3268,Z285,Z285⟩,⟨(R u21 Z1145 21),Z4832,(R u21 Z1145 21),(R u21 Z1145 21)⟩,⟨(R u109 Z1912 109),(R Z5673 u106 106),(R u109 Z1912 109),(R u109 Z1912 109)⟩,(R u84 Z2661 84)⟩,⟨⟨Z403,Z3388,Z403,Z403⟩,⟨Z1337,Z5156,Z1337,Z1337⟩,⟨Z2050,Z5812,Z2050,Z2050⟩,Z2828⟩,⟨⟨Z698,Z3732,Z698,Z698⟩,⟨Z1521,Z5370,Z1521,Z1521⟩,(R Z2267 u12 12),(R Z2993 u106 106)⟩,⟨⟨Z818,Z4298,Z818,Z818⟩,⟨Z1598,(R Z5492 u106 106),Z1598,Z1598⟩,Z2455,(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3189,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1007 84),Z4610,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1642,Z5530,Z1642,Z1642⟩,Z2483⟩,⟨⟨Z322,Z3288,Z322,Z322⟩,⟨(R u84 Z1215 84),Z4870,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1977,Z5729,Z1977,Z1977⟩,Z2748⟩,⟨⟨Z484,Z3522,Z484,Z484⟩,⟨(R u84 Z1422 84),Z5243,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2070,(R Z5848 u106 106),Z2070,Z2070⟩,Z2869⟩,⟨⟨Z724,Z3820,Z724,Z724⟩,⟨Z1545,(R Z5436 u106 106),Z1545,Z1545⟩,(R u109 Z2316 109),Z3023⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3211,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u21 (R Z1044 u17 17) 21),Z4763,(R u21 (R Z1044 u17 17) 21),(R u21 (R Z1044 u17 17) 21)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5619,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,(R u113 Z2511 113)⟩,⟨⟨(R Z351 u67 67),Z3307,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1274,Z4897,Z1274,Z1274⟩,⟨(R u99 Z2015 99),Z5752,(R u99 Z2015 99),(R u99 Z2015 99)⟩,Z2777⟩,⟨⟨(R u76 (R u75 Z593 75) 76),Z3610,(R u76 (R u75 Z593 75) 76),(R u76 (R u75 Z593 75) 76)⟩,⟨Z1476,Z5309,Z1476,Z1476⟩,⟨(R u34 Z2151 34),Z5874,(R u34 Z2151 34),(R u34 Z2151 34)⟩,Z2893⟩,⟨⟨(R u75 Z762 75),Z3853,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1565,Z5453,Z1565,Z1565⟩,(R u109 Z2358 109),Z3050⟩⟩,⟨⟨⟨Z263,Z3254,Z263,Z263⟩,⟨Z1121,Z4804,Z1121,Z1121⟩,⟨(R u99 Z1850 99),Z5645,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R Z2574 u98 98)⟩,⟨⟨Z388,Z3326,Z388,Z388⟩,⟨Z1321,(R Z5120 u106 106),Z1321,Z1321⟩,⟨Z2038,Z5785,Z2038,Z2038⟩,Z2809⟩,⟨⟨(R u109 Z654 109),Z3688,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1507,Z5348,Z1507,Z1507⟩,Z2244,Z2959⟩,⟨⟨(R Z800 u12 12),Z3887,(R Z800 u12 12),(R Z800 u12 12)⟩,⟨Z1585,Z5477,Z1585,Z1585⟩,(R u109 Z2419 109),Z3089⟩⟩,⟨⟨⟨Z289,Z3272,Z289,Z289⟩,⟨Z1165,Z4841,Z1165,Z1165⟩,⟨(R u34 Z1937 34),(R Z5688 u106 106),(R u34 Z1937 34),(R u34 Z1937 34)⟩,(R u84 Z2670 84)⟩,⟨⟨(R u1 Z414 1),Z3413,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1354,Z5183,Z1354,Z1354⟩,⟨Z2054,(R Z5818 u106 106),Z2054,Z2054⟩,Z2834⟩,⟨⟨Z703,Z3760,Z703,Z703⟩,⟨Z1526,Z5378,Z1526,Z1526⟩,(R u76 Z2275 76),(R Z2997 u106 106)⟩,⟨⟨(R u76 Z822 76),Z4334,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1603,Z5498,Z1603,Z1603⟩,Z2460,(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z3197,(R (R (R u65 Z34 65) u67 67) u97 97),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨(R u84 Z1011 84),(R Z4662 u106 106),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1654,Z5555,Z1654,Z1654⟩,Z2487⟩,⟨⟨Z326,Z3293,Z326,Z326⟩,⟨(R u84 Z1225 84),(R Z4876 u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z1999 u35 35),(R Z5735 u106 106),(R Z1999 u35 35),(R Z1999 u35 35)⟩,Z2756⟩,⟨⟨(R u76 Z497 76),Z3555,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u84 Z1431 84),Z5265,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2075,Z5854,Z2075,Z2075⟩,Z2878⟩,⟨⟨Z748,Z3824,Z748,Z748⟩,⟨Z1549,Z5441,Z1549,Z1549⟩,(R u109 Z2321 109),Z3029⟩⟩,⟨⟨⟨Z194,Z3229,Z194,Z194⟩,⟨(R u21 (R Z1048 u17 17) 21),Z4775,(R u21 (R Z1048 u17 17) 21),(R u21 (R Z1048 u17 17) 21)⟩,⟨(R u99 Z1797 99),(R Z5633 u106 106),(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R u113 Z2517 113)⟩,⟨⟨Z357,Z3312,Z357,Z357⟩,⟨Z1286,Z4901,Z1286,Z1286⟩,⟨(R u99 Z2021 99),Z5760,(R u99 Z2021 99),(R u99 Z2021 99)⟩,Z2782⟩,⟨⟨(R u76 (R u75 Z598 75) 76),Z3615,(R u76 (R u75 Z598 75) 76),(R u76 (R u75 Z598 75) 76)⟩,⟨Z1485,Z5315,Z1485,Z1485⟩,⟨(R Z2212 u11 11),Z5880,(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R u113 Z2921 113)⟩,⟨⟨Z774,Z3857,Z774,Z774⟩,⟨Z1572,(R Z5457 u106 106),Z1572,Z1572⟩,(R u109 Z2365 109),Z3055⟩⟩,⟨⟨⟨Z270,Z3260,Z270,Z270⟩,⟨(R Z1125 u85 85),Z4809,(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨Z1861,Z5654,Z1861,Z1861⟩,(R u113 (R u99 Z2604 99) 113)⟩,⟨⟨Z393,Z3373,Z393,Z393⟩,⟨Z1327,Z5132,Z1327,Z1327⟩,⟨Z2042,Z5793,Z2042,Z2042⟩,Z2813⟩,⟨⟨(R u109 Z664 109),Z3692,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1512,Z5361,Z1512,Z1512⟩,Z2253,Z2970⟩,⟨⟨(R u76 Z808 76),Z3998,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1589,Z5484,Z1589,Z1589⟩,(R u109 Z2423 109),Z3094⟩⟩,⟨⟨⟨Z296,Z3276,Z296,Z296⟩,⟨Z1175,Z4846,Z1175,Z1175⟩,⟨Z1954,Z5704,Z1954,Z1954⟩,Z2675⟩,⟨⟨(R u65 Z441 65),Z3420,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1374,Z5204,Z1374,Z1374⟩,⟨Z2058,Z5829,Z2058,Z2058⟩,Z2838⟩,⟨⟨Z710,Z3765,Z710,Z710⟩,⟨Z1530,Z5387,Z1530,Z1530⟩,Z2285,Z3002⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4446,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1609,Z5502,Z1609,Z1609⟩,Z2470,(R u109 Z3147 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3173,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z969 84),Z4494,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1629,Z5507,Z1629,Z1629⟩,Z2476⟩,⟨⟨Z305,Z3281,Z305,Z305⟩,⟨Z1180,Z4856,Z1180,Z1180⟩,⟨Z1970,Z5717,Z1970,Z1970⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z452 65),Z3470,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u75 Z1383 75),Z5217,(R u75 Z1383 75),(R u75 Z1383 75)⟩,⟨Z2063,Z5836,Z2063,Z2063⟩,Z2848⟩,⟨⟨Z715,Z3774,Z715,Z715⟩,⟨Z1535,Z5413,Z1535,Z1535⟩,(R u45 Z2297 45),Z3011⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3203,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1017 84),Z4706,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u34 Z1723 34),Z5585,(R u34 Z1723 34),(R u34 Z1723 34)⟩,(R u49 Z2496 49)⟩,⟨⟨Z340,Z3298,Z340,Z340⟩,⟨Z1236,(R Z4885 u106 106),Z1236,Z1236⟩,⟨Z2007,Z5745,Z2007,Z2007⟩,Z2763⟩,⟨⟨(R u76 (R u75 Z542 75) 76),Z3598,(R u76 (R u75 Z542 75) 76),(R u76 (R u75 Z542 75) 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5273,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2081,Z5865,Z2081,Z2081⟩,Z2886⟩,⟨⟨Z753,Z3842,Z753,Z753⟩,⟨Z1554,Z5446,Z1554,Z1554⟩,(R u109 Z2327 109),Z3035⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3238,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u21 Z1086 21),Z4789,(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨(R u99 (R (R Z1814 u67 67) u97 97) 99),Z5638,(R u99 (R (R Z1814 u67 67) u97 97) 99),(R u99 (R (R Z1814 u67 67) u97 97) 99)⟩,(R u49 (R u34 Z2528 34) 49)⟩,⟨⟨Z377,Z3317,Z377,Z377⟩,⟨Z1298,Z5084,Z1298,Z1298⟩,⟨Z2031,(R Z5770 u106 106),Z2031,Z2031⟩,Z2787⟩,⟨⟨(R u76 Z609 76),Z3635,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R Z1497 u85 85),Z5323,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R u99 (R u75 Z2224 75) 99),Z5887,(R u99 (R u75 Z2224 75) 99),(R u99 (R u75 Z2224 75) 99)⟩,(R u113 Z2933 113)⟩,⟨⟨Z786,Z3868,Z786,Z786⟩,⟨Z1578,Z5463,Z1578,Z1578⟩,(R u45 Z2395 45),Z3078⟩⟩,⟨⟨⟨Z276,Z3265,Z276,Z276⟩,⟨(R u21 Z1142 21),Z4821,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u109 Z1905 109),Z5662,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 (R u99 Z2617 99) 113)⟩,⟨⟨Z400,Z3382,Z400,Z400⟩,⟨Z1334,Z5147,Z1334,Z1334⟩,⟨Z2047,Z5807,Z2047,Z2047⟩,Z2822⟩,⟨⟨Z685,Z3727,Z685,Z685⟩,⟨Z1518,Z5367,Z1518,Z1518⟩,(R Z2264 u12 12),Z2983⟩,⟨⟨Z813,Z4170,Z813,Z813⟩,⟨Z1595,(R Z5489 u106 106),Z1595,Z1595⟩,Z2452,Z3102⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3182,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u20 Z1003 20),Z4570,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1636,Z5523,Z1636,Z1636⟩,Z2480⟩,⟨⟨Z310,Z3285,Z310,Z310⟩,⟨(R u84 Z1209 84),Z4863,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1974,Z5724,Z1974,Z1974⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z481 u12 12),Z3517,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1389,Z5221,Z1389,Z1389⟩,⟨Z2067,(R Z5844 u106 106),Z2067,Z2067⟩,Z2864⟩,⟨⟨Z720,Z3816,Z720,Z720⟩,⟨Z1541,Z5420,Z1541,Z1541⟩,(R u109 Z2313 109),Z3020⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3207,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1021 84),Z4755,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5603,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,(R u113 Z2507 113)⟩,⟨⟨(R Z347 u67 67),Z3303,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R Z1260 u17 17),Z4894,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2011,Z5749,Z2011,Z2011⟩,Z2770⟩,⟨⟨(R u75 Z557 75),Z3606,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u21 Z1452 21),Z5303,(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R u109 Z2128 109),Z5870,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2890⟩,⟨⟨Z758,Z3848,Z758,Z758⟩,⟨Z1559,Z5450,Z1559,Z1559⟩,(R u45 Z2332 45),Z3047⟩⟩,⟨⟨⟨Z247,Z3246,Z247,Z247⟩,⟨Z1118,Z4796,Z1118,Z1118⟩,⟨(R u34 Z1829 34),Z5642,(R u34 Z1829 34),(R u34 Z1829 34)⟩,(R u113 Z2553 113)⟩,⟨⟨Z382,Z3323,Z382,Z382⟩,⟨Z1318,Z5098,Z1318,Z1318⟩,⟨Z2035,Z5781,Z2035,Z2035⟩,Z2804⟩,⟨⟨(R u45 Z634 45),Z3654,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1501,Z5329,Z1501,Z1501⟩,(R u99 (R u75 Z2235 75) 99),Z2946⟩,⟨⟨Z797,Z3881,Z797,Z797⟩,⟨Z1582,Z5469,Z1582,Z1582⟩,(R u109 Z2410 109),Z3084⟩⟩,⟨⟨⟨Z286,Z3269,Z286,Z286⟩,⟨Z1149,Z4833,Z1149,Z1149⟩,⟨(R Z1920 u97 97),Z5676,(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u84 Z2663 84)⟩,⟨⟨Z404,Z3390,Z404,Z404⟩,⟨Z1338,Z5161,Z1338,Z1338⟩,⟨Z2051,Z5813,Z2051,Z2051⟩,Z2830⟩,⟨⟨Z699,Z3756,Z699,Z699⟩,⟨Z1522,Z5371,Z1522,Z1522⟩,(R Z2268 u12 12),Z2994⟩,⟨⟨Z819,Z4318,Z819,Z819⟩,⟨Z1599,(R Z5493 u106 106),Z1599,Z1599⟩,Z2456,(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3193,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1008 84),Z4630,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1646,(R Z5535 u106 106),Z1646,Z1646⟩,Z2484⟩,⟨⟨Z323,Z3289,Z323,Z323⟩,⟨(R u84 Z1219 84),Z4871,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1985,Z5730,Z1985,Z1985⟩,Z2749⟩,⟨⟨(R Z485 u12 12),Z3524,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u84 Z1425 84),Z5258,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2072,(R Z5849 u106 106),Z2072,Z2072⟩,Z2870⟩,⟨⟨Z732,Z3821,Z732,Z732⟩,⟨Z1546,Z5437,Z1546,Z1546⟩,(R u109 Z2317 109),Z3024⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3216,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u21 (R Z1045 u17 17) 21),Z4764,(R u21 (R Z1045 u17 17) 21),(R u21 (R Z1045 u17 17) 21)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5621,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,(R u113 Z2512 113)⟩,⟨⟨(R Z352 u67 67),Z3308,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1282,Z4898,Z1282,Z1282⟩,⟨(R u99 Z2016 99),(R Z5754 u106 106),(R u99 Z2016 99),(R u99 Z2016 99)⟩,Z2779⟩,⟨⟨(R u76 (R u75 Z594 75) 76),Z3612,(R u76 (R u75 Z594 75) 76),(R u76 (R u75 Z594 75) 76)⟩,⟨Z1477,Z5310,Z1477,Z1477⟩,⟨Z2152,Z5875,Z2152,Z2152⟩,(R u49 Z2895 49)⟩,⟨⟨Z764,Z3854,Z764,Z764⟩,⟨Z1566,Z5454,Z1566,Z1566⟩,(R u109 Z2359 109),Z3051⟩⟩,⟨⟨⟨Z267,Z3255,Z267,Z267⟩,⟨Z1122,Z4805,Z1122,Z1122⟩,⟨(R u99 Z1851 99),Z5646,(R u99 Z1851 99),(R u99 Z1851 99)⟩,Z2575⟩,⟨⟨Z389,Z3328,Z389,Z389⟩,⟨Z1323,Z5121,Z1323,Z1323⟩,⟨Z2039,Z5787,Z2039,Z2039⟩,Z2810⟩,⟨⟨(R u109 Z659 109),Z3689,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1509,Z5352,Z1509,Z1509⟩,Z2245,Z2967⟩,⟨⟨(R Z803 u12 12),Z3888,(R Z803 u12 12),(R Z803 u12 12)⟩,⟨Z1586,Z5480,Z1586,Z1586⟩,(R u109 Z2420 109),Z3090⟩⟩,⟨⟨⟨Z291,Z3273,Z291,Z291⟩,⟨Z1172,(R Z4842 u106 106),Z1172,Z1172⟩,⟨Z1940,(R Z5691 u106 106),Z1940,Z1940⟩,(R u84 Z2672 84)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z3415,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨Z1368,Z5189,Z1368,Z1368⟩,⟨Z2055,(R Z5819 u106 106),Z2055,Z2055⟩,Z2835⟩,⟨⟨Z705,Z3761,Z705,Z705⟩,⟨Z1527,Z5382,Z1527,Z1527⟩,Z2276,(R Z2998 u106 106)⟩,⟨⟨Z827,Z4350,Z827,Z827⟩,⟨Z1604,Z5499,Z1604,Z1604⟩,Z2461,(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3199,Z35,Z35⟩,⟨(R u84 Z1012 84),Z4674,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1655,(R Z5567 u106 106),Z1655,Z1655⟩,(R u49 Z2490 49)⟩,⟨⟨Z330,Z3294,Z330,Z330⟩,⟨(R u84 Z1226 84),Z4877,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2001,(R Z5737 u106 106),Z2001,Z2001⟩,Z2757⟩,⟨⟨(R u76 Z499 76),Z3557,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5266,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2077,Z5856,Z2077,Z2077⟩,Z2880⟩,⟨⟨(R Z749 u11 11),Z3825,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1550,Z5442,Z1550,Z1550⟩,(R u109 Z2323 109),Z3030⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3233,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u21 (R Z1049 u17 17) 21),Z4779,(R u21 (R Z1049 u17 17) 21),(R u21 (R Z1049 u17 17) 21)⟩,⟨(R u99 Z1799 99),(R Z5634 u106 106),(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u113 Z2519 113)⟩,⟨⟨Z362,Z3313,Z362,Z362⟩,⟨Z1287,Z4902,Z1287,Z1287⟩,⟨(R u99 Z2022 99),(R Z5761 u106 106),(R u99 Z2022 99),(R u99 Z2022 99)⟩,Z2783⟩,⟨⟨(R u76 (R u75 Z600 75) 76),Z3616,(R u76 (R u75 Z600 75) 76),(R u76 (R u75 Z600 75) 76)⟩,⟨Z1486,Z5316,Z1486,Z1486⟩,⟨(R u99 Z2217 99),Z5881,(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R u113 Z2924 113)⟩,⟨⟨Z777,Z3858,Z777,Z777⟩,⟨Z1574,Z5459,Z1574,Z1574⟩,(R Z2381 u106 106),Z3058⟩⟩,⟨⟨⟨Z271,Z3261,Z271,Z271⟩,⟨(R Z1126 u85 85),Z4810,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R Z1870 u98 98),(R Z5656 u106 106),(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R u113 Z2612 113)⟩,⟨⟨Z394,Z3375,Z394,Z394⟩,⟨Z1330,(R Z5141 u106 106),Z1330,Z1330⟩,⟨Z2043,(R Z5797 u106 106),Z2043,Z2043⟩,Z2815⟩,⟨⟨Z665,Z3694,Z665,Z665⟩,⟨Z1514,Z5363,Z1514,Z1514⟩,Z2254,Z2971⟩,⟨⟨(R u76 Z809 76),(R Z4022 u106 106),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1590,Z5485,Z1590,Z1590⟩,(R u109 Z2424 109),Z3095⟩⟩,⟨⟨⟨Z297,Z3277,Z297,Z297⟩,⟨(R Z1176 u85 85),Z4850,(R Z1176 u85 85),(R Z1176 u85 85)⟩,⟨Z1960,Z5708,Z1960,Z1960⟩,Z2681⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z3452,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨Z1378,Z5206,Z1378,Z1378⟩,⟨Z2059,Z5831,Z2059,Z2059⟩,Z2839⟩,⟨⟨Z711,Z3767,Z711,Z711⟩,⟨Z1531,Z5392,Z1531,Z1531⟩,(R u76 Z2286 76),Z3004⟩,⟨⟨(R u84 Z920 84),Z4450,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1610,Z5503,Z1610,Z1610⟩,Z2472,Z3153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3175,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z988 u67 67),Z4498,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1630,Z5508,Z1630,Z1630⟩,Z2477⟩,⟨⟨Z307,Z3282,Z307,Z307⟩,⟨(R Z1181 u85 85),Z4857,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R Z1971 u98 98),Z5720,(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R u113 Z2712 113)⟩,⟨⟨Z459,Z3471,Z459,Z459⟩,⟨(R u75 Z1384 75),Z5218,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2064,(R Z5839 u106 106),Z2064,Z2064⟩,Z2854⟩,⟨⟨Z716,Z3810,Z716,Z716⟩,⟨Z1536,Z5414,Z1536,Z1536⟩,(R u45 Z2305 45),Z3012⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3204,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1018 84),Z4710,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u34 Z1724 34),Z5593,(R u34 Z1724 34),(R u34 Z1724 34)⟩,(R u49 Z2499 49)⟩,⟨⟨Z341,Z3300,Z341,Z341⟩,⟨Z1239,(R Z4886 u106 106),Z1239,Z1239⟩,⟨(R u99 Z2008 99),Z5746,(R u99 Z2008 99),(R u99 Z2008 99)⟩,Z2764⟩,⟨⟨(R u76 (R u75 Z544 75) 76),Z3599,(R u76 (R u75 Z544 75) 76),(R u76 (R u75 Z544 75) 76)⟩,⟨Z1447,Z5281,Z1447,Z1447⟩,⟨Z2082,Z5866,Z2082,Z2082⟩,Z2887⟩,⟨⟨(R u75 Z755 75),Z3843,(R u75 Z755 75),(R u75 Z755 75)⟩,⟨Z1555,(R Z5447 u106 106),Z1555,Z1555⟩,(R u109 Z2328 109),Z3037⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3241,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1096,Z4790,Z1096,Z1096⟩,⟨(R u99 (R (R Z1815 u67 67) u97 97) 99),Z5639,(R u99 (R (R Z1815 u67 67) u97 97) 99),(R u99 (R (R Z1815 u67 67) u97 97) 99)⟩,(R u49 (R u34 Z2530 34) 49)⟩,⟨⟨Z379,Z3318,Z379,Z379⟩,⟨Z1307,Z5090,Z1307,Z1307⟩,⟨Z2032,Z5775,Z2032,Z2032⟩,Z2792⟩,⟨⟨(R u76 Z617 76),Z3637,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R Z1498 u85 85),Z5325,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u99 (R u75 Z2230 75) 99),Z5888,(R u99 (R u75 Z2230 75) 99),(R u99 (R u75 Z2230 75) 99)⟩,(R u113 Z2934 113)⟩,⟨⟨Z791,Z3874,Z791,Z791⟩,⟨Z1579,Z5464,Z1579,Z1579⟩,(R u45 Z2396 45),Z3079⟩⟩,⟨⟨⟨Z277,Z3266,Z277,Z277⟩,⟨(R u21 Z1143 21),Z4826,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R u109 Z1906 109),Z5667,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u20 Z2646 20)⟩,⟨⟨Z401,Z3384,Z401,Z401⟩,⟨Z1335,Z5148,Z1335,Z1335⟩,⟨Z2048,Z5808,Z2048,Z2048⟩,Z2823⟩,⟨⟨Z688,Z3729,Z688,Z688⟩,⟨Z1519,Z5368,Z1519,Z1519⟩,(R Z2265 u12 12),Z2985⟩,⟨⟨(R u76 Z814 76),Z4234,(R u76 Z814 76),(R u76 Z814 76)⟩,⟨Z1596,(R Z5490 u106 106),Z1596,Z1596⟩,Z2453,Z3103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3185,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1004 20),Z4602,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1640,(R Z5525 u106 106),Z1640,Z1640⟩,Z2481⟩,⟨⟨Z320,Z3286,Z320,Z320⟩,⟨(R u84 Z1213 84),Z4864,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z1975 u98 98),Z5727,(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R Z2731 u85 85)⟩,⟨⟨(R Z482 u12 12),Z3519,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u20 Z1403 20),Z5235,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2068,(R Z5845 u106 106),Z2068,Z2068⟩,Z2865⟩,⟨⟨Z721,Z3817,Z721,Z721⟩,⟨Z1542,Z5430,Z1542,Z1542⟩,(R u109 Z2314 109),Z3021⟩⟩,⟨⟨⟨(R (R Z113 u11 11) u35 35),Z3208,(R (R Z113 u11 11) u35 35),(R (R Z113 u11 11) u35 35)⟩,⟨(R u84 Z1022 84),Z4756,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5607,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,(R u113 Z2508 113)⟩,⟨⟨(R Z348 u67 67),Z3304,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R Z1261 u17 17),Z4895,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2012,Z5750,Z2012,Z2012⟩,Z2772⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z3608,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨(R u21 Z1458 21),Z5304,(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨(R (R Z2133 u97 97) u106 106),Z5871,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z2891⟩,⟨⟨Z759,Z3850,Z759,Z759⟩,⟨Z1561,Z5451,Z1561,Z1561⟩,(R u45 Z2333 45),Z3048⟩⟩,⟨⟨⟨Z261,Z3248,Z261,Z261⟩,⟨Z1119,Z4801,Z1119,Z1119⟩,⟨(R Z1843 u35 35),Z5643,(R Z1843 u35 35),(R Z1843 u35 35)⟩,(R u113 Z2555 113)⟩,⟨⟨Z383,Z3324,Z383,Z383⟩,⟨Z1319,Z5100,Z1319,Z1319⟩,⟨Z2036,Z5782,Z2036,Z2036⟩,Z2807⟩,⟨⟨(R u109 Z648 109),Z3680,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1502,Z5341,Z1502,Z1502⟩,Z2242,Z2950⟩,⟨⟨(R Z798 u12 12),Z3882,(R Z798 u12 12),(R Z798 u12 12)⟩,⟨Z1583,Z5472,Z1583,Z1583⟩,(R u109 Z2411 109),Z3085⟩⟩,⟨⟨⟨Z287,Z3270,Z287,Z287⟩,⟨Z1163,Z4838,Z1163,Z1163⟩,⟨Z1924,Z5682,Z1924,Z1924⟩,(R u84 Z2664 84)⟩,⟨⟨Z405,Z3395,Z405,Z405⟩,⟨Z1340,Z5164,Z1340,Z1340⟩,⟨Z2052,Z5814,Z2052,Z2052⟩,Z2831⟩,⟨⟨Z700,Z3758,Z700,Z700⟩,⟨Z1524,Z5372,Z1524,Z1524⟩,Z2273,(R Z2995 u106 106)⟩,⟨⟨(R u76 Z820 76),Z4322,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1600,Z5495,Z1600,Z1600⟩,Z2458,(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3195,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1009 84),Z4638,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1648,Z5540,Z1648,Z1648⟩,Z2485⟩,⟨⟨Z324,Z3291,Z324,Z324⟩,⟨(R u84 Z1220 84),Z4872,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1987,(R Z5733 u106 106),Z1987,Z1987⟩,Z2750⟩,⟨⟨(R u76 Z486 76),Z3525,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5263,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2073,(R Z5851 u106 106),Z2073,Z2073⟩,Z2874⟩,⟨⟨(R Z745 u11 11),Z3822,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨Z1547,Z5438,Z1547,Z1547⟩,(R u109 Z2319 109),Z3025⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3218,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u21 (R Z1046 u17 17) 21),Z4769,(R u21 (R Z1046 u17 17) 21),(R u21 (R Z1046 u17 17) 21)⟩,⟨(R u34 Z1738 34),Z5628,(R u34 Z1738 34),(R u34 Z1738 34)⟩,(R u113 Z2514 113)⟩,⟨⟨Z353,Z3309,Z353,Z353⟩,⟨Z1283,Z4899,Z1283,Z1283⟩,⟨Z2019,Z5756,Z2019,Z2019⟩,Z2780⟩,⟨⟨(R u76 (R u75 Z595 75) 76),Z3613,(R u76 (R u75 Z595 75) 76),(R u76 (R u75 Z595 75) 76)⟩,⟨Z1479,Z5311,Z1479,Z1479⟩,⟨(R u34 Z2156 34),Z5877,(R u34 Z2156 34),(R u34 Z2156 34)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u75 Z767 75),Z3855,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1569,Z5455,Z1569,Z1569⟩,(R u109 Z2363 109),Z3052⟩⟩,⟨⟨⟨Z268,Z3258,Z268,Z268⟩,⟨(R Z1123 u85 85),(R Z4806 u106 106),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u99 Z1852 99),Z5649,(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R u49 Z2586 49)⟩,⟨⟨Z390,Z3343,Z390,Z390⟩,⟨Z1324,Z5123,Z1324,Z1324⟩,⟨Z2040,Z5791,Z2040,Z2040⟩,Z2811⟩,⟨⟨(R u109 Z660 109),Z3690,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1510,(R Z5356 u106 106),Z1510,Z1510⟩,Z2247,Z2968⟩,⟨⟨(R u76 Z804 76),Z3890,(R u76 Z804 76),(R u76 Z804 76)⟩,⟨Z1587,(R Z5481 u106 106),Z1587,Z1587⟩,(R u109 Z2421 109),Z3091⟩⟩,⟨⟨⟨Z294,Z3274,Z294,Z294⟩,⟨Z1173,Z4844,Z1173,Z1173⟩,⟨(R u34 Z1943 34),Z5698,(R u34 Z1943 34),(R u34 Z1943 34)⟩,(R u84 Z2673 84)⟩,⟨⟨(R u65 Z437 65),Z3417,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u75 Z1370 75),Z5191,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2056,(R Z5820 u106 106),Z2056,Z2056⟩,Z2836⟩,⟨⟨Z708,Z3763,Z708,Z708⟩,⟨Z1528,Z5385,Z1528,Z1528⟩,(R u76 Z2277 76),Z2999⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4422,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1605,Z5500,Z1605,Z1605⟩,Z2466,(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3200,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1013 84),Z4694,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1656,(R Z5568 u106 106),Z1656,Z1656⟩,(R u49 Z2491 49)⟩,⟨⟨Z334,Z3295,Z334,Z334⟩,⟨(R u84 Z1227 84),Z4878,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2003 u35 35),Z5742,(R Z2003 u35 35),(R Z2003 u35 35)⟩,Z2758⟩,⟨⟨(R Z510 u106 106),Z3559,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u84 Z1435 84),Z5267,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2078,Z5859,Z2078,Z2078⟩,Z2881⟩,⟨⟨(R Z750 u11 11),Z3826,(R Z750 u11 11),(R Z750 u11 11)⟩,⟨Z1551,Z5443,Z1551,Z1551⟩,(R u109 Z2324 109),Z3031⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3234,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1076,Z4781,Z1076,Z1076⟩,⟨(R u99 Z1808 99),(R Z5635 u106 106),(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R u113 (R Z2521 u97 97) 113)⟩,⟨⟨Z366,Z3314,Z366,Z366⟩,⟨Z1288,Z5058,Z1288,Z1288⟩,⟨Z2023,Z5762,Z2023,Z2023⟩,Z2784⟩,⟨⟨(R u76 (R u75 Z601 75) 76),Z3620,(R u76 (R u75 Z601 75) 76),(R u76 (R u75 Z601 75) 76)⟩,⟨(R Z1494 u85 85),Z5318,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u75 Z2219 75),Z5884,(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R u113 Z2927 113)⟩,⟨⟨Z780,Z3860,Z780,Z780⟩,⟨Z1575,Z5460,Z1575,Z1575⟩,(R u45 Z2383 45),Z3064⟩⟩,⟨⟨⟨Z272,Z3262,Z272,Z272⟩,⟨(R Z1127 u85 85),Z4811,(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨Z1871,Z5658,Z1871,Z1871⟩,(R u113 (R u99 Z2613 99) 113)⟩,⟨⟨Z395,Z3376,Z395,Z395⟩,⟨Z1331,Z5143,Z1331,Z1331⟩,⟨Z2044,(R Z5798 u106 106),Z2044,Z2044⟩,Z2817⟩,⟨⟨Z671,Z3716,Z671,Z671⟩,⟨Z1515,Z5364,Z1515,Z1515⟩,Z2256,Z2972⟩,⟨⟨(R u76 Z810 76),Z4030,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1592,Z5486,Z1592,Z1592⟩,Z2435,Z3099⟩⟩,⟨⟨⟨Z298,Z3278,Z298,Z298⟩,⟨(R Z1177 u85 85),Z4851,(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨Z1964,Z5712,Z1964,Z1964⟩,(R u49 Z2682 49)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z3460,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨(R u75 Z1379 75),Z5210,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2060,Z5832,Z2060,Z2060⟩,Z2840⟩,⟨⟨Z712,Z3769,Z712,Z712⟩,⟨Z1532,Z5393,Z1532,Z1532⟩,(R u76 Z2287 76),Z3005⟩,⟨⟨(R u84 Z923 84),Z4454,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1616,Z5504,Z1616,Z1616⟩,Z2473,Z3158⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p486340 ok486340)
