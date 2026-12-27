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
private def s486340 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 68727597867061) (lf 57349) (lf 57349)) (node (lf 105014032031887) (lf 3277119) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356211759) (lf 7527109337371195686940) (lf 35738356211759) (lf 35738356211759)) (node (lf 778267) (lf 9371873836529263165504) (lf 778267) (lf 778267))) (node (node (lf 81000833945388945089052676) (lf 136905775456473) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7181033517) (lf 3178869) (lf 7181033517) (lf 7181033517)) (node (lf 9445602264933595545760) (lf 8855446048566051340318) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345441489) (lf 9150666036628746534988) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 88520417992845) (lf 141304358985967) (lf 88520417992845) (lf 88520417992845)) (node (lf 102816619602099) (lf 900825489529700416) (lf 102816619602099) (lf 102816619602099)) (node (lf 990906280989769868) (lf 7527109347266800336942) (lf 990906280989769868) (lf 990906280989769868)) (lf 16712016073)) (node (node (lf 1515669) (lf 9482770506746634698944) (lf 1515669) (lf 1515669)) (node (lf 34638710399027) (lf 9371729694952907980816) (lf 34638710399027) (lf 34638710399027)) (node (lf 132505178579145) (lf 8265069185507607035956) (lf 132505178579145) (lf 132505178579145)) (lf 140203773485263))) (node (node (node (lf 1204363) (lf 1135041812513980596) (lf 1204363) (lf 1204363)) (node (lf 87046201075363972919820304) (lf 3342663) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 96111964126363120197550110) (lf 8855364982673246896156) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 2056347) (lf 9372026958916594040896) (lf 2056347) (lf 2056347))) (node (node (lf 112711552835717) (lf 16980599019) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304812884133) (lf 3187075) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839118409) (lf 9371729710346070769708) (lf 5839118409) (lf 5839118409)) (node (lf 1594336947366314084) (lf 9372026966613175435342) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 7674566190327676371080) (lf 9445881521099734106302) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 101716973740181) (lf 963880282359513160) (lf 101716973740181) (lf 101716973740181)) (node (lf 131406606508239) (lf 9298023799943902789678) (lf 131406606508239) (lf 131406606508239)) (lf 68727060930605)) (node (node (lf 10537361555) (lf 3244301) (lf 10537361555) (lf 10537361555)) (node (lf 1126004373065261210) (lf 7527172381168909221904) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 12470512451469814947858) (lf 7600959378354602573878) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 70926084202577))) (node (node (node (lf 1105927) (lf 140204444672243) (lf 1105927) (lf 1105927)) (node (lf 1351843) (lf 3440987) (lf 1351843) (lf 1351843)) (node (lf 105015911309487) (lf 8264925058224903012382) (lf 105015911309487) (lf 105015911309487)) (node (lf 6376054815) (lf 9150512912042392404040) (lf 6376054815) (lf 6376054815))) (node (node (lf 81605370723237347941498886) (lf 141304224768237) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131404458746023) (lf 107212853379100) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436416009) (lf 8855301941074556616748) (lf 5436416009) (lf 5436416009)) (node (lf 1876069) (lf 9298240000213807661152) (lf 1876069) (lf 1876069))) (node (node (lf 12013756563) (lf 70926889590897) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424759972) (lf 1144037463741677664) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750412361) (lf 8855364992568851546158) (lf 53331750412361) (lf 53331750412361)) (lf 139104127590605)) (node (node (lf 103914386186389) (lf 3326229) (lf 103914386186389) (lf 103914386186389)) (node (lf 95509714830349899516968988) (lf 1080943082922999824) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16577667287) (lf 9371810782835944980538) (lf 16577667287) (lf 16577667287)) (lf 132507057856721))) (node (node (node (lf 1646729) (lf 9372058511608756486326) (lf 1646729) (lf 1646729)) (node (lf 1450151) (lf 3244397) (lf 1450151) (lf 1450151)) (node (lf 70922862583841) (lf 9150449838557864919070) (lf 70922862583841) (lf 70922862583841)) (node (lf 106390194929471084095537232) (lf 9371954905720602493000) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 6420178585566483398790) (lf 9445872513900345131196) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16174686381) (lf 927837191689322542) (lf 16174686381) (lf 16174686381)) (node (lf 1679437) (lf 1135001672419541036) (lf 1679437) (lf 1679437)) (node (lf 974951) (lf 1769560) (lf 974951) (lf 974951))) (node (node (lf 12147990677) (lf 141304359002353) (lf 12147990677) (lf 12147990677)) (node (lf 12819292327) (lf 6862963493724590800912) (lf 12819292327) (lf 12819292327)) (node (lf 101553310987325458780586000) (lf 9298239972726016966702) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 69826438094895)) (node (node (lf 8117414157133615890572) (lf 3326251) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139101174472861) (lf 6420241642551826022428) (lf 139101174472861) (lf 139101174472861)) (node (lf 12691900407449987498068) (lf 900825484228100160) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 7718199347)))) (node (node (node (node (lf 155655) (lf 112434528969722038816768052) (lf 155655) (lf 155655)) (node (lf 1318945) (lf 3547567) (lf 1318945) (lf 1318945)) (node (lf 69823350956079) (lf 7600923335263932383260) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810643) (lf 1116998268757901376) (lf 1810643) (lf 1810643))) (node (node (lf 81000834017453136398098436) (lf 136905641238745) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1342130966160048138) (lf 3309941) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 1663171) (lf 9372026940224896368670) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005191888) (lf 9372081008709192351820) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 114908697059465) (lf 141304358953151) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929043885775664726162) (lf 1008913531800387648) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1062970472298815628) (lf 8264979110216524578862) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 893035)) (node (node (lf 1777825) (lf 3187075) (lf 1777825) (lf 1777825)) (node (lf 3959840795) (lf 7600896307069098344464) (lf 3959840795) (lf 3959840795)) (node (lf 132505178579089) (lf 9150593965840568942644) (lf 132505178579089) (lf 132505178579089)) (lf 140203773452463))) (node (node (node (lf 1597587) (lf 66528440377399) (lf 1597587) (lf 1597587)) (node (lf 106113677910173) (lf 3244369) (lf 106113677910173) (lf 106113677910173)) (node (lf 96114251527134608588390430) (lf 9372026939125384740892) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 8389402717) (lf 7600977402648716738632) (lf 8389402717) (lf 8389402717))) (node (node (lf 7527046280383705464964) (lf 17114816699) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062952877965025444) (lf 3178881) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5839069191) (lf 9297978762848117375020) (lf 5839069191) (lf 5839069191)) (node (lf 1876163) (lf 1117010363385823316) (lf 1876163) (lf 1876163))) (node (node (lf 7674638256168252833928) (lf 9408965512754617893054) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 134702859460787) (lf 1135017070347386952) (lf 134702859460787) (lf 134702859460787)) (node (lf 131406606491791) (lf 900815588623450158) (lf 131406606491791) (lf 131406606491791)) (lf 110016824881924623630630956)) (node (node (lf 12550627475) (lf 3162383) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504365) (lf 8265042144118633463824) (lf 33539064504365) (lf 33539064504365)) (node (lf 7852466261) (lf 8855364996966898057270) (lf 7852466261) (lf 7852466261)) (lf 111225898279995991730552880))) (node (node (node (lf 9597689991) (lf 140204444672183) (lf 9597689991) (lf 9597689991)) (node (lf 11611185285) (lf 3375457) (lf 11611185285) (lf 11611185285)) (node (lf 140200551833775) (lf 9371729702649489375262) (lf 140200551833775) (lf 140200551833775)) (node (lf 17114603743) (lf 1008916274136907848) (lf 17114603743) (lf 17114603743))) (node (node (lf 96216999387275) (lf 139105067180221) (lf 96216999387275) (lf 96216999387275)) (node (lf 1071961176731410598) (lf 107212987596830) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 127557846040777) (lf 7600959372857044434988) (lf 127557846040777) (lf 127557846040777)) (node (lf 958565) (lf 9372081019704308629600) (lf 958565) (lf 958565))) (node (node (lf 46731190509587) (lf 70926889525313) (lf 46731190509587) (lf 46731190509587)) (node (lf 1499191) (lf 7084252365015470014480) (lf 1499191) (lf 1499191)) (node (lf 62127843434513) (lf 963865983540953134) (lf 62127843434513) (lf 62127843434513)) (lf 9298240007368016167116)) (node (node (lf 103914654638221) (lf 3178785) (lf 103914654638221) (lf 103914654638221)) (node (lf 139101174472891) (lf 9298167898639304491024) (lf 139101174472891) (lf 139101174472891)) (node (lf 1777753) (lf 8855337977568157040698) (lf 1777753) (lf 1777753)) (lf 141303419314385))) (node (node (node (lf 122891) (lf 70926621139033) (lf 122891) (lf 122891)) (node (lf 1450149) (lf 3162479) (lf 1450149) (lf 1450149)) (node (lf 106115691421881) (lf 7600959365160463040542) (lf 106115691421881) (lf 106115691421881)) (node (lf 106390194929469984315408416) (lf 9372062992111659581512) (lf 106390194929469984315408416) (lf 106390194929469984315408416))) (node (node (lf 7600842271574581174406) (lf 9445872510601273245884) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8855301943827497320592) (lf 1080959579020197934) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5436448781) (lf 9371954890327439704108) (lf 5436448781) (lf 5436448781)) (node (lf 16577847527) (lf 2015350) (lf 16577847527) (lf 16577847527))) (node (node (lf 1499283) (lf 141304358904033) (lf 1499283) (lf 1499283)) (node (lf 8120639543) (lf 8264916043329066860560) (lf 8120639543) (lf 8120639543)) (node (lf 101553901350691461164236816) (lf 9372080992216517935150) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 110621361578709332567638062)) (node (node (lf 86441664369572614550798350) (lf 3277107) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 139100905906333) (lf 7527046286976412385308) (lf 139100905906333) (lf 139100905906333)) (node (lf 123709622509769) (lf 9150485886046581620800) (lf 123709622509769) (lf 123709622509769)) (lf 16443662547)))) (node (node (node (node (lf 1138821) (lf 136905641320629) (lf 1138821) (lf 1138821)) (node (lf 35736342749201) (lf 3260741) (lf 35736342749201) (lf 35736342749201)) (node (lf 69823216705591) (lf 9298023790048298139676) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827019) (lf 9298122889031309770816) (lf 1827019) (lf 1827019))) (node (node (lf 86321394720901) (lf 9445854497302812360920) (lf 86321394720901) (lf 86321394720901)) (node (lf 4094009357) (lf 3228023) (lf 4094009357) (lf 4094009357)) (node (lf 6778691657) (lf 6715398563727063498796) (lf 6778691657) (lf 6778691657)) (node (lf 9445746397715736690848) (lf 9150548944137946316878) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 88520417976457) (lf 140204578889967) (lf 88520417976457) (lf 88520417976457)) (node (lf 64325255864371) (lf 1135012670153392192) (lf 64325255864371) (lf 64325255864371)) (node (lf 7449747535) (lf 9371783754641110941742) (lf 7449747535) (lf 7449747535)) (lf 16846266603)) (node (node (lf 14563942537) (lf 3260675) (lf 14563942537) (lf 14563942537)) (node (lf 138001528627387) (lf 7527136352371890192400) (lf 138001528627387) (lf 138001528627387)) (node (lf 132506252353681) (lf 7084387493895012302902) (lf 132506252353681) (lf 132506252353681)) (lf 9372026984762366017710))) (node (node (node (lf 1409392645) (lf 69826975260759) (lf 1409392645) (lf 1409392645)) (node (lf 15100813471) (lf 3359063) (lf 15100813471) (lf 15100813471)) (node (lf 106115691405471) (lf 7527046288075924013086) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101304989) (lf 8855355999663247949896) (lf 15101304989) (lf 15101304989))) (node (node (lf 1171471) (lf 68727732084845) (lf 1171471) (lf 1171471)) (node (lf 4228243471) (lf 3342721) (lf 4228243471) (lf 4228243471)) (node (lf 1468220762757857286) (lf 9150422824656682041388) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 1892547) (lf 1117024657037197396) (lf 1892547) (lf 1892547))) (node (node (lf 5570453523) (lf 70927023841377) (lf 5570453523) (lf 5570453523)) (node (lf 103916265447573) (lf 1008919577168183374) (lf 103916265447573) (lf 103916265447573)) (node (lf 8781650092566125297806) (lf 9371846805035894243374) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 110016824881924623227781164)) (node (node (lf 18143888187405) (lf 3293455) (lf 18143888187405) (lf 18143888187405)) (node (lf 33538661785629) (lf 8265060158517142978576) (lf 33538661785629) (lf 33538661785629)) (node (lf 7852433429) (lf 9371954895824997842998) (lf 7852433429) (lf 7852433429)) (lf 132507192107217))) (node (node (node (lf 1368199) (lf 140204310421719) (lf 1368199) (lf 1368199)) (node (lf 8412526040113556504708) (lf 3162467) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9371810785588751548590) (lf 7379535385880762466334) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 17114587343) (lf 1144024264971288648) (lf 17114587343) (lf 17114587343))) (node (node (lf 113810124972175) (lf 141304224653533) (lf 113810124972175) (lf 113810124972175)) (node (lf 1071961176664227982) (lf 864785697394393132) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1044953874766045320) (lf 9150485875051465343020) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16443613413) (lf 1146892) (lf 16443613413) (lf 16443613413))) (node (node (lf 10182836931262867980292) (lf 70926620958785) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819308727) (lf 8855139796094808195088) (lf 12819308727) (lf 12819308727)) (node (lf 62128917192781) (lf 1135002771931168814) (lf 62128917192781) (lf 62128917192781)) (lf 9298226494919463764140)) (node (node (lf 121506572181645) (lf 3326241) (lf 121506572181645) (lf 121506572181645)) (node (lf 103916399599773) (lf 9372026932528314974224) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332287348809) (lf 8265069188806141919290) (lf 53332287348809) (lf 53332287348809)) (lf 8892402629997261095088))) (node (node (node (lf 10403045515) (lf 113643749955257345633878072) (lf 10403045515) (lf 10403045515)) (node (lf 1515697) (lf 3285391) (lf 1515697) (lf 1515697)) (node (lf 141300197744817) (lf 8855337962174994251806) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345490641) (lf 8265105227498765598796) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 44531361898509) (lf 70927023726687) (lf 44531361898509) (lf 44531361898509)) (node (lf 63225610018867) (lf 900818892459933748) (lf 63225610018867) (lf 63225610018867)) (node (lf 130306155323595) (lf 7084360467899201519662) (lf 130306155323595) (lf 130306155323595)) (lf 8121032777)) (node (node (lf 1761415) (lf 141304224751841) (lf 1761415) (lf 1761415)) (node (lf 16711622839) (lf 6862972500923845558288) (lf 16711622839) (lf 16711622839)) (node (lf 114912858316945) (lf 9298023803242437673012) (lf 114912858316945) (lf 114912858316945)) (lf 132507192090831)) (node (node (lf 88521357615247) (lf 3195197) (lf 88521357615247) (lf 88521357615247)) (node (lf 9298023808194401632412) (lf 7084333436405832597532) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 14564384969) (lf 8855355995265201438784) (lf 14564384969) (lf 14564384969)) (lf 16577880243)))) (node (node (node (node (lf 1138823) (lf 1135043461982863588) (lf 1138823) (lf 1138823)) (node (lf 53328528777233) (lf 3211591) (lf 53328528777233) (lf 53328528777233)) (node (lf 34638307647519) (lf 8855337961075482624028) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056403) (lf 9298167925027583557696) (lf 2056403) (lf 2056403))) (node (node (lf 112710479126669) (lf 9445854497302006923448) (lf 112710479126669) (lf 112710479126669)) (node (lf 103915728511117) (lf 3342711) (lf 103915728511117) (lf 103915728511117)) (node (lf 1459212463857270788) (lf 7600842279266732589100) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 942181) (lf 9298167932724164952142) (lf 942181) (lf 942181))) (node (node (lf 114910844559501) (lf 140204310388927) (lf 114910844559501) (lf 114910844559501)) (node (lf 64324987412501) (lf 918844288233209928) (lf 64324987412501) (lf 64324987412501)) (node (lf 7449731087) (lf 864786791604420654) (lf 7449731087) (lf 7449731087)) (lf 1941613)) (node (node (lf 2080612379) (lf 3326211) (lf 2080612379) (lf 2080612379)) (node (lf 138001528610995) (lf 8855301925681393827856) (lf 138001528610995) (lf 138001528610995)) (node (lf 8855446076609906966672) (lf 8855301946572114755638) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 9372022478413690945710))) (node (node (node (lf 10000375941) (lf 113039213253971786519461942) (lf 10000375941) (lf 10000375941)) (node (lf 15100813469) (lf 3277145) (lf 15100813469) (lf 15100813469)) (node (lf 140200686117047) (lf 7084333437505344225310) (lf 140200686117047) (lf 140200686117047)) (node (lf 1135030266232406172) (lf 927851480038883400) (lf 1135030266232406172) (lf 1135030266232406172))) (node (node (lf 43433863553039) (lf 70926889492541) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015240155279) (lf 1008913528579162128) (lf 105015240155279) (lf 105015240155279)) (node (lf 1646665) (lf 7600923344060025405484) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 1144052852273938516) (lf 1925283) (lf 1925283))) (node (node (lf 14161191059) (lf 70927023808577) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460773) (lf 136352529055828) (lf 134702859460773) (lf 134702859460773)) (node (lf 44535523156041) (lf 8855355985369596788782) (lf 44535523156041) (lf 44535523156041)) (lf 132507057823949)) (node (node (lf 85837127663781805736280084) (lf 3195157) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 95509714830349899919687724) (lf 8265069165716397735952) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 135804250415315) (lf 864793388674187322) (lf 135804250415315) (lf 135804250415315)) (lf 141303419363537))) (node (node (node (lf 1122437) (lf 9372063017957968363702) (lf 1122437) (lf 1122437)) (node (lf 466993) (lf 3309923) (lf 466993) (lf 466993)) (node (lf 9371806279240076607646) (lf 7600923336363444011038) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 70925010280529) (lf 9371909869724328706120) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 113811198697611) (lf 139104664527037) (lf 113811198697611) (lf 113811198697611)) (node (lf 11879702673) (lf 878307492130979886) (lf 11879702673) (lf 11879702673)) (node (lf 15772262603) (lf 9371864818334892130348) (lf 15772262603) (lf 15772262603)) (node (lf 1892455) (lf 1458226) (lf 1892455) (lf 1892455))) (node (node (lf 83418980840616371454885892) (lf 116061638510497148122693696) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135802505322675) (lf 7526983229984559317008) (lf 135802505322675) (lf 135802505322675)) (node (lf 53331750363153) (lf 9150593962542034059310) (lf 53331750363153) (lf 53331750363153)) (lf 69826572574799)) (node (node (lf 8117288054694580748428) (lf 3195179) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115557138589) (lf 7084261378811794538524) (lf 106115557138589) (lf 106115557138589)) (node (lf 66526426865737) (lf 9371954898024021098554) (lf 66526426865737) (lf 66526426865737)) (lf 1990771))) (node (node (node (lf 42333143965709) (lf 136905775554745) (lf 42333143965709) (lf 42333143965709)) (node (lf 1908921) (lf 3441009) (lf 1908921) (lf 1908921)) (node (lf 141300197728417) (lf 8855364983772758523934) (lf 141300197728417) (lf 141300197728417)) (node (lf 123709890961569) (lf 8855446073854818779212) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 82209907356971112272592904) (lf 69826438225983) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11289920815357227335731) (lf 864793393975787578) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 121510062301325) (lf 9297978763947629002798) (lf 121510062301325) (lf 121510062301325)) (lf 16712016101)) (node (node (lf 14429905031) (lf 141303419248833) (lf 14429905031) (lf 14429905031)) (node (lf 1581241) (lf 8264925050528321617936) (lf 1581241) (lf 1581241)) (node (lf 132506252353743) (lf 7896107282434980642868) (lf 132506252353743) (lf 132506252353743)) (lf 132507192058031)) (node (node (lf 105014166282383) (lf 3326269) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356244535) (lf 9371729701549977747484) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711950553) (lf 8265069192104676802624) (lf 16711950553) (lf 16711950553)) (lf 68727597867123))))) (node (node (node (node (node (lf 90117) (lf 112434676557187077582389332) (lf 90117) (lf 90117)) (node (lf 12819095695) (lf 3326271) (lf 12819095695) (lf 12819095695)) (node (lf 35738356211743) (lf 7896044218846057807900) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007643) (lf 963875879145603136) (lf 1007643) (lf 1007643))) (node (node (lf 81000834017446539126980612) (lf 136905775325369) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7181131821) (lf 3195253) (lf 7181131821) (lf 7181131821)) (node (lf 9445602264933595480224) (lf 9150593953745941037086) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123709622460577) (lf 9298239989218691383372) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 97316511015053) (lf 141304358985919) (lf 97316511015053) (lf 97316511015053)) (node (lf 102816619585683) (lf 900827140743299136) (lf 102816619585683) (lf 102816619585683)) (node (lf 1062963875027697804) (lf 7600896323561772761134) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 9150666052579048063176)) (node (node (lf 1777813) (lf 9482770504547611443392) (lf 1777813) (lf 1777813)) (node (lf 4228358203) (lf 7527082309176361648144) (lf 4228358203) (lf 4228358203)) (node (lf 114912724066449) (lf 1008905279020630068) (lf 114912724066449) (lf 114912724066449)) (lf 140203773485231))) (node (node (node (lf 1335435) (lf 1135043461982748852) (lf 1335435) (lf 1335435)) (node (lf 10625756967207516225552) (lf 3359055) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 96114251527134608856891438) (lf 1116978477548601372) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 9224371956932425629850) (lf 9298276011418640646208) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 112711552966797) (lf 16980598971) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739076749) (lf 3219847) (lf 130303739076749) (lf 130303739076749)) (node (lf 6912860233) (lf 6715425585324827770924) (lf 6912860233) (lf 6912860233)) (node (lf 1892581) (lf 9298276019115222040654) (lf 1892581) (lf 1892581))) (node (node (lf 7674638247921714299016) (lf 9445881521099733975230) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 134702591025331) (lf 963880284506996808) (lf 134702591025331) (lf 134702591025331)) (node (lf 122609573945487) (lf 9371810776238875213870) (lf 122609573945487) (lf 122609573945487)) (lf 62129722466349)) (node (node (lf 12550643867) (lf 3260685) (lf 12550643867) (lf 12550643867)) (node (lf 1126003273486450842) (lf 7600959357463881646096) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16309215443) (lf 900819986669961270) (lf 16309215443) (lf 16309215443)) (lf 70926084186193))) (node (node (node (lf 73735) (lf 136905775538359) (lf 73735) (lf 73735)) (node (lf 1368227) (lf 3473755) (lf 1368227) (lf 1368227)) (node (lf 105015911309471) (lf 8855220868584682405918) (lf 105015911309471) (lf 105015911309471)) (node (lf 8523604047) (lf 9298086864632337252424) (lf 8523604047) (lf 8523604047))) (node (node (lf 81605370723245044590043146) (lf 141304224768189) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 131403384938639) (lf 900809546275553310) (lf 131403384938639) (lf 131403384938639)) (node (lf 5973352521) (lf 9150449846254446313516) (lf 5973352521) (lf 5973352521)) (node (lf 860261) (lf 9372026976508780085344) (lf 860261) (lf 860261))) (node (node (lf 14161436819) (lf 70926889590881) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424759956) (lf 1144046257687216240) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 44535523123217) (lf 9150512897748741242926) (lf 44535523123217) (lf 44535523123217)) (lf 139104127590573)) (node (node (lf 103914386186381) (lf 3375389) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187765) (lf 1116971880478834704) (lf 106115557187765) (lf 106115557187765)) (node (lf 16577650899) (lf 7600959380553625829434) (lf 16577650899) (lf 16577650899)) (lf 141303419347153))) (node (node (node (lf 1138699) (lf 2039929) (lf 1138699) (lf 1138699)) (node (lf 1515687) (lf 3260781) (lf 1515687) (lf 1515687)) (node (lf 70922862567457) (lf 9298023791147809767454) (lf 70922862567457) (lf 70922862567457)) (node (lf 106390194929471084095537184) (lf 9150666034429723279432) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 7600770206283894702214) (lf 9445872513900345000124) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12953460881) (lf 927848737299611694) (lf 12953460881) (lf 12953460881)) (node (lf 7315497035) (lf 8855446056262632734764) (lf 7315497035) (lf 7315497035)) (node (lf 843815) (lf 1933420) (lf 843815) (lf 843815))) (node (node (lf 12147925125) (lf 141304359002337) (lf 12147925125) (lf 12147925125)) (node (lf 16577454263) (lf 7084324422609508073488) (lf 16577454263) (lf 16577454263)) (node (lf 101553901283135817486237712) (lf 9372026949020989390894) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 110621361578709332567834702)) (node (node (lf 1302559) (lf 3162419) (lf 1302559) (lf 1302559)) (node (lf 103915996946589) (lf 6715389547731715719196) (lf 103915996946589) (lf 103915996946589)) (node (lf 12691900403601495457864) (lf 7896107289032050409536) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 111830139851395719213236274)))) (node (node (node (node (lf 155659) (lf 112434676543674628493180980) (lf 155659) (lf 155659)) (node (lf 18144022470673) (lf 3178821) (lf 18144022470673) (lf 18144022470673)) (node (lf 69823350956063) (lf 864776895999770652) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810635) (lf 1135012667535818816) (lf 1810635) (lf 1810635))) (node (node (lf 86321394720907) (lf 136905641107641) (lf 86321394720907) (lf 86321394720907)) (node (lf 1342130966965354506) (lf 3342709) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 1728707) (lf 9298275992726942973982) (lf 1728707) (lf 1728707)) (node (lf 8302034753247350751392) (lf 1117005965339295822) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 97317584773263) (lf 141304358887647) (lf 97317584773263) (lf 97317584773263)) (node (lf 8929061900174174208146) (lf 1080969474624847936) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1695823) (lf 8855274920576303972398) (lf 1695823) (lf 1695823)) (lf 909419)) (node (node (lf 1777801) (lf 3195139) (lf 1777801) (lf 1777801)) (node (lf 8254873651) (lf 8264979093723850162192) (lf 8254873651) (lf 8254873651)) (node (lf 132506252353737) (lf 9371954894725486215220) (lf 132506252353737) (lf 132506252353737)) (lf 131407143362735))) (node (node (node (lf 7158066364012550996100) (lf 69827109511255) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123705863954589) (lf 3293521) (lf 123705863954589) (lf 123705863954589)) (node (lf 96114251522628260181950494) (lf 9372062967922403770396) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6510321693) (lf 918844280784126024) (lf 6510321693) (lf 6510321693))) (node (node (lf 7527046286980976582794) (lf 9372081034555501134010) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062952877965025420) (lf 3211649) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6912925775) (lf 7084387488397454164012) (lf 6912925775) (lf 6912925775)) (node (lf 1876131) (lf 1080987063388209236) (lf 1876131) (lf 1876131))) (node (node (lf 1204243) (lf 2105473) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 1144024269602144328) (lf 99517816152213) (lf 99517816152213)) (node (lf 1071978771065200842) (lf 8265042160611307880494) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 110016382146554406048989228)) (node (node (lf 6862900449933387776138) (lf 3211535) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33539064438813) (lf 8855337954478412857360) (lf 33539064438813) (lf 33539064438813)) (node (lf 5973385237) (lf 9371873831031705026614) (lf 5973385237) (lf 5973385237)) (lf 111225898279994892218925104))) (node (node (node (lf 1122439) (lf 136905775440087) (lf 1122439) (lf 1122439)) (node (lf 15369347237) (lf 3440993) (lf 15369347237) (lf 15369347237)) (node (lf 140200551833759) (lf 7084360459103108497438) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101321375) (lf 1080973869248577608) (lf 15101321375) (lf 15101321375))) (node (node (lf 113809185431691) (lf 141304224719085) (lf 113809185431691) (lf 113809185431691)) (node (lf 1071953480082833550) (lf 878297596391964716) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 118761216090248) (lf 7896107278036934131756) (lf 118761216090248) (lf 118761216090248)) (node (lf 827429) (lf 9298276037806919712880) (lf 827429) (lf 827429))) (node (node (lf 46732801122323) (lf 70926889394241) (lf 46732801122323) (lf 46732801122323)) (node (lf 65425170161715) (lf 7379400270195359711248) (lf 65425170161715) (lf 65425170161715)) (node (lf 53331750395977) (lf 1008901980485746734) (lf 53331750395977) (lf 53331750395977)) (lf 9298240007368016167084)) (node (node (lf 121506840682637) (lf 3211553) (lf 121506840682637) (lf 121506840682637)) (node (lf 103916399665325) (lf 9371954874934276915216) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332287348821) (lf 7896125300132025040954) (lf 53332287348821) (lf 53332287348821)) (lf 141303419117745))) (node (node (node (lf 9597722763) (lf 70926621122649) (lf 9597722763) (lf 9597722763)) (node (lf 1515685) (lf 3211631) (lf 1515685) (lf 1515685)) (node (lf 106115691421857) (lf 900806792530427934) (lf 106115691421857) (lf 106115691421857)) (node (lf 123710025179345) (lf 7896134317226884448332) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 7600842271574514024582) (lf 2089087) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1466419) (lf 1080971124630487086) (lf 1466419) (lf 1466419)) (node (lf 59928820162573) (lf 9298239971626505338924) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911015) (lf 2097280) (lf 16040911015) (lf 16040911015))) (node (node (lf 1761427) (lf 141304358904001) (lf 1761427) (lf 1761427)) (node (lf 12416639157) (lf 8855211853688846254096) (lf 12416639157) (lf 12416639157)) (node (lf 114912858317001) (lf 8264979113515059462196) (lf 114912858317001) (lf 114912858317001)) (lf 110621361578709332299202606)) (node (node (lf 10551960982613844549646) (lf 3309875) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 7084401006900703232156) (lf 9297933718055750565916) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 136904298930391) (lf 9298059838636526469184) (lf 136904298930391) (lf 136904298930391)) (lf 16443662515)))) (node (node (node (node (lf 1204357) (lf 139104664576181) (lf 1204357) (lf 1204357)) (node (lf 53328528793617) (lf 3293509) (lf 53328528793617) (lf 53328528793617)) (node (lf 34638576082975) (lf 9371810766343270563868) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056415) (lf 9371909865326282195008) (lf 2056415) (lf 2056415))) (node (node (lf 95117487743109) (lf 9445854497302812360888) (lf 95117487743109) (lf 95117487743109)) (node (lf 7315365933) (lf 3252619) (lf 7315365933) (lf 7315365933)) (node (lf 6778691661) (lf 6862972516317008347180) (lf 6778691661) (lf 6778691661)) (node (lf 9445746396616225063072) (lf 9371909873022863589454) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 114908697043081) (lf 140204578889919) (lf 114908697043081) (lf 114908697043081)) (node (lf 33538661834773) (lf 1135014321366990912) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436465167) (lf 7379562416274619760686) (lf 5436465167) (lf 5436465167)) (lf 15906726091)) (node (node (lf 14564139169) (lf 3285391) (lf 14564139169) (lf 14564139169)) (node (lf 103916399648923) (lf 7600923328666862616592) (lf 103916399648923) (lf 103916399648923)) (node (lf 8855446076609906966728) (lf 8264979114614571089974) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8855513644349823500462))) (node (node (node (lf 106501) (lf 69826975031351) (lf 106501) (lf 106501)) (node (lf 106113677910161) (lf 3178841) (lf 106113677910161) (lf 106113677910161)) (node (lf 140200686117051) (lf 8855211861385427648542) (lf 140200686117051) (lf 140200686117051)) (node (lf 16980353229) (lf 9150503904843137646664) (lf 16980353229) (lf 16980353229))) (node (node (lf 17043571204107) (lf 70926889558125) (lf 17043571204107) (lf 17043571204107)) (node (lf 7449600047) (lf 783715955024183312) (lf 7449600047) (lf 7449600047)) (node (lf 1468229558850879494) (lf 9297996777246626889772) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 1892515) (lf 1135039055815114836) (lf 1892515) (lf 1892515))) (node (node (lf 1220755) (lf 70927023841345) (lf 1220755) (lf 1220755)) (node (lf 134702859493557) (lf 1008919579315667022) (lf 134702859493557) (lf 134702859493557)) (node (lf 1071978771065200782) (lf 7600977388355065577518) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 139104396091627)) (node (node (lf 33537319477269) (lf 3326223) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570810925) (lf 8855355968876922372112) (lf 68723570810925) (lf 68723570810925)) (node (lf 1761367) (lf 9372026953419035902006) (lf 1761367) (lf 1761367)) (lf 132507192107185))) (node (node (node (lf 4899086345) (lf 140204310421687) (lf 4899086345) (lf 4899086345)) (node (lf 12282355879) (lf 3195235) (lf 12282355879) (lf 12282355879)) (node (lf 9371810785588751548574) (lf 8264979101420431556638) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 14966972575) (lf 8265105225299742343240) (lf 14966972575) (lf 14966972575))) (node (node (lf 113811198713999) (lf 141304224653501) (lf 113811198713999) (lf 113811198713999)) (node (lf 7583703057) (lf 878307491996762156) (lf 7583703057) (lf 7583703057)) (node (lf 1044953874766045320) (lf 7600977387255553949740) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 15906676901) (lf 1163278) (lf 15906676901) (lf 15906676901))) (node (node (lf 10182981046450943836164) (lf 70926084087873) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802505339063) (lf 9297861653864642740240) (lf 135802505339063) (lf 135802505339063)) (node (lf 53331750395921) (lf 1144009971320127534) (lf 53331750395921) (lf 53331750395921)) (lf 9298240007367613317292)) (node (node (lf 121508719730837) (lf 3424553) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100906021037) (lf 9298275985030361579536) (lf 139100906021037) (lf 139100906021037)) (node (lf 66526963769431) (lf 8855364999165921312826) (lf 66526963769431) (lf 66526963769431)) (lf 9445818464107209818288))) (node (node (node (lf 13624270987) (lf 141303956300021) (lf 13624270987) (lf 13624270987)) (node (lf 1450121) (lf 3309935) (lf 1450121) (lf 1450121)) (node (lf 141300197744801) (lf 8855355976573503766558) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025113761) (lf 8855401037858544992332) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 44532435656719) (lf 70927023726655) (lf 44532435656719) (lf 44532435656719)) (node (lf 32439150206995) (lf 900827139937992756) (lf 32439150206995) (lf 32439150206995)) (node (lf 114912724082829) (lf 8264952088618760306734) (lf 114912724082829) (lf 114912724082829)) (lf 16175145191)) (node (node (lf 1761463) (lf 141304224686305) (lf 1761463) (lf 1761463)) (node (lf 12953526453) (lf 7084333429808762830864) (lf 12953526453) (lf 12953526453)) (node (lf 123709085573321) (lf 9371810779537410097204) (lf 123709085573321) (lf 123709085573321)) (lf 132507192090799)) (node (node (lf 105014166282395) (lf 3244349) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298010295745849426076) (lf 8264925057125391384604) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16711885015) (lf 9298077853035035983936) (lf 16711885015) (lf 16711885015)) (lf 16846315699)))) (node (node (node (node (lf 1204359) (lf 9298276040563618513076) (lf 1204359) (lf 1204359)) (node (lf 53330676293661) (lf 3227975) (lf 53330676293661) (lf 53330676293661)) (node (lf 69823216672815) (lf 8855355975473992138780) (lf 69823216672815) (lf 69823216672815)) (node (lf 1728667) (lf 9371954901322555981888) (lf 1728667) (lf 1728667))) (node (node (lf 112711552868493) (lf 9445854496202495295672) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304812916909) (lf 3375481) (lf 130304812916909) (lf 130304812916909)) (node (lf 1459221259950292996) (lf 8264925065921484406828) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 876647) (lf 9371954909019137376334) (lf 876647) (lf 876647))) (node (node (lf 114909770817673) (lf 140204310257855) (lf 114909770817673) (lf 114909770817673)) (node (lf 33538930286613) (lf 927851485340483656) (lf 33538930286613) (lf 33538930286613)) (node (lf 100949364644900102929465358) (lf 8265006131814288850990) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 68727060930667)) (node (node (lf 2080595979) (lf 3350935) (lf 2080595979) (lf 2080595979)) (node (lf 855787295844221082) (lf 9150449830861283524624) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8855446076609906933904) (lf 9150449851752004452406) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1974385))) (node (node (node (lf 11074117765) (lf 113038991888536552793096246) (lf 11074117765) (lf 11074117765)) (node (lf 123708011454621) (lf 3293529) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691307167) (lf 7600842271570151194654) (lf 106115691307167) (lf 106115691307167)) (node (lf 6510338135) (lf 7896134315027861192776) (lf 6510338135) (lf 6510338135))) (node (node (lf 43433863667727) (lf 68727329366109) (lf 43433863667727) (lf 43433863667727)) (node (lf 131404458762415) (lf 1080953530431176720) (lf 131404458762415) (lf 131404458762415)) (node (lf 663625) (lf 864785692092792876) (lf 663625) (lf 663625)) (node (lf 1990851) (lf 8855446079352376918102) (lf 1990851) (lf 1990851))) (node (node (lf 1269907) (lf 70927023743073) (lf 1269907) (lf 1269907)) (node (lf 134702859460757) (lf 1080987066810892384) (lf 134702859460757) (lf 134702859460757)) (node (lf 53331750412365) (lf 9371864819434403758126) (lf 53331750412365) (lf 53331750412365)) (lf 139104396091597)) (node (node (lf 88521223397517) (lf 3227925) (lf 88521223397517) (lf 88521223397517)) (node (lf 95509714830349899919687708) (lf 8855364976076177129488) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 14564384979) (lf 8265006138411358617658) (lf 14564384979) (lf 14564384979)) (lf 141303419363505))) (node (node (node (lf 13490004101) (lf 9372063017957968232630) (lf 13490004101) (lf 13490004101)) (node (lf 860217) (lf 3342691) (lf 860217) (lf 860217)) (node (lf 1581121) (lf 864777995511398430) (lf 1581121) (lf 1581121)) (node (lf 53332287299617) (lf 8855446071655795523656) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 96217938911367) (lf 139104664395965) (lf 96217938911367) (lf 96217938911367)) (node (lf 16174686383) (lf 900815593925050414) (lf 16174686383) (lf 16174686383)) (node (lf 15772278987) (lf 8265069181109560524844) (lf 15772278987) (lf 15772278987)) (node (lf 860263) (lf 1540156) (lf 860263) (lf 860263))) (node (node (lf 10182981059645553156100) (lf 116061638510494949099438144) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12282388647) (lf 8855148803294062952464) (lf 12282388647) (lf 12282388647)) (node (lf 62127843385361) (lf 9298167915131978907694) (lf 62127843385361) (lf 62127843385361)) (lf 62129856700463)) (node (node (lf 8117414157133615939732) (lf 3244331) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139101174472885) (lf 7379409283991684235292) (lf 139101174472885) (lf 139101174472885)) (node (lf 66526963769417) (lf 9372026955618059157562) (lf 66526963769417) (lf 66526963769417)) (lf 7986913395))) (node (node (node (lf 42334217707533) (lf 141303956300009) (lf 42334217707533) (lf 42334217707533)) (node (lf 1908873) (lf 3457393) (lf 1908873) (lf 1908873)) (node (lf 141300197630113) (lf 9150512888952648220702) (lf 141300197630113) (lf 141300197630113)) (node (lf 141302345474257) (lf 9150593979034708475980) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 82209907429036952849072140) (lf 115457138711704186634616894) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11289920813158069854226) (lf 878307492936286266) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 130306155323533) (lf 9371765740242601426990) (lf 130306155323533) (lf 130306155323533)) (lf 15638241481)) (node (node (lf 963870386419810438) (lf 9482770506747171700960) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 16711688377) (lf 8855220860888101011472) (lf 16711688377) (lf 16711688377)) (node (lf 123709085573265) (lf 8265042163909842763828) (lf 123709085573265) (lf 123709085573265)) (lf 140203907735759)) (node (node (lf 122606352326799) (lf 3162431) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738356244527) (lf 7084360458003596869660) (lf 35738356244527) (lf 35738356244527)) (node (lf 16711885001) (lf 8855365002464456196160) (lf 16711885001) (lf 16711885001)) (lf 66528306159701))))) (node (node (node (node (node (lf 155653) (lf 112434676557187077582389300) (lf 155653) (lf 155653)) (node (lf 14966579343) (lf 3350935) (lf 14966579343) (lf 14966579343)) (node (lf 69823350956087) (lf 9371783744745506291740) (lf 69823350956087) (lf 69823350956087)) (node (lf 104576584825608356753915930) (lf 1008911876090396736) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 81000834017453136398098442) (lf 141303956283625) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1342104577880981514) (lf 3228021) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 9445602264933327044768) (lf 9298167906335885885470) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345441441) (lf 9372026965513663807564) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 114908697059469) (lf 141304358953199) (lf 114908697059469) (lf 114908697059469)) (node (lf 6863008549520194945170) (lf 107215269298240) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8707854109071898132620) (lf 837765193840148526) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1925227)) (node (node (lf 1319049) (lf 9482761497348356702400) (lf 1319049) (lf 1319049)) (node (lf 4094124083) (lf 7084387473004291375120) (lf 4094124083) (lf 4094124083)) (node (lf 132506252353741) (lf 1116991671688134708) (lf 132506252353741) (lf 132506252353741)) (lf 131407411798191))) (node (node (node (lf 1597579) (lf 2023543) (lf 1597579) (lf 1597579)) (node (lf 10625756967207516209168) (lf 3178833) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 96114251527134608856891422) (lf 8855446047466539712540) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 6510321749) (lf 9372062987713613070400) (lf 6510321749) (lf 6510321749))) (node (node (lf 6346382602072256233604) (lf 17114816755) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304812884109) (lf 3359103) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302198279) (lf 7084360466799689891884) (lf 5302198279) (lf 5302198279)) (node (lf 1925349) (lf 9372062995410194464846) (lf 1925349) (lf 1925349))) (node (node (lf 7674638256168252850316) (lf 9445881521099197104318) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103915996995749) (lf 1008916278633300040) (lf 103915996995749) (lf 103915996995749)) (node (lf 131405666967695) (lf 7527172397661583638574) (lf 131405666967695) (lf 131405666967695)) (lf 68726792233005)) (node (node (lf 10671579275) (lf 3293453) (lf 10671579275) (lf 10671579275)) (node (lf 1126004372998078618) (lf 900799095949033488) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1089988771729391762) (lf 8265042165009354391606) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 62129722499121))) (node (node (node (lf 122887) (lf 140204444672231) (lf 122887) (lf 122887)) (node (lf 1466531) (lf 3539291) (lf 1466531) (lf 1466531)) (node (lf 140200551866543) (lf 9150368773764572102686) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101321431) (lf 9371873840927309676616) (lf 15101321431) (lf 15101321431))) (node (node (lf 81605370723245044590043142) (lf 139105067245805) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 131404458745999) (lf 900827138461597726) (lf 131404458745999) (lf 131404458745999)) (node (lf 128107668971721) (lf 9298023798844391161900) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852630117) (lf 9298276029010826690656) (lf 7852630117) (lf 7852630117))) (node (node (lf 1220629) (lf 70926889590849) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 1144046259834699888) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62128917192783) (lf 9298086850338686091310) (lf 62128917192783) (lf 62128917192783)) (lf 130307497500845)) (node (node (lf 88521223348365) (lf 3359007) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557187757) (lf 8855446040869469945872) (lf 106115557187757) (lf 106115557187757)) (node (lf 16577716439) (lf 7896107285733515526202) (lf 16577716439) (lf 16577716439)) (lf 141303419347121))) (node (node (node (lf 1006739467) (lf 70926621139061) (lf 1006739467) (lf 1006739467)) (node (lf 1368201) (lf 3309933) (lf 1368201) (lf 1368201)) (node (lf 96718788228421268288241696) (lf 9371810767442782191646) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106390194929471084095471648) (lf 9298239987019668127816) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 7600842263877932630150) (lf 9445872513899808129212) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16174817457) (lf 1008901984982138926) (lf 16174817457) (lf 16174817457)) (node (lf 5167996941) (lf 9150593961442522431532) (lf 5167996941) (lf 5167996941)) (node (lf 16040927463) (lf 1949806) (lf 16040927463) (lf 16040927463))) (node (node (lf 810733704834072708) (lf 141304358969569) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16577388711) (lf 7379472327789397770256) (lf 16577388711) (lf 16577388711)) (node (lf 101553901350691461298487312) (lf 9298276001523035996206) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 110621361578709332567834670)) (node (node (lf 34636831121423) (lf 3195187) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100905971885) (lf 7084324429206577840156) (lf 139100905971885) (lf 139100905971885)) (node (lf 12691900407449987498056) (lf 8265042170506912530496) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 16577896691)))) (node (node (node (node (lf 1161938600137375748) (lf 112434676557187076642734132) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 35736342749213) (lf 3195205) (lf 35736342749213) (lf 35736342749213)) (node (lf 34638576148527) (lf 8265006121918684200988) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056413) (lf 1144019866924777536) (lf 2056413) (lf 2056413))) (node (node (lf 95117487743115) (lf 141303956185305) (lf 95117487743115) (lf 95117487743115)) (node (lf 1342130966965370890) (lf 3162487) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 5704884297) (lf 9372062969021915398174) (lf 5704884297) (lf 5704884297)) (node (lf 9445746397716005191840) (lf 1135020364117213262) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 114909770817679) (lf 141304358887615) (lf 114909770817679) (lf 114909770817679)) (node (lf 8929061901273685835922) (lf 1080971125838446656) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5436465227) (lf 9150422825756193669166) (lf 5436465227) (lf 5436465227)) (lf 876619)) (node (node (lf 1777849) (lf 3219847) (lf 1777849) (lf 1777849)) (node (lf 105016045559987) (lf 8855274904083629555728) (lf 105016045559987) (lf 105016045559987)) (node (lf 123709085524113) (lf 9298239976024551850036) (lf 123709085524113) (lf 123709085524113)) (lf 140203773255855))) (node (node (node (lf 1089541) (lf 69827109511223) (lf 1089541) (lf 1089541)) (node (lf 10805829777) (lf 3227987) (lf 10805829777) (lf 10805829777)) (node (lf 106115691405495) (lf 6715389548831227346974) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305037) (lf 7896125307828606435400) (lf 15101305037) (lf 15101305037))) (node (node (lf 7527046286980775231620) (lf 2072701) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062952877763625100) (lf 3244417) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5839118343) (lf 8264979109117012951084) (lf 5839118343) (lf 5839118343)) (node (lf 1925351) (lf 1117015860944044116) (lf 1925351) (lf 1925351))) (node (node (lf 3422724115) (lf 70927023841401) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573477) (lf 1080976071694614604) (lf 134702322573477) (lf 134702322573477)) (node (lf 999913480378728590) (lf 8855337970971087274030) (lf 999913480378728590) (lf 999913480378728590)) (lf 110016824881924623630434348)) (node (node (lf 1286173) (lf 3244303) (lf 1286173) (lf 1286173)) (node (lf 68723570860077) (lf 7600977371862391160848) (lf 68723570860077) (lf 68723570860077)) (node (lf 64327403610133) (lf 8855446061760190873654) (lf 64327403610133) (lf 64327403610133)) (lf 132507192107241))) (node (node (node (lf 1171591) (lf 136905775440055) (lf 1171591) (lf 1171591)) (node (lf 12148056197) (lf 3473761) (lf 12148056197) (lf 12148056197)) (node (lf 140200551768223) (lf 8264961087021922041886) (lf 140200551768223) (lf 140200551768223)) (node (lf 14967038159) (lf 1117002666804412488) (lf 14967038159) (lf 14967038159))) (node (node (lf 113809185431687) (lf 141304224719069) (lf 113809185431687) (lf 113809185431687)) (node (lf 1071961176731410574) (lf 837764099630121004) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 127557309112456) (lf 8265042159511796252716) (lf 127557309112456) (lf 127557309112456)) (node (lf 15906709733) (lf 9372063014101892137072) (lf 15906709733) (lf 15906709733))) (node (node (lf 29139004465157) (lf 70926621089889) (lf 29139004465157) (lf 29139004465157)) (node (lf 12416639155) (lf 7526974222785304559632) (lf 12416639155) (lf 12416639155)) (node (lf 62127843418185) (lf 1080959575597416494) (lf 62127843418185) (lf 62127843418185)) (lf 8855504637150434525356)) (node (node (lf 121508719763613) (lf 3277089) (lf 121508719763613) (lf 121508719763613)) (node (lf 103916399665309) (lf 9150666003643397701648) (lf 103916399665309) (lf 103916399665309)) (node (lf 48934106603593) (lf 8855355991966666555450) (lf 48934106603593) (lf 48934106603593)) (lf 9445818464107210014928))) (node (node (node (lf 10403029131) (lf 113643749955258445950943320) (lf 10403029131) (lf 10403029131)) (node (lf 1351817) (lf 3244399) (lf 1351817) (lf 1351817)) (node (lf 141300197744829) (lf 7896107270340352737310) (lf 141300197744829) (lf 141300197744829)) (node (lf 141302345490649) (lf 8265069198701746569292) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1187857) (lf 70927023792239) (lf 1187857) (lf 1187857)) (node (lf 32439284441139) (lf 1144009973803499566) (lf 32439284441139) (lf 32439284441139)) (node (lf 6241755149) (lf 9372026947921477763116) (lf 6241755149) (lf 6241755149)) (lf 16577781927)) (node (node (lf 1499295) (lf 141304358772929) (lf 1499295) (lf 1499295)) (node (lf 12953526455) (lf 9150359758868735950864) (lf 12953526455) (lf 12953526455)) (node (lf 123709085573325) (lf 7379562419573154644020) (lf 123709085573325) (lf 123709085573325)) (lf 110621361574202983892762670)) (node (node (lf 10551960982613777399822) (lf 3326259) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9298023808194401697964) (lf 9371720694350722990108) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15101272279) (lf 9371846814931498893376) (lf 15101272279) (lf 15101272279)) (lf 16846348531)))) (node (node (node (node (lf 1335429) (lf 139104933028069) (lf 1335429) (lf 1335429)) (node (lf 53330676293663) (lf 3342661) (lf 53330676293663) (lf 53330676293663)) (node (lf 69823216705583) (lf 7600959364060951412764) (lf 69823216705583) (lf 69823216705583)) (node (lf 1826971) (lf 8855446067257749012544) (lf 1826971) (lf 1826971))) (node (node (lf 112709673787525) (lf 9445854497302812229816) (lf 112709673787525) (lf 112709673787525)) (node (lf 7315234829) (lf 3277175) (lf 7315234829) (lf 7315234829)) (node (lf 5704884229) (lf 7084333445201925619756) (lf 5704884229) (lf 5704884229)) (node (lf 843877) (lf 8855446074954330406990) (lf 843877) (lf 843877))) (node (node (lf 97317584773261) (lf 140204578824383) (lf 97317584773261) (lf 97317584773261)) (node (lf 64325524299827) (lf 1144019869408149568) (lf 64325524299827) (lf 64325524299827)) (node (lf 61028331806735) (lf 7527136368864564609070) (lf 61028331806735) (lf 61028331806735)) (lf 16846282987)) (node (node (lf 972878685320413320) (lf 3293443) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 138001394393267) (lf 864770298930003984) (lf 138001394393267) (lf 138001394393267)) (node (lf 8265082710607389065360) (lf 9371783759039157452854) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 9372026984762365821102))) (node (node (node (lf 172037) (lf 113039213253971786519593046) (lf 172037) (lf 172037)) (node (lf 123708011454623) (lf 3211609) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691372719) (lf 9297933719155262193694) (lf 106115691372719) (lf 106115691372719)) (node (lf 14832738461) (lf 9298077857433082495048) (lf 14832738461) (lf 14832738461))) (node (node (lf 25840603766799) (lf 70926889558109) (lf 25840603766799) (lf 25840603766799)) (node (lf 7449468943) (lf 878297594512916496) (lf 7449468943) (lf 7449468943)) (node (lf 1468229559387750406) (lf 7379562415175108132908) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 1990891) (lf 1144046255204073556) (lf 1990891) (lf 1990891))) (node (node (lf 10403094675) (lf 70927023808625) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025301) (lf 1117005970372755534) (lf 134702591025301) (lf 134702591025301)) (node (lf 1071978770998050958) (lf 7896125293534955274286) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 132507057873101)) (node (node (lf 33537319477261) (lf 3457297) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570810909) (lf 9150503874056812068880) (lf 68723570810909) (lf 68723570810909)) (node (lf 7986683991) (lf 7379562422871689527354) (lf 7986683991) (lf 7986683991)) (lf 141303419363561))) (node (node (node (lf 13490004103) (lf 140204310192311) (lf 13490004103) (lf 13490004103)) (node (lf 15503581351) (lf 3228003) (lf 15503581351) (lf 15503581351)) (node (lf 9371810785588751483038) (lf 7379562407478526738462) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 17114587295) (lf 8855401035659521736776) (lf 17114587295) (lf 17114587295))) (node (node (lf 96217938911371) (lf 141304224522429) (lf 96217938911371) (lf 96217938911371)) (node (lf 11879702701) (lf 837765199141748782) (lf 11879702701) (lf 11879702701)) (node (lf 5302231115) (lf 8265060173910305767468) (lf 5302231115) (lf 5302231115)) (node (lf 16443547813) (lf 1212436) (lf 16443547813) (lf 16443547813))) (node (node (lf 10182981059645553156114) (lf 116061638510497148659695680) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 16577405111) (lf 6420178585559972954128) (lf 16577405111) (lf 16577405111)) (node (lf 62127843418129) (lf 9371909855430677545006) (lf 62127843418129) (lf 62127843418129)) (lf 1957999)) (node (node (lf 121508719730829) (lf 3457321) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021021) (lf 9372062961325334003728) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332287332425) (lf 8855446063959214129210) (lf 53332287332425) (lf 53332287332425)) (lf 9445818464106941382832))) (node (node (node (lf 1155085) (lf 136905775554793) (lf 1155085) (lf 1155085)) (node (lf 1908913) (lf 3342703) (lf 1908913) (lf 1908913)) (node (lf 106115557105825) (lf 927828390294700062) (lf 106115557105825) (lf 106115557105825)) (node (lf 123709890961617) (lf 9298122895628379537484) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 44532435656717) (lf 69827243663423) (lf 44532435656717) (lf 44532435656717)) (node (lf 63225878454323) (lf 878307492667850806) (lf 63225878454323) (lf 63225878454323)) (node (lf 130305886871693) (lf 7600878309163263246382) (lf 130305886871693) (lf 130305886871693)) (lf 15638257865)) (node (node (lf 12282224787) (lf 141304224555201) (lf 12282224787) (lf 12282224787)) (node (lf 1515701) (lf 7527055287578597376016) (lf 1515701) (lf 1515701)) (node (lf 132505178595529) (lf 7600959377255090946100) (lf 132505178595529) (lf 132505178595529)) (lf 140203907735783)) (node (node (lf 10805829775) (lf 3277117) (lf 10805829775) (lf 10805829775)) (node (lf 9298023808193998979228) (lf 8855220867485170778140) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 136904298930377) (lf 9371864829330008408128) (lf 136904298930377) (lf 136904298930377)) (lf 16309182643)))) (node (node (node (node (lf 1335431) (lf 1135043461982863540) (lf 1335431) (lf 1335431)) (node (lf 10625612834976808796176) (lf 3260743) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 69823216672799) (lf 9298077833243826683932) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056395) (lf 9150666030031676768320) (lf 2056395) (lf 2056395))) (node (node (lf 95118293049477) (lf 17114833147) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 3424633) (lf 130304007577741) (lf 130304007577741)) (node (lf 1459221260487163908) (lf 8855220876281263800364) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 942183) (lf 9150666037728258162766) (lf 942183) (lf 942183))) (node (node (lf 114910844690577) (lf 140203773386943) (lf 114910844690577) (lf 114910844690577)) (node (lf 64325524299797) (lf 927851487487967304) (lf 64325524299797) (lf 64325524299797)) (node (lf 131405666967755) (lf 8855301942174068244526) (lf 131405666967755) (lf 131405666967755)) (lf 68726792478797)) (node (node (lf 3959676955) (lf 3178765) (lf 3959676955) (lf 3959676955)) (node (lf 1126004373065261234) (lf 9298023783451228373008) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8855446076609772716176) (lf 9298023804341949300790) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 70926084202605))) (node (node (node (lf 11074183301) (lf 113039213253971785714155574) (lf 11074183301) (lf 11074183301)) (node (lf 15100813457) (lf 3342681) (lf 15100813457) (lf 15100813457)) (node (lf 140200686117039) (lf 783713202218582046) (lf 140200686117039) (lf 140200686117039)) (node (lf 6510338127) (lf 8265069196502723313736) (lf 6510338127) (lf 6510338127))) (node (node (lf 81604190059559036492267526) (lf 68727329366077) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403519221903) (lf 1080971122617221136) (lf 131403519221903) (lf 131403519221903)) (node (lf 729161) (lf 7896071249239915102252) (lf 729161) (lf 729161)) (node (lf 1990819) (lf 9372026971011221946454) (lf 1990819) (lf 1990819))) (node (node (lf 1466515) (lf 70927023743041) (lf 1466515) (lf 1466515)) (node (lf 134702322458773) (lf 1080987068958376032) (lf 134702322458773) (lf 134702322458773)) (node (lf 62127843434573) (lf 927837186387722286) (lf 62127843434573) (lf 62127843434573)) (lf 139104396091565)) (node (node (lf 103914654638235) (lf 3277077) (lf 103914654638235) (lf 103914654638235)) (node (lf 95509714830349899919622172) (lf 9150512881256066826256) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 135804653084887) (lf 8855301948771138011194) (lf 135804653084887) (lf 135804653084887)) (lf 132507191877809))) (node (node (node (lf 1187977) (lf 9150697582724241866934) (lf 1187977) (lf 1187977)) (node (lf 89464347826477860477239304) (lf 3178861) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 35738356260897) (lf 8265006123018195828766) (lf 35738356260897) (lf 35738356260897)) (node (lf 70925010280481) (lf 9150593976835685220424) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 113811198697607) (lf 139104127525053) (lf 113811198697607) (lf 113811198697607)) (node (lf 12953460909) (lf 900827139535339566) (lf 12953460909) (lf 12953460909)) (node (lf 13893197963) (lf 8855364991469339918380) (lf 13893197963) (lf 13893197963)) (node (lf 7986864231) (lf 1556542) (lf 7986864231) (lf 7986864231))) (node (node (lf 10537312403) (lf 116061638501487749844697152) (lf 10537312403) (lf 10537312403)) (node (lf 135801968418983) (lf 9297870661063897497616) (lf 135801968418983) (lf 135801968418983)) (node (lf 62128917192721) (lf 9371954891426951331886) (lf 62128917192721) (lf 62128917192721)) (lf 69826438324303)) (node (node (lf 8117414157133615939724) (lf 3260715) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557073053) (lf 7526983236581629083676) (lf 106115557073053) (lf 106115557073053)) (node (lf 103972048137830297584173128) (lf 7527172407557188288576) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 7852679219))) (node (node (node (lf 42334217805837) (lf 141303956299993) (lf 42334217805837) (lf 42334217805837)) (node (lf 8560118009300832780424) (lf 3482023) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 7121298999747529801888) (lf 1080950779504394270) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 123709890896033) (lf 9298167931624653324364) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 82209907429036952849072136) (lf 115457138711701987074490430) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11289920815357093109778) (lf 900822190994817082) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 130306960629901) (lf 7084387489496965791790) (lf 130306960629901) (lf 130306960629901)) (lf 16712081641)) (node (node (lf 1319061) (lf 9482770506747171700928) (lf 1319061) (lf 1319061)) (node (lf 2039993) (lf 9150368766067990708240) (lf 2039993) (lf 2039993)) (node (lf 132505178595473) (lf 9298059832039456702516) (lf 132505178595473) (lf 132505178595473)) (lf 140203907735727)) (node (node (lf 10671579279) (lf 3211583) (lf 10671579279) (lf 10671579279)) (node (lf 35738356244511) (lf 7600869292068403839004) (lf 35738356244511) (lf 35738356244511)) (node (lf 1117015867454570696) (lf 9150512907644345892928) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 66528306159669))))) (node (node (node (node (node (lf 90119) (lf 112434676557187077582258228) (lf 90119) (lf 90119)) (node (lf 8191210140627843104910) (lf 3375425) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738356146207) (lf 7379562406379015110684) (lf 35738356146207) (lf 35738356146207)) (node (lf 1827037) (lf 1080969471202066496) (lf 1827037) (lf 1827037))) (node (node (lf 81000834017453136196747268) (lf 141303956283609) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1342130966965370924) (lf 3277173) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 9445602263833815416992) (lf 9371954882630858309662) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141302345375905) (lf 9372062994310682837068) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 88520417992841) (lf 141304358953183) (lf 88520417992841) (lf 88520417992841)) (node (lf 8929061901273753084066) (lf 1008911880586788928) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1062970472097464460) (lf 7896044228741662457902) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 7449976939)) (node (node (lf 1515681) (lf 3162371) (lf 1515681) (lf 1515681)) (node (lf 4228341811) (lf 7379535378184181071888) (lf 4228341811) (lf 4228341811)) (node (lf 123709085556881) (lf 8855446060660679245876) (lf 123709085556881) (lf 123709085556881)) (lf 140203773452495))) (node (node (node (lf 1335443) (lf 66528440377431) (lf 1335443) (lf 1335443)) (node (lf 10805829789) (lf 3211601) (lf 10805829789) (lf 10805829789)) (node (lf 96114251527134608856825886) (lf 9371954881531346681884) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6510321741) (lf 9372081002112122585152) (lf 6510321741) (lf 6510321741))) (node (node (lf 7526974222789667537028) (lf 17114816747) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 846773498580074636) (lf 3383707) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6912925769) (lf 7084369473998944649260) (lf 6912925769) (lf 6912925769)) (node (lf 1990885) (lf 9372081009808703979598) (lf 1990885) (lf 1990885))) (node (node (lf 7674638256168252850312) (lf 9445881518900173848766) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 103915996995733) (lf 1008916280780783688) (lf 103915996995733) (lf 103915996995733)) (node (lf 131405532717199) (lf 7600959373956556062766) (lf 131405532717199) (lf 131405532717199)) (lf 110016824881924623630630988)) (node (node (lf 12550660251) (lf 3326221) (lf 12550660251) (lf 12550660251)) (node (lf 1548349) (lf 7896107262643771342864) (lf 1548349) (lf 1548349)) (node (lf 5704933397) (lf 8265069186607118663734) (lf 5704933397) (lf 5704933397)) (lf 111225898279995991999184944))) (node (node (node (lf 319495) (lf 140204444672215) (lf 319495) (lf 319495)) (node (lf 12148121765) (lf 3318163) (lf 12148121765) (lf 12148121765)) (node (lf 105015642808479) (lf 9297942726354516951070) (lf 105015642808479) (lf 105015642808479)) (node (lf 15101321423) (lf 963880277192114248) (lf 15101321423) (lf 15101321423))) (node (node (lf 81605370723245044522893318) (lf 139105067245757) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 855780697969049742) (lf 918841536971112478) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 119311039013001) (lf 9371810775139363586092) (lf 119311039013001) (lf 119311039013001)) (node (lf 893029) (lf 9372063005305799114848) (lf 893029) (lf 893029))) (node (node (lf 29139004465171) (lf 70926889525345) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424645268) (lf 6420169578360718196752) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750412305) (lf 9371873826633658515502) (lf 53331750412305) (lf 53331750412305)) (lf 139104127393965)) (node (node (lf 103914654638229) (lf 3522847) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557187741) (lf 9150593946049359642640) (lf 106115557187741) (lf 106115557187741)) (node (lf 1108007568621101266) (lf 8265042167208377647162) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 132507057660081))) (node (node (node (lf 106507) (lf 66528440393817) (lf 106507) (lf 106507)) (node (lf 1908903) (lf 3342701) (lf 1908903) (lf 1908903)) (node (lf 96718788228421268288176160) (lf 7527172388865490616350) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 106390194929471083827036192) (lf 9372026963314640552008) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 7600842271574581174410) (lf 9335178535360133824700) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16174686353) (lf 1008913530592428078) (lf 16174686353) (lf 16174686353)) (node (lf 7315529805) (lf 9298167914032467279916) (lf 7315529805) (lf 7315529805)) (node (lf 16577798375) (lf 1998964) (lf 16577798375) (lf 16577798375))) (node (node (lf 1302675) (lf 141304358969537) (lf 1302675) (lf 1302675)) (node (lf 9076653869361651925158) (lf 7527046280379342618640) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 101553901350691461298454544) (lf 9372062977818008420398) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 110620845065368920025317422)) (node (node (lf 10551816850933027127310) (lf 3227955) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 139100905971869) (lf 7379472334386467536924) (lf 139100905971869) (lf 139100905971869)) (node (lf 12691900407449987481672) (lf 8855337980866691924032) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 16846332147)))) (node (node (node (node (lf 1106053) (lf 139104933028083) (lf 1106053) (lf 1106053)) (node (lf 53328528793629) (lf 3227973) (lf 53328528793629) (lf 53328528793629)) (node (lf 34638576148511) (lf 8855301932278463594524) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810587) (lf 8265105220901695832128) (lf 1810587) (lf 1810587))) (node (node (lf 112711552835723) (lf 141303956054201) (lf 112711552835723) (lf 112711552835723)) (node (lf 1417261) (lf 3211639) (lf 1417261) (lf 1417261)) (node (lf 6778626121) (lf 9372080983420424912926) (lf 6778626121) (lf 6778626121)) (node (lf 9445746397716005126304) (lf 8265105228598277226574) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 114910844559503) (lf 141304358756543) (lf 114910844559503) (lf 114910844559503)) (node (lf 1482805) (lf 1116999922857476160) (lf 1482805) (lf 1482805)) (node (lf 6376005711) (lf 9297996778346138517550) (lf 6376005711) (lf 6376005711)) (lf 16040960235)) (node (node (lf 14563942549) (lf 3227907) (lf 14563942549) (lf 14563942549)) (node (lf 105016045559963) (lf 7379562399781945344016) (lf 105016045559963) (lf 105016045559963)) (node (lf 132505178546321) (lf 9372062981116543303732) (lf 132505178546321) (lf 132505178546321)) (lf 9372026984762366017742))) (node (node (node (lf 73733) (lf 66528440148023) (lf 73733) (lf 73733)) (node (lf 12953329823) (lf 3342675) (lf 12953329823) (lf 12953329823)) (node (lf 106115691405487) (lf 7084324430306089467934) (lf 106115691405487) (lf 106115691405487)) (node (lf 16980386013) (lf 8265060189303468556360) (lf 16980386013) (lf 16980386013))) (node (node (lf 7527046286980976582788) (lf 70926889607285) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1433647) (lf 3277185) (lf 1433647) (lf 1433647)) (node (lf 1468229559387799624) (lf 8855274919476792344620) (lf 1468229559387799624) (lf 1468229559387799624)) (node (lf 1990887) (lf 1135030259721961556) (lf 1990887) (lf 1990887))) (node (node (lf 3422773267) (lf 70927023841393) (lf 3422773267) (lf 3422773267)) (node (lf 134702322573461) (lf 1080976073842098252) (lf 134702322573461) (lf 134702322573461)) (node (lf 1071971074416656526) (lf 9298059828740921819182) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 110016824868412175078228012)) (node (node (lf 18143888236557) (lf 3260687) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723839311917) (lf 918813494458548240) (lf 68723839311917) (lf 68723839311917)) (node (lf 6241820693) (lf 9298167919530025418806) (lf 6241820693) (lf 6241820693)) (lf 141303419363565))) (node (node (node (lf 11208351879) (lf 136905775308983) (lf 11208351879) (lf 11208351879)) (node (lf 15369412773) (lf 3539297) (lf 15369412773) (lf 15369412773)) (node (lf 7084410014100092207262) (lf 7084387480700872769566) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 17114587351) (lf 1135017065582329928) (lf 17114587351) (lf 17114587351))) (node (node (lf 96217938927759) (lf 141304224719037) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715618958) (lf 878304193461829676) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 127557845983368) (lf 8855337969871575646252) (lf 127557845983368) (lf 127557845983368)) (node (lf 16443580645) (lf 9372081028500401651824) (lf 16443580645) (lf 16443580645))) (node (node (lf 46732801187861) (lf 70926621089857) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669491) (lf 7600761199080276983824) (lf 135802102669491) (lf 135802102669491)) (node (lf 44535388905489) (lf 1116988373153251374) (lf 44535388905489) (lf 44535388905489)) (lf 9298240007368015970476)) (node (node (lf 103914386137229) (lf 3293473) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100906021045) (lf 9298239956233342550032) (lf 139100906021045) (lf 139100906021045)) (node (lf 66526426882133) (lf 9371864826031473524794) (lf 66526426882133) (lf 66526426882133)) (lf 9445818464107210014896))) (node (node (node (lf 13624254603) (lf 113643749955258445145505848) (lf 13624254603) (lf 13624254603)) (node (lf 1908901) (lf 3260783) (lf 1908901) (lf 1908901)) (node (lf 141300197744825) (lf 8265042151815214858270) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025179297) (lf 8855365009061525962828) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 18143082831885) (lf 70927023792191) (lf 18143082831885) (lf 18143082831885)) (node (lf 30240126951443) (lf 837768497676632116) (lf 30240126951443) (lf 30240126951443)) (node (lf 7315496973) (lf 9372062976718496792620) (lf 7315496973) (lf 7315496973)) (lf 8121098345)) (node (node (lf 1761439) (lf 141304224751857) (lf 1761439) (lf 1761439)) (node (lf 1515703) (lf 9297933711458680799248) (lf 1515703) (lf 1515703)) (node (lf 132505178595533) (lf 8265006135112823734324) (lf 132505178595533) (lf 132505178595533)) (lf 140203907735787)) (node (node (lf 10805829787) (lf 3178813) (lf 10805829787) (lf 10805829787)) (node (lf 9298023808194401697948) (lf 6862972507520915324956) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 136903762043081) (lf 8265060184905422045248) (lf 136903762043081) (lf 136903762043081)) (lf 16577880275)))) (node (node (node (node (lf 1597573) (lf 139104933028021) (lf 1597573) (lf 1597573)) (node (lf 35736342732817) (lf 3162439) (lf 35736342732817) (lf 35736342732817)) (node (lf 69823216705567) (lf 900805693018800156) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728715) (lf 9150593972437638709312) (lf 1728715) (lf 1728715))) (node (node (lf 95118293082253) (lf 9187586568371679461560) (lf 95118293082253) (lf 95118293082253)) (node (lf 59927477723149) (lf 3309943) (lf 59927477723149) (lf 59927477723149)) (node (lf 1459221260487196744) (lf 7527055302971760164908) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 876645) (lf 9150593980134220103758) (lf 876645) (lf 876645))) (node (node (lf 114909770817677) (lf 140204310388959) (lf 114909770817677) (lf 114909770817677)) (node (lf 64324987412517) (lf 1144021520621748288) (lf 64324987412517) (lf 64324987412517)) (node (lf 6375989263) (lf 7600923345159537033262) (lf 6375989263) (lf 6375989263)) (lf 16040943819)) (node (node (lf 1269787) (lf 3318163) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 8265006115321614434320) (lf 105015911276699) (lf 105015911276699)) (node (lf 8855378520966094717072) (lf 8265006136212335362102) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 9372026984762097385646))) (node (node (node (lf 9463472261) (lf 113039213253971786519593014) (lf 9463472261) (lf 9463472261)) (node (lf 10805813393) (lf 3227993) (lf 10805813393) (lf 10805813393)) (node (lf 106115691372703) (lf 6862972508620426952734) (lf 106115691372703) (lf 106115691372703)) (node (lf 16980353181) (lf 9371864833728054919240) (lf 16980353181) (lf 16980353181))) (node (node (lf 43432789811215) (lf 70926889558077) (lf 43432789811215) (lf 43432789811215)) (node (lf 61027123585039) (lf 1008895936393117712) (lf 61027123585039) (lf 61027123585039)) (node (lf 1468229559387799558) (lf 7527136367765052981292) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 1925315) (lf 1144050653250650196) (lf 1925315) (lf 1925315))) (node (node (lf 12013707411) (lf 70927023808609) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 1144027568137027662) (lf 103915996881045) (lf 103915996881045)) (node (lf 1712209) (lf 8265060175009817395246) (lf 1712209) (lf 1712209)) (lf 139104127639757)) (node (node (lf 33537050976269) (lf 3178773) (lf 33537050976269) (lf 33537050976269)) (node (lf 95507501207548606221221916) (lf 9371864802941729341456) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 12618104422856315822162) (lf 7527136375461634375738) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 132507192074449))) (node (node (node (lf 9731907717) (lf 9372063017957968363734) (lf 9731907717) (lf 9731907717)) (node (lf 8486322024707295297670) (lf 3260771) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9371810785588483047582) (lf 7527136360068471586846) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1843297) (lf 9150548940839411433544) (lf 1843297) (lf 1843297))) (node (node (lf 113810124955787) (lf 139104664527069) (lf 113810124955787) (lf 113810124955787)) (node (lf 12953460911) (lf 864786796906020910) (lf 12953460911) (lf 12953460911)) (node (lf 13893214411) (lf 8855355984270085161004) (lf 13893214411) (lf 13893214411)) (node (lf 1099008067021611172) (lf 1310752) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 10182981059645083369476) (lf 116061638510497148659564608) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12819292339) (lf 7379409277394614468624) (lf 12819292339) (lf 12819292339)) (node (lf 62128917192777) (lf 8855446057362144362542) (lf 62128917192777) (lf 62128917192777)) (lf 62129856929871)) (node (node (lf 6936696433977169445004) (lf 3162411) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557138605) (lf 6420178592157042720796) (lf 106115557138605) (lf 106115557138605)) (node (lf 66526963769429) (lf 9150593969139103825978) (lf 66526963769429) (lf 66526963769429)) (lf 9445818463007429755056))) (node (node (node (lf 24740957921293) (lf 136905775554777) (lf 24740957921293) (lf 24740957921293)) (node (lf 1515657) (lf 3375473) (lf 1515657) (lf 1515657)) (node (lf 141300197728433) (lf 8265069173412979130398) (lf 141300197728433) (lf 141300197728433)) (node (lf 141302345474265) (lf 9371909871923351961676) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 44533509529617) (lf 69826975227967) (lf 44533509529617) (lf 44533509529617)) (node (lf 11289668611578937106450) (lf 900819991971561526) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 130306960662733) (lf 8264961095818015064110) (lf 130306960662733) (lf 130306960662733)) (lf 16175145189)) (node (node (lf 14429905055) (lf 141303956250849) (lf 14429905055) (lf 14429905055)) (node (lf 16711622837) (lf 7600842263873569800208) (lf 16711622837) (lf 16711622837)) (node (lf 114912858284177) (lf 900818887158333492) (lf 114912858284177) (lf 114912858284177)) (lf 132507192058063)) (node (node (lf 12819112095) (lf 3309885) (lf 12819112095) (lf 12819112095)) (node (lf 1564735) (lf 9297942725255005323292) (lf 1564735) (lf 1564735)) (node (lf 15101272265) (lf 927847081992372288) (lf 15101272265) (lf 15101272265)) (lf 2007157)))) (node (node (node (node (lf 1597575) (lf 1117027414004498612) (lf 1597575) (lf 1597575)) (node (lf 10625756950164884652048) (lf 3293511) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 69823216607263) (lf 9371864809538799108124) (lf 69823216607263) (lf 69823216607263)) (node (lf 1663131) (lf 9298239982621621616704) (lf 1663131) (lf 1663131))) (node (node (lf 112710479093893) (lf 16980599027) (lf 112710479093893) (lf 112710479093893)) (node (lf 103915460010125) (lf 3449251) (lf 103915460010125) (lf 103915460010125)) (node (lf 1459221260487196676) (lf 9297942734051098345516) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 942187) (lf 9298239990318203011150) (lf 942187) (lf 942187))) (node (node (lf 6493974569610265067656) (lf 9445881521099734106334) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 103916265447603) (lf 109964249694280) (lf 103916265447603) (lf 103916265447603)) (node (lf 114912858300559) (lf 9150449847353957941294) (lf 114912858300559) (lf 114912858300559)) (lf 68727060930637)) (node (node (lf 10671595675) (lf 3195149) (lf 10671595675) (lf 10671595675)) (node (lf 9224227824150620029082) (lf 9371810759746200797200) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5839167571) (lf 9371810780636921724982) (lf 5839167571) (lf 5839167571)) (lf 62129856946257))) (node (node (node (lf 738671712145571973) (lf 113039213249465437307715638) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 8265006124671624773776) (lf 3359067) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 140200686117023) (lf 7895990176750040891422) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510338079) (lf 8855365006862502707272) (lf 6510338079) (lf 6510338079))) (node (node (lf 81605370651179753903570950) (lf 141304224768245) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 105015105872015) (lf 864780749122306076) (lf 105015105872015) (lf 105015105872015)) (node (lf 5973352521) (lf 8265006130714777223212) (lf 5973352521) (lf 5973352521)) (node (lf 8929278100447367282850) (lf 9150666047623862812768) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1728659) (lf 70927023611969) (lf 1728659) (lf 1728659)) (node (lf 6936804533563976614036) (lf 1144037461594194016) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 44535523155985) (lf 8265069182209072152622) (lf 44535523155985) (lf 44535523155985)) (lf 132507057627309)) (node (node (lf 86322065875085) (lf 3293461) (lf 86322065875085) (lf 86322065875085)) (node (lf 95509714816837451367415836) (lf 9298086833846011674640) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 14967054551) (lf 9298023806540972556346) (lf 14967054551) (lf 14967054551)) (lf 141303419347177))) (node (node (node (lf 13490069641) (lf 9372063017957162926262) (lf 13490069641) (lf 13490069641)) (node (lf 1368229) (lf 3195245) (lf 1368229) (lf 1368229)) (node (lf 70922862583869) (lf 8855301933377975222302) (lf 70922862583869) (lf 70922862583869)) (node (lf 70925010214945) (lf 9298167929425630068808) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 113811198828687) (lf 9445872513900345131228) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879686289) (lf 918829992434565166) (lf 11879686289) (lf 11879686289)) (node (lf 8634004080183119200394) (lf 9298086849239174463532) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 909415) (lf 1704016) (lf 909415) (lf 909415))) (node (node (lf 10537312389) (lf 141304359002361) (lf 10537312389) (lf 10537312389)) (node (lf 16577388723) (lf 6420241635954756255760) (lf 16577388723) (lf 16577388723)) (node (lf 101553901350691461298487368) (lf 9150666020136072118318) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 69826438291535)) (node (node (lf 8117414155484147122316) (lf 3309867) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139101174472877) (lf 9371657643955939688476) (lf 139101174472877) (lf 139101174472877)) (node (lf 12691792317210438565960) (lf 7600959383852160712768) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 7986896947))) (node (node (node (lf 80999653353768227677749252) (lf 141303956299961) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959808045) (lf 3424627) (lf 3959808045) (lf 3959808045)) (node (lf 9445602264933595545776) (lf 1134993975838146590) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141302345474209) (lf 9371954907919625748556) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 79724190736521) (lf 141304358985975) (lf 79724190736521) (lf 79724190736521)) (node (lf 11289920815357227327506) (lf 900827140340645946) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 1062970472298815690) (lf 7379535394676855488558) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 16175145161)) (node (node (lf 1220745) (lf 9482770506747171569856) (lf 1220745) (lf 1220745)) (node (lf 1531963) (lf 9297942718657935556624) (lf 1531963) (lf 1531963)) (node (lf 123709085556937) (lf 9371846808334429126708) (lf 123709085556937) (lf 123709085556937)) (lf 132507191861423)) (node (node (lf 12819095707) (lf 3244351) (lf 12819095707) (lf 12819095707)) (node (lf 69823350956091) (lf 7379535384781250838556) (lf 69823350956091) (lf 69823350956091)) (node (lf 778333) (lf 9298086860234290741312) (lf 778333) (lf 778333)) (lf 68727597867093))))))
set_option maxRecDepth 524288 in
private def p486340 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c145507591de41ce1a58836a0e3122c2dd87e90b4941be16e84869d5f2524757443188623b72836c2e3090d41ae46588871ed33da43a450698282050c3115067848a1fac35f4989951a2624832ca330bc9418e0609061935626344ec828893db266c4f6505f8b66218c2f2505d941a2a8c51a446d88da3b72486c90d1dc9416e7da8a0a950b2a4c5425059933626ca3dac7b51dc9415e81e8808935f264c4d744d989b2135c3c75027a04e0bfa82aced11da601ac05250538f1e3b927d7cfaf13c54146145904f93362782826c6d111b20cec40d504b89863ff2824c649200d411e4ec8aa314d520663198818a08b091476c50438a163c020dfc1bf1da13e5e3f48820912b3b747cb8ed89123224413c8894a03f0e44464901ea083091478640e381c63b4a81fc803207b28445388a86826f04dc76c4fa9848a1fac7d447d38fa609d43e64fb59312278a3f8c7f11f6940ee4f6880513362a2a0f9c1f31dad40e6506898d146a178a81bca8d1542282a81aca9313cd40ce1c28284a063073c768502f935e40b65388a00a057000c814c70905260a2a531c99314c5409e810828aa04b3e64547502393262772810c9e71526276a80fc7ed0e2222aa80ec29505113d363858f4c838f071c76b4f27848a3c9a80dc3850515406614a872aa02f1c2414a828aa02b3b641ac8f96a0270acc14650118676233c40e4327848a04dc3f883270611403e3f2887310b1403615a8766a01704dc122832706160e4c1ca8622a0130c3c404410182023b4a803c62d0d11401645c900385261cba800c7990ade1e427ffc65d0bc93ff62d486c9092d3fee3ed886710693fe6384872e9fb71f6c7b88a8f131a294c7ed4f718fb63dc27fbc79f0e0e1d8a074c5250f7203a27fac70b051103a6374879681cf039c00c80e89fe729944d2ca4713493fc61c08f7693031c2c148828891a7234c23c89809fdf1c2400182890e563fb64eb8aa114b93fae26c84d70f313fa625f86590ac13f9e3d1855e94771b7c383879f0ecd265e4cb8a3a9fcb3b9c43188229fc72604775498393063baa7d5cfab14353f860358101038a029a7efcf3d14a53f765508a169fb71b147d24fd99ea6158209cc139026a188a795c2451e551ec63d88ee290ef21dc7704fd7944a26a655089a89fab219c3ed85e3146628d44c4898d151a2a0c41a869510113f4e2f18fd1942e2a84519490d921a3b727e7ca1f0d42265c52c4fcd9db60c9c76c4fcb8dbe12ca0c1c1831dc13f2603681bf035515f62be812689a31bfc2ba84d09f8f26b47e2ca93143526c64d88fc3948e29ca7e0c7f11db13efe3dc8ede9f7b1cac393828f115a0fd27ddc3851eed3e5612281371f293ede0018fb69f730dfc14648618fe23e6c4304fb78e160a327dac35910c13ece4308ee89eef00147bb4fb1822a0b840524faf95422a027d6ca911f572a4c5364f778fba3dda7d4c137064e0e341854f878dd23e1a7d3c57d1dbd3e9638486a09f47000c14782a505161c247714fa18fb63e7e3628f9d931a294c3504f9b8db212ca7cccaa313c93e5e09b8245064e0e341824f958fe20c327c9c99d1f232a844eb4f8f856a32527c5cf8b13bd3e361c28f4c9f1703047c4c99713613e1e48c87989f0b0c4c0ab4f838522020a7c0c65910d217927bfc12d06260e0417e4f7d856201a40634f7b87020be27bcc6990d2a16d441f4f77862a0bf27bac9d91ee72a8c4d54f7190ce20ea7b7c4bf0a2612ca7b6c28f05113dae32c88690bb93da635a88189ecf2a8c4ec4f658d320dfc1c68ed906320bf27aec69907ea0fc4187837f071a3d7243ec69902b70e1417e415582b600140aa447388e63b5a299c87d1dd114be29786110a653d8e38787af0e953d860268ed29ebf056400580869ebb0bf476c4f5b90ca20ea7acc31902ad26664cd89989eaf12cc2af8f539ea6285a7aac2e702453d4e5508a249ea33d447a98e97129e37e27a9c94d12a637f27a8ce9d1d2a25446fd4f4f860a3b627a6c29105153d167a28ee49e9720fc7a4ca951e8f29c450e445788ae3b727a2c70f0f5e1e527a1c8191dcd1a163428ed6831f063c76a4f4189663cfe4ec8f3d9546286279dc0f10181328e191832d04f932464328834985b32446518c2d080e0f0c6534f398d2e0a3c152828b00ce3b4279bc45f116e0ee279ac38705fd3cce0198f1309de3cc650a8087134f266c4d34f2f8dd214943d887928f871b443e188cb0e953cb60d881529e5704dc0154f298f863b8a793c7f10d7d3c9627d87c30b313c8e3f286d10d7d3c860168039093a16ac76a4f1f8b56127278ec31302a13c6e38586a0907320e434e883c9e333b8c4698eda9e2f1b842898f15808a12ca789c03309de1b1c24d4f118d2a1a6c3974f0f8d321a7c3974f0d865e04dc1844f0b86ae04f40bd4f098fb604ac09e81331db23b5418c834b05f53c1e36485a909d2125a782c70b05660e0c14882869e071fc4122830d06ba1fc4186830b069e0c9413e44c18e0e1e7c7764105820a1662021c043098212ca780c70b1dff0acc3b64efd88ba07942134efb809a04340fa80e29df30dfc1c08ed906be04f41864ef78e0e0a4c77ac2b307060a1a044c297036e0216042800301113bce0768105022e3b4c76b82b7018b0794061c0c3000e0312778c4e109de1664777c1051da13bb636384e70e4d) (q (ReplayFast.packedGroup 6 0x45676b81151da1047676b811d1dbd043e76f810f1da5040e76881031da511de77584771db5046676881191dbd0ae676e82b91da525fe4bf8eea9037206c773482190423b9a411c8231dcd207640e8ee69ec73bac7728f631dc50fc61f88eda87df0fbc76d43ed87da3b6a3a5c74b1dc51d463a88ee29ebb3b6c7ae8edc8e7b1cf477147478e8e3b8a39fc73f1dc5025e04b8ed085333b6c14c8ed085433b6c1508ee285373b8c14d8eda853b3b8c14e8ed0853f3b6c14f8ed085473b441518ee2854b0a9477142a98e320e9c154481390263b9a192ced9064a3b6a195ced906563b52197ced91daa0cbc77343299db63b9c1948ed899473b9c6518ed886433b541908ed886830bac3fb83a706810f3e1e78eda87cb0f9476d43e787ce3b6a1ecc3d91db50d1e1d381450fee0d1a1e6c3cd1db50cee7738edb06763b521f1c3e31db50cc676a83311db50cde76d83371da90f5e1eb8eda87970f2c76d416182c23b52113c2271dad08e611c8ed683e707cc76e41939dc2064c76b41c59dae3b540e28ed082fb3b540be8ed682033b5c0808ed0846f08dc76b41c99db63b440e48ed6838f3b6c0e38ed4831f3b5c0c78ee08cfb3b7c33e8ed68d0f3bac76b86871dbd1a0e76b8edf0d063b82086ced71da6043476f4efb9dae3b4c77d8ede912f17243fb8825112d3c0e7748edb1e063b62266c53709991b5e3fb87190dad133e2e484ce8993172429b84c889a7172429b84d28b37166c76f45fd8bfa3b82373c6e71dd11ba677286e91dd11bb63768ee88dd71bac77247e59dce1f9477450dba1b63ba27e0cfc11dd124667748edd12323b922e0cee90b823b821b1cedd06c63ba243bcee710ee3ba21c9cedb07263b6218fcedb063e3b621a6c34d1db10d667748edd06b23b621c6cedb1db20e3476e4fcd9f9a3b5209bc1371da90c0e1818ed89e173b747858ed88f271e4c77247498e923b8a3a7c74f1dc51d363a68ee28b33166476f41059da63b440828ede9de33b4c7788ede8b2f165c76f47358e6a3b8a39bc7371dc515be2b78ede8adb15b476f45718ae23b7a2b5c56b1dbd161e2c38ede8b0b161476f45898b123b7a047c08f1da11ce639c8ee289fb3b4427e8ee289ef3b8c27b8ede89e33b7c2788ee28147028c76847458e8a3b8a3a0c7411dc5160e2c18ede8a0b01d438c85370a09142603a87190a6e1422050c0a11da1025604a8ed089eb3b8c27a8ed089e73b442798ede89ff1c6429b84fe89f73b8c76884fb1dbd16062c08ede8aff15fc76f42ad8e3201d41d382ac855701d438c83a70555249e4958755104a0fdc493452f81621d5429b852e8997172429b84ca9e5f3b8c7698ee91dbe3cbc7724ef99df23ba2185c7eb002a004c1bf838306160ca476d50ef8dba23dc78050ed897a16d486e50eb8b3a166425c850b21a143a612982c8931b1b7447b876486bf0abc070c0e11da50d76034834908be0ac414289d9131a27f421188ef06be3ba21a7c34f06ba09f2870c4fb21c21d3a873c12d063227048648158a1cb2a844db50e386d60d1a870c039002a004c008859d01561a0c0ed83e707aa0c2a4e0c12d0fba0c6417d499b933627024c9c30f06320c2242ec49d1422264c54389bd21be434434e86e110123ba4431885ca1bf00240ab50dd893a433484d50db86be3b6286ccc411886253462250d78896248c3108206a1ab16cc0bd50d3893a4334257497b92f63baa868c49d219f12cc866cfdd1415432e45e90baa1933ed44db43999db20e6476e430986123b62863c6dd1fed43161a78ed89fcf139c7f34a3b8a2228ea807d00f1dd1430e24f849d09c212f42ca86811dc10fd61fa8edaa18305b411f50058e12401285fc36106a209f285ec7070f3a1c9a85cc12d217142ee3ee812d0632202c7d782fca173202c85bc00d150242d6550898690b32164774443388663b7242bc8571dd142ce383879d11721ca2858c85d1dd142be18982fca15b1b8425950ab8e120a1a854c30b1db1429e36e8f1a9e2b1b7c78a50a5808a01a400650a38fbe1a823c7cee50f1e3baa78ac5191e294286476876c885f10bc76e509f90ca200a84ec34d06b609f21f9c3f31db5244e77489131db9217e35386a3008a01a4259800d0dc204b40e7cee91db20d7c42e40ad805a00d405681cf1da91d4e37d86ff0e990a9676d82a51da1078637a86ff0f21049609282730241075e0f0860f03ad1d3e3a986a50e9d119e009802101491196232825908cd036e06d80d500550136026806b00550c161ab830490b71ab435a88568f73216c357885e8f1f1ee43c750198d8e13bc80c509b8a1612bc25886df008a3b942928ed2a13305f40c0847ca12f183430389250dd2248a4b3c37b12ce11fa5efc7eb10352f5e84b8bd717f2101c5ef4bd78812102c5eb509798262fc420f8bd88887069c22183a0a12b0d64183509384de09d41544245848a05040d1830aa11317d48445091a1223a044a88e78a123253c4a98e7aa11f24e4766893f1d7d24e64a889391d8542360f180e71da6422c5bd80bb1775422e05b80b51a8142262b98688a10f078c0738ed3210e2ef405d8b7ca10f02d405b8d42a10b2a9c4e25083815a3b42840c9e3154227ba83dcedd0f1e1e54372907aa0ff24c44978e5aa0fb078c10181f71da63b5c03280ef017d41ee3c786eb057609f283cc69720ef) (ReplayFast.packedGroup 6 0x3ba2161cee505863b4a160cedd05823b92440cee111023ba2442ceeb110a3b9a444cee111123b9a43acee710ea3ba20c8ced703223b820c2c1851dad00de01b8ed08317062c770417f82fe3b522b9c5731dbd16362c68ede898f3b842638ede898b3b842628ede8b17162c76f4f239dc63b9c7918ee88fdf1fbc77447ed8fda3ba23f9c7f31db11fd63fa8ed88fd73b9c3f58ed88eeb1dd477247ad9dca1eb477147338e663b8a39dc73b1dc51f3e49587550e321f3a3e9c92b0e3214dc3aa87d28faf24ac29b87190fad15d62ba8ede8af315e476f47c19dc61f0476f47b79dca1edc76f4815902a3b9a367c6cf1dcd1b5636a8ee68da33b9c3688ee28e871d0c77146cd8d9a3b8a369c6d31dc5029e0538ed09e433b548188eda8133026476844f99dbe13e4768409181223b4204fc09f1da1027604e8ed0921b3c8476840399daa00e4768409381263b42035ced300d63b42372c6e51dc91de63bc8ee48f773b943dd8eea8f673b943d98ee28f632434775451d9dca147476f47738ee63b923b8c7711dc91dbe3b78ee487473b943d88ede85a30fdc058875505a10bae17583a707450e7617583a707ee0e727b2cedd1eca3b6a15fcedd057e3b4a3e6c92b0e321d5429b87cc8fa31c643aa85370fa1237e49587190fee237a470c92b074e1fdc38c88e08f0b1e1477247838f063b923c0c7811dc91c5e38b8ee48e271c4c77147118e223b8a38ac7151dc91c3e772870f1dc53ce676d8f391dc5121e49583a70412121a21bc4371db90f761ee8eda87bf0f7c76d43c5878a3b6a242c92b04120fdc24243db87b63b6a1e1c3c31db510fe21f8edc88ff24ac1fb83a708fd08a61148ed6845f08bc76b4235846a3b5a21cc4391db911be76e846f1dd511a676d84691db925b64b68eea87930f2476d447d84120fdc1d3847c890324ac10483f7074e1202241c92b07ee0e9c104848287c30f8476d423b84763b5a235cedb1dae11ac76e43c7878e3b6a4b5c96b1dd510ee21d8edc92f325e4775497592ea3baa21ec43d1db908fe11f8ed68b3b167476f45938b263b7a2cac5951dbd26164c28eea920b3bac77289051dd1235677588d51db5234677188d11dd51ed63da8eea8d0b3bac3428ee092df25bc77544799dd63b5c23c8eda8f933bac3e48ede8f7f3bac3df8ee290e73bac77488731dcd232e7758ee311963b9a443ceeb1dc2221c77348cd9dd62334773487b9dd621ec774488d9dd6223477049099dba3bac4848ee88a673bac2998ee08f5f3bac77287af1dc511ce77584731db911b6775846d1db53c6678c8eea9e4b3b7c7718ed11e4a3baa794ceeb1e523b7a7dfceeb1f7e3b92340ceeb1dc21a0476f444f889e3b72616cc2d1db503ae0758ed28b7b3ba42de8ee0920f3bac4838ee892173bac4858ee4922f3b9448b8ee88b7f16fc7704205840a3b4a2e2c5c51dd12476772891d1db9246e76e891b1dd1243e76e890f1dd519ce76b86731dbd19be770866f1dad07ee76b81fb1da5148677285211dbd19c677586711dbd19b6775866d1dc119ae770866b1dbd140e03a85370e32140a474c92b0fee0e9c38c88e891cb24ac38c83a711c9239e38c83a70fee239a283c0750e32141a280c0750a6e1402067c0cf1da508ce1198ed6845b08b476b423d847a3b5a08fc0b100ea082408f4127841214dc0588126825301d429b82090251049610480750a6e02c40924121816214dc03a82090241048e058853700ea048a7aac0b100ea14dc7aa457b8af63b7a088ced702223b42083ced7020e3b4a08dcedf02363b5a2bbc5771dbd026e04d8ed08b23164476f408d811a3b422c7c58f1dbd045e76b8edf022e3b42777ced31dde3b7a089ced102263b7a065c0cb1da5042676f81091da5114e2298edc88b3116476e41dd80ea0e9c10481dc87430e9c1fb83a0874b0fdc17583a487370bac1fb83a70735077e0a28075074e077a0edc3a7028a08240ed439f87ee0e9c175839e8f0f1e1c772477b8ef63b923bbc7771dc9149e77285271da514a677285291da51e363c68ee481bf037c769477f8efe3b923c5c78b1dc914b605885370a5914d63aa80b10a6914c605887550a6e14c2295c7550a6e14aa068c0d11da503360668ed281af035c76940d381a63b4a06ec0dd1da5147e769851f1dbd148e76f85231da503960728ed2861b0c3476c4307860e3b6222ac4551db93d167758f451dc51e463c88ee48f2b1e5477247998f323b923cbc7971dc9039e0738ed29de73b7c7798ed08f731ee4774418383063b5242ac8551dd1210e4218ee890932124774485390a63ba21aac3551dd121364268ee88897112c76e50c5a18a3ba21b3c82507ee0bac1b3430186023b62216c42d1db90d4e77483531db90d461a88edc86af3b741ab8ed8888f111c76e444188823b72224c4491db910d621a8edc92fb25f477540ff9da603fc76841f99dba3b5c0fc8ed2858b3b7477282c51da514967728ed30a4a3b7a027c04f1da501260248ed2867f0bac1d38145067d0d160a287f705d60d120cac2090b9205140ca434385d60e9c3fb814506850a9e03a83a7054d00fe0a28075007d11ee775847b1dad11c677584711db91f2e77587cb1dbd1f1677587c51dc511d676d84751dad0af677282bd1da5042e76b810b1da50aee76e82bb1dc91ef677287bd1dbd1f1e77187c71dbd))) (q (ReplayFast.packedGroup 6 0x96412d87a8a1af04cc01c804ca187330465b909b0a7a15343178cb9196a191c34585f6a183227449150bf9316003284ecfbf0b351e5e0068f3d13151e563cb86ad0f29426e6608cb7198a1c7c3a750999976123465b45cf8b9e32ea84bccb50bb232ea84accbd0b9632ea849c5d51975422666086ad0d46242442287a10f3a330c3a6894d20fb15b465f507b996e32d42468cba9dd3068c1ea863703b53b9e0688c2e9dc7296424d8ee1948e284a76fccc3197a331c41586e91dbb1f9442b4ed9998632ec66287ff0da21d2c76bc6b51e8525866618cbd197625844b48cc5198e1ffc41587e510ae1a8c7a14ed185c20b744c2430b9dce0c2c76c47f7a1da3b7a3aad0eb1dbd0d3e774834f1db10fde3aa83f721d10e9e8608ed6828b0e9c3fb814521c50d761ae8ed89257427476c48259db23b7c7708ee321c23b42104d0dd1dbd02c64958209104a02c486b4245848a3b62182cedd060a3b62836cee91dba425476c4ee592560e9c104906c83c30784772485b90b63ba2838cee720e23b82837c92b07ee425a7b4cee71ed23b8a3a9c7531dc541ae83e8edc88870e9c2214edb925608241d3906e815b3b6c0568ed08e331c641d390929dab0e9c1fb90991da93bae85f8edc9da73bac7738ee320d63b8206dc0db1da50136769804d1da141a684d8ede97bf3b9c5ef8ed888cf119c76850679dd6430c76f4967874e0fdc4b3504d92564222824d07b1dc91e3e3c78edea0833b648338ee69e4f3b647938ee8827304e476a500f9dce403c775500b9daa3b6c8058ed8a03f3b6476a90411dcd405676d8ed51dba405477443279daa3b6477483271db53ea676a8edb1db23b9c7d48edca0033b7c8008ee481d33bac7748ee51dbe03a476944d989b23b922e4cedd1dc63b6c80f8ee88a6f24ac2e48537209140c68348ed8a00f17244958537200d206640c8ee69f2f3e5c77347f19dd23b743f88ed8a0233b5476d8eeb20223b9a7f5ced51db63b9c8268ee29fc33fac7724fc99daa3f24768457d841202c42be44d18b9213427caced51db23e5477448d39dd63b6c77188d31dad3cae76a8f2b1db13ec676b8fb11da13ef676b8ed51da23f847694f879dba3ba47c38ee49f473ef476d48619db2218477448959db6225476a4f0d9da23e8c76d46938b92082449585370d2508c61188ed6845708ac76b41f79dae07dc76e42039dba080c76941f59dae07d4769468f925614dc104868e8d13172449585370d111a3649582090b921a32348c2090b9224ac29b8690924724ac41283f712451a2e2e482090a6e1a2a33dcedf0cf63baa33fceeb0cfe3b5a33ccee10cf23b5a33bcee10cee3baa33acee10cea3b7a4b4c9691dd5258e4b18eea924324ac3aa83f7104a2482494c75507ee2094494492592561d541fb8924923f24ac3aa8825123d07f60fe8ed283ff07fc76e42019dba080476941ef83de3b5a0f8ced703e23b4a481ceeb12063b7247fcee911fe3baa480ceeb12023b92488cee512223ba248acee5122a3b72036c06d1da101ce0398ed280e301c4769406f80de3b421cacedb072a3b621cbcedd072e3b621c7cedd071e3b6a1c8cedd07223b6a3bec77d1dc91e263c48ee4889b113476e4445888a3b7206ac0d51da5036606c8ed28193032476945c38b863ba22dccee10b723ba2428c8511dd1211e4238ee88bd717ac77045ed8bda3b822f4c5e91dc116ee2dd8ee08b8f172441285c688a3114476e489b8b921fdc495889a912724ac41287f71125226649588250b9222624b2c9651dd525c64b88eea92ef25dc775484b90963ba2427c84f1dd121164228ee8912317243fb8825125622422f9c5f31dc121064208ee88beb17d477045ef8bde3b824b9ced91daa3c3477347e78fce3b9a3f4c7e91dcd205e40b8ee690232044773488f9dd6223c77048839dc2220c774487f9dd221fc77543359daa0cd477343339db60ccc77343239dce0c8c76c48799dd221e4773488b9dce222c77043399dce0ce476d433d9dce0cf476a432d9db20cb4773403d807a3b5201dc03b1da10b261fb875505910b1e1fb80b1058d1f5649587550a6e1f52167c75501620fdc16742cb8eaa02c416542cd8eaa0fdc05882cc83773b5c0dd8ed0837f06fc76a41c19daa070476d41d19daa074476841bd9db606f476b43d187a23b6a0e6cedb039a3b5a0e5ced703963b420eacedb03aa3b420e9ced503a63b6a0e1cedb03863b420afc15f1da9022e0458ed092bf257c775496192e63baa471c9611dd5230e76d88c31dd5230677588c11dc5237649587f7074e238a463cedb118e3b9a45fceeb117e3b9a462cee7118a3b8a46bcee311ae3b9a407c80f1dcd0f561ea8eda919f3b6c77588cf1dcd236e77388db1db5236676d88dd1dc50fa61f48eda91933b6c77188d91dcd207e76d88c91dc50f4e1e98eda815f02bc76840ab81563b42052c0a51da102a60548ed08f873b9c7758ee30f863b7a0a1c1431db105060a08ed8826b04d476a413382663b5209ec13d1db10fae1f58eda840f207c773416582ca3b520ecc20901620fdc1034075828a01d410481d883af051403a83a70412075a2fbc5f71dc117e62fc8ee0830f061c76b418183023b520c6c18d1dc1062676b81891dc117ee2fd8ee08be317c4770416382c63b520aec15d1da90d6e1ad8ed886c30d8476e436586ca) (q (ReplayFast.packedGroup 6 0x32c662909b128e41f20f9cca70ca232ec0ce81211982032c44e87ff197e2534661896103e62494491878d108e325465e840d0832172c6558c2f034e15f40c441f3833a22743ff81f314b641ec31988df0e81296e65d85a9033a04846608cbf129a293e2fd8cc283e706740908cc1113a1ffc65f894d1986194465d8ad115a607cc3c3879d123e422442386bf197a1cdc2e585fb20f507ce35a8a4f17ca2274328819d02423304065894d1986210448f878d14b615c431990e916c623741c7821903e6113a52dc121019632dc83d874d0aee13bc0554a4f913a329c65d819d0c6e1ffc65f896111ba0f541f38cab194a0bb42d8889492c306740908cc1129a330c44e865119762b445698815101e1e1c48f884710ee21be2e58cbc8f0f1e1c3c086be8fff32ec065856d0ae632dc2468cb48bff0bb4652457d924a076429240af97ca01e4055c0ab002202ba0ceccbb0afa32d40ce8121019617542ec8cbf0bfe330a2bec19d0242032c2b9856b0aee32fc84d8b631976172c2eb8cbd19861ffc56885ad102e203c4678173194a05ac2be47ff82de05f439ac213185d18ee0fa817a833b048466080cb0d0232fc0ce856b0aee17c42fd8cb716c632f466186270c761bbc3308a4b153e2a743318ca70cce0622331c369105e21ba0cec0cb0d02198c0ce86698b8217f20cec19d197a032c3408cbf031205bc617821316c615c483d419d81961a0409086631306261444e86511986062465f863b105e329c3338b630ae232dc313866114922a9c4e2818302da30bc1078be51dd206740f289290a4906760b68c2f195606743d884491f1e07b2333c21302da30ba331c8870c8343ac65d463f94b61a822ffc56d12e2426a2e7c6690bfe199a2bec3130611152e18c8ca48a7320b465342378e161d8a0d0ccc3197e1e6c0658cc7126e3ca44bf87070d8a22b43944121819615d465a856f2131032e0908cb7019608dc65a8a4f21f217dc0c785fb198232fc65d86ff0aa62d8c17385b109ce1b440d087d5119614e20d0c0cb0afa32e40908237196a293c0c78cbb0b6232dc0d090f9198217ec3bd8ede846f032c0908cb70a96153c11b457d8196048465b853b0a7e08de65f823d16c5032e0658237197d032e0908cb715a22b4c32d853b0aa615442a5865f19722d8c6608cb500ba0b9c2fd8129024e3b9c65d8be50122032c0ae85b109ce232c36885399e861ad43a84237824241ec09090c300c244142fb41a1824232dc2be8cb90a7614f429c86628243442465e812102ce06843208c2e8343442465e8237034232fc65d859f0bf2330c2fb8cb50de2258411e862d024205a46538369105e1ee42db864914621a3c5538a9b10dd068609089610b9e18fc31a8099034201d40ae463f97ca083c0b38c2e8b9f062411bc237212a32fa11bc121221232f44b0805d0c5a08f43458649198e04cc0b48195194e0df441987b88243442465e82371986173c0908cbf0bee12ec65a412192c218fc04a8ad115a6048465c8513009918fe4b081211972151466082e700ba04a40c441998c661412090ccbb0c4a195c11b8cc312c203b42708ad115a6142c26b910b0242034406980cb185e325401685010a06181c31a863317ca331476c820f0332250c3ff879b0e6a43843d7863f1e45048602e81211eaa43da885c4d712c22b445698099012a2f94065852d0ca630bc107818881970334065802aa12b442484a423792c2017488585f90bf632fc65a855719820b9c886823702520262886d10b0bf232fc2fd8cb50aae33044b082e70a8232e45f281891dcf017410781271dcd442e8848cbd221632d42e68cbaa217258402e870109a544264b0805d0afa32e48848cbf0a82151465a8cc10dfe134c2f851098bda18b4322868b047925865b189610afa32e42a385430a92198e65f8cb51982198c2f6496196c6258465f85590aba32d4660910780c21bfc266510389ae14024b0c96116c6440c65c85430a9232d43318cc0a20b1bfc269510392c218b4323868b02fa25842d58cbaa2031fa487149618c5a2d8c2fb85f9196a150c2ad8cb91982191c4b090ff8d1e062287ec00f0032029287dc6af1e8543e62a885f7197d293e65b8663198215442aa8cbf16c6430c11e46638dfe1322268c06109a115f62be84c3196a132e264827b099515f62be85ed197d15f62be8b630ab217c465a457d8c9a198c02e8a4f0cb632fc345862f0c5a18c484d8cbb05ce15f409480cb210616ac01c4a4f8cc601742f885ed196a32fc2a58557196e3304173857d0252034404c8c2f041e2f92331c64d21f232d487d90fd047a08b411b818f0be632fc6178be5198632ec2a5814f196e329426b852b0a5a1dec3bf8101198e32540db841f126e11541e7897e8c7f18fc36e806705661c2c04181e9133a271c5508a0914d2293c3b188ed0cc543f611e90f6a1f743e465a823d212632fa87cc05f047a17c426890f7997e33042a88cb70aba2d8c26b8557196a017c2658cc1197e154465b8557196a17ec0c78cc3197616c44a689850c6613fc46550f5948e2992879ccb51972128465e50f18f363efc79487070e562974876caa114a21b7c35050e98ada15bc874856b196a32fc26b86230fd232ec2ea90eb8b62060a874ccc1197e227c4528cc5128e3f8a871c7e70c4543862958776a1bb2a4c507849a84b7) (ReplayFast.packedGroup 6 0x48407c8cb901fa292c54f8a9d01f6329c2508173197903f609080cb01aa014c4b18cb9197e18f43308625197503ee06a805312be330c1b488e319821bbc320887081f3048465c80d500a6258c65f863d12be330c4718cc10dde032c65a85f1197632f431286611496293454f8a7d153a26d453d8663194e03e407d825b21d621c207dc0d500a6238c66081211972032c3ad8519192a043c1fb844881f3329c06a805312be330c4718cc10dde258c65f88ad11d6048465c80cb16c6166416984e10f521eac3ad87570a321b1c64a872f089229745308aa1152627ec50784291e26084c07d4053824232e40658cc501f2330c26a8681197e261431e86291f7e3ca43308a49154e28c40298cb50be216042c78cbb0a3232f465b8b63015e167c277806b0152003c07182270cce329c41785b680a7032c26a8681197e048465c863d198a18a43308a4d14fa26d45258a9f153a03e44c28f291f7e330c25c86f10d8e152c5b1859500a6138487885190ff221c412c836901fa199c653454b8196162484c44d581f2330c06a80cb09aa32fc4b4909b0afe425a26ac0f91986111e2eb8cba81f303e465a85fb0883018426a440d810e07a67c9828881f332ec06a8965197e1754875888681ab173c06a8cb5081a32fc0908cb9198e190c06581e91986260c37885db1e5203e465d86250cc2292c54f8a9d10da123436387fb21e103e666381211972032c20681e913063efc3b08c9501aa32fc66180f9105a329c47b8447185e084c5b1858920f507a606a812121e6035465a840d03d232fa07cc0d5081a331c0908cb9019603e4116859b0b9e3efc22088f70a3207e2220c0cb081a32fc0908cb9198e190c07c822717ca18ac06a85cf0cca292c54f8a9d196a110466186f10bb6063c43685b11975110606a8cb5081a32fc849853281f3035465a840d197e331c2be844101f224dc0f48cc2888330bc0908cb90196325405d819b821a039a07cc0d501f215f42068cc7024232e4065819b1982166c4c18fe30b261d6408b884b0c661e3c26c85070e1d066e157860301f203542068cc7024232e4065879b1f7e3ca43ae819b0b2a08fc270844108a60dfc14389e1140a299c395872d0d8a22b4439897e888303542be8cb5081a32fc42783590882330c4bf8cab0bb60e140c788cf07ce152a301c0d50afa30bc663841d0c0503e661780d5198e03e420e857d0c0705cc65340f98b9e30bc0908cb90c06066c5b180b701ce173c301819b01f22d8a0cdc0cb0336045a301c5cf01aa32d42068cbf019615f47df81e91305173e06a8cb5081a32fc6638937198615f40f4d0930be5066e66381211972032c3ac8cc10b123ca42778cb681f330bc06a8cb5081a32fc0908cb9198e032c05b82c511da03e484985ce81f3032c09080d5081a03b42cd8cc7197202dc16288ed1e521d743cd8cb500a60abc3218a49149a2a9c53e89c5136a07a407c819b02bb0a244f08a0514ce406206ac40d197e048465c8cc70c86032c4078759198216042c78cb716c602bc313873301aa23dc0ae8665044e29246178aa7016e27140f541a1a09e0a220aeccc7101e035447b80cb024232e43ac8cc10b1e2d8c3b08c95081a32fc1098c2f088e329c419816f197903562068cbf0196048465c8cc7101e1d64660858f16c603540ae8213185e1464101415d81aa1ccc2068cbf0196048465c8cc7101e1d646608581196e189c2c780af16c6190c3328227149230bc55380b7138a2a940f4860311f5035603080cb024232e4663880f0eb233043998f290b02163c0578b630ec2325416d840d197e03544b7853310fe21cc66288bd02ba089c617841d07ee329a0aecad115a6084c0ca8c2f02be057479080ef01b5035606581211972331c407875919821ccc2c0858f015e1d8464a82db081a25fc31b886f033e089c0d088fd059a03520d0c40d0e6625fc66180cb024232e4663880f0eb2330479485810b1e02bc3ae875f119e0f9c0d086c5194a29743fe8a239542294435048fd83ba076c0af80a890df288c6174733824232e4663880f0eb233043b08c9505b61bfc2068cbf126224dc47687cf198a330c3998ad115a617ec1be889b1e4632ec425886e901f103465f8cc7024232e40658ad115a623f449d8931126e33046628cc30b02163c37f8b63015e296c2fd837d044e226c44c8c2f101e205437480b70d7e1dcc0734a5b8cba17ea511c4171956228c1ea896183460e8247ec0cb081a01847df898309aa17ea29cc69d1005146e099802a89ab1c04267440d824232e4663864301961034343867112c215fc2c5858d196e426c6608b63015e13544b8875905a6330c3ca86ef0f5229dc5538a23154a146c05b8c2f033e0764223853911f9258665a80cb081a12f434048a182de038a206c0cb081a33042c2858b20f51ffe3468238815f2d8c0578cb6881b331c0658935198610342bf8cb50afa12f42f5457d824243ca206c1210f3632e46638759125e331431789351986032c65b8cbb20f6163438085f506fa2264374905311421c3c47284ef0b5607ce79080aa833b1a8c35290528243032c0908cc1033a07cc663893b197e15b42b9907a83e710340ce81211982032c328889d03e61ffc65f894d12c2330c1b88849123e248c44985250f1a112c3808c95185e41ec05a857116c510360ce81211982)))) (q (q (ReplayFast.packedGroup 6 0x295c5508a7114ba27a4260872b05f60bfc456828f07660c3c1bf8f2107e532ee006898b056a32ea8d3c5db05f546964438f42996f330c1c28cb6a34710944fdcaa113f5468636888c9067617ec41149d79542275c6614ed78da23b5a8cfc06b0402070c8cec38f0355466e3859196a3330c4c0d982fb219205428cbc6dd0f4246564768762a3271e8432f855e888f21942235191915224a28c7c46b08a9463601080e08343068453a518b8626056a8c4c46d1fc5461e2398fe2a30b1c2c8c1c2b50511459603f899d0e160ad48b251818e22188a771c6dd0e0e139c3638ee3214545fe2398982a2fb208c1878150a2f727945518a6b1e0145e636e87070d8e431c851917794da45d65498a549e6b0d2c3ef90ef14da2a4c4f38f34936726cc502917394ea3c02576c8cb08910cde1598387066e2bb28b8c13d0fd64114186830902f6069c1918329032a0e840fb516f8d7a4404036802aa2db0194040516b944e267e551899ea2d31f7c1a59167870e32dc55251659542275c1445163889e1e342295161838a05928aec30f22ba0cea8afc62f0d1145761c282f8a2b70d5c8acc13d22af1fac822870911fa0dfc1c18329215145560d381d8a2a706cc10e51518676233c808914f8d4e208a8a6d0450fd625ca8a5c189018b03cc06251498002126a8a3ca0f152626848a2c2950105450e1bf830ca27b44f417d514184ce09e41b34fff90d23ffa89fc8c9089144f64f289e9154629c451389a30ac6020c3cd828f0e9544ee54989bb02a144e63d88790a1c7009c09d813f21c61afa89bc6d111ae13f43a8513580d22b42899c8c9103544c688086bea25f23243a5512d944e1582895c8d709fa1122894c7e71155449e0df81d10c4544960bd81a502f9448e1f883eb115a0c3c4055121a08a0c3c18e838d1e9d447e3fa85a4873341141cc87f3061944760c4911b81e6079488b51198362020288bc2b101854456096882ca227233c23c8984a22307240ca8f20a21f116c4c2510d85123fb4394510b8f1a215a884c70f1e45441618788209f1f1f9447588f31f1d43e615d8790a1ef23ac42b4adf94161e065508a688eaf1f9442b84e901e2142c82d87810f1a2b7c78987a30ead2b7e27487e50da23c8c1588adf1032440a879c06b020206ec05350f1851e0292874c3871b99438643990cb91963d0a861c2db0fa942d63f288731212215a84dc647200d426655189d9212f01a41c38666a12b29cc849ca471455422655089d720fb0e1c552507b8562355a82dc7e510e6241442b503b8fca1dec3eb8f8f90e6215a7c6c28f01513dce27387a3056234e27aac8c90e9d3cae12c83629dcf1f7418a8f7a9dbf21ac4014ed983ca03bc0614cc780c60ac40634cc38e1632fa617c29f185d32fe0338f8c997b090413e4cbb954632e64d580c0996f276c81a82fe8b93244c2e44cb581da03cc653c06b0151329684180a509c203b42b04c2f853209f25f2cf191ec52b5607680f10392119a569c29b054209f2568c2b105092a9638488fc953b18b43454a9b80ce096253dc8a3073929de45389248eaf28343ab8562888f1f7418a88b7088d28c601c8a308c7b14cc1c2863c8ed722cc85e47698ed21a6c3b54a5b80723caa527c5b1093929360958137006a0032525c1a70ff10cde3fc8ad4853f0cdc14f825094930a74151827c94633c84152908293c31e8432f8566938b080c0bd49b586323f044c9496f8fba0c644044965854a1d3a4afc31911f523f603482b1051923ee2d880350d92415c24e48e39526283a438c38705f921be86482fc90db21ac404484b8d8a432a416c319101f16c401a86c902ae12743ffc54b13791fee03085fb06fa06523fcc8a90749069632980d7034a07623d5c65b007213a407a8f070f5315843afc75714191d763ab8a5e8eb7161427487358e6a28323abcaa3144d1cd65518a270abd1cce323868a8e5b3c8405346f191922082377c37f0ccf1c2c15a828c8ccb0034331d0b5141519862c2806501e228347b980be8c870a2c320cf91141518f643188770fba0c5445b86c920760bf22c2c4e90b0918ae17287d48c5316a470446278d2215ca312c28f050d180e36488088bff1a9c7d945ef8fca21cc85845db93d6055c2ecca47137d175e4c8800c8bab12e42cf45cf80e2188a2dbc5a90305167e36485b1006a270482d849c8b0b00cc24d457d871e188a2a5ca71142113560e480aa89930a943a8444b8e021322224c6d10e91111e4028a81070a2a844f182f886d3017c26942d380c2065212dc53312121ee212cc70b05660e1c14642279f66215c1b880fd8e02226a07dc70f0e222492057ccbb01f603f465f80af044e330c2eb85f0844f02bc07e8cbf01f6014c06a88470bde1c0432e8187113102be07e8cbf01f632ec65e85cb149e032c07d8cbb01fa32fc65e85cb00a60354568894d128633046628189030616042c7889d0b622d8c05782130c6e3ba46178cab0caa05b40b3819f044e329c0ed87e507ce17fc18640fd81f603f42fb422780a60354491882f0896329a07ec0fb019615fc2c5909b0c5e163405780d50c921ffc02940fb996a15f407d8cc3097a17ca07dc57d196a32ec02985d90bda32fc4a6907b198232d465d85d90312218c06585850b1232fc2fe8b6302de1cd207cc02102f5014e06a805312c6257c65f8cc3088e) (q (ReplayFast.packedGroup 6 0x3cd679a8873130a0f5c40d4f358dbe1f7c2da8f35095e11b450e89851fc629c443188eb152a20d209ccf1d092a134428f85230aea15dc2b586df0a1612e48f587070d8e3f7c3f291f3115a233445f88cf027247d48fbc6c71e2613bc14b90f5942643d439751f59fbe01ac8ef85a58916170c2d251f39e3a12e428586df092a13442b5857523d61c1c3638fdf10e61f948f7d1ed1e853f7e2da90a31fbe12ba8f5c8cb0da21d2435a84411e853c7625c84d10ae615ac2bb8575092a3c742858be90fca03e6383879d01f247aa872d0e5142d03e63ce87070dbe16ac01a86c7093a434c8688a0b0b6601045508a690ec61d9c47982af04060d8c07c80e0a3d712e48f091ef23d51cb603580390e5947be45691f100d600e465380a723de0fa28f8c6c71e2613bc50990f50e4d47be01c8ca71f7a3b6c32e84631c2947ae8f588b9067620848f6c6fb22ed47ae7418ec109de19748f4c0391f79479e0fa84850405479606b802aa3c7091c19f51e184ee09e426751df8072449c05351dd84e609d42674f1d892a110478e519983ea08fa8bbc061099d3c7636884b90a1612545f487e509a215d42b58f69040e232478e806106ea0cfc85ac26f099d3c7626885750ad61b447b488d71192231425c850b092a2fa43f282070a3e148c2bb85730dbe3c742e185b30c4612bc0388a19154627640b181611986029a848c34906c623cc22f838108453c767b081391da6188c03881fd00c2058c0b0817d02f6133c053865d08c606d41b1827509063032769c48b0b493ad60b080a697d31b7c3ef886911da26fe2da88351e9212ba24ac49517d2233c268856b0aea362c36387070aee1b7c25c89bf030617041898035025a1f9438388870dbe142c0c4818d036605444db89bd154229c45348a111e26307410386a310ae42d41598d8f91d61db260ec33f048e093465349bf8a16428c5298a591546291c50c89bf0966002400081890306306e0d98f1c97d313442b9856b0aea12542bb84b9110e25ec47589851b16363c3f28f43103a1b541b98183067e444c1ec83d7015613bc0d88be9183a1c8460d4d8f8d8e1c1c36f850b2146294c52c8aa3148e28645358a1309661db4789804100120abc03580e11e6a080a6c5c6d11da512562fd84d10a4615d42bb856b0ae6142c25c84951b1e17043ce87e51d6a060c84882070d46215c858889d1b1542461ba917707ca0f9c19c80ab09de42428bbc33f048e093465384ef052e335a795c3630f713ad638387e50dbe3d0c3518857216223ac3b18a6d14d62a4c5518a1b13b212cc0038f2a9b1f17c424a84d10a4615d42b586d10fca3da410388c511920dd40c1833f048e1d34356885b2162362e4928362892b1b7c28588130be21252409c8ed0e0e1b1c3ce90a30fcf45dc3b1449591da134429185750ad615cc75a86b50fce112448f88c9102612540c183131b16363a75ac4d10aee15ac75a4d8b929a362a75ac6d10fbe081c7a1830f11920dd40c1812d067e091c126838505fa27a453889dd1986329a24ac7df1d0a3af47668eb5105e12540c18189145704b48cc44d189a247142658a2a965f191c295860b0d1128ae2688a2b0dbe142c25c8877165e16cc32685e9095e14ac50b8a1b09ae2a845498a5d14da3fdc47591d923a325ec45684c0965f13448bc8a2b09a22cb643b91d10f3e1f942738b2d165e476e8e690a6a12342441ba8df1067e0f6a8ecc79f0dbe139c74090dd128624dc2608ff723af1e0452e50dd8d8e139c7f38f571452000486e51cd8df61b9c35f44d1a39a13448eb51a9a3521f528ebca2b10ee47343f286ff0da246a43ea90caa3531bfc8d451cd899617c451588770fca473426b852b23ab19448e9c8570dce429a8e8c4db10b6194429551cd945621dc3f291cca39f14ac30e8924a39b1b447b48207119201840c68ee383061334137833e945728ac77191c58dfe1f448d4c27309993b8e51587070dbe142c25c8ee30b6612bc50c8aa314a64712771ca2b1dc645e626b852b0c0e13fa771ca2b0a1612e43cf84e722f23b8c7398833000a46a2515c4cb1455472e18981b7006205428e4c8cb110e25ea515d1071456135c29586510c8e17ec73d8ebb8f4223b47618eb18cbe062273dc8cb12f528ae88386d11456191c2fa852b1da63da430e861f0f4223b446482eb123e0e146ed4a2b8e163f0c28584b9030600d436887df1cf6017c26687011da63aec3d08a2b1d61464e1528f549f871b4436f850b097216cc2578ed3143e3f0c8cb4e7b8a1612e40c1812d1e6a080c01a8f610da21f7c75d8a2b1cf605ec1a485fb031246644648f689cf7004c0108e7b214f01842664e7b8e02429c2748bb51d02157473d50a78e0209e413780a9054a0c4c19f8d8494571c2c3688ed3232e29b45398a93148e295451590a70926464c0c44ebb90c604b436887df1da63da43d081891192466432f882f1d753c6e5518a531e3507ce03482b5051a0a241c2828f03e5471e38391c58d8e428a8e1c6c709ce470624d91bf806a060a8decaa10fb6294485351bb8fb61b248dcc8f70dba429c8bb8f00a36f28544d380829e17080c78551b5920622aa8d9c30f17bd2a365508a8ca3632a845288f1aa35f0c7440751ad91ae2082816d02d14dd46ae53a904f050d46a63cf87070fbe1b7427386c71dc6428c019803514a2) (ReplayFast.packedGroup 6 0x232c224874f0e0a0a3c034901b1ef1050e25c80f91e2a2864551898b028506fe1478385032f1c2c1454143830604e60968035214903e60cb80f9099615aa07cc4e301f2065c09c86df037e050c28584b90b6612bc50b8aa11416132c8ee91e10d8e3c4c2b985770aea243442a85ab006a434a42ac8730fd6407c3968fbd10aa0d6423e89828287142c25c86df037e16cc2578a171542282c32684e3032e04e482285c70916050c4b94a7fa08a0c24186830f06fe0efa4b9c6c71e26243402647e38fd63d0a0dfc1bf01f2065c09c84cb0a46147c3f188cd117e40c44b98a418916447a4b9d03123111f8e0cb80f9037e04e443987eb23dd06fe27180f9032e04e436f850b097216d42578a171542282c3f590450972132c3638f130aee148c28f849500d6243409b832f014e07440df8ed30fc622fc31147e390421aa402645af8202029a271c0f9032e132c2b5857523d503e60cb81390fd6142c25c84e3099615cc2b585770aea03e428584b90dbe1f8c2d984af14362a4c5368a17154228cc09c87eb032e138c265851f0a4615d42b585af12e6231446b90310b86188c8bc88f31e0125ce2d586d10b6612e47b488f990c6178a47ad04521b604f47b091e502f51f8e09c87eb032e138c26585750aee15ac2b9850b097203e40cb813909c6132c28f85230aea15ac22086d10fd63da446288d723a916be36887eb065e110410344e3832e04e43f590450dbe142c25c886911da16d42578a1b143a2a4c5388a6d152a20e441a83490d321a7c4b99197092b16ac01a87f6832f04e43f58495110e065c23dc329119e20720cbc495110e04e43f586df0a1612e4740906d0e0e11ec2d9864d0bd216e42578a171432286c5508aa31526282c52e8a5314da2cb42ba851f0d8e43cc46688bf2062188c0c18197006a127424d85a70b5e138c8bc8f0111ea23e43028a41153e29fc3f186a0a2f341148ed50f392f623ac7808908965b1b7c2858ff711d647148e8447b82721254740906d0a1612e459685730ad615dc2ba85230a3e1fac23d88cd117e4752596c139092a3a0483691c522f22cb2836c8871d753cd61ac825a9d0341b474091790ad53c2e7b08f0a9d0317c48368e810a3e148c2ba85770ae6125409c850b09721c1c44387eb208a11ec45688cd117e47dc818806b1da6477c3118f35040e42a412286d5072e02ac49482a905ba260a79ac0350e0e47dc03586c70fd61b7c18791d3152627cc5368f350ec61db415791750966285c5508a0b09361c8c87981b307823d8422e8f0aa1e701ac87981f1001e03828bac04122e93cd647b8f3488f7221c36387070fd61b7c7a1881d12f6261436a830f065e23ac22d803523a62a4c4f98a6d0ec647642598a171542282c24d8f130e3e1c8c1e081ad036602ac23d82a8a3b31b7c0208f011e15474e50d89bb096600240a891a983660622740d06d092a221c8e284e70d8e1e7c38386df0a163a043f385f11ce51f9e413882b0fce1a82836c495110e04e475dc7eb1d071b44865449582721fac82286df0a1612e424a83290de21c1c3ce8e830ec623b4479838d20d93a0e82286df14da29ac5498aa31436276425984af0082001c2d9813d1e1642a41bf90128de31b44378499993320032534caa314bd1f360048150892b46a409c87eb092a15ac26b852b0c8e19343288ebb10ee474a24ad1a9092a04e43f586df0a1612e43e688ad1d061c1c3ce86c723ee47cc43b91d90aee29a42d984af142e2a8452e8ee9852642ca534c79d0e0e1b7c534876311d623cc1ac87b894d341145348aa114ba42cc14790db027a06240558ee9061947ce36f88ed0ec629b45348a931542286c52a8aa9096612bc02085b31e161a8422f882712a946a62ba8fc38dfe46a2741c7cd11ae231409c87eb1d06148c28f8fc30be247528edc359072e0c328ead0311da6462631190db1ec207f40bd4fc38bf604e436887eb040e0c8c3e688c51d06147c46b85230be23f0a8bac1fd01c13f0e48f88ed20623b4c3118f3508be3d840c481fd02f6120418083831b813cd6822839706ae0c3278eca6d1d9745d43504e8382723a0c43b87eb1d9614ac32691d49d971fac822848909b6476a741c1390dbe142c25c870b232e3f0c5368a6b15262a8c50d89d9096601040038f0b0706404a3e6cf1d1d0615d437f87cc9d073c7436388b90f3a1c1c09c87eb0dbe142c25c8e8309ce15cc7608f3510ee3d0c76586a3126e1d8c5368a93143612bc0e7c5b3039d3cd645c879d0e0e23b43b18a691542297414987289e3b04e43f586d11b0717ec7a1449582721fac82286df0a1612e409b832f21520dfc24a8fa911e61c2c78082b314da29ac5498aa31436276425980070519125609c87eb065e411409b90a90972125445688a31b061c1c47291f703a2361601c81649b071fac19786d109a317ec10344958bf6207209cc6df0a1612e426885730ad615dc2ba84951e3a04e479a870723e622b4467850b0972462443983130a1612e42d5803523c21b1c8fb90d3183a360c2e98d84a3130c4c09691f49ef31b7c3ef85b51fbe12bc50e8a71152a3de4431883511d623dc8c44f7992f62614475846d06963de28fcc9bd02ad47d61c291f49e6b04b436f86d111961d243a786b51e6a0c4c1c291f510e6261440d837323c547d63ef85b505fa12bc79ecf3d13c9))) (q (q (ReplayFast.packedGroup 6 0x12e42858201008a1b842598a1d14e22a543ef88690b6a20d48f090a314be20ec2b58a191546262c50b8aa113de03e458791618d8e1c247ef4b0f808a1c3c368844902721d344568133051e01a41c28b0ea1471c0444c4b0f87720ef418782ef035a0034016816494bf23ac49e908e8e63297c2fd873094bf12e42858201008a1b842598a1914a72a8c52986c70e12428a528c4630781283e077807e8e631b4425c850b0402011437084b314322a8c4c587311192208c09c833a8e6312e42858201008a1b842598a19154627943ef81830c8704b48c5420181f2190c3748525099608042f8905a8403294407c82010d8e149427387a30972142c50787310652132c52f86fb214d297e32188770fca081a398c29311721cc2507c7a309ce1b1c52e8a5f14c22a845518a93130e289c507855f1e26126c32f8001000600b401a8a4d065e4582100ca5101f2190c37487e50a4a132c8ed8201120a416c3d785e92391080607c85250c861ba452890452212476426588770a4e14a410090270da21f9422f847f161e481458485e92406081a902c937129a2c5c3bd8b0ca4071ba4858830107062bea8ecc27323b1173e35f802b0e2a173a900c8a311c947fe3f28f42a3830c3c17b51318fca21dc7a14ee392321e426e6c919058a1e42528c0f90c861ba43f285250a4e142c25c84cb10ee1704858885720b60d8c3bd878d1dc61b1c27387a322622944758875a94a301ac1c38dcd0d561bec8f584cd02ea29426e6c4e7040e3d0c46d83cf09fe3732898c6c711720a4c3988a611526283c8e04ee38da23d0c46490270996081c0308ee284031b4438784cb10ee1ba43f28919058a215c0f085b9099a3d0c46288d72262188c1008a50a3fb21dc3f286d111923d0a8fdc63311c9409e13b82790999360e13282670999009e3748027005244224f1c29520ed190e4f18d830652409c3f5904501f2149429485270972132c09e90a906fe0e4c1ca870923f647ac14a8f1300ce190a8fdd0711042236c31151f591de20da8f9c0f5031147be03380869b0703e481382930dc2149428584b90996360c7898a0b1542285c25980071e663fe60db81829b07409c07c852513c6411409e91eb0d8e12e427384cb030600d424d8a0f152629841498ff91b0547ae35486fb23cf01348f2c05b09993fe627386c7115a3fe2813c9e30fd6409c8edc3290de1475646288d70c45450616f82a6a04f1b444f187eb01f2149429484cb204e360c46588c511de248c268832308be17dc0c4865f0902386a6c1c4cb0fd6360a89ec863110e23bc41c502781f2149426589e31b2b17c47854a5180aa017c0704a1b8e12019c1c390268d7b1af401549e393c61f7c37084b914361b1c5288f12943703e44f1852509d2286c3ef85290e1e474c8ea91030c1a18d4316913d214e0d2c46486d10e021bfc8a088230e960f2c1eb8985070e248c4778d94a27b03e429284cb031244f402f812923b309d4266513d840603e48e2806301f20b14387852509d200c4096850b214e232436884b90e021bfc411874b061e0f2c1eb844f047e0d2407a913ca3ab03e43ef89e314361494274870f23a623248838448a263008c01280712261474e018812d062606dc033838505220bf404389e9134729c44d151d1836a471e07a8084a2eb09d413782a70ea53e9612186eb04ad2fee32d85de93c71f7c37080f90a4a12e450d803513c61b1c273849b14a3282c508caa114a23e924f1c0f91ec201ac292852913c613f450886ff0efe1ecc3d784cd04ca09dc02f91c501c20d2c1b381f523ce1a3c32f84611b2d28464f184fd09c212e42858a1b01f21c3c7b086d1006a04b403587df0dc214942948bfb238a0d2c1c382ff13ca27a45518a711432277450884b30936001c34b828d05160abc14780e122ea1d2c0fa88cb119223140ed892311de06cc1cd8c04a38b3d8410182c501c12fee368805f013602640808103099a1d2c137827911962324243846306260cfc0d98bfa93c7286c07c8f610a4a132c03587df13c61dec37f877f0f661ebc266827700b6017c07080a9040607f40fa91e7054a0e1c1cd845d11de37024f1c6d10e1e04b4224874d115a232c464828f06260e1417e89e3154227bc1dc8a5588c60622509c6c70e120e148518a5914aa291c5498a1313b64626815849aa3072864740caa314a63e9250dc0f90a4a132c0c1414386ae450a07cc1430fd612e407c8f1514362a4c5368a19154627644c580450dbe142c740511f8b821ee2879c7070f3a465280fc37f1f7b01a43334f79827a24ac53f4e81a08a1c2c03482b50cce29343b6837f061a436c47b8356907b21a4476883c89c72424795414381f2011436f850b0972050c27186c71d0216ac01a90d09d0303e4297856b0aee12e478a8a19154627642718707142e2a845058f1303e5306e05380ab00c60a3c8c144e3897203e478a8a191546276429785750ad625cc271864d0a6a136c2248cc31191138e07c852f0ad615d425c8f1514322a8c4c5813913b225cc099814309c61f9450d8a93135a01142858b2d056e3b640be4b2d8a160d8c8358c1b02f61c045964c1b8a160d8c83590b102f61b9c596c055099d25ce0349193070a199a486c12d183521563ce876289c712e407c8f1514322a8c52989d90a5e15d42b585730dbe142c8e3814317d2) (ReplayFast.packedGroup 6 0x271a12eca7d04b9265654f89948d43295c3504a2d94b21a82302ca450c09275652186048b4328bc2d049d3945a168212ec9d504b926564e9825c801b2654006498f931e00324c3c98700192a9e14782a500ce1a5c1444a3f954e28fc30250e3a2e24532617c039185d00a601490e2a2431aec8b74a1b852a286a7efc6e11fbd424684890daa21304b48d350f3a40e2612854d13d10ed20f636e883c837f06fc15250a5a2ba0cba82dd07d22ad331e663806a816319540584f698da23da2778c4e71de1132636884c8a09b1fac8ed503b8dba43ca313c6470c4d0a7e01e829ea0330c648904cb581ea32d23b5c6c50ed53e3e47b8f8e866f0cdc8224ad581e62b527e4c6e922110c1609e83049e5f1c3c79740e9920a03a277ac70b1de902b601980ac9f1b1c2480c4f738c8e413249cc94f12713c1e2618f069edf01147b7498b9f82262a0a0c14122f13d3e374905a826b04d47e4430da08a0c32526d0451e9d0c1e822830686134114184430b870e0c2a128c24104a1095e121825689bf122426f4a17a08a42a24ecc6e90b82416a42fc7eb10ee262c50b8045149a27644ed8aa3152628644c784b10b66217a526c2b10e1201a48ab8289002600847c64a1786521fac103435d828603e409c87eb08f621dc4c586e90402142c25c804505260e0c552835d13b244fc858498b8dd20d6419f45a5830611ec07c86e902721fac43b92030286411410080450a1612e47bc852d0b4a4764505848909b62a848e68a17096216cc42b905b207624643c68f7288f7050c09c87eb0402011428584b90dc212cc50c8aa313162764852888708f601143f5904500d21c241498a4d22b6450c14550a5a2ce15ac2b98577040204e425c850b008a1b842598183006a15d40a186c70eaa286455189d91316285c55089ef214a0ca43f5904500d229348ad8308a4174114854830906fe0d2421152099152248a852c8b9214946a63f583231116081a852c0350fd601140348293214a29340a4915706ae29fa8b3c2010972142c02286e10966060c50b8aa11416050c7bcc4e70d8e00d424d4143827203e438786d102863de42b585770aea148428e873109921d34224912b053a23148b386e91e4e005c012848b23c2029c7a08623037616ac23184871609459e25c850b0402011437084b3142e2a84519814301f23de42b5873110d216d48f090a322ce45d62d585e2a2cf04e40a187eb065e47b27bcc4cb02871b4407c870f02721fac822820102861ba401388771e4e480c00b80250912122c296856b0aee15d426284c70152029c224912b053a0a8c462834f0c46068c186414382721fac8ed86d101f21c3c10080450a1612e437084b3142e2a844f78183028615ac2ba84c5098e1d34224828f053a0a8c45691a91ef1050e10081390972142c02286e10966060c01a8a19154627644c58a171542282c4e487eb23b603e40a184e109ae126429686470ca2459c3d791c8a2cf00d48528149031203cc6c1c65f03c3118c11241438da203e409c87eb0402459c2968651220e47646c1870f208a01143a6828f00d2293403084cd03c20abc16381430509459e36880f90e1e04e43f590450402011424484dd0d7e1bd4266805500b601a4526802aa2c324647d9501b8692011425983630d3a459a50ec7df1fc625ec2368863069620ea398c7af1439132646484c88bd3197c0c741398402011407c850b097204e439886e9120a21cc82d85b30962286455189d90bd22bb42f884cb0aea25ec4678e7b852601a4384901a95db1ebc73d45e98bd2132c2b94731827203e428584b90dc21cc4265856b0aea458450ec70f15d9169626b84ff0c0e14b209cd175088245d42658a1d0272169436380f90dd21f9410080450a1612e4904812d006a16ac86882090d3a16cc85883630692459a904d175143a04e43f2833b23db47b41035175943a04e42d280f9040212e48ba92089b0b3c846c252098fca21dc90286e9008a142c0c1812d006a42944c58aa3143241a425985b30d3a215c8b38918a3fb0aec13e5175943a04e42d286c7040212e42738183025a00d424d86638cc642922d2c0f923fa132c2b58575161d04e609c84410b4a04e426580f9143a1f9410084b922e9481e70f8e19129a388a8bac6e900d21c241c28293051627645518a1913fa41a42d990b110ae0d241b188eb0562277622f84228b4b080407c870f0272132c2ba856b0da21d34034828f143a011428584b9070a16944c889dd025a42ba2d2c0f90e1e132c2ba856b0da21d3422488d7118a009c28e85210aee1f944f285a51e83188c03691de93cb1c3c265856b23ba45d4153826d099d277634f869d1e820a2a4c8c9e513d22a8c5388a1913ba12cc34d828a827303e450e87e50402142c25c88770272060c0968991240b1ba4577c34913cf17048584991808a01a4384838505260a2c4ec89db15462a4c50c89e709661a7417f433f9232216209cca1d10ee03e437487e50402011428584b9067e060c09683130272262c4c88aa314e228644f49069096616cc34e90b106920bea19fc6d101f21c3c50e87e50dd221dc9018201204e14b4244861d0c3e1afc0c18241070a0bac189833f15dd480e326865110ad44fe55185b3143212c250ec0f90a1612e43708731099615ac2ba8a1d22c22c3e387913e943b1cc426585730aea)) (q (ReplayFast.packedGroup 6 0x3d9c2bb8a57a1b60c9a2bbcaa32055089e07c80190072083c265856b0aee009c25c850b0dbe1c1c52b8227000212cc50c8f6713e23ad47e78ee39e42306a75ac03900d6329c39680a7051e22f45604a57804e16a436484b90a161f6c1ae40f98032083c26585750ad6478401384b90a16450c07c870f0a4a0114034819701fa28647b38a570ea645da52bc6e90e1e0a3c551828513230abc1588ee281fb3f043748525008a009c25c850b20d2436c2d980fc90c33f0437484cb0a4a011401385a923c21b2425c850b041212742d98a0b21b63f7407ec861216203f448241978b521b842da88671fa612ca07cc20f0996450c00c80390ad615dc25c850b0dbe03e41138001000612cc50c8f67032e329c5518fbc832f0a3c5518196844f00647e081370072083c265856b0aee009c2d486c90972142c868804521b601ac75a830881f3083c26580270b521b2425c850b0fb61fdc0008a82803300e410784cb0ae615d42b58577004e16a436484b90a161f744c8835d0a4a295c374916f000a000c7bb8f2101f2029c1478709003228647b38a0d1e1a0a2483e837f055e24641b1879108b21ad40b7822680330064265850b0972009c36485a90fba0d74292813320d2406c2d9912500c2246426787010f713dde1c291671f5e3dda8b7c50b0972009c364820f099615dc2b58039132216a43ee835d0a4a011452b8209093a43442d98a0b0a961a6c7c88a8722ce3c8407c80a7051e018c145907d130e0bcc48c83631012218c3dc51678fba0c548abc8bd1015295e3848fde86bb1b7c383835c9323083c26585750ad6009c2d486c90972142c8b3916f0a4a450c18a83851322455c104849d0b6645c24c8c7dd1f6a26445408a570e9d45c62a58a8714163ed43ee8315070a202c40482f9116e218c1a489050f7145be01387dd041e16a436484b90a161b7c385835ca2cf009c10785a909961b2425c87f70b6a455c79e9068844f215c113886308da200c8aec8ad1fc5455e0138fbb22873c8415280f8a27f1b7c86f84b2a27b1e8c7765115920a14cc42b485d825a01a44cc420f8972009c3648183006a16c424e8a151336282c7ee820f0a16170488a90451f8204f486d899310ba437c7cd51158972445401350bf8b62127450a899b1eb304b47ac509fa39a13327e7c027117a00e425c852f1e2a1c1c2bb856b14320a4c7b389f118362b0609b8fc1035a2b040e24f83935a26ac7e28f6709663b9e34d88fc994b3df47ba8284958329fc502845d06b12a8e1bf838306b23e52550c8b710092a7e28e8f409527408c73d4a918dbe1c1c53e4991808a01a44c84a838dbe1c2c53ecfcf0965291e37487ed1222215a4c8c28f1321276635089e8841f009c36484b90a161b843ed89d9030600d42d8849d21a23b840228a2d1b2a29f429385290a4a1c2425c80270a1600d437086c90b6243440048045027a46bc82291eb0fb612747708a2d0e0a152c54382a5041e016c26686ff0e9622b484f8f18841f0a9409e806b0972009c36480350b6212745048a27142a266c822850b009a1aec2458a4709fa2a0c0528ca515820344080820f15912a0e0d681c302b2188c1878395142d29f601386c9097200d42d8849d0a16282c3c090ee94e3079405f4a6f826e3f346c24a598f6225ea09ac3970269295e456880a948f1d4c65380ff0999279624482050a55276601387db0dc21b2425c850b03060c642cf80350b6223ec41790d286bb3e745168a191dc212cc100c0010939050e3a68749051e22b41df413986963b9a07cc5770ad602aa013c14302721fac10080f909720d742b58575004e2c3c1948f1314163e4442f84d1827a285a013c9d90402050c03284b9036e009c14b8f32804f142c09c80f90402050c268835d0ad615d401386d10e1e27924ecc13909a21d5e86d914c804f1ba402287eb097221dc4c5875713b2073c4f78a0b1e261b44826870f0e9a009c0db845f0e920a3c4568a04839f3f740e784b08eaf01143f5832f026e285c103881d0da222b42778f131416238c7ee8f9114c212cc42f82971e210d7607c84d10dd2050c100804502721fac25c850b09960d7443b84b11316480c2d9852d09121d5a2d2c8b90b49134652385750ad603e4268850b0972080402286e10966286450481431e261b443878b0f13cb27943a64a478996134223dc07f08f60202268c50b0972080402286e10966286450489f1028604e43f580f906ba148428e856b0aea3c4c3988b0f0da21c3c3a4874d115a235c462828f206213440db85a594fe1694502c3bd07820dfc1878a168b4b117c1ab44d18fd60cbc268435d8402050c09c835c88f70a3c270874c86bb03c450c8a09133e019425c8f13006613a47c1904c8287281407c85a50dd20d740a181390fd612e4363847b006a16ac10485b321b611048584a0589960d7242fc37f154a0e322d2c35d02861b1c265849508f704e4197835d0fd611048f6435d8a1612e423d820101f2060c09c89d9028600d42d2835d0aee15ac42f4a03940a280a4fcca0513f1274650289d0801b291c00649cf948e273a50fca47143d1a8653886a08baf29c42eb4a4594e229ba4c7ca93131d274e54989d2946f2a4c51b49bb952626ea521ca93152128be55190be941b2a8c5414a09954628324f8caa313e126e655189b8930f2a844c349c79412) (ReplayFast.packedGroup 6 0x332e0b9817d199611746f182dd1da9498e370806705220a2c14290790d3e1c2c1579273107e0e8c931527d80ce1c24043927b9f260a2a938d271100549e67a48f70a4ef269c50a52758d9200cc24f8a150a96269c543880910060ecc1da8086a19f011428984bb219e49ce25d8584a4e32834547526f8d92127c81e880aa4db23b441a526b8a323c6c50c84b6a4d3023492bc1830b6a495a933c9f915151986022851309761982932c9a513ed498e4758794a4c300cc0da80f509d212ec2c28a15134e019c04050c180fe0a3c1d1808108f613840ce920d0b261d3c32490c0a4bf1a0492ecf290b35496e827863ea4b313842cb525790ce49423b0c7611ff549563cd8794a4a703b403f525180661b242d484bd20721272927c1370d5e1b94375923106114936475924b855e1e52924c4e124191d863b08288a48f1ec47df8794a48b0b5c23e524389ce38d2920cee114c948fe86d8fb2a47b13842ca523b822e02aa91cc8bd100508065408a871fba152c10084b4a46f03b40604aaf948a2aba91ac5c109c548ce03784dea4630c84195827ca45f22dc2318803141a2aac4aa89570f36195c2c95219856a0a3c034870b2431400e3849002a45b1b343d68702a45718844924f0f8a962a1c4718a61117a3c3c40550c59f8204dc19090c50611483e24b9179a19a12d24b8c48909fe139c58c408d811a25c43ab509d8d0e42724b8c1830b5200e409b9045097a38e458f920f12e13e562708ffc92e3060c2d484bd163e38e40468039026e1ba48bc851312e2071408b8165174a0cac05b80b918d634a4118859b07461edc3b986d71e4d25c60c185a9097a38e48bc8513011a3f0453790db1f2a25c445b865d1c9e392490dc8a30c5e23724b8c6e9120a48848a18fbf10b222f438a8e4f11ce25c427c8592a2f3060c2d484bd163e45e2732c4631bd6486c73252299c1637ac2468df2a44f118c25d851301e6377c7728ba2a44b3bbc1d1922389f6165a910c70f0dd21ebc4829052a43f408c7de521d94462a0290dc2e5090d486676589db0511485e78d8a8ea42b139c82541978d4a1e62046c039026e41140468045009a065c0c152138a2212ec58e4197897a16d458f8b230b5205cc8a6408d94de00e409b90450dc202340cb914d065e1fac1a48165142e07141bf8183097a16d425a8a2114060d5c0b988f708ba109459191eca42301ac0714197811a00e409b9045030616a425e8197163e483e28c804ca41b3ca4903c6810b25023601c8137208a02348a6832f02ca07140c1817306ae05b425e85b5164631b48f6c1e50099456e16280e6811b0234723c4bd030523a65088a80811b29bc04688bd0fb61b1c37081830b52219c2da8803096a287c54448e191d2183447048d79f7e05c6340859a811b235c01c81370e1e0e8c27d8597011a0cbc3688165012e1d32046c8d709f60e8c2cb85930e1e29bc046874f0e9a18bc0ce889d22b5023604681830b5212f42da8e47163e05c452d51a78d5e414a8adc8dd12c5235e25d915b234e1c3c46b8513163a38e40c185a9229a0cbc3f5904106de081c41086e51132232a46bd1a722b612ec01c8137208a47b419787eb1042059446b88cb038a197c0c1804d0d262c9a8f6c4bb007204dc822804d0b6e2c7a8f5c2c523b71ec47a251cd91d6218c41a51a789ce456c25d86e114de0a4c8b784b514323d1c5348a9522e2453419787eb0692081c4108863115a3c3c41d51718d8e45c28b7c5b50305456e25d86a30d4a1a9c354916f22b61b4436686d3234e144c0cb8182a34f01ac52d8049009e09f43d99124a2b712ec53791a70a263c5c50c8f67239a456c8a651cd89ce38a445e8e430c6613fc30e88e6a34f1aa48bcc039026e411402651718fb63a028b7c13706420dbc1845143920a1e3a89fc7bb224b0af43c950bf861e0c22815c79905b6414a6e6c79b0f4624140ce415b8fba0c540ad47f78dd2373200cc0270972142c364801900661fdc2d8849d142a266c8159045217e04f489f84cb092a449289fd02b0a1612e401380190fee42fc00486c9006616c424e8a1513363cb288cc0f522313cb67968188a24b436c86fc9b521bd42fe0198067039f1b242d8849d14163f7425986e11f821a7436c9045142a26640e7812b10c6436c4da88faa05712e401386c9003200cc85f87f6965b1b8425748618d9200cc2d8849d142a266c096831902b206c40c447f7803200cc01386c909722cb40c184cb0b521fdc24e88612037282c7c88fb8a02b0624538c06501de29c27e7c1b5031d3ee67e0813700ce1c2c75a90151f9a0acc7d7cfb9142d3ad6033829115460a2a596c18302662cb475a4f5981de07640f28b58965b142c25c80270b52006401986c909961f741ae8525008a434434d8065093a282c4d48f91041216cc3fb8575052a41f41448b2d0d6a264275ac4b9004e1b2400c8033030616a424e8a0b1352132c77087f70aea142c75a85250e1e0114032899101823c36077817c9d6b1f7436f870b14592a86028825693231ba44c84577920a1e42113c7dd062a2a82107cf130e0e3b8451640fd93de0eda07cc5b3095d006601386c90972142c10784cb0b52006401a8495093a282c50a8fdd13363d64822813d1f82218486d8993227d006610784cb23c2009c25c850b003203e41138525008a065c43080fd1432))))) (q (q (q (ReplayFast.packedGroup 6 0x275c505436b868202340978385062a1f74364836b0dc229ec22384fb241a219445b822715022a2c5068a2313f22aac382870b0746164c32b868308c60ee44ab828f11d606743a644478fba0c5453d86e10d9200cc223870b24b6330a223c29100ce0e1457b844694f71b8436485b510ce16a425e82011011111e1d18447147e29ea57bc29100ce0e144ce89a11f222a1414282af248e21941134a7b810601fc27081b50d06164a223c31523d6219445b8227151627e47fc83be86d70e14945928d0e161a8431f89e9209e0bf46618fbd001600e427d8eef037e329a1a0c08d025e0e1418a87dd245e29ec1a5813913d23d1c2a586c9097649cc1988f1700721c3c09984470f5e0d0402686b115fe414c480839c86830c541208af715e20dac1a04a7ba45e02340978385062a1f7436484bb0662488445b925714f616a4289921a94f70e146e18a7b1c85486e046818f2442117c45b870f070a197c96387b3090637ac6f2921b1b694b1e22f86e9070a1e4c82982bd1222120c1ce8db4a4af1b2418a87dd10162a045438fb50a963eec24e522f811a04bc1c283150fba1b2419883a3245e04e44f489af24ae13ec2cb80ed1dde045c022806905624b160f280bca4af0234097922f02723e6454789e90a96408c1a5838522de498a917c08d0fba04bc18a83850d920cc40c185a9097a495c27d86e90e1e48841d1905310d6165c475922f022d495e033829100664a24320849c86631b7c38592c10d42002c4f482fc825f02343ee812f0d92495c37083310976060c2d485b510ce0804404813325870c3c6c251f589c203b40554331a4ae1b848fa812f0d923c84152808d0fba13ec51880ab00c601ac07683311973011478d82b50a3232e2198c2a51e4213ec0558119022628c4010870f07461d3435186cd0da61e4c1608d85066209f292bd1f5025e1b2404687dd030616a425e925709f628c4035804525161464541528b8dd24a2a94fca0b229147d604681830b5212f48fa86e1069616d44338f71152e265c2f151f5825e060c25e85a90d9202343ee91f524af495c94ac5131c71495e25e85a91e420a9401c806b1462029427080ed02023ff432d8a09144e28d42b08511244221ac2f351f59e420a9404684fb146202ac031811725821ba438792210746414c3a78593122e2364346412fa4ae04ba0e0c1c103a6188a51fc0ed01de4a524e1c2af084522d643291f4915f288482c80c08e1b0d8c7b08203005605ec03885c50c4504be033808d0fba00cc364812f02621b7c3858a231416060c28bc5a9097a1272098c6e90e1e24649428f8720a6011415783a324e6144c0788a0b13520302097c6c90066019c04687dd070e4b04374870f244204bc00881830b5212f4435849d1416152c7c889fb150e2024098804511fa261c34d82ef219e0e8c94f81b983ca05f2098c033097a12745048a3524424b149108efb0cba179a097c08d0fba019c36492c124421c3c3748387006604cc0c1886b0b5212f424e8a0b142a28242a58f9113f6269c51a8a871006202445688b5115e0c3c96283a30f260abc14682850d361c34147874f09c24b0c022898721a204c409782ef0a2e28fc94f89c3016e07940dc8080a5873d8496152c58cb2179a961d2210e1e1ba41c383a31e5e414c1578917050a0a3c3a5874f0d521aac27b802b00e203243fc859b07e60fb4346823aa5831b7c385925b04b14afe4568820a57b0a5c45e86c5006613bc2d4872f2577490424f52b98dba23dc1598ffb0eae0a2295bc79b055e443295ac79b24b146b636891aca567232c41052b18e161b4447b82b3051a276c521883d1072232c431881aa55f07a404152ad86ae0c32955c7f31245295e3fa86be8eaf413c54c408d811a04dc3ab8fcd14ae1fac0198a1700ce4aac36384ef202e1c2414a89db13be3e4447189a514ba4a9493980831f1a1cbc076879b115a20742fc859aa5571d5c7e68a570fd61bc2954ca0b25494a9e36288b30f3a1ca2952c4bd1e254a8e2da8f70a02f0dfc0339016a5431b14508899d14162974934c2950e12019c362803309de49cc7c680830e5e1e6c07688b302e1295e3ab926914ad4a7e829879311d60abc215529d8c9e171a7e7c511237122561ab889499970fd422d84208eaf332c7e78756a533232c5ef529790ee081a7e7cccb1f82023409b90db06120c3c7e79299252d4a6e435880ca5331b1414b80330b5212f42778f0f09394a463749290a52f3f3c09b8ccb1f82436c184830f011a00cc36485a9097a1274505854b1f222a1c75a8fb90d3e21b491052958d06166a949c4f109bd4a463878f269f9f332c04686c91f9e22f427792878e12400c7f68eb49f9f02349438ccb15463f3c36480330522019c94884bb1e614a4614880672512277c7c889a513de021c270920d116e117c1de5289850a3bd415782b11e5d3cc601984e91e621612943c08d19964a247c88a5d0d924a1c45e84ef20054a1e04686c919964a244ed88e324e600cc09b8fc106b23f3c943528f8a32262a946c6d90dbe4a2e48c870f0746414a944c2911546019c75a82851f721c141578f86a50f0a4403389df1f2226944f7808714fe138445b920ca50b1ba448c870f058a1e62665d269011a060c25e85b5229a0d5c1488ccaa507184c30a83a0a50309140ee527f88ba2f9c60382dd08f9) (q (ReplayFast.packedGroup 6 0xdfc1c3898907dd4ba6387883b107e218c43488eb1fd61ebc8d34989a3d611ac434865d131220ea0afc6e10b6a019c7b0812f11921b44099833b011a12f497c81ad038e4ba41a4834b040605ec0c0817f02be3e5c2e388230c8a193c97f846d110a115c22982b9057e0f4497ec25104f94bde2748498a5d31f7c46486d106764ba454a8fe510754ba625e870b0fbe00cc0338f472046268c35084af04b2144410192f706821f0c35a92e8a5f312f437087df11920cec98092f925fa2a54004883d107e12d447b8a1908da3d9c97a8f1aa60312f47b088c90da204cc19d83490696080c0bd818102fe05f47cb85c70c8a193c97f846d1fc60fd422b87bf057e2b4a97fc8ed0cba398297ec7df25f227a454a82ff107a0dfc1c392fb88da0fba97cc70b0fbe408c350825925ea11b423592f790d220f432e8988a5eb0fbc1fa837f1e710d061478aa700fe0abc1a052f388da11a444c52f192761c9a977ca191ece3ef2976c909201d4bae3f28820a5d3232436892e786762082972ca870a96145a90ad215219a4b7a971c63311bd4b860be92c580ca03bc96252df808a12fc28984b0a5bb23ac3dc43178b6617f2188c87b0e05097618b831104b94b6e1b9847ea5b313ec90652d789763c5a96ac0331332285428b52d389f64b467778ca6a59f031c966d02f084d277647989dc8b7b16e42de8622a597080c075529581da165a946c9871339492e7cc8a8f1ee1481e36484bd0b52434228bc6c90a2d275e27088ad0ea1230e46189d6a36b196472451238e161d9c7408a6a9ff3408417e49d7872246d20b8ca0b093d056e3508a94826300cc4c7412f811a1f7409786c50e12275c0ad86e114223a0431f8a5d1432413c098817103061b8425f8f6f1fbe01ac7b082030a220b1407541978d46065a0b8c7090d8a019c14a84eb0e5e1cac14492cb11661e6c15787b10f2904c60978709011a1f74362815b0dc218fc82789d7026205c473d8c2e82e304c404687dd025e1b140ad86e113ae060c2da8171185e3e56022926a985f3bbc035836b9ec2080c07141718d8a3a0450c8a1114ba1c240b8804506bb12f425a41719e4200e436282c51522415492384e1051e0daa098c12f011a1f74362815b0dc2284452e8a0b133a04c20adc12f0e121b14046817106ba22f4149815b14ba139c801435d82e2492c4eb812f0e120d740c1475d8eba1c9a1aec4bf0d8a02343ee84e70b5248545058a0911c6288c5138a3514c21b7c48c92950dbe12fc79086c5058a1e543cd928d0e5505c609787090d8a02343ee8171062a0e14149815b15020d742d4916682b70e140ad435d852622f438486c513de297454083b920061ca440284e10f36253c9034171a49604bc362808d0fba060c2d484bd02e21b7c1ae8a110a32282c7ca8a9082e3060c25e85a902e2492c4eb812f011a1f7448c86e9185e01a48918a851ff23b7c08981192286491c35286b50d720b041b18181053e09f443d8858a2471c2436289db14c20a2415792470f2a22cc3cd87289ff316a44718a851ffa3b7c2708fbf0b2d30be48c82c51ff230bc1bf846906a61142617c9191e4200e41628eef00d641547c3879501ca1a9435c87b70092013c6174171a4963c8401c812f0e121b1404687dd051e4154022806922460ad428c86df1e362a0c65c8a6b097a03b43b3879b0f3a05c2891d24b00723c84147905500d2275c097808d0fba060c2d484bd22463ff427087230156045c9668fbf1c954b3643592c99dbe197454489970bcd448e38486c51416152c7c88a871dbe11b492382af051a0dfc8914edf8d8a3b7a82aceef20a9492e925812f13ae02343ee92c8a5971c2436f879f1422297439552c9852a019c38486c524e6111c50588e30512288c53082af0dbe3e3492ac91924a9492e097829500ce275c38486c5011a1f74277844705120abc0c192a51416238c5118a610dbe1cbc459924693af04bc362808d0fba275c370834b1d022a3c9518182a1e305fc13e4edf91663b7a548ceef0e59275e0468387025e1c2436287dd21e2139c25d8a9113ae22f4149900302b62972548d2c10a22001c54849d793ae3c8487884bb025e139c04683870e121b143ee81830b523ff45058a0911c63e445118a27146a2984552921b120a4a3439582870f36492a946c06b00720a3c05280ed0202196c2b084ab0bbd49a63cd897ca43722cc89e50f193ae00e40468387025e1c2436287dd24361b7c15992c1066218fc0318069062a413c7778f2121e20a1a90dc08d070e04bc38486c524360c5445e829302b627bc54083b922ce1174917c5a9031d056e7c88fb50516002c0ad521b93ae02341c3812f0e121b143ee81830b5212f47fc804500d20ac447e89db13be238c51b8ecb1f123ff4270817d03ca02f406380ed0956165432b85de9ff33c8401c87090d8a01ac777872d014a13841478ffd1416238c7c88a2314c20a1c78882af116603a257bc2af14f73d8407249d7811a0e1c097870900ce0a54145844793b6277c7c888e3134a2974098436b91661cba098d2a524d104be04687dd025e0c540988a7b03050d0607680e682630dac1a0808d025e1f7409880390d9212ec22386df0e1614449098a7d163604cc022804c888f0e1494292210a2622dc6e18e431146237430782ea82630dac1a0808d025e019c36492730262) (ReplayFast.packedGroup 6 0x2347c08385025e197425e895d090237ac6da91db1bc9498e31788e492bb22e414986c70fca246416287091f0e1e54352879b0e52299c53489f915560ee44ae830f21211cf66bc8f81025e1f940af86d124424a142318481160212f425d88770e7a3d0a240c48104e2120a580cb0116063f227c0cf81030542661b6847c8e7b1fa401c8eef09f61cf46534f81811a12f47c092631e2a426450c526382be02347c08381025e35e425e81330fd200e40358f61234e498c77d8eef08ba039407181e303fa081496392fb26060d24982804d07362bf2982c45d0912122c57f8b03224e0b5c4548483201d4c0e157845d084228048118ef6a5f71c1c36382af1dde01ac36f9055014e0a3c27092fb13b63e447b38fc511c629744fe849b0e56109c000875909654bee1478ef4a58f1fa401c84fb014e16542cb81d10d1a3ca28edc62f24013e0625e8f81097a1fa49318c2e9f034bec78a4d79830602343ef815f025e16d47c08381069635e48ed84bd008a1b8465b8d7d096a23ac477883b1432218c7cc82f9061e4b1c3638e80a58f1b4446592c70d5e206a8edc34b07021f7c36e88f7056e20fc54c8a031dfa05f26bcc08d1f020d2c0af83810b6a1f7c3f480390dc2476c41f88eb11ee23bc25e8133234e4b1c3638e810e12286435084b513d235e2963c70f0f5e414a8d3c6b1234d476e04684bd1af93e062da808d02be4b1c25e80450dc212d450c8f671cf616d49639303008a1b8409784bd096a3f745198a191ece057c04687e9070a3e041d184fb23b6164c43486570bc94c0e046815f258e12f478a8a191ece4be2963cf810fd230ba7c0c5b5011a057c09792c7070a4c0c96f8a191fba3d9c5198f811cf6476e368870f0f5e476c465874b055e0a3c03482849f03130c2da8f80a6071fa403592cb858a3d8496552c78b6a4b1c96f92fb94323d9c0af808d25f30e147de52c78986498e3f480390266484c2888b1b0099469e359804c8177109405d8422a1c3475497d8622a123218c1034f4b896e3d2441a4e579e9612da6bfc1f901cd32de3ef8d7e8fd3060c65b87e9097a057c0468e57138a39ec732c6411e252716374815f011a0e1409789c50e1e144c94583a320a624441ce8afd15fe3f2272bcf151e7e330a65bc4bd02be023465b8f130e12282c7c88cbe996f02340af87e9196e0e1425e9221250a1c3c22f817d258e395c3d9860d0c1e120c1758db49caf057c942922108be1c3c04692c70cba1ecc1d184830d263792668c6490d191cf639e8596866b0cd440d4cb78dbe04bc3f487e5097a057c04683850522330c38589db1f223d9c4718a3713de29ac4fe92a51ec21b4465b82b321c204cc22f88f32122109c3b281e302f605f42d981b50cba0ef44a085e4996f1b7c09784bd02be023466189db1f8a3d8409988e3254a3d9c53589df134a28dc385829100ce1fa40198203131216cc2e285c3030205f425781b50a2201fc04380ed09c2038c07385950b2e01cc03882af0cae1e6c79491d50bca1d944968e648fd312f42da86e10fd2011425a8a19133e00cc0af82911427283c0be47e9811a04bc0af84bd196e1b842da87df070a284c3f48cd1069635f485289e92046152c9314cd1825e32dc046815f097a1b8450987e9066a0cf438786d105223d8410182c523d603ac0738869004600948a08cd11022226437286be8fd31c3c09786d102be02341c286e10b6a1f7c25e87e9069635f441d883f10c621a447588cb0f5e469c40d47e98e1e04bc3688f610b6a12f410182c523d603ac4348023004a4c0c3c987990d7e1eb448e87e925f2171c72b53038da21abc37292f9040d32de37085b5011a1f7c25e815f070a330c4ed8a131f8a40d465b84b5061e4c0600482fc942713bc5094cb7825e1b44046815f0b6a3d8409986e10fbe12f401980670522330c4ed89df1f8a290c4d284b5095e49b40048511119632dc1a4834b040605ec0be8f97036a171c03f80870c8a03b491e52ff915a261297dc4f70891283e03281b5141d4be61be8898a4db21a493649b180d20ad43b389b1018d409617f9025106d057e0af8182a5e701940d681c701de0202974c79d0ec9495645690bd119d3ffe09981649aff20fc6beca95151e3d1c7cc92f89af3002417f415f825e0cec046813302be35e425e8a1d1b090cfe3748363067d28763848067052a3c4c5058a1511c63e444d38a6105160a247c68a1d070e0abc92a4d79825e057c3638133067602343ef86e11422282c9528d84943b1b1c3848067052a13bc0198f8d04b20a2c043872f0f3a0dfc0d688ad25f5057e097833b0da22324975812f02660cec6c285b5011a1f7c0af8069025e2324368833b006612f43708045096a28647a38f67145e2a547ff92e906960bbc6be8d751af2144c7cb85c7074624743228d7f20fe28727ffc5191f7a0bcc6ba415f825e04cc19d8d85025e2324368833b02be4baa79cd0230a96126424e84e11e721d424e2cb1d16363f224c4cf6106c627120afc12f011a1f7c2da86e102be12f497992e913122a5454b8a8f038e3d1c4cb8f99096a002417f83871ffe47aa979c12f097a3d8446486d102660cec0468349069647ac10182c510d205ec0be8f970b8e197448e86450f2a115c72e87ad25e526263ef88c906764ba454b8a8f1f32262450f92f985fe002425a49898fbe))) (q (ReplayFast.packedGroup 6 0x267c7c889cb05120a2c157837f01d6113c010845b1312089432e85c091e321dc858482d855e0b14383829500ce00344ef82888c0b05e40d88031039a1b8430282030e120a5403380e701da01fc4ce89a51f220a2c1bf882d0fd21f643f586c5145920b63ef86c714591f863d18f8c8c0b0abc16288ed0f3a169e14a85a180ce35e2276c29503db019c4c3899d00fd07360f681f9039a01ac15283418392040425680a4839b07b40fc846b06824a142e48f61031213b4071802100e601c44c485c50b86188c0e6823f0cfa401c28884bf09d238a2276c10d0a22196425f823d1c7912b6007801101c507b61a092850e161b7c7b08203071607b40358c2f097603ac07185110f420abc07689e1212a1d9a1c5c38d1f821fa20f6c179036200c41a0836304063d840968c91137228d425681ed0716038a272c03109d24462256c1790062019c0968341040606c464889b7130e1e047b092850e161b7c2d984a9095a262460a8021027601d407588d90c620abc7218e3d12621db20f6c179006206c41a0812d06c6080c64889b9146a3d8494281ed01d60e2e010817b0b8219741c4c4bd0b56177a0f6c0310362019c0968363192226f44d180ed00fe0a3c04089b9139626dc4c38f910f02266c38582af051a0dfc1c5838909c204b40d8870b0dbe13b427285a103da1db43b284a50f3620b47aa41ed840623ac47884530c0a116c4e381ed0439168609687e10b4e16828cbcfc106193d4e7a985669fcb0e347e08306992305441878319138b232436892ea86831b841a082c5192211ac0fc8ac30216041c7b080eb002220444e28f5b871a0d5c22749c58fbe05e4096846b1eb623ac4e2883510d206227adc7df0e1e1e6422a84570d461bac372837f06920d4413e8ad305fe09447cc8339151e3d6a648c341058a1b840bc8f61040603ac0738063004201ac076803103624a744ce89a1151a3ed44dd8c910b663c2c0bd812d0fbe0d248cb8151138223ac18788c90da23f9441b4c9182f206c494e899d151a4b1c1c683570fd211643ec87eb11d63242963c17903624a744d089bb133a2a34018812d0fbe465c4758835255a218c46486d122f94a760bc80310e1e01fc040828f09c213a41d187930d461d328cbc179036200c43ca879b0746197c2748081133a267c4c38a270ad212942b24341868211ac0fc9197071a0d5c3f48f0b0312114c3fa929ca55b21943ed8834a32f0d0440886e106821f7c4e2926d031127160bc8a97132e062443485ab097a178a41ec511232d20462da81888683271446486d10682162619487eb10410d067b082030e160d040358c2f01c612ec28880ed13c242548cb434182f223b42c485b30e16080c3ef812d138a1b4446486e1107a00c403381b1255a4b1c35a8341137a20441a4883710c645f2408c2031ec21b44464817b031a062c009802122fa03ac444881105720afc56992fca58f1f7c09692c7069220dc4318f42a58f16cc7b0817b00423ffc07589b7055e1e044c384ad0ed91626370858922b54ab60bc81b1006223b410187df025a271436888c90dc22a5454b83410bb21ad47ff515b84063d840358c2f01c612ec28880ed13c23d4c25745898e161f7c0bc812d138a1b4446486e111da00c403381b10406456c41a886323b61ad41a089bd22f90d060d88031148a408c4d186a1068216228edc6d11e85462636888c921f5456e0bc81b100621f7c36888c911da1b8454a8a97148a408c4d186a10bb20d048ad86b50b131d2c3a8879b09c21d9488c82af0b11456e0bc8031025a1b447ffd10502a116262c480e6938b1b8447688650fb627147ff8a95106a16cc7854fff8e161f6c37086c90d4127163ed86e102f204b418c870b138a30bc7c0c4bb11f5271601881b102a226dc3648a22907b23b40bc85b50cba21a46e68f8114662a34936883d0fb227127c0c5ab0bc137367fd85ad152e265c2f04d798e1606843b249c58fbe0ca41a4838d060d25761c687e9827a4ab226cc06b0202038a0bcc17902f902363f48179011a3e0408b909c866b228c8fd408d92ba136419a808d20fa3fb44e2495d89b204bc6bc833502be02347c087e51cf63e4452e89c510e60cfa26cc12f1af205e44ae83350d8e057c04687e91f020e1437487e523d2040414984e10e1231448c48873120a4274395879b1b9a136440c84fe98a31b1c8c49004958707e48ad49c582be0cd414987090d8e05e43f488b9200a1ca489e84e10f36045c2cb433582f20cd44aec4bd031d0cd619a8f811af2271239ec4fb01550cd67c0870f1af2488409786d10fd205e40e286e90fca00e40af806b23d2040494284fb014a117c25d829d0e8e1cfc580905308fe259c19a41799af23e04097895d1e9e17047c0812f1af225747a786e9120a403c439873d02be02343f483850fca00e425e833f03ca04cc0bb817915863144562802b00da0e6a4aec15f12ba22e4231873d011a1fa41c280391cf60a4c7c889ef07720ef418781ad1ffd25767238d791f02271439ecf811af204bc4ae8f4f0e7a170284cc6a51e851cf66bc8f810dd204bc4ae8905201e21cc0af873d052602341c287e5097a0cfc22e91db228603a438a82bd073a42646da51db8e1221cc36387e509ce4624801872b115a37347a151898d8e29745308f9111c646224aec18302be1cf445c84631af2) (q (ReplayFast.packedGroup 6 0x21c479c91c1238e44147b081f51df627a407584bb09d2408c2a582af09361a5c14651c786620dac88a91c102f200d409686d1119200fc1c388711e72019c34c869f238e282c9398efaa38f3e444c3828d00820abc0fa80eaa383008c0128fc8a20b0e1c46486d10fca4412438c70f11921b443f2812d136e26f47da887110ee48148e0881aa22b019c01f838706622324368836b02f204b401a86df04b21c2c15989db1ece40d44dd88e3026229ac79c91150d3249cc086925d11e61db43b284a50f36496424d511586d60cc446486d10fca05e4882c12d220a0bf279cc7e503623ffa1b5c179025a00fc370836b0d8e286e3ef83870e1227664ec931e86d7286c3708331007e05e436888c909b20a94035834b0fbe04b41c3931f13d23e645228a8f13fa3d8479c8be508c223bc211836b08493ce615288f7056638ec1a088370846253c0b54a1b807e0d2c3ef8179025a286c0bc803f06623ce4464834b0fbe1b84096838700ce4c7c4f48f9920462a3c12c91c703113ce60d888c90da204b401a838700ce4c7c4f490231346096438784e507464c5c5874871806a12f42d58f388e3b0e1c98f433182f200fc36485b10fba0c64993871d10e204b418c93290b821f742d886c9070e0cc485d82fd0dd222cc4f49115120a152c35a93050f1d21c609682a510e200d44f489eb0a96176424e849f02b212ec27081ad1dde02aa994c4bd101d1c760bc83190fba16c43648035007e1b841a589c10b3e27a47da8f990a961a845408a8f093e202c95188b509c21c7425d920ca64f05e418c87dd0b6204b401a803f10de06c40fa8189097a145c2cf8c6b1416103c7da82fc90df0c643ee85b1025a00d4437532591de21a441c529b8d8a22cc94d5323857a24aa955d2ab20a513667b081f509b1471e2da883b107e218c43488eb08f241463d7897c9fe71c241454cb589c232d2664c00302a1272e384806720a218fa1eec29502f206c4018803f238e13ac07a899f134a272c532870924fa3fcc39583fb082608842a28557182a377c1ee8cc8a6430de4242531f8fbe0d2c17f531d8b8244528e3c1b1052a13ac8e3531b8dfa1f52988c7e521b6015a985c8ff120e188a929c8f323131e74232512d9f22405a842c7dd063218fc4cd81509dd704b43ee831910df0e1c43781589c7714448774dcd8d0218026d0c2050c452f6e4d2925296371c1c1598067052a103256fcf93010d281e3ed91b8931b16d49884601910e17f22d3c067052a4432232c2b30b4d0e3e1a4834b00ad0dae15781e301d50d06159870b13190a864338dcc80af04f41948308807f015c01f806b02f23d841018c2f01d60abc0f382c484931b1c0bc80350b62419c5058a110fb61f7498141e7a60a2b7c51d41cd8dbe144425941a18d8a448c3ec87dd12b9015e01f806b054a015c0fc834080af00fc035805706d505ae27d8f290e9d015e0e691eb0dbe05e401f80350e160a9478c806b08da3bbc25d85112426377c58d8f61040631a410a820d1c7a3054775809901221d443a7802b0d5a1ad44b4897702d205ac42c8e411b4220bc71d403f839a11b40bc803f03ce07e403382950e12015c0d681eb1586039c11f82af0d0e068451d41eb852a019c277803101da043404192772609079e01f81f9039a11b48f5925d0a2212ec6348ddf08ca281c84281e70c0207aa064c08301020a3c0d68f5c807f05e40e6846d036200fc02bc4ef0d8e00c403382950e12021c79989a1134a12ec25e88e314ca1a0424f8f8d0e5e16c43cd88ad110e261201fc1cd08da05e478c820301924c2c25682b900ae04a401f8f29049209343a783f507da13dc1c78074819305e401881b1039a47ac38586df1dd6080c7b0806708da0a840648bda9dd71b0435386d112ba16c418c87dd025a4bf40ac4bdb9e5205e40d880e300e2497c2cd84bd0cf601d45a58bdb0422301a150c0f5225903260bc81cd1e32080c03391eb0e1606c4018846d01da44b479480c90542267403f8081051e13843a742a182f207341018f6101d601c42368f5b021e042479491eb0dbe019c38581b11f224c6c14782a105160dfc22783491dd6439c44291890e054c6e7da812d1e523c64236874f09ee161c03a8fe31eba24240f4c7df144503260768f6100ce06c401882af01924c6c27081e8a637019c0d8803101023fcc4ce828f1f221d2c3a7828d0d6e1ae427b837f00560fc409d8074a25b05e428884bb09d213946348ddf133e085489653198da2208298bc74b09c20a3c04353158d5e1a8c2d585b123494c4e7c9807ea62312fc25741e98e9e0a3c0f4530f933a020a92ec687021a4972957cf9105193fce03392ae83d307a403f46059376054a0e6c1cd0c0a07e47b084d90e120a540338ff30f3a1b1c7c68a5d14c23e44471828924e60abc0cd4ff382f207e426c803100ce0a5456180ed021a13ac3f08ff301054c364718a611f194c2e007801101d518160e6860500d63d841018c2f01d61e8c16293098a221f4c25d8e3ea60f152c982c4bb1ef14c0e1ac838d232d4bf64cd863ea5f7495440e50e7806a16c487352eb82a20c3c10352c7871a4a7619491198fd6285a4e3c4bb22f23de2302c1cd02f200c40d886051ec2080c384829500ce271c07680e701c60abc01082891312276c2e0909591c64a924e3c06704060d8c7b0807f133a) (ReplayFast.packedGroup 6 0x209e88a87db02f216c42b4842b0d8e1b8401a92a114223bbc5059066866312ec288879f1e720cc44b58e3e8ad310ac3708015208a00fc0bc88ef124e1fac194898d160215a44088f61027a11848388309142e0dfc1ca8393104e368441086a90daa1b3c084887100d60134072803726450426084810f1255209e36393050f46197c5058a0914222aac413895a8ad326340c48015007e05e4370842b11de249c3f5838f131a0ca42308569027a41c450b837f072a0e4c6d0881d21522a5454c90231406405c212806b1dde12926d0cf6111b60f4c1e483d5015e0a540358eef0156038c2798da08ad300fc230801502f21b8421588ef124e0ca43f586c709764c1427383dd0f46271c32f8a0b141201ac02089fb144e04f49058569055e03b40724b0182f20054370842b007e23bc493879d1602471c4084b0188562c043ce803f02f2005437089270fd60e3c4c683290d8e47340868683068216545368a6b09c2290c53490a925f547363ce88ef238f118409e83290fd60acc1a0902d241543061598d231c420b6c164498d802a05e4370842b007e249c3f586c7006a12f42d585b5093a0e3c5058a8d2649249e36385b10fb622cc43288e9100510ae00a89271e32332c493842b0e1e05e401a803f0d9216c44c6925d222a235c90680ed1dde13840d88067218244fe93b849ea22b05e487bc5b1006a12f443385b52072145a4c6c7db02f216c4364842b124e1ebc78c86e1006a12ec24e8a0b151a263487b84790d0a20447f191cd130943de370842b124e1ebc4c681790b621b2401a84bb093a28544d3870f002a411409e8eed054a2f9435186a90d9a1b4c89f8793009a0b0c01b818d04f93bb603384e4931b05e42d886c9006a12ec24e8a09146a282c7ee88670b6a17744c685451c95249e00a892720993a4683c849e924f05e4493818910ca1f6c01f88ef08561c3c3708015208a05e42308e9107463bb445a92ad069216cc7b0813d02f6081484c830913260c3447d8395078612844918e00a1331abc9554eed88560e8c3ed81790b621b243878015006a2a54547854b141a127c404880309c204f418788ad0e92165c35386cd0da60424087892b06113a4623088650fb616c436488ef006a12ec32f849d11f6282c504830f151a2aac45a92ad12b63d8409e83490b661e6c184817b0d5e1fcc102892320a5249e43285b1097a2244726442b802a1b8401f842b1e32249c665c7eb06524c62493c70b02f200d436485b10fb63f3c5118a0b0a2e492424f442b807e0054370817908564132490c71300e64a4a215c70b11ee00d436485b10fb63e748dc8a23151e282c95684a109390dae2d884bd1ca10cc625d85111c89065e49386131241005601f817906620dac3f2801508560e1c3748197119e21cc48288590692332c43986e90fca42648a14ccb8fca04b40f5d30514163ed417b830f1039065e0f584d903d610ac00a870906d61ba401f838700d61b1c19887e502f2065c7778ccb1dda1e6c7484eed80d63bbc2cd85970cea19ac279817590ee1ba43f28f610b82038c52390b103fa188c0ba90709d231f9443b84610dd20e1c7b085c101ca038c523885721620af40fe83a50efa0d542428dbc999712942308035097a16ac32e849d1ec2282c50480e513f628d415785e70bbe109c43185b321ed065e23084bb260a139c3d1865f1412289c7f3856901da129498288e314c2282451a8a0b13f63ed427383870d8e1f940968eed0e5622b41478ccb10ee4814210842505ee0abc475830f032e206a665c4bb0b56332c2558bfa999712940968035097a16ac24e8f611416285407289fb1446266c157815302ae06b418782f5199510ae01f81eb00d60cc41b580151d22445477784a510e6233c38386df0d8e1f940bc8035070e0acc8e386810b361e6c3e5925911d61d945368a7511c6280c833842b262a2bba92ccf610b8203941fb87b8a38f0e1c363812d006a12f42d5849d141628547c889fb1422266c143815302ae0a3c0d6830f19970bc466551158dbe05e425d93050a221e7c79c8a0b1c7e11dc4b58fdd0fa2391425786e70b663e3a748c0150e0e07ac01f879d16023bbc74884d8a20b078c11f4e9191e61b7c0358461094a1ffe1c382b30cff1ffc21344a583c63d8407141eb802a0dac1988179025a00fc27781eb070e21c425288cf10e6241423c897d12fe3efc342867f097616ac2848e2a894b0a5427786c700ce1c2414589db1f22238c0988a5d1e264a947c6872f094a12a443b85c112823a42438c29509de00d40d8927c83d700540bc803f10e207aa79cc7070dbe05e425d930503ce14443cf8a0b1bbe1e04204876296031e7498441eb8dbe13bc01a8b1b24a60acc0f581ad08f2079c4e2c687233121c600a84ef02f200d401f81b116351ffe8168764866700d42d592a50ffe054a067c7070f3a23cc39591d70ec900561b58331007e1b44464887100d60a94067870f244213243a584fb0f6612ec19981c90202029400a80171f910cce46486d10fca1184580848506f60ccc40d40cf90e2136401f887105660a9419888c906d60e1c4e280cf1dde13ec0b584c90156165447984610e220f641e68dc11b87192449240cf897614446e18d27079a0f0c60a8ddf042e08345d180cf18d121c619888c90da20dac0bc812d006a00fc1c38067222a)))) (q (q (ReplayFast.packedGroup 6 0x26c0518b4b182a152460c509d8902197c6038db51bca2f9e0d18aac938f0a440eb80f524fe2f9c5a5826b2281256e4e3807f061e0c4c4d187eb027a27d495f8a0490df138486f8498803b007400f8fc890970244413801502f20b147b0820301d6039c031806b01da00c40db829100fe26744d08f9111c649cc34b9079197e1efe1bf87eb0fd10246413909d0fd642a4035809110de1364252801508ba05e436f82b30da21c2c1c190cb1196437c28884bb1c710246909801502f242a426c81b310de209c076810301fe427482287eb027a013404a803b0126024442588cb0e9e1efc49583090a220c3c4ad484b802a11740bc81b31095427643790a909b20acc00a8179006a427286fc5ab2349432e47987a10cfd42a64378179006a005427481b715bd212e240884a95bf3c14033829115bd3e4e4db815090df209c36881791ec2080c7c987eb027a0d5c78583090b660dd4196886f00d6136407580e3057e0b6407f827d032a222436f915b219521be7c988270fd61fa41bf870b002a0a44033927b10dd3e4e1018f6102f200d400a8f9300d6136407582af213b42744db890ca13b00541c2870b1fba3e44146800721013e4e00a8cc31f2621ba840c4bb0399419e36892b290df0054148886e90971e844258c0e9ebf19647584c09827a0c22425c0150faa09e423f85111811209e425801502f20c7441380350b621364787c6c509de0a5c787849e94a316cc416c8630bf9022614b81b70062022404380ed0016001c41680e6904f212c26c884b1ebe1b2400a925d116e04340bc831d036e294456188270522117c50a89f9078129460db85b1021a0c74833845f14a1419e0db81f90522039c157870b00ce0a247f9cb0113b53d7e4258179002a0c7401a86c90b6212ec24e8a15134e266c26c803509d206dc1488f5e9f4b12ec24e4f39836e0552531c03113e627d44dd89a302b2002c03f487189764342437c01502f206dc018806709d2021a425c179002a0c740d9887108ba00d436485b110de22f479c8fa514c60e0c42589e69f4b0054149886e955b18c40ed486f9e722ab41d1886f1dde488a437c01510e22ab41c18f3902f216c401a845d03660c7443789e7116e488488a925f01da271a4f3c6c9077627cc4718a850a2e202c40687d90fb6218c37490db13cd2ab679c81790b621b2400a887108ba0c7436f8fa51dde0acc27d85950b2e195c3cd8f2911e622dc4ac8aa9155a1e0454287650d3e202a7d2c179002a21c422e81b3063a294279cc179006a16c400a81b3063a1b2425d8f1f893a368650a899b02a92ff61c180671fe5298e383817903660f044fa89f714c6273c397872909c21e6c2cb859301da195c1124bdf9e521d22580c9bb02a929467828383052203f67c880fc938f0e0c0338291131b01fc93283b692b711745fe8c09169e0b8c1b9847c90e300540bc81b3063a00d436485b102aa26f44dd854b13e6127c28b849d09c212ec61784ef0522483445b8a50877f0efc84082fc807f0dd41a14015802a042401f93108c770b0c0278fa48ad300d425e8f1e888f1c1c47992e8885723cc36f9188807f00fc215801502123f040bc8f61027a436c186830906fe0e541c983cd0796111c438806b1dde02ac07184f309f208142b44447802a042401f84d9088e18ea413c1790b6200d428b849f0d0648f201fc109007e10ac1d186e90e1e414c4888917124200547e0813d21b60c341848393079e0f2c3a784f70ad3188c2e18a40807f0054826803f002a0acc385842b02123f040bc80350d9216c47b0813d21b60c34184837f072a0f3c1e583c3104e15a40fa84d902f616cc2e0892790d649422b4c8f31ec216c423085690b6605ec10289251c19209e794816b0e9e019c270828d0c82127a2b4c8f308c215a42e085c5124a0daa2b4c5b11c0510ae00a8109262210ac00a8179021212ec01a86c90b6212745058f910ad218ee7e0813d21b6136480b830c8ad310ac00a81090ad216cc7b0813d21b618ea2b4c179002a04241ee922109761b2401a85b1093a282451a842b1ec204f486d81f502f6170432c85de8857042400a9311002a05e408483dd0dd212ec7e080350d9216c424e8a0911c628d4530842b0e12486c48285690b6648fa2b4c6e917f64c72215c179002a00fc08483dd097616c47e0922108c204f486d830d06120f0c6f043dd89761b7c28893110663411401a86c90b62434424e8a15027a436c4cd90de821315a4084833107ba043484e43dd866200542158179131a209c198c01508561b1c3708179260a282c7c88a110fb21f6c1948331027a136480b8a16866315a4370842b0d8e00540bc9305141628443ed88cf06521f6419885b512b50cc600a86e108561b1c0bc9305141628443ed83290fb204f450b837f06123d841ee806b1f22139c25d8709208a271c003828d055e03940758177164638b404a804c821315a42158015208a00fc0bc88f706622c042da8811027a249c3f58329119e221c1848a1717be0dfc35486d50d9e05b4438804d021212b2580c03f085615a447b8331002a2c04343810d0b361e6c49387eb0652233c1a0838f14da290c41c886310392c0601f842b0ad223dc198801502f2249c4c6c7eb06523d8409e8309142e0dfc438896b80d63bbc0b680e292b7221c40e4927807e10ac2b488f70662) (q (ReplayFast.packedGroup 6 0xad45bb813d06ae2e8c034870b197603040768d7f097613ec2ca85970d061e6c0d9876714da29ac4dd8f670cce0a241bf83a9061a05542d887ea9aff01a401a8519008a3c540e78a190fd63d9c37787e8997700540eb8b7700d205e401a8ba306ae04f415a8519008a1b7c4d689ab1f123f147b38a73096632ec25d92d89977146436f870b0cce1db41bf88ed232d2e8e28c80450dbe12f49038f150fd628643f48f67203d2dde00a824902f20c4c1c28cbb0312005428c824903ae0ad41c28179062632ec6bf8b77006a011436f80f309f6165c3cd8069025a48f42eb8a6b13d21d9c34f82fc96ef2e8c5bb8b89097610bc92f8b9308c646226bfc179025a00d400a804501da35fa65dc12d0a32011436f84bd22823c5434c8a191f320bf2124c0150a321b7c0bc82b5197642840f39259027a4b1c0d0879d0491496636f80450a321b1c8a082b5006a01a409687070dbe48f40068a1914d628b425b87670fbe16cc3ce825b86c6096a8a0c035097a16ac86850a19976005415a8179006a146402286df00d249644ae813d07164b1c3ec91410d92073c25d870b1e36497c53590a0a4b300540eb82a500d232ec15a8179006a146402286df025a48f44c38a1914d626dc25984bb097a497c27d859701561e6c0d6876911da324265dc01502f203b465d48f18d6a1ab41b185c111e142160968035210932ee01a8519008a32ec005812b025a4b1c3649258a31312f40c441d783ae005428c91410311075e00a851902f206c4077925d169e2e8c0eb84bb2311497600a80ef02f206c401a8125239a462692e9189027a4b1a8c4c01502f214648a080452311497600a80ef02f214648a08065008a1b2492c9189825a462292cc6df12ba1f6465c514182f212f48a052498fba3b2a91ec12d145d48964d68fc5096d488e1388194a4273e448f5c70700d20ad41498288a3af06cc0a98155121a04ac1878357061134f661e80b71a7947360328291262626028e3c8690cba118c2f0822513a228f226ac2a509a940760328707056a40728d2c4e1015505067e08140a31300540328179006a0ad4385813111ae29b451f879b0dbe1d9a8b2c32907dd456e43b85fc9303019415a8980a1570ad414990aaa28316ac71c5119836603cc5a7511586ea0d1a865c30f063a4462855c79f0e0e145403482891f223d9c52e8a6b0ece1a54273872aa153261c4db509d80d20302798c349061938a600689de9aff01a446b4cbb80d232ea651c29100fd235e060898f13590226032828f22c900560bc80151096022204cd241260902260488827002a05e4044806b01320a4c7b084d925960e0c22e86c719463bbc07280cf13b63e4447189ef0ad2256c46b87eb027a1692651c08909b200540358099259611741c18f6101220a4c0bc9305141628547c889d1019e039407580ed03c60872067c2af21550266044806b012200540bc8f6109b2026477780e501c607f406784e10b2e165416d8aad0156029c01d82a8819f02240358f6101323bbc07280910d8e136465186df019e005204cc0891ec201ac04c80e5055e35fa04cc09109ce022428884bb182a02647144d7f8122079c0bc4ca381123d84048806b02f230bc10180eb055e079a1b7c7eb19460c241b7827d0daa094255fcee904bf475c22340cf855e11741498d7f019e098412f826305522afa6bfc2af05260b2406782d705aa014a60cc2931dea0acc7b38a6b14752f6e471930496971fac1864089812200540bc808909de0e0c14b8915806249f2044c089002a024414b81790062209c16282030e12019c3df80e717b6277a044c09109de24540444abf88fa014a4e3c429084e0d241bf830c92b70c4c1c083b681130244383801502f2209c10187bf13be26942778088922b00540bc803115bd0e2607680f51afd024600a8179012206dc48a409181220e2491249158122005448a895b08ba117c92e495b802a0e2448a838301220e8c148806702f200c441386d112b603b42cb84e1010e26744d18f911f6a27d49448b4b076e0ef43f5830f257d256e03380310da2256a48ac09107120e8c00a870f05223d8403381790062248441391eb058a4a14101879501d6039c48a891d004201c4076810d21c201fc83889a10cba16ac25e85b5146e177a1c4c091104e00540bc86df071206b40db81b300d63bbc27d925d0b2e029c3cd800f095a1c2c07281e303f20abc22f88f3061619fa1c4c6df0122209c00a81791ec20e240358eef09f630bc26c80e3094a165c2ca82b308ba07f43cd87c71e522ab44798483138e2afc3f28ef90e1619fa5a5c12d07024c7a4e3c8f708ba120c0cb8c12871305e40188f610dbe024441380150e160a4403389c704061efc4ed89df146e269403f808701da138407380e30b2e165415780210f363ca432b8d7911da26242d983890b811efe0338291197e1efc145404f809e0b224e3c2b302f200c414880671e0a2b7c4ef84e1134a01fc07685970f363ca44798d78812300540bc8091109706dc0d984d881230054048884b0706209c0bc89c708ba117c26c92210e6200c414880670dc21384043899d1f222a3414582850d3e10242008811107d271e00a884b070605e401a84bb138e136414884e900ce021c798899d1f2241e24e3c091097600544258383104e1b440bc89c7213a1cc43d788cb1ec6) (ReplayFast.packedGroup 6 0x1d6e340815f0dbe1c1c3cf875a8e371b7c383879f0e361d6e15987668e372f6c536466187fe060a204c79f0e0e102403584e70aca03b428dc0390d8a1c9c39588bd051e3c84052440981ea4d421ffc319025a4d6c4f585d90b6200d40ab42238d0a1a040af81250cae08360f280f3044627244d4911a82bf17dc0af8680824b17dc340812502bf142c2898014824b1a1422e85f70d02057c78c8125041a139c2d884bb1c55085e03681c3210600ac0208b56841b0494342845d02be3c642fb866d0d0219dc097c4ff0b62187c26b801503ca076463a4125824a1a1422e815f1e32258c2fb86810cee195c097820d09ae13fa106c45d1e4200e427383ff042e083420482b1018a26a451284bb0ac10ffe22e8c1f08160ffc5ee8c01034a0f4c84141258d0a11740af8f1912c617dc33686810cee146c0c184eb01ea117422d80310cc21c6c092875b01a2034c5eb83e9052a49f41fe8c308eb713ac5a68bb707aa0fa41ff829516c1049607a81e5024a2d647ac819f16991c6e07a8015024a2eb2330c0f50a0a187c26b8075002a04945a7451b8d0a11740af8f190d8a17dc10681b1025e1a04275868501ea140c330840989762e840688c6682bf1a142fb866d0d0219dc32b897702be209c293851b26be1b14275850509761d6c71a871b08114d863708a10a6bf03d441385270e1e1ebc9aa85010e91146e32b86850d0219b42fb897702be4d7c22d87af26c21b8422e82a50e9e13847b186ab0d5212ec0358f6126c6282c50a8a091fba266c51384b30a364d4c00480010b62085c0a953638d9243ac24b53618a6624144be535f8cae1a14340866d0bee25dc0af88270a4e19dc38484098d8a12ec27384ff08121f6c94fc6e124ba4a7c53e440988b614cc482897d1c6e1dfc2048d24a6bb27b41c3821ea6b70e1c9a6c7dd043f0c649ab415f88ba116c07981e5008a057c15880c5135a26ac4d490351ece27245128b5726a64d3410f83f0a6b31b847d05357825a0bf29a6c45d08b6217c9a68319061e3c841fa53538f5e1d3c25d84e10ac14d361bf885f0fba0bf48d5c12d03052d5e14790610549057e0f280f3024a2d5c0ec819f0c3e14b40af81b1169d2d5e25d8b56843f06b410f451b8072146a4bbc5f726a6195c34286810cda46ac035882708ba1b7c29584db09ae4d5c1528a3109761b2405685b10e9e1d44869897712d216cc7268e5110564d329abc6df08ba4d64076872d17b629b49ab53598dbe4d6c9ac8ff6a6b7102451d935994e6424c9a851ab904e03d436f852b09b6135c8d5879f09d61594512878126af28ec2048ff6a3571b7c9aa87490ea216843cd828f08120ffc38591ab0ecd4d5636084bb09d21ea493945a18e921d443cd828f056616829a9c68508ba1a042978cbaa6a31e7c2738564a69f3c644b2534d8d461a9c42b534b800e09629a4c7ef0c454d1e3628a1aa04f409c8ec847ca68b11740d9895aa1f71a8c87d534386521fac40e40298d6a00a489045a38b46171c3f250398b5600d481c849881b71ae406d473790421cdc35f4cbd848632f29a0c479047d4cfe7de90470ed9142614a84eb24f9140e284860b0a054cf651b85e4a677181c30884fea0bb177482e8498a673019c3858fb904b2114c22b837f266f0abc1464f8b80d21c2c7c5828ca4731b1491c533580ca4cce018923c8897112c2fd53318c6e237a892c7b30e1e142c2899124a1f31ecc38786e9123243e2997c7db11ee20d2103c8631046081c46788690fc94cb62358452a6570a3c14250c9a1920552994ca450ecd4c9e387879b06814c9696f88af8a2601144575323932e2a2298ec0691f160a122d7c1c90b5d4c660d681b30b5d4c5e7c88aa4a6130a4c22e83b8a5f71b8450d52e98d7e418438752e78dd242c296ec28f039a28647b38ef4a5b3187c29652bf91d63eca959c6a70d464c72955c2b12541454e22e9152a0c31c24158806920c23df2950c06905114a4e37487010dfe216c829509d856a427293fceef01c50d4e1a9890910fe2162237c35108de115a93bc5b524ed49ee1a48456a0a31ec42368f1920a1492e92589c0a4ef1b7c78a84af24cb142c2888c2ea4bf1b8478b84af0a164b2a92ec6e1144549660d68154a4573f1453682b523d71c2c3b648558e0e215211bca250f0208da8cbc6df1e2a3eae7d5876ca297146478a8fab0ed1428636e87df24d90cde47583370c2a48aa048c1d705a2024280fc26504ce133a79dc8c925cd3ad6030827c9c771c3c8294d7f9e26282c7c887e500ce1c245bb828b06760dfc50e8137142d2dde65f8eb4947f005403281790062146402281d7056e04b491e88d714d62ddc51f42d185a209841664cbb802a01140bc8cbb006a12ec1ee8f15025a28640348a2e9977005428c81d7056e32ec6bf914a9b9b019479d4d7f9f1229cc71d4cbb802a075c2da92df1f8a29b471d4b778f361da2124c27d12560c7c18441d7802a05e436f80450a3209240eb86c722822ddc5d1c7070a32011436f82b5052647ac4ed8f911ece3f147658a5d14d612dc859876d0b6620c479a4b7782f200540eb85950dbe011428c86c7228209240c486df0d8e45043838035036642145bb8a1914d612dc2d98dcd0e0e1e74409876306c621dc96e4b77937224322cac4bb260a0ea68668f1483af09240eb8179006a005428c80450dbe))) (q (q (ReplayFast.packedGroup 6 0x1144ae846103ca0ac460a89c713fe280447189af149e031c05e84b90a164a5260ac8eb11de170491f4c01825a0c643ee8bdd90162f6e03490b689ff00a427f8647175a14b227fc6570052060c28984bb0ebe1c3c0228b4f0bee062427f8c690c961a3c318862d182a38e40d985b1099113fe0c480f30cae00a40c1851309761d7c3878045169e17dc0f285ed0bf2063471c8b59244e16c427f84e109912eb630590fe97431f6c45a4b61a1b63f049734a4f806a293a3afd3050ebe3f9a046c58d0af602325acc9191e550e661ab8398969f144c25d84e901e215845128a291fba238c5a6c4b30d2a49ca581c03500d2175a54fc2b10851293e3648a4e94f300d40064965915a22cc45b83a309f625924cac2d709091a0633a866b0dd2291c42b885b1f821fbc461868112eb05e42b6857b153d230e2b9858b20a51d762898f570abe1a6c3ae48ab90ee3b7242ec3872175209e27380290f46195c25d90dd1fce1a6c5148a2711c629a47bc8727243622b445c88770fca0cec40e47f1851e01a415282b10706329239ac4f50c451a1648c86e9131617ac3f846818fba0c642d880350f720d248844677806a1b242d8849d10ba285212dc069130d01062138349257d00a6020815f04b6060c01486810d0a195c33b8735025a011407987af0e1e144c41381b100624d54032928d08f5209e28987df025a4b5c50c8fdd1f3228948c58f19054a4d4a39ac0290cee011434086850306010432b851306ae03cc3d8806925ae288482c89d1017e03040f182af08ae116c23681b3044919de014825b03060104340868508de19b62f68f0a88df0b143d8812d0fbe11bc10188c30692115c22c846d06fe42ba237c7b10f5e0b14365866d00d61c3c3d887af058a1e4437286eb0d96080c23791c501fe040c524827d17ca3d8c01d82510686232a336c9e913461c3c07a81b10062019c23d425b8306010401487b10cda1a0433b85ed0e6a0b142fb80150a4e096c3708f6104063c2c3ef8827106222ac09d817b06921ea4461c12d05f60bfc189837f08da1152455c12d0f62440431188bf0e2a230c455831306fe0bf4384896d93d2258e36386a0906304fc83848278d8a04b416287b10e121a844f4918b138211b493d425b808217b412d47a9a60e27a23d3ce8113551cd62f680410d021cd47ee84bb1e2e096a39ac6810e6a060a365c6a30d951cd650593048d971a943c846c3836200c48b644ff89763f6496b44e5869205ea18dc4e100d628c2014c1830052010434081bf806a16c436481bf14163e920dfc09b02bf14cc91a409b8d9246f2014c6810d0a195c014851109761d6c5128fdd039a001c11181828053060c34084bb0dbe221c020866d0d0a19dc32b815f0da2232c4118f43061e1ad43ec87eb025a00a43cd81bf09c213240d9918b13d227ac38586a10bb2124c0aa4029910e1b444658f430d6a43ec2888d8b0e9613d405182a5013602842959119005106fe09686df0a22195c7ab855f000e011451282031f223ed40df82fb05fa462c3a5834906fe11b44b4845282bf12ec28884e7260a1e7c39a404182be0102097c5f7002903de46793428083010425d868080873e644fe84248083060c34086850cae010c079804109ce1ea47bc404180861a0402088870da2232c7a188230fb21f943f5830f025a0d2c17d804793d23d1c96b40438082221c09786d11196010c0238f4310461f643f5830f025a0d2c17d89e9148a43ba023c041025e232c368888723fd010e020812f11961b44443866d0d021a1433b865723fe1cc427086d111963d8c01a804314323f745048a2509321d6c98a90df09ea0284014cf610051010e37086d111963d8c147873109c200d402184b30012001c0238223054a11741c181b309ca158407b84ff0abe0c6c24d44ff941628547da89f90e3a46cc1db431b8d2e1b2c361828b0f4e3e4453c89ef132a0c6c1db44e5944a28a47c888e305161a5c24d422389ca45ac3ad412f8082221c34086850cee195c36384e71ef2282c5048fdd144e1d6c2b0855f00d603b43cf81251e9e1b8425784b3001204bc22e88cf25f64d0a097cf6113f61b1c097802701ca12941578a1114361f64418813d138d04be27380150a4e13fc6ee8e3312da20ac71b41258b6612bc37085c0808319b434086850cee195c2fb812502be088c02081830d9216c401a84bb093a2824513875b104e258c4ba812f1c5525d636485b1006a127450a89f912ea25dc7b18be5115a0e0c0d9831d077525de14782a5070606cc18e83b692eb1b242d88035093a282c7da8fdd0d461a9c35486ab0d9a1b4c7b092b30dc23c24259804d001200dc38e91af1bc211dc124892b0586095a4b1c68109ce15543d78e4a904f12ec36485b1006a12745048a270eb628544fc85670ac21e6c27084e7269e0e0c0d9831d076e0eec14788ad26a51d6e07a84e90ac119861e2874a881304dc822803916060132020c5f70446209c0af81250cda1a0434286570cc210243ad896312f225d429584bb0912135c26d84dd0e921d3c02080f526a901065188a5b00824b724b1c52b0976122426b84dd1bba13a41598a5b01ba344a3adc6810cda17dc0af82230cc2209c295861d0dbe16c425d833111ee24a4728471b8d9216c401a8fa48813195c342868102be088c38d875b14e629ac8498a690811) (ReplayFast.packedGroup 6 0x3e649ad81828b0f0c5479b44ff8e12486a0f5c08f03064d6c4f4854b0e36023c0c1935b13d2152c0f58f9913fa17040088f61070e01ac01486831dde14943408461094a039447582af084d07ae00885f5002a078638d8524813b1aec35e408f830600441c3806b005204b4047870f013a0d2c477931f1f323d844fe81eb09fe07843418eef0a4a1184252804289ff00a4477860d0c1e19e4318862d12460e9460281b3099107ae00880290c9614a433780eb08c2270a0f0d0ff0051027604785c103c217dc04e41e18dd21f9443b85c110ae1924008806b0cea3bbc292817702e9027600880150c8e21dc3f2801d0dd21c3c035802910ae1e343bd912b0d1e040411880e0811f00447b0808f025a0e1c04e81e10022040403586e90fca21dc0fa84d90b82442c070409d811e04b41c3809d03c31ea498f4147804e03aa04ec12d00521ba42e087e510ee215c90286490d1e18bc0f54043869623bc021931e811f04b4008806b0cd619d4777852502ee1b1c97d81748023060c0478147002204b40228edc8023051c27f86830052023c230809d02ee004400d86750cd6060c32b81e10e120a4c0f6822507260e5431185bb1da5089650b832912ca2aaa0f0c1e508c20ac438492ab03da3d9c4fe89c711de1ba460a414789fe1a0c014808f08c20274008805103063004152829d036612041588383058e2fc45f38cfc811f0274008801b09fe060c014814706ae023c3f58965203216c43648c750e120784600408f828e1fa41cb808e83db1fac4b286c50b6233820f0c0110036051c1cc809d09fe19d4014870f09f60e8c152808f072e1fa435387eb11ba1d22047c4ff028e004400d8399013a05dc33a866b011e188a0a3c09d16b23c24600409d89fe1a0c0c181b10052195c022809d03c2118c0778065044a00c40f6409d81de0272008c4ff0d06060c02280290cae004407781b1028e027604e89c913520ac4962414789fe1a0c0c18011036203bc01880650052195c0f0814703db27344d18ca283c3078414784ff0d06060c0d880ef00620114014859103da1c3c1d1812d208a0e344ae83050d4e0f8c1eb83e50e92161c5a88b5312922d220f0c5910e1e07822c8c4ff0d06060c0d880ef0062019402284ed052a04ac096807f258e1a144ce82218fb61b149b041e189fe1a0c0c181b101de00c40328045074607844ce8987025604b496383570d0a25743ed90190d4e1d343a584e1115a16c493741e18062020423d84e10d821a9c368874f12ba0c643ee85b1115a42e20a3c1b103c1027623081e50441004627f86750cd630c48578177013a01a4008409d827a0e64050862300da07fc1cb8147013a06aa0bbc4f30a3a1c5c9194147827a4114036839700561aec3f440a1827a023e2dd8a408023060c27f90af006a04f48228c310d0600a423081e50022138427d80a1011e1b1c01586b10d76305415889c713fe28044719023093e024e2d8905a802313fc34181e5005211840c190af006a04f4618828f0cd601142c8803b006e024c04e85f700220764158817716ae0a9414c850b0d8e1c242cb81470f361edc886892b11662d2a0a3c85f07960f144ed8c4b17b2051c4c7417788c22b12008cc31013a004427f868303ca00a423090af027a060c0bb81ab07262b160d9848117b105de31084ff215e04f433581830052069c56285eb0b8205dc4778923061a1fac2d888651d6d2b16618803b09fe42bc09e866b0d06060c014818d02da3f645268fc10fd60d1c477892312ca16c41f28eb88b2317dc27f868303ca00a423090af027a411461886750cd6060c2c881d9158a00ac0378ac712ca16c463f8c5b09020f7a563c13d10623d5c38783a323aa11222c8c13d208a01b401586b10d6e1aec2c88ac5958e2b242468ac48b2301b409e819f034e029c18685910af6436c0589052a15f30c40c18045025a3c248578edd9dba277c83e50af98622d64784c183025a0a3c27f8683008a00a4152806908c606cc1c2831314f227dc1db4b59830601143848f090b8217e45ac4f57906244847d28623073211840f2905b056223bc7b389fd138d30c660084ff0cea1a0c0c1802918623d5c09e87eb215e4b1c3f48293036622e4900839703b62faa857cc311eae3e943f58c0109fe19ac3418029215e17b47ec50af91de0794230813d06922a7c838ca012046416a7ecc13d02f645541864fa58fd6170443b90db25cd3d5e0c18c0109fe00d43638e390d0600a423081e513b30e1c09687091eae1b843ef89d89eaf011437485c110ee1f9442b8aef11d62a7c4ff8069131d38e60228e390e123c2609686c71b163b760348a789c73170443b8b589b171b843ef8a2c9863300427f8183008a00a44b286c518622f763ee8319025a00d42d88bdc986300a427f8965180219d433586830306011432b80350b621b14618870919c2257415884610d8a1c24670895d03ca01a4555885f072a0e4c4ed89df11be07644718f8918c6127c05e83c723e933863ec8fc110ca329692e8a8110052aae09e895d061a436c370886522e223bc555895698eb1f647e0880b18d349745404c318b6223841498ce0980313fc33a868303060114014870f09f60e8c01a874d0e9e1b0435186a70da222b42d88c0118d201a46184c698b6222b401a84630366237418e89e711460e0c3f44c31827a)) (q (ReplayFast.packedGroup 6 0x2dec5bf89410bf22df21b6c0110322216c04786750d0600a43c283df06da077407781b5168d216e2bf856d03ad1e1601480110cea06443478b5f16ea1e1446e83e1168e01f40554785913a228c5c084590e4b23b41b1468f811e1a0c33a80ef01560f840ed818286db0a9446e8edb113a228c1b684588b17162c2bc81d68323023c33a866b0d06004401482b703ca1c943478197124a22a430c861d0c421fb40ec87850902064461b8387201616c461e478583b2079423082b705a230e2392c08f0d060794014846100220adc33585f90d1e065c49287e50b821874310889d03b243ec85885190a6a0d5461d899518b11a3e2fc802900221a0c047868f0e4a17040b687b88e4b023c341802900221a3c2fc88f308c21c9471285ed02da384c4178d9e8e4b023c341802900221a3c2fc88f3056e06446b385ed02da35544178cfa8d1f07944798461056e31946248191932a0b5c13182ce825f0e1c194408f9582023c0978877138624b400886df0cea19ac01485c110621a3c0c880730f091a3e53b885a83231a3c28f850b025e20c404785c11ec200a40088ac10d0611844e189c9125a1b7c33a866b0cae1c94368874d0d7a07f40c880e105aa0fda392c8f30f3a215453587811ece2aa44ac88b926221c947428925115243a2392c7070e4a0e1c15982868d1f04bc418808f0b823d840148011158223cc341846110ee1f944e489c3125a1b7c335865701ca038c25282af03fa1a3c3ce844714ea1e045018aa9085225641a488ad21f642c2560c08f025e21dc4e186750cd617044c488f10d0a008428f84de955706b438388b90d8e3ba452e8a6713f20f0456083bd05ea43b2520c379090d28ae6f885f71c0e12346f349c98b1a15ec00a49c38afe15b400a492d8b1615e400a48a787b60f2450b488198aa315c2468c5a90c322a44924827861e0c7418c8fe48fff118c45b83bc8f53006c8c6466d8bda19b2097c08f002200a42e0812f11d623cc1b1866d8bf21ee2097c66d0a1604ba336c66d025d1d7e44e89248cdb023c2e08f6100221b7c33a866b0d0600a428f85790ada19b4431868508c21d7c3d487b902f62494454889d03c6037c3f6830d05661c2c3ff83871282343a3d4c08f21b60d2433586750b82147c33688630d0a004436f917b1382060a3afc66b0cea023c2e08011005204cc09d813f0c4605a43f687b92162229c44e86a30e9216c4459879d1d651a164c48363027604fc3dc89130c4519b62b685790a3e023c2e086750cd61a0c3368989030604ec09f86230bf216c44898eb68cdb004436f80290cae11843368f0114d61e047b38aa912ae22b445b874f051e0a9403382b31fe919b64598855155e255a047c011005223b42fb80150ada023c34288650cda065c2fc8eb71cd2123474346858d0a28044de85f7002a15b404787eb0af615e428f8011005223b436e86750cd61a0c7b0813d106219b40cb84610ebe1e1407081e30566271a3c2c06b00e2494c35e475f88c21fac157920b061e0c8c1978329132a06cc6fa8ded091a0552342c08f0bee00542858011005223b436e8a451e0219b2047c5f7002a15ec2b685790a3e142c008802911da1b7433a866b1ec2023c41888130d0a1af454a807103fa291407082af23d51a16008802911da17dc00a808f0fbe15b42bc851f0a161b74335868310261a1441b8863030600d47b48a2b11911af6368862323aa1c443a446859ec20d241a582030bda0646418817b0bf204ec342408f802200a43ef86dd10ca060c18c86c90b6220248d88a808023004404781908d1f2484342d1d51ed119be25c8014811f023c33746818fbe23bc1c39024811f0624285808f0cae060c03384bb044519e625d88608cdf004409744098c5a14120fcc1f9231d0b0e25d875e83d71f7c432895f03050646292812e811f17dc0478191002200a400a850b0a4a191c347862f0c6218b425d81eb0d0a19bc33c846105861c6c5058a151fba27e4092897701563d8409e90db01a205ea161c46100d600e48628a6f08123b6c84141eb8022005429280290322191c34784bb0c5a18c4317850b011e195c37082c303d61c3c3f586d12256132441091a90f66118c19784870366301a047c191002200a432b808f0bee005428585250c8e12ec347860d0c1e18bc318862d0cf21b8416181830e1e13240d9838505d62ffa33cc8770fca19bc8ed408f811e0044035867900324b2a33cc6790fba0644008806b00520054292864709761a3c317862d0d0222dc1528a310e9e0c642d8877b11f624b47284681a1d6393a33cc191002200a445985f7002a1494323868f0c5e18b425d9242832317dc0c8426b84d609e413b82711f820d3c973419183260642337c6c7104d0b0e3d184bb21b906460088191020201ac7b0825183ea03820c8c011002a1a0c01482c50f1a1dfc3c2878b011e41140c888ef03d61fac25d8b2b1cce1afc3d186d083230044162808f002a1e2c3c2878d057a0b0c28581910d0600a432b8fc10cde215c25d81251fba28947f3922d04fa292401d86d304a23c9c195832d0b622c7a337c68310ee220413e866f0d8a209a337c683031e1b4c25d85b1163e3c9a2fac0a51f621f5c52445bb89721646285801483d700a44328011030616c42fb85f91c9a005425d8524811f00a404787dd03d61b841a588b5151e) (ReplayFast.packedGroup 6 0x28d450a89a70fb616d443383b48fcf1fcc50b47bb8066127450a89a700223ccc043807f0746138407687548f0b0dfc21d43b58f0a200c40480ed07660ed403f478590ce1f6c2d485dd24ea48e432b84e107461662392c033008a144c25d84e91b9a26b44718fc509361a54259471d898a1c0a2bbc6e90f5e15da347c6ff0f251a0e0198f0e8ceb1ba448287bb0f2119b61578709254119ae25c84e118a1190625e82088bf316a440145f78a4a2b0a2f6c4bd20d117ae27c86228b4f05e437f90528b1712e425f852502f115ce25c8486873b13842cc439b873618841ce44dd82f212e41498709257a35fa243cf130c82405a21fc37f20520e3221dc1370fd60cbc50b4439946616a42f1443780d226449924435916e200c11387db131510c601a85d6885f01a48c2442d91d63caa1efca090e35023e385908480fb026c50540298dfe1f52008c08f0bee00543238011005201f45d6852a80ab015402f80e4859704b438e42558002418a0c8c5b111ba3542047c07d0976023a059c74d0e9e2374368408f80d2004403e85150052195c04787a10ace03c4079855f09c203b40598239015502ce00882b5051e1c2c14489db1f8a3c52047c011144a3f7478a40898f423a848618d4680fb17dc008819110b6162c047866b0d0602cc03e808900fa02cc008819103ae095442d858b011e19d433586c10d4e1b4416582a50156070c790870b015606b436f8535210a137441280a88597023c03e86d10d4e1b04059801103221a0c03280ef12ba1b7c3ee8cb88113075c04482a505961d32044c0ef00660b2c3a6808906db06c40c142cb8e2614d203ec0110322095403e885b0b1600a43ce82cb1bce37c42468e06859700440c880290f3a1a0c04782cb0d8e0ad438381d70a16162c10883df085a123463e836d1a9910b6008819110b6162c639836d1a710f7e00881910b1600a43ce8683011e0b2c10886c7056a1c1c0eb850b18e234b41b6c44d002200a42f685f902da19b436e88ed1d9a1f9c75e42cb802200a43ce819104aa216c2c58bab176612345e040b38022064412a807d10b6162c341802908c602cc3ce8a2a8167064405982cb06c619b2165c0b300221a0c01484630322095403e885b11da37d40a0cded091a3832059c08f0022064442d858b0cea19ac01480b30dba247c30c861d0c42227435e874f0d921f6c90c40b386da23ac341808f0596004415a802908c6064412a807d10b6162c0c18881016605042d886d111e21c2c3478f6d0e9905060d98d19181611145568db9070a05021b6c011011e1a0c15a802908c6064412a807d10b611346898d15091a3462165c6830052118c008819104aa01f442d8b91171e12345ca42558b1a15ec0eb407d80520044341808f0322162c42d8255087610fc165807d086219d415a836d0d5e1ad435386bb085e1f9482088ed070a34421b6c011011e0b2c15a80290d0606442c5885b04aa10ec21f807d08620db44768d11070a1fa21b6c437087e17043dc8fb311061a8c3568edb0e9901f61b6842d07c20f7c05580ef056a02ac5a38b5f00fa2dd2216c74f054a0ad40778b7f125e2e021b6c36d0e9e0a9415a80ef16f50db61f083df015603bc5d98b5100fa2daa165c011011e0ad400880290f3a064412a8437087e10ec2c58d6311da19b212ac0110322216c2c5808f0d0600a41b682af087a10d416b842d04aa1c1c36288b30f3a290403485a7221a0a3c0558f2107c20f647678d8d11da209a12ac36d05ae00440478255059510be35387490e9a227c46e83de84ab10b41b682d7032210d421e801110b6162c341802904ce098c12a8487087210bc353874907be1d32217c02906da0b5c3418263090e0954133842d032210d421e801110b6162c047842f10b223b44328bd5191a03bc10582a518560f843a74439811e19ac00880290d6a1c4c217885911da21945ea8c8d016e14d4752442f805217ac4498fb2885b0db416b81910022216c2c5808f0d0600a421686d10596098c24388c91eaa11241eb86b5104110b60c8836d085e10d421e82af0022064436380290f3a023c28c86df22461f643f4881310ee447a1b6c0110322216c2c5808f00520ad41b6879d16f6310c69c908b0ae634b42468d4c86db004404782b506da064442d858b0d0600a4216878508721c945c08d1101de0d5c1c291928f0b1b44047806900220ad4385819110b6162c33a866b08b223ac3c2868f05120a3c7aa874f0e9a0e1446286b50e2640c4186468f811e01a400882b513be413c7c48a7512b21a3c28c8a77808a03024acc08f0022222e03482b50a320114063468f856a1c2c05b868e8f0b0ad43858fbd186e2dc482780b714ea1a3e36f876c885b00440c8885b0b16023c33a868300520dfc2168fbd1f2227bc34783c51ea91a3e368868f08921d3c35a8edb06e6222c40d468f86fe116c45688c512b21a3c1de82910156068c0ed82eb22991a3e0d681b501550db6008808f056a00440c8885b0b16023c33a866b0d0600a41b686210c36187c347878501de3d0453b874f054a16c445b8d5094ef22cc3ce8d608d1f188446e83e107be02ac077818303622d1a1b6c029002206442c5885b06da22cc3ce8b7b1ac21a3c47083de86db023c3418029002206442c5885b06da1d3c3c280ef054a25661bc8eda8f0b00440c8858b0052)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f4e44e88e50c0e248a3e8cfc10f3f10fc18645d38c0e182c296459586b60d941b082b122d241f409689df1f12144c2b1c0c502f907e6344801083cf0afc12b40f98b2a142c0fc879f0dbe14bc25f80f901da139c2b18a25144e3f744cf84b30002001c0f391450201079e0fc86df0b2a142c25f80f901da1e7c0f3852f09ce158c5128fdd095e16d42d987811fee28ec06885d30cb61f4c29586471cb631bc173841f0fa21bf427140f98ba607e425f859503ce25e407c865b0fa614ac329864718de2ea41088de48fa707e432d859503ce184430584d70d16139c71745d383f212fc2ca8b2f0fa503e62ca8b750ba6195c32389690a56135c5ce81f9097e165429786df0a161e7c273855f144a07d47ee80f91729174e0fc84bf0b2a14bc36f850b03ce2eac29584d700e62eb42738e2f0ba612bc7e28a6d1ec207d41af8a3a8ba716d42e988731c652eb62ca84d717392eae2ca864d0ca2194c99d8b95173b07e425f81e702fa139c2d68e2a972b07e425f81e709ce377471b8c671c5a102c2da887309c52dd60fc84bf0b2a079c3cf8bab16ea396c2a98e3109ae14ac30386130c9a194432985051caa260c7f1823f0b6a21cc47381c896eb07e425f859503ce1e7c323852b09ae2e524bcc1f9097e16540f3879f16ea191c295860b09ae1a244bc8b9589ce38c25bac1f9097e2dd43e98473183211e23e9c1f903ce1e7c3e986591cb52dd60fc84bf0b2a14bc0f3879f0cb62c9c5928e5b17520b943e880f504f609e40ca90d696b307249a04b57861e125a5a9cccf0ab22daa5a8c4e71cf12d2e90f89e896930dfc5a3c2b51f152b0627384c31c6129962858f7c9447130c7bc459583ce165400a488d9f82436c09e885f061915960e4823e83f307e40f385650b2b16540bc45658a5e07e2260c0350b620c643ee88b324dd115685581f8885b480c29541f99ec2079c36f80150f3e10b407680d101a6139c51182b3098222347c68067052a079c00a850b0f3e1c1c52e8a6508aa1e047c89093134a3fdc1458565010623ac1bf865f00622ddc0fc488d8982019c14a8a230566079c00a842d09ce034c068850b0f3e1c1c363872b08aa057a260c42d020213040f380110f3e1f4c32f84bb1cb51306216810303ce1b1c51182b3002a139c07686df0a161e7c38384c10e561c9c25d8293115a158c2368a25111a1e044758ff6911b00444bf8fe3111a1f42511c1e7002a10b427380ed0a161e7c51d8a73212612ec2b1451b910e4d0a216c42d055e28ec53688e3260a060a216c42d01c2139c0f380150ca614ac25d84d71a4a0acc10144c189ce1b1c25d84c088ab0a54275870714ba29943c08f91134a40ec86390ef051623ac1bf845508da4744239442d80d61e7c1d6c6c71f1a2984471927283cf10b425c879f0e0e144451186c709ce476400c8ac11cde140c03584c1075a146c57b81e6898329745308fdd11c645240e643ad80321e7c273851123b22b047378503085a2eec36384cb0022288c38384c10e5622b41d68b47110e26145a4902709b12d260088887130a3a54889821918420f6424b4b478a221e7c0088e950cbe13621d6c8ad00223a541d683af0cbe252c2358dfa875f00444438ac8875b22b400883af075a22e46fd8dd3110e10cc4bd4ac78fba4b02511c5110f3e1b7c38384b9144510b625c879f0e0e10b428a86df14473c547e28a6d201910b651184e101da12e43cf842d14e6424c5a3442d885a0acc51d442d958e2d245128a291fba1e044718b4b00be12e436f851109a612bc7fb92770e0216cc2164b4b8972470a5a4ca2309c203b425c879f168f14442b14ac988da2612563c50314471e7c56384eb14460b7c1738ac4958f139c0818ac10f3e144400c8e6e94472b043cf84eb01da12e438386df0a22158c7378a25144e009c06880d30f0229a43628fa118e634e43b18a230e56107c3ee829707152b1614a8cd6953b2a740084ac18dfe1f42556c29500ce2844987481d8da20ca4899458d9f4e163c0bc4497a29e2072246ce0b1bd6004470c848d1be615bc2b884d71c3e43cc5ce81830b62221c49d81891c4e086410986511822318c31a819f092e01d40ed910103b213ec4ae879d1c71125e0088e190cbe0864608819f0c6a01d427d8497002a14942b7879d1c3d125e00885fb0b0243ca116c22d1bfe2ab428c8917092e07948aa8c62892f08b46ff8513115228ac5608e11092e163470c81890b96382a561d2cd01792b066ff8e11094237aa116caad109236744548651124a1e34690841918c6069c0ec822d092f2e7455688491b3a22a45618497083202dc6908ac11bfd125e4548aad15862e74420884514563844475837f10c62c4c5888c630caa24945628dff094202e42898d21084e1e0c3be89ff13f61afc4718aa90d82255c32b859909c2125c24d85cb237d2b1600c8ac504623862562cdeb1c2217440c44ac3909228ac56181f518c52b0e6ce81e3083234847b0817b0042038c560c651124a1e32556c8a91456248c32886550c9238645568c630cba079400a87fb03052ab64088e109457193c491884692b325645cb8b99128e2e724acc95912a6252c5e74959978a25245e448f19796254c5e8468b8d16004244fc60d0c1e0e92440cf612421216e265865b097e2ea2412c0a50b06420a1dac0330d9212742a58a871412) (q (ReplayFast.packedGroup 6 0x9840c88a4905be0b740788b72832313f40de82b10f66189c0c8829101e22d7a0c8c383056206446858b710aba15542a48a271a022f04681419185620e6c9418301208a1884307861f00da068c0528017007206447e488ef1246144c2968d46832322dc0c8462789fa06f41c1845f05621ecc1718c9519fa0a4494183010c1e189a27ec1bd08be0ac427e82e302320b6416f8291192913f60de845f09fa0b5c16a8abb09f60a440574abb8e1e1ecc1c1845f0e9e1d34368891719560a440558637016622740ce8b0d003230c400849178e9e228c1d0860f016513f60de838308be0ac403487b30e1e09d4139827104c213f41748b7319fa0a3c524839b050a3e444f789171a2a01e41de88ad116e112248bc7b31a3a2b6413a82710e8e1d146909291128e250468d8d1f1132004227ec1bd07060ac43d9848105ba13f41488c930602068c5f0868b836e05f227ec70f09f61d3405586a304762f2a0dec7b3053606f455d84fd09f60464345874e89fb2aec0de870f05361ecc5d682b117fe13f43a7874d11b21b2c32886270d170ba41f080aa8c4f0454171865f08c21a2a27ec70f0f660ac414d8bad15762ffc31381bd09fa2cf4076811505c6300432f84611a46245c345c68b1a352cf6174847503ca197c0798b5516f2072c54e4abb8c4e06f4387829b0f662eb4158827504e20b6416b8b3d002221ac44d8b3f157603cc26a85370b523ada59fcbad10d613ec2d484d508c2382259ec2d90f662cf427d8b0d0b312cf616c870f05361ecc5d68abb01e61354270817d0d9200d42d8849f141228d40c4886b0cb2130c2f34627837a1c3c14d87b3175a09d413888eb11de1ba43c8902b05b20b5c3138a5f157a226c5868b1581e60622586c4fb1739189e387829b0f662eb4008864712f2189c61841bd8e1e0a6c3d98bad0562301416c82d7037a03c455d88eb11de1ba48158abd0022191c344900711b21d3a55ecabd127624f45cb4abd978a24fc5cc4abb85ae0b643d9870f04ea09c45858b1512b223c43c68789167a2f145dd8abd1576254429d8bcd1766224c4208b0c967b09d4138894f12a62adc55c8bc71772224c420853d0d7e1d045d84b1585b209d4138801110d6226c5978bcd0f1a14dc5de853d17692c2e5cf8b990f1a2e4c2a2853d172e2e443f7c537002106f660282d705b21c3c14d87b3175a0ac40198b9b0032142c3c6851d0a421e2c0228b75186200445ce84f7161623c407787ef02422c5458b8e211c3601dc4a38c13037a389a3f7c7ef12a6252c5a28ced1d9e2d0c03b881f0e8230dc61447ef968233a459f8ec300ee25246138ec9037b06f440f87410c461fbc35f4b0b8e1e297c5858933080a24fc49e8dad16763b0459e8843161b1d0435f4b0b80661c3c5d6812116162c2470a8b97125e03bc03b8e19181a1d040e392910b623baa585c93112762c2c5868b991c3e03bc03b881f0e82303c61bc6bf037a4d2252fca5f186e387449d8e16986f24dc49a8e14986309d4138886b113612f46f48e69127a398a5bac8ef16ea1b84903801097371c3c14d87b3175a301416c827504e22e6c44d8011185717ec2cd4b9b980a1c3c14d87b3175a1b2401982d905622e6c4358011008a166c2cc84b909c2126c50589a9258a30825cdc70f0f660a6c6028b9b175930963ee895e97370b6416b8b9b184a00446104c258b5246248ee8e4c98430b642cd91dd03112e6e077846117353016387829b0f662eb41588c0517b207946108c250f2a1e4c35186e90e96219444e8c450caa248a612c46101de079415880690f661c3c2858c011db2011437489ad135e1e4450088eb084e0e1c7e089c7025604c2610c46103ca0ac4034827504e2224c37480450f221e4c47588411092142c967837f18330e1c608c13d06193016387829b0f662eb4158827504e203c45ff850b18021ba43c8865118223014420889b002230645738ae526aa1afa60cc70f0f66197c23a8c1912a6252c5758ae91ac21afc3a084e91a71306668e85570032344a608c86b0022301c17184750cbe2de2603cc071a36253468e4c0792a2253c6ab4c0596fa357c1718d1f12a625246ac8d6522be0042600c27504e223bc449886516fa357c6b382e30ca2347c4918949113a35925ffc27504e21e4c374889310ca144c6a14be78a2e060a5ecc11d08ea0ba25eac1e510212f3e2ce82e3023a06d40f281d917b12f2e5ce87929783426c0084bad8da244ba5d5c6df240d2ea671282d71acd2dd613a8271112621945ba4b9d803216725cac27504e221ac44d8b759d9a3b1c6b3895305ae3892478cb7505b20b5c16d88f1173d2dd66ae8b8105ce0b8c6b189531a452cbe13a8271113621ac5ea82d91acd29de3a783d5015528ee008856d0afe146425e8e4492f3004426a900709f510664548dc28397195432987948377117c0dd84811a360ba40e2c2b1020506ee1c18115038a06ec5138d571baa0acc20c8301034e32020e2c11504e209a427d859d01561d3c2cc8027038a072c18e88dd068e228c6b541bb822a25e40dd8a278f420e0c1d8830100da069c0d190fd01c20ac45bc85490ab634fc1d9c0191a550ec65c585490ab6374400c8dc686031c3c1d088a311521b2c3a541bb8706338c6d68dd507360c046c383b307623b0461288a303760e824bcc7a30526338a4b4c51314ed) (ReplayFast.packedGroup 6 0xacc0c783871f82082c5bc823509ee13ec03b807517e5082e0cb8fc104161d3c27b84fb06da01d61ec8245142e01d409b436d87e63f340d88bf5128e2fda105c19703773f0409e88a6831f34246858b71128e086468783e117dd02ce04882e305ba0b5c3e3801705660e0c0c780b31926342c148894709f602ac68785990b3a18dc44e88dd004d063e00b82b319360a440dd4091802e23cc0c7809108be0e0c70d80b31b7502460c787c7002e0acc47980911c363b0c23089491d9223245ca81888123005c15987c7031e0a6c1b682d1046a13ec01984e111e61c2c0cb80910a16148c07d86df175a3c043648a6d14d63b2c4718f670fba127c2d88fb88123005c0cb82b30f8e063c14d836d046a13ec033803309c2024425c820b01f624945d6889d0d92126c5058f9104b23ee42d88e051d5e3aaa105c01705661f1c0c7829b06da024416c823509f613dc30a865523ba30842308c5d172e082c0c1807518190db668d846117b108d614d87c7002e0acc479874f0a8a207c49286550ca2166408782d9023a0794620418f8f8e005c1598235031e0dfc2a881971152218430a86550ca20e941b68599021e0b6408e81e508c230e21b6c29b0f8e005c15988f30e16138427d803300ce0a344ed904f1ece238c53a89fd06da254c36f876486db3f04159842306da0d24905832706521b242d8849e8aa3063c1bf823505361f1c00b82b311e61c2c47880ed03e2019c14689db209e238c53a854509c200cc2a8849b0972166c36f90428aa31a5436487651192254c4a38e268a8b23c407687c706032e742cc41f189f629da0c7c23505361f1c00b82b311e60c0447880ed05d20b440f88e21129a251c7128e2711922e540c780df1855063e6328213031e14de2d88e0c83e3005c16888f30f8e09d4138846112a6252c8478ddb1d9e0ff41fc838711b2207c4648c891b66224c0fd80df03e2210c42789210c4640c47694301846a0a6c3e380170602194429b846118422f6229bc0170f8e08d414d83010caa19441b68197056614dc1c38cfd189e0b645c28213184114de7e090db06190db6159801b00420db45ec8c3903ca03aa1b6c02100360b6416880e28603065c07d8925175a183430c861d114a22741f8830108c2254c4a581c70b623aca180c3011b7a0e1c80585b11c0d0c064a689471c4636fc4248c18846b1f1c00b88f308be0e0c0c882d905aa0b4411a8dc11b7a32ac4a382911b7e13ec082889d0a46249211ac45f11e64a0c4308e2101aa251c1488e27037b13ec4518961015506461c1845f056623cc6918cfd01674a0c430401784ea09cc13882610e1e1ecc0c882bd002e043c2928f2f0f2a1e4c07386a30396248c454889d0e961d2456982dd1386117c1c18dbd1b76251c6df401783220af43d9870f04ea09cc13880b305362eb40de82e308ea197c0d18235002e226c5e38ebf0ab6134c72e40178f66064415e80b3053606f41718475046a068c32f870f175a09d4139827106da2f1455c8ab7178e224c18084bb002d0db63d98191057a02cc14d81bd05c611d411a81a30cbe1c3c5d6827504e609c407a806b06da156c2a480171126397400c8e96802f1c3c5d686e9002e1e443a586a70d521aac84f8e5d1a563334424827f07620f0c1e38d7b08ce264c0c1436d85c609d41388d5719c62cec75f827f1126375437483c3078e1e446c38467014a21044248993007108d60d1865f0e1e2eb443286e90f2608d407a836d1aae338c13f8dd507920f0c76088011b0d0db63878bad10ca25042ad80170032397a00bc06b07920f841d880ab014a0e1c3a08017252108d65e28b6916f2250413f8bc907922e2a0dec70f01660a6c3d98bad03220af40de82e901da042c32f84610196068c70a8b091a362c1c13f8dbb046a0c0470b894121e60f541b68c0c86030af43d9870f04ea09c444986e90f221e4c892884126aa1e1a11ac27504e221ac44d8e168347004434986070d2102ce0c882bd0f66117c05981a3037a0a4406582df0e8e0c044ac82351c2a387c2a38559116e37ec27ec0271bcd0c0600886270a6e14a43ca423592b215742ad85491bca38646fc88b7004d068e0598191057a1ecc24082dd05c608d418084fd03460a445b48659129a155c5b685fb16c9068e27e8383144e068c2ab8545170e00645c444fd87062dac5c6829103450c0617182dd0706064415e87b309fa151c2ae85590aa20a440d18dd3003237220d1c06b0602069c0d190fd01c1154666e801916a513f60c882bd01661204171823505ba1ecc0dd829119c6156c2a484fc846b08d4313852901cd13f60c882bd0f6606ec1488ccd0032336a059c38308be064415e87b30e1e13f416e82e30e9e1d3448b86a30d961e4c44e8019016612ec3178dc9170e15746e344fd857a1ecc13a8273037a0a4406582df0a9e2e645c885510a9a2e5c27e8b8e8a9f09d413985551be2154c2a78e1509fa379a2aac27504e615742ad85551bde377427ec4d3002106f614e810305d106463d9870f037a117c1c184fd03220b6416b82d515762cf448b8db70aaa36f259ec38308be09d41398b3d1616004431384d309864a0c6da4b3d8a8e15742ac8dfb0032379a585ce150ab615246f280191bf12aee1c1845f0e1e2c2c5c28abd2506245c313d0070021064627e81bd08be0ac413a827304e2))) (q (ReplayFast.packedGroup 6 0x442928527097e13ac20487a309a638c203dc28f002e117c384829900ce01ec1fd828b1f2229744ed88e3056201d404880150fc21492048c4b91e25022632a865101cd01ee22f846105ba0b7c048889d07d201ec044892280f7117c04883d300f6253c4a982d501f63564684884907f233da07dc45f01220fa41e9889d00f6253c00b87a305320b5416f862f11be084c008889d1a1a2dc45f78a2b00f234146838d010b9a15fc67f409180f6253c4a4895308c20b5413a82711ab635940088899109233e42018231188d01ee00b845f0e120a3c048829880eb005c383879d00ea0a3c03d845f05320acc048c06702b901ee03a82d505ba0b8400b879d0566347203ac075002e03e43ce809100f603ec32a8651025e0adc08780e6825f04bc17182e5211a310a097cd1d1872345c17380e7016e2dca07dc07b012201d40cb80170f3a2184492889d0566050407d88b3046a0b941f6812f19f908d66858213870e4c4207dc0fb1a41050600b879d032222e407dc2e51ac1037614a81c880f7024403a801701f2116c230845f023a037407d821300f503ee230845b032e184c32a86490ca2193c11f80e7056e03ec4a8894b02822d546238c45187e4cc443b85cb1a79050615b8403210e212428c8cf481f7039c5bc8c41016e34fa048c07505b20b5c0a0846108be02440a0845f08c2005c03a82d905ae0b6c07d8213835a071c01881bc83f711846578ceb07fa252c619822b19c506f62778b1a8283005c03a82d905ae0b6c07d879d052a330207dc79d01ba2e6407d8141039206f470f88b303f621846de812f07d907ee32a864918be084c70a41bd837a227470a89250426195462f41419172387c44e863711c903ee06e8cc1181e43f407d886100f60eac6de40fb8caa19243288c5f047e079490840dd88c2117c059809180f6022632a8649047d01ee430892500ef22741f8407591e6005c3ce807500ee0b6416b82d505b63a145e88ced1c4201ec05980aa80ef01d4479801701f21e7403b809101ba022405580b3097a477473382e51bd9037647980170f3a0b841598d628113022400b879d01f223cc04882b3194201ec5c04091821e0b9c15b8d62811301d447982b31a7501de03a88f3002e03e43ce801101120b9417082e70122037466c8e7f1a7637d45db8077052e0fec4a58c1f1b9e0f5474440dd812213bc00b40d981aa01ec5cf4091802e1e7407c88f300ea022417382e105ca02ac0598df51a460adc04881408167118422f81c8812315d4277806b194e003c07240898022358c15b810f060101d615988f3002e03e43ce80751ac616042b780150a32351a03ac8f3002e03e43ce82d905ae0b6c5e88e2108c201d44e1856d1d4208c405b8c8880eb23cc16b80170f3a0b6c710846105aa33b403a829505a2136203ac8f3002e1e7416d82d71c423b0c4a584e10e0e142c3b48a6b14d21b1c393401784ea098400b88f3056601d43d08091016603ec3098615046a0b6416b82db05a22f448608b45168611840fd8c8908060ff46d98ddb074a0c0c044864701b20374761802b0ab247947334089856623cc2888088846b005c47982b300ea024405980fb0f4209d41308d630c561cec8608d6912963574323864b046902ce0488337002e01d43d082b311e609d4130836d1942358c69d862b05ce064486080b317010db60488337002e01d43d088f304c20b6416b82db17a243047428ced08c2117c03d84d481f709d43d080fb0112135c29540fb81f6189c47885471d860b6c6ae40fb81f60b6416d8bd10a7e3a1207dcd631a760b9c29f8b808123005c03a80fb124a18742958017012203ec492889d066e1d3c16d807504ea18ac0c88273099a32ea19bc01704ea09cc138826115a60b7416a819081f7024400b80750f420acc32a86490ca208d407d82d905aa0b442568511194e33745dd807b1cdd08d600b80750f420acc4798275066d024600b80750f420acc4798275012219543288235066f18ac16d82e70322039c65d84b9229508d604886510caa01d43f78017032e1e8415980fb05ae144463c8dfb1ea2100c4248da881f71e846ab8c431a82197c84685150215024603a87ef002e1e8443089250c1a187444e809101f60b6416b82d512b2140459e83f10392197c2308e1481f7005c03a87a10566342c6ab8d610706197c4a584751a39024600b8925113a229430e860d01f6218403a87ef032e0acc13a873f0c560b6c39c819107e20cdc04884610a020722048cd1b15b2348435f8943108a347a03ac0170f8e01d40088091053608d43248925037a18343a7868d13860b445ec423580ea005c47982351476270a11ac091053601d400887c7002e0acc479827504e23d54597889b10d603b46778e87175202ce03d846109a9024603a87c7002e23cc22f838301220b6416b82d505a2270c3a780b3052202ac0de8dc10417228c4b041bd8c921d7a059c0d5083232aa048c38300ea005c15988f303220b7417184810ce608ec39e82911926218465040758f8e005c15988f301220b5c16e82e300ea23c46ae8ca11ac6251c6b480b307060a440de8d1081670b5c23a83e104322fe203ac09105c60b7416b87c7002e0acc0598475046a063c03a83870416326a11ac86103e2195432880e701de07945aa4075812202cc23a8017032e0b8c16e82d70f8e) (q (ReplayFast.packedGroup 6 0x277c4d281fa833f067c0c7845f00ea0af400b82d705b201ec2338077066e06a41d2813c866f117c1f886c7115a1c24034829505123e4452e84ef0e5d01de4548076833f063c22f801700ea1c2415e82d705b201ec0cf8aa520b64aac1bf8295016602ac1f8889d25c5067e0c78089002e276c471819f052a02cc0be801700ea048416c807b01560af416d82190f461fbc0c48659060f144c74a421989c21b1c01a849b093e12e42d580110b3507be0be81c38d8e15a20cfc9df134a063c22f8075057a01a416d82d705b20224090819f0386192411f81ad0166071c018807f010e03c41ce41c380f607bc4ef89a508be01a400b89230386086418389db150a01a400b823f07ea00440be830f008a0cdc98885ad25350cde16189de860f277c034801707aa08fc317817d11be4c4402282c3825a29e20e1c45f002e070c16183eb047e0c1c61983fd195d0c1e22f87a3129e19f446f9311102e0e1c65842c388be08660d680b3038e00c40fdc4ef010d070e22f81c283df117c454889d03870fc40fd894919660ff461a419f831e117c16d82d7011201ec32a819f124622a444e83f1045607ec4a9894919cd067e0c7845f00ea09d413882bd00d2005c38487890f060b6c16c808900f624440cf838703de0e945668caf159e254c4a4894f195a32cc65880111082226c40a86be833f078c7c88a5d13be3e247e090db26220c3418480450d8a22cc1e783cd0e5e2fac27080ab00f202f20c7c2d700f602bc03a8783057a0b6c16b82d90112048403d88eb002e0a4c14a81c90156119c270818f0d8e067c2cd823f097205f40f18655006a126c5058f9113f641f44e390991f81067e008857f02f216ac25e8de0831f1fbc1814089824201ec03a801708c2022416c82d705b60af40c780af0526067c0d18302833f0794230812100f605740b3859b033e317462f865d129a17ec630419f802e1b1c0f2846100f601d432a81d90c4201b40d3819f12460fc41f580a511be0cec01691dd13b23e920c7c29501de2d8a044c46100f601d400b8089192a027c3de82e9052a0b0a04fc65f0346346a044c12100f601d400b82e305ca022404f906f0f261c1414a806716be0a24077812f93b600544718090813f022400b82e5038a0b8c090807502ce166404f836d0a0d027e30885068113005c17281c509020b8c090807b02ba059c2cd81c3025e027c32a808903ca17ec86c412f802e01d438482e5038a120417183c707b23c840c7838703da134204fc12108c20b8c1728481002e071403d815d02ce027c2338337060e251c10c409f813e04ba19bc07b05c6120400b82e5038a05740b3889d07920f6c46f8923031e1f941c38a1684332dfc10c8bf6860f059c2408c9b17e61c846ad889d07920f6c46f818f19e60c2c6a5814f02c9070e00b82e5038a0b8c090807b090205740b391dd0b35059e668801082bb13e40ea80aa813f2dec5758ae91aae166410c8bf5013e070c0b381d90099048603d8075002e1dec3c6815d02420ba419b83e908ea071422d86510a1623ac292806903ca01147be92cf135e0dfc1c38a01060e1fcc4918fc0860f116c2148349138e0c1c1ec846687d301d40ae878d00f6005c45c82930706327c649889d11ca183c1d0433780f601d43c6877b02420ba422d815d0ca2005c1f4833708ea22e414b8c9f193a227411a88e111ca1e8c013860f0c6618dc5e743e9852a14943d18c9c866f03bc14a8b5e8243057403a878d0ef601ec00b82c3052a0b8c00b8c9d02421e8c230811c8587046408a81c58f46197c0d18d5682bb05740e2815d05c601ec00b829505620484230810a82bb01d40ae82b10a490ab60f280ef03b22d6a0aec0750ef6005c3d181990fde05720ccc27504e6139c26684bb1c61057600b807b00ea1e343bd82e903321e8c14a815d16d603d423a4199802e1e8c03d80750f1a1dec174850b056201ac0ae84750cbe338c13f8dd5078e0294161803882bb22e414983ab19d501ee03a801705be0b8416e807b02ba0ab40cc8299056222e41c183370a4a1e8c5cc8e1f0a9e0eae44e91fa866f0c0c2cc866b0b350ab60ae807b05aa0b7417082df00ea005c13a82691a3a2b6468d8ad7180e1e8c4a38d1f1a42227415683370b3218cc47288df07a60f941f48cfd19e22fc468c8387029e10ea19bc5210f0e248c42042ad8dae20520ccc15d00f60b7417082df00ea005c158819912b20ab429287a31c3e3854459855909f90ab60cc82df05aa0ab4158808900ce005c384815d00f60b74170828f00ea005418184b90b3213841b6833720de1e4c3638f130d4a282c4718f9114c20a2c3978387116616221b6c61d0e2e248c3748792866f0b840ae82df002e0b7403d83030a0e16620ccc2df05aa0ac4044801702ba01ec16e82e100ea227449186e903321e4c38b83030b3218cc28343038f462e646fd85471c290666292852709d61e8c0cc8df0855b005c13482ac82bb01ec16a82dd05c201d400b815d01f60a6445c82351a42387c15887a30a4908d644e926281f70b5416e82e105be01d400b827504e609a415680fb056234745b987a30ada08d20aec0170e1201ec16a82dd05be0a3c475815d25560ac47b38d1716e627f405b842718720e0c14c80ef046108d668a871f00f234841f48bf082bb00548ee8010828304dc7e68a1681f7) (ReplayFast.packedGroup 6 0x388416c8b9901e6072409080b71782385452f85590cb217ec6f340b78f462e646fd8303016e189c3258c5e82070b5c0e284748197026403482b1002e1c2404987a311720a4c363910c8133024c00b810b05ca0b8404c845f0526032a04cc10b01f601ac08180170e12024c13a827304e209840c78199039217d401c80992279066603a80fb02060af40358f6101c2063c08582e105ca024c03b84610cbe068c04f80cb1c36386413f88ef083636ec6cb81a711460e9486d418f82160b9407d8075012601dc00b827504e622cc0c784cd0029063e0818529004e12ec0cc818f0c4e068c0fd41999262252c6f6418f9cc224cc6f2410b80ea0af400b80930f4601dc085818f08ea197c0d181c51d8623bc20a841f0dd2375464087910792069c38a8ec1074a22cc988418f82160b7400b80930f4622e4149838319d632bc90086330331042e07d810300ea0af400b80930f460ba414c845f11720e0c6de8b991c3e0cd42a740fb802e024c3d183ac81ab277c7c492e0812701dc03a801700f603ec270810b01aa142c2b68045031e08e404980650e120ac414a906320c203bc0f18475066e08fa049c4e101263df40f181e508ea1592049c0350d8e01a44d689ab11c6263c7b3849f0256024a11cc18f00ea01dc03d80d5008a142c00b817d03ca08e47be89ab1ece41f4537423980ea01dc03d80fb021603542b6817d03ca1184022850b0f7a005c11c86e901de0ab416b86cb0f221ad435b86b9052a4ba2156cabd173d08e603b80d501f615ac13a827111de060c44c8869097a39a20c7c07500ee01ec07d818f002d08d65109059044b29c40be418f89c21c2414992ab1f222974363900481ab01d43de8077002e1e5416b82d5031e117c14980d4831f005c36380fb031e15fc03a87bd00ee1e5416a82d7021601ec00b823501aa0a5411c821914163e4483e813d055a072411f81e304490ab603a807700f60794112c01700ea01dc07d810b0f7a1e5416b82d5046a035414a82390432238c530870909c2282c7c8807b20b622cc3938aa506fe41f44fd82af03da089449d89c6847303ec00b80750f7a01dc3ca82d705aa08d406a829500f6042c79084671b0a0c3c19d8fcd20fa276c0c18a850b524a6a11ac46102fa01dc03a87bd01f6063c2bf8939002e1e5438482d505ae042c03d823513b62a94955837f052a0864059854b08ce0fc41f58a8720b622b418785b1101908d64718218831f01d403b87bd0f2a03ec0858179031e166a114c30f26ae0ca20c7c0fb0022005c03a870905aa0b5c270807700f61b1c01a85ab093e282c471854b1f2229845438aa520fa4aac802837f052a067c1f5818f0391067e187929b0651063e00882732445042e3de82d90ae21e5207dc01701f60b8c16f8119023a118414a80ae81f701d43de810b173a01d4085852100ee01ec00b8011031e117c45c80fb03ca1a34240860f0c5e076463140fb88be01d403b807b008a142c00b867d033e019414b80fb01aa0b5c38482b120c6325c03c823b17c1067e00b88b908be1c24158829307064aac7c889ef077a06b41ce82dd05aa33f49008d20831f042c0c7819f03f70724090419f80ea01dc03d82b1002e1c2423a80450a16019414a906320c208e40f18017052a01dc0cf82d501f62f5c20580791a75067e06a840b19b201e45f6418f802201d4085852100ee01ec3de801703ca1a3430786310c5e076409080ef1eb20ab438f8b5c82430a64055410b80ea01dc3de801704e609c43ca810b0b2e0b5c16a8011024202ac05980d505264442090c07500ee01ec00b870909720a5473292aa821f1b1445987dd10d617e206ed31121b6022644d885880f71ef415e85250f2901de090807700f6004415891dd002901ee06e808900ee048403d8075002e043c3d184eb158a0b9c14a8cd316ce151c66a410f82160ac4087410b8f7a166206ec0dd011201dc090801705620a54033801509723ccc0d891dd030503760448077055e01ec03a801702160374306861d11522274282819f052a22e41c18cb2821701dc158810a81bb022403b82af024201ec00b80dd031e0ba423a88b9052e337c5b780b901ce08a43458bea831f022403a80170a061ef206ec08900ee0abc03d8075002e18cc4728503033d022603b82af02420ac4035810314f501de090807b00ea005c044818f01ba07ec1d5811506da1e8c3f78235052611d403b82e9047e1dd43b7865512460fa41f883f5034e0fcc1d288b306510fce6a28b7f0a8e356a1f4c63311be1f941f48ab515662dcc5bc86bf12a220545be43e98fca09d413983e91a7e150c2668d2a87d3151c2ac8ae115c6427c693436d89f2067c45c829306d90eae00b807500f60484044818f01ba07ec1f4819f11720a5c1d58c9e87d3005c03a807b024202240c780dd03f61e8c3f78295046b326464e8c9b05ce151c5af41fb873a08d43d184eb03f508d63de811d0b32067c11a88b9052e327a1cec115015507ee64b8d39052a0b9c05540dd831e022403d80170e1203740fd84e10c6a0cdc45c836d993e22744724337835a07240e380670062103206ec29301b907ee0c78089024201ec64c8c9703f6325417182e504762d7c29f859883f701d400b845f016613ac0cfc7bd17b1063e0448075002e0af43848069031e117c0cf81ad0166071c14a80310512)))) (q (q (ReplayFast.packedGroup 6 0xac469840b78022357204bc7e51f921afc37b87d68117184c30e852c80eb01d47af808a8127005c03bc37908fd01d603b801100ea1a243178093012e1e8c3d0874f0e1e11241528749098616a407884e90d9a38ac1b48bae812f024c00880750d1218c40d18077056208f42e980b701e202ac26a8097051e1c2425c92ab13b6139c36388e31fde126a05bc5131775025e56084d48127004403a86890c1e183400b845f01260ac41c183a11a16025c6de407580221924323807481271e843d1870f002201dc00b82b101260b1c13186eb08fe02dc34486490c8e38ea05bc38308be1834307862f0742112445b8dbe81270e0c3d087a30e1e004404986470d121834307862f0742112445b8d0e81271e843d1870f00221e543c9864920de1a22045c077002e024c158808b08be02dc061847f04c60b1c69f853d1a6d030e6fc853d1bdd02de22f82b1002e355c70a8097858e098c23f408b802e01dc04980c301160a943d18b50811701dc049808b0a2639b2045c4e700ee005c04980c3011602ac18387a10a7a15343878e3d00be1d4c266408b802e01dc04980c3039203cc05b8127012e022c00b8277006e02a48418111016612142898df8818703c405b812300be144c7368e950a9a38f205bcbc5177214f45d8409381260e0c0614093816e03ec04987a300ee0a9426a874f0156118407983e1172d030e05b80fb01261e843d180770762030c1528a76818701a4158870f0a1601dc48b828f050a277c7c88f8913de031406184491e6e040e18e817c81874a0c45192d9074102de04987a1003202dc2a681031cc21e340614103802e24f449a892f1bca397472f837b090a11fc11983c918de105c6e340b7803201dc05b40fb80ee005c07884e91762048c02f80b7897638ba049c0771cf213a400b8093056e0b346ab409380ee39e400b907b0f1a3b0c163826304a636b420e84050206320470a86110c3e076423f823309ce135203bc0771782024c7af80fb016e1e3483d40b781f63d7c03b8bc11d8641ec07d807717823d7c26b81031b5a005c05b4103883a040c64040fb9ebe024c03b8bc101f623bc0cc878d003212ec730419981f6024c3d1801700ee2f047af8199056207164778ae71aba194449188a5113a1e1c6ad86d10d9a25244a08d1b1ab20dec449419984860ac41638ae481f7024c3d1870f1ebe01dc5e084d7002e1ba429686510c9a1e44085812101f6063e12182c68243006425d8b2682173f0491f40fb80ee2f047af87a301261c3c37485d309ae14b430986510ca63f2407d864d0c2a042c1a4841d081e100c7d98dd91c361a9c1cf811587921982085c7a301263f243ee80770e1e1ba426b852d0ca2193408586bf10ae3ecc366886306aa12ec4af889b0305042e03b84d70a5a19447af8bc10216045449789411b62210c76341159b5e3b2442189351d89042e03b8bc11ebe1e8c049870f0dd2174c26b852d0c2619443298fc901f61e4400b88dd021602dc6d8410b927a24d420b810b1086385c1e48dd68217364c1e48d9681f7321c49e8935125e31746418c850e8223741e486bf18a6210c2088c4c81870ac469540b784a60b1a049c52f00ef01dc47580930f420adc25d914a812701dc04980b70f461c3c07d86e912221e4c28980c31ebe374408a88490216369c2078c76822b2cc45998f231ea23a5c4a08e990c6623743a083db0d7e3c9c6c0885305da369a085c6e916621c3c5998f231ba2210442486bf1b4e1d143a083f91d3237e445b837b132a08cc5dc8ad5070e0c32061c0c303ca032c06181e501f6024c03b80b70f461c3c374851312222cc45998f23021604546fc8f51080621246d34115822a18cc46e83c881870dfc0498077016e0ac428988eb01862ccc5988120818715744a992cd0185048604980b70f461c3c07d86e900ee144c791810b149631da08ac7dd1d32250425d895f02f9042e3d18f271f82436c3a08c091ebe3a644a488b7078637e207dc0b700ee024c07d85130242248c310889d0216076408a89470aba254c5df82331bfd045674c8949045e37e2085c10b0242248c44e88a50f461c3c47580450dc204542d984b71e8e2a5495686d1031e25344a385571d46112c721418f96622ccc6e886bf08261e2469f41218caa193c085811583ca032c4088e8e8217011463b855d0aae445c7e390ac81f701dc04988a91246195432785131ebe31dc5ea8e8e819719640c440b78126144c7af8e9481333f0486d8c1080ef024c03b80990a263a54750865911de24c449b86e91d3e3a7471d90530c6621dc38a88de8133005c3d18e3b0dd21b9447785131d3625344a389531d4a3a9c700837b112611fc46440938022189c3f780758c8a01d403bc8f30f42145475040758f2a005c28980750dd238ec82986b51f661654163407591de16d4749401784e609d400b807701261e8c07d8099019601d423080b3022a048405b810b031e004428984bf09a638fa0c7c5131d2a24fc750410b88b6042a05bc0fb00ea118408a80cb0166048422d80990562024c03b82db016e042e26b810a816f09d413980b70a26351c49f8d3e816f004428984bf09a6349a03ac0fb019601d404c82b1012601dc00b80b705ca0b6c173809f1a46072447781210dd23f840c785131a2d063e04f810b978208fc081c6530a5902de3d181031a3a) (q (ReplayFast.packedGroup 6 0x7141bf83871e05071636f867e835323cc22f86df020d013e03580751dde005c93f804f01cd041e38583830cfd034603a806b1df601d427d81050022005400e88f3002e118406884830322407c16440d180223bbc27d8a91054a16ac0ae80ab0e9e059c1f08e0c803b01d427d83a30a4a04140088eef0b2e018426786e90a4a0e8c71d891109f6041477785970e1e01ac37d87530e920a9431788dd02ce0074118927e818b1c6c92084fe818712ec4074097806a1c6c2d88a151336056203ac075018a062203ac09706f201d204fc6d10fca44ca04bc017090a01d60618075012e441c00a40978cbe03140088461160e2c2408380c300ea005c3bb877b0ee21dfc70d809f11de106c20f80971b2e31740688b9721b603d486b84bb0b3d041e061865f08c203140088075002e23cc01487d5002a09e42428e1b0ca2473a061c1a90cbe1184062801100ea005c7b0820d090a38545848b070f42089c6cb81c5070e36ec1178a5f1c2e386c4a088a921e608cc11c8015018637e42a48b9700be04a404a806b020e00aa11cc5290f0e248c42942339c2a1d0425d80c300323792117c017041a121423080c50022197c1138d97035238543d0870f00ea08bc426884920a61e4470d80d316162af2117c863018a071411386e123561a020e2c017041a121423080c50022197c1138d971c2a1e8458381a900ea436c4778e1b02da317411785fb002a1e340e285290826248c4548dba845f005c106848508c20314008865f044e365c86d88ef1c3638540d48e171282219487987eb118a20744918383250636ea113c461018a004432f8017041a121470a87a100ea06a41a48227027a08bc119801111de386c70a8e17128220bc43290f31c1e23142df892284673d8400885f30bf605ec00a8de501a2156c5cb422f802217045b084bb0bf63792113c70f00222c1c584818306960e1c7e48dbb063235bc1a1834507960f3c369874a841b03140c64115827a302452686b50d4e04520d4c65f08c2031400880170f464c8470a41238dea1a3a083c1a90ff1031603a80c50a16048a06fc37d2145031625f820d10d6031447786e10fb626fa062c017020e083406284bf09961ba44358659047201d400a8e5d164a089c72d87a30e1e08bc44d86f90d7e21044218e610f22369406f841d18dd08be1b8837b1b4a379420284011cc21e34695422790d6397437e877b0efe226c7308d2b06e2106c6d240c590d612fc32c87a1018a397498d8e5a818b1e844358659018a00a475f420d8cb212fc0838239002e08341138233047a3f243d087d5045d08f65988027164908e62658b2684671e8c3eb822f9cb6009c74a4227897e196437085b510d212bc7ee9064841b041c25f865900ea1b3c10688750dfa1c0447785b51cb600545928b271cc2394c3d086510b461e1a106c4bf0cb208344348e97004e3972106c6cf097e19643f286e7099600545928b270e061afc3b884db0859041e03a8127024612fc03a80171782191c01386890c1a182431781070fca083411391db06fa0122106c7e50d9e21d47a1410791de248c2da85c71cb1012625f8bc1004e089c02486470d12182c295862f034632f444c8fc9003a2c6410684e90201012632386890c1614ac31780271782068c25f827704f601240838899041a089e3d184e70fae38c2106c6d10e1e47043a4877f04a1049e25f8127018a083400a40c58e020312106c6470d1218bc5e081a30b52393c71588b3116e13a40808978824f21ac25f84cb0b523932091c4cb0029031644d827709a501d60628075214d031609180c502f2011428984bb006a19dc03481ce80eb12ec06280750dfe05e437e82790246144c00b8e4110ca21ac0088e3d128625447218ddf08fe0f241ed8d7506320262091c0c50a2601d400b82b1024e03e43eb820d0dfe089c3be8773031e12ec58e81231c89089e28984bb1a4d049e15880c50a2601d400b81270faa00a465d826704f2117c23f82cf1a2d049e36882b1018a011428980750e1e083411388eb0efa2b845718fc920821afc370834b0fbe229472b89230c92049c69f422780ea144c06282b1041a005c3cc818f044e025c59b84bb163a132c0088877166624dc59a4227818a011428988ef0dc22cdc820834b0fbe36ac72b82530b6a06341b3420d8dd21de43ba88ef1a8d049e32f8810824723bc04b40c5856214bc03a80c50f5a1bf43bf877b0116174c09188b311be35946b4886b126e00446ad41238a5e01d406286ff0efe1dec00b812311de12ec69841238efe1dc43bb84bb024d031603a852f0efe1dc43bd8777002e031409180270562049c25f85c11155049e56d8add012d048e09181e5002e01d43eb852f0efe1e6c1588069024e06220fdc61525b1049e04585d30a26196443584bf024e07ec2b38fd712d107ee07680f109aa2f041d94127916e23746978d651ee6356a091c0c5002e01d43eb852f0ef61ddc02285130f36048c32c886b097e3df44d689a91f8a2a1451292df1ede159c2af85b30d2a03b407980f109c2042c11384d48247144c0c484610cbe0832062c513008a01d447780c50fb61b844328f4b0b6a14bc3bd8123024e194c296861f033307640c4412780223ac46434123808a1f6c37088ef10ca2f547a5411183ca0622062c52f0efe1dec01384bb018903ee3068922818b) (ReplayFast.packedGroup 6 0x22625c85fc809f013c1c3804f06fe3d84035801d011221943ed88b30d8a1b844748803100a0c3c2d88039026e027450b4089809e1fac1bf813d142e0e0c194404f80d601d477788ef003a02244ff8a0113fa40d48118a45009e0abc0688525019e0a4c384828d00164c7c9ac8f6100d649fc19487eb02da3022068c6dd088d013e5008a450dc2013a044cf61011201ac03a8eef11de007400b8423084e082c1a4834b03c6142c2928f61027a05ec81d86dd032e1c1c36380190b6629b453580d11f8a290c83492ad097a1fac1c78f9d0be611fc4148e24811301d4777806b055e03941598524809f3d84072850b10aa149200ec07509f600744778089009e3bbc03581d9020a0a3c6538107001e00e41a582cb025a3e6402189fd028b078c1af8422820b07c40ec804f00d601d47778089003a23bc08282b31dea413c7b38a7513fa43bc285820a820b07c40ec804f00d601d47778089003a23bc27d83a30a4a041432b801110d2051405381ad038a2bdc105c4a5084d07161d1870f09f627f44fd89f115520ef40e288ad0891051600a84b900d6003c01c84ad01ca16d42d581e3055e17742138a031479041e0f88075009e3bbc044801d09f6329c0d38013007600e4083870f0746245c3a6830d142e0514368410780ea013c77784fb194e004c00e8089034e02ac0f881d911de005c0cb82b3020e1e6c3a7820b061a0fdc68841078e160acc00e86dd0026003c0f881d9009e01ac03a8eef011223bc00b8341020e29b453581e31f8a3d9c93f80e1051a142c1fb800721aa12da0f8c07509f6013c77782a5015606b4548801d03e20d2c16590e713d213247aa8a45264d07c603a804f1dde13ec1528ca7002602ac0ec8089003a23bc00b81a7042e07c41e383cd07460c240cb82b307ee348a10bc8ef00ea285c1f383d90e9e37040cb83a283b301d40278eef0112007427d837f070e0e0c54882a5194e069c05580130616285c43287db0d9216c418783e710121d3c54080b181360e8a027c089003a01d427d82b1009e0dfc1c38383054a069c0d481e511de005c09e830d069a0d6c16384851a4602c461c41a989f6045c26a41a791de01d435a86a70fd61d343a888650f360e8c4568341155e2552027c2b101120074477807509f6013c1a4834b034e065c0d482a503b21ad4353874d0f363ef4823834083b304f41868c0907860b4469141cb86961fac1c741a9803a069c0cb804f06960d24158808911de005c0d487eb18120c8c23f82cd1a4506a600e82b1034e1b7490f88ef14022a5477e88112559069e03a83a30e1e0074027834b027a0d2427d81a70e9e1d34353830d1812245c1e741a780d201d41d1870f003a013c1a583490562022447784fb051e0a941428f911ece27bc4fe8efd034e1d2445683b9061e30240be831d0fd5069e35386d118120c3c79b40dda43e2802027c089003a23bc15884231402408c7de80750112007447782b10846280481184fb009e1a7c47e408980ea118408b81a8809f01a403a83a30e1e27fc5008a43204623f4142869b051e22d4368874c803b01d400e82b1009e03b408b846103ca03741c38089008a23cc0348ac281130374044801d008a01d4027811703ca118407682b10dd21c3c1d18387034e36f40348ac311d624ec829857b1b75069e06e838700ea0e8c38786e9003a0114027811703ca118407682b109f601a403b839b1586090c1528b0f11d61d3c3a689650d92414c45186a917ba142c1d281330072085a06ec089003a011403a804f022e079423080ed056213ec00b8069017a26ac4d78f671402069c16682c70dd21c3c1d1826704c63f0404c813d06fe271c14288eb182a0a3c48b80dc834f079461c809906fe069c7de81d90746072a044c075009e045c00b932080ef01d400b8069058e0e1c56188eb11e61ba438783a30f21013e00e82b100ea13ec00b804f03ca135403b8088841b3f046044089811201d427d801d0562013c0f284d5070606a40c88ad715b233f438783a31f920e6c48b896525221d0c690408980ea13ec00e82b1009e079426a83830352005c0c782cd058e1ba41d1826704c6094c23f8089083a366457a8d91126a3f241cd8d9b1f82226c60a4089803a0ac402781e500ea13ec26a8383002e0b1c131847f04a6099c16686e9031e06a4106878d1b822c5c1cd8fc91f8202240c4404f80ea013c1d1870f0dd206a400e84fb008a089c47590530a1614843f880ab161a18c400c80110d1a12f411d822b18a9089e0d48227084e0dfc1c38098844f0074022804f140226bc532820d80ea0e8c38786e9003a13ec00b87930b2e1664008901f058d0716008865712ca21ac4ab404f803a23cc03482b7008a146436f89b3018d007600e804e81a306341bc84bd1bd9007606881e3003a01d436f850b056623cc0358eef09f61c2c7808a6d14d629d47e28f67140607141c18ef513ba0a341478349000e02a425b800f002643520e2c1e3003a01ac03a8eef09f6005c54882a509aa02a40078013006e03841fb82c902f6098c0ca85c081a3007403a86df0a163bbc0d482b311e601ac27d8f01205a03420d4c07509f6118422f84d481a3109c1c383831f820a944e380130151013e00e801501a21e6c37f804f03c6007415988f300d601d477784fb002e1c2c0d482a509aa02a42308013006e))) (q (q (ReplayFast.packedGroup 6 0x10c25e85a9042621746f081bb1c9d084e28581e50425010602780750a4a142c02181ef03ca0444230801d042612f436387e50a4a0ac4022850b0dd2070c01a85ab22824c4450582090d3a0e1c0968fb513f616cc02082fe83df0444021804f00ea1494022850b003a07bc27082330d8e4c4411c8a0b0ad205f211cd0890a4908ce25e86c7116616a44358ffd1416152c7ee8a870a7212ca0f7c1c900ea045c02785250562044400e80ab051e1c24034828913b6238c0f7422fa1b60832088c0190086060c2e08110844f1e6c2ce4213808a3df44d58f6702832a9483e837f1f820502088c04f00ea14940888213003a1b1c021804f00ea1494022850b020a21dc45985b110ba02647be8f7510bd084e02780750a4a0114285801d02220a4c83041f1910609aa068c91110b1013e36f801d01a20adc2238a6d1f8a010c02780450a323c5425b84b90b6612f4008915a81a3013c0f88213004e391c0684213803a01d402786c71ec201ac77786df0f3a1c1c479804301ca3bec1578461094a19fc55f821281a3007402786c7044e1b7c02180d1002a29ac2858f6714d212cc774800704b24c420f8c6df11e600740f8822f0a1608b442a423191c615a2117c1f11ec201ac03a8eef0dbe007407282af088e08b6536821991c6070a0f8c22d1ec201ac03a8eef0dbe013c021801d002221dc2e08105004e16640728219055e07c4505422b90ee08aa116cf6100d601d477786df0086013c3f2801d002e1f3c13386f310ea1bfc06886c714da238c2b485c1216205b416480e084571b9c367871c844f007436f8fc514da089a105c0110b31013e00e8707009e082c5358a6905264a9a105c01d0dbe089a027c01d0e0e1b7c027828f254e0acc12f41f18f02111a027c6df009e00740f8820b044f0acc223420b803a01d45358a690ed6138428c92d083e31b7c02788f3003a01d442a8a7314d63e245348ef30ed6138465380a9015601140108023004a331c8f681c8809f1b7c159801d005a00e42d8804f09c21b14459879d0e0e23cc0218075088e29b45358781137649247658f6714d22aa4953828f016625543fe888d1dde496405540d191e6111c42a82b70b2102ce03a8461016648ea027c6c525761daa021c01d00ea010c22d846108be02cc08b804f0f3a07c4068820b0d8e16c443287db1166085e401809b1501082e38386dd0d8e0acc1a08a6d14d63b2c7b38a690fbe0a1c194828f234a3e8a068c04f0dba010c1fc801d07f603445368a4317420dfc22f821683972a94143828f20a9013e021846102fa010c22f804f0166116c10588ad03960dfc1c391648397010c03a801d08c2117c02781cb041625140c48199152a408c55282268417010c230801d00ea082c0969169044f01ac2928efa841701d400e804308b6118422f80b3009e089c38481cb022e23bc194820b072a08ac1fa828f045a08fc008867310d206644918a95191e408c2038286845b010c2308231008602cc03a846108b6117c02783290fd6302408b83a68457010c22f80b300ea118408b804f04160ca43f581cb08b600741e980ab08ce0c241d380750022270c43481990eae217a105c45f0415089e1bf8217870e082e3f5832909a1013e02781f1808602ee230817c809f007445986c50e121f6c43285b11949010e02782b1009e07c40f28189003a013c02180bb03e207940be840f0d8a22cc3ed88650b5a200c98b8a8083e30074477804f008621943ed80bb06920d2c0f8842706fe007402188650fb61b14459834b027a0d24526830f100a4d8454041f1827a1b1445989ff140227ec5429023155220144ab830f149a217c18e810303b319740c140bb803a013c02186c511661f6c43288ef01722a3c54c8a0d1406200c54f81e50b6205f205cc7db0dc222d2021c04f003a02ec05c80430fd623bc00b83490396302409e81c5117211fc18681071c4a1f4c71140438172010c05d804f003a066454a902322b1066647781988173010c05d804f11de0d2c05c81998b6a20e205cc38706962a3c54c8f9914064c7c54f812d0371010e05c8387009e02e408891ab008502e60278111033202e402788ef003a005c54f8045140207640e2847e83b3408c42f806920b6076421d41998fd602e402788ef003a044454f80451402408c0cc885f065210ec50b806903b300d409585d68333013c05c801d022223bc05d88b903b207c43e98c651c4a205c6b98199240210ec09e90ca8333181c307819883e305b463141d9917223bc6cf87d31b3902e605d804f11de00741a4834b0396453409e87eb11720c34184811106fe011437080b8820f205c1168e2681730c3c00b81c508fe1fac09e801100ea06240d983bb13de27dc4fc8fdd13f6273c55889c722a6255407680b90f3612cc25b84b90b66166c2fe8817091902ee02788ef003a21a405d87eb008a1b840838349039620bc8a68c09027a22e4187830d02220dfc0c481b3077627bc4fb8fdd13f6273c25b89c70172454a083c869009e044402788ef020e2a7a0e2c7eb06460d346044107817604f400e9071009d041600885fc81771f7c1a5804f11de00741c38107020a02ec5498a00820f0e1c158842313fe40d417f82f9025604b496141058fbe1b84477804f008a0d2c72b85b310d20e1c431810502221092082c6e1008a00444ff8fc50966) (ReplayFast.packedGroup 6 0x63e374871512221494020879920a60a5436288b30e124ada063c1811135013e01d8065008a187430c860d0c2601d4019804f018e063c270823911e60adc29a851903e21e6c35e820b240e3c540088a210b32416491b4239831e138402780c70e2200ec01980450fda187430c860d0c2601d400b86e9122201041d187910a161af49038238831f013c0638711007600cc02287ed0c3a1864306861300ea005c12586e9122201041d18791031e097c25e82398b8208e212fc0190a1612cc50c8a0909361b0436486bf23aa1af45958b290ada41fa125c03b006601d447982b70a3207c43cd820b232e3c5434b8a191412126a105c5190c26187429a8045097212f40088a3f0b3602640768b4883e3146415b88f3007601143b4914b14e612f47c49014818f187430686130076005c2778507018e0adc29a85190f3a34cc73782cf04ce1f3a063c03b09de1ba448880c7097a1704455810b0982060a063c9110e2a1ba401d803300ca01147898a0b1fba26a425984b50a1616cc3cc810b055e4b1412f404f807600cc03280450c3a183403a86d90dbe24440f880c703ca082c2778507009e042c1258f131416097e4c3812d02f9092e36f84a3097a129c0088e6b1a6a39dc738877f127639ca105c0c703ca1b7c48887150db21a5401d80330fda01d400b804107461e44105823984723eca105c5b30b8212f410485ab02f9031e0f886df12221c5436c803b00ca01143f68075041601041d1850b0f22031c4d68fc504963ecc129c5b30bda1702125c01704730d94163420b8dbe244438a869b0db21a5403280450c3a18342778507009e291c085820b094612f425380c7002221dc73b89ab1ce222cc53492f0841713bc36f869b0db200cc0328f13141626a44c380c7025a142c255817920a639dc461879b041639c2027c6df12221c5436c85b30b8212f49528a0b11c63f745309069009d07c636f89110e2a1a6c36c803b00ea0abc80087990f2200643cd83a30af208e425e85c103e108e62778e371c5e082e49891f083e31b7c523803b00ea244436c8715055e1e441d184ef200212f425388771cee22cc20a8e751146372a0ead2251ef906ee782819fa08e3c020bac81f0b41043e215803a80831ba402040bd802a12e478988e314c2010c37487151222013e829879b1f19010e3ce8f8c80830e8c4888e3a807700ec00d810e8077010401d80751dde00760fe88808037010401d801500d601d4777801b017a013c0bb80430dd20074309860d0e2a244482987b70d8e06ec8bb8174821f006c1d2803b00d601d477780bd0082013c0bb8043003a2204102810f09c213e4260819f02e9043e03a803b1dde0104440820500d6006c1d2810f017a013c0bb8043003a1b1c0dd819f002205d40ea88db0c71067e01d806b00ea010477d8461002a006c1c380bd002e16ac8f084851b7100ee05e801b025a0e1c059801c8037043c027804300ea00ec1bf801b12ca4c42059c04500d22a9453c89de8077010c04c401b827a0074363801b051e010c7e0810f017a010403a804f002e02cc00a803b0a962a1c0f885ab033e436c18441f1821e01d4777815d008200540218fc1009e05dc00b84c5098e3c0c1c983950b7a07c410583090c760c9413e420b8086436a01dc4b91dde00d47e08a4f093a126c19485ab09c20c2426284c7194e00ec1a740b38d8e411455289db11c62a1498890db038616c44da85c1101a218c5b0401b821e02f400e87090082010c03a86c70036094c1058aa51f222974397824b09c202ca105c075003a010405e87091dde01ac00a84b9041608e2129c01b1f82436c11d401b806a1c2400d812b00420944777801501ca12e4067820b806a1b1c4ed8f9111c6297424e849b0e5216ac270879b0415094602280691c522a92125cfc121b60c24186823b07860f3c662423b86120f2c186410f817a010400e807508be22e41c18293029a043a11cc0cf14f5053614983830e12276c7c888e313de29741dc83bd029a053c0d981170d8e1274394872f09724ad2087c107019e3bbc0358a7a817b01040278043003a005c01c8179017a117c45c8383052605f40308483021e23843f28213073632ac1548719048e092c26792968427238409b843b065e084c0b2410f85260e0c01c86e91b7e2c4c6628b1107360aa47e08137048e092c8f683091e4e318c38a8442817b013c021804102f229bc1c3801d017a01ac0a08f6713fa276c5428a37056212e4374817d08c20794213842111d60d240c1865d0466043c3f2423390b2417c7d940bd817a044619d81331b0902f603a801d0e120104088828f017a05e425c88b30466060a05ecf2100722a440538045056201a495580ed022e277c0f28f89017908ce36284e121ea3ff2109c637240106ee00e88b30b622172088c0391e4220940bc40d18dd21fb40684041837601040be41078e120a4c95540418082044402780750a4a0074083831d0b624a6c0f7c709056201a41c192af1501041e02780750a4a007402088b908be044402180450a161ba400b86c7097a070c01a85ab2282282c104869d1f6a16cc7bf810b16c2026486d88eb12ce041c10641bb8082117c00c8111009e01d4290801d002e120c32e88b9037612f46f2862f0d1906ee70c856d2451010600e80410d8a22cc08881ef009e01d429284610032)) (q (ReplayFast.packedGroup 6 0x9ec38783a3175a0a3c568419fa0fa0422006c045001904be084803b025e011403b819f0e0a23f415889df1f124b1412f817c833f04bc084804500ee00ec032819f041600c4128420b80661994130419f825e067c3748109008a01dc0cc820b007604b40be82291416098695281828453079401d80ef08c204b403a89a913f64b1453882af0a161e4c3cc81790b1a1604475842509de0bbc5c1419f821204bc022807706964c7c096817d11de00ec23081e5084a27fc50088e3135e29c4285809102f101de3878076825f00ec479812f0a161b7c0cf412f80762a6c4ed8fc511e6042401d807504c23c52084c199007608a409786d104ee04241c3803d15361ab435a86b70d72276c81a820b0e6d09de03a8229025e1b44270803b0066066438783a3070e149400a84b9007a23245d6828f04ee282c24d84990d2a41e40ba89db069640d452182ff025a09fa13bc075025e0e8c3878525007a2eb4147803b00ce00541c381991f222a347da828505160abc34d8f2f04ee4c7c09691a0845308a4097c387025d08a603a8229007a098a114c6d10452042401e86b51e7508a603a8199070e00f409786d104f2232413189db021240d435a8229104104be01d8067052a1c24167812f05150b3e03a810f0a490ab62b88583002909e601d8075007a2a6c131c3a3161d07ae03b83870332087c08fc1eb055e047a0f5c10900ea149400a84b9070e0e8c3c987951e5e1b64475834b196e16d40f5411f8d9200ec019810900ea149400a84b9070e0e8c08f88ef069602e454a8a990a96280c24e849b084616a42708461002204342cc411f80ea0424292838707461ba482988eb03061b2401d803300ce066443585a925aa145c505854b13f62a1c40482ef04f101de167812d055a04b416c800500ea04241d1817d05620e1c01d8065002e118407781e5258a01dc56189ad04ca098c471811f090a145c0088abc855b0ac41c3834b05590b66158803d070e00ec032807502120e8c5d6828f01aa0a12167c2b1007a0e1c01d806500ea04241d1819905fa0b3c5d6828f0262276c14242cf8076019418c92d503050ab6156817c859b1b24435903f0a2d0b2e25c850b02f10ab601d846103ca4b148178420855716cc1ae85c082131b7c01e8108853304b48e5427f833209dc0c14109807604245058f91153509e605d8422821304240cc803b0d9209d6385925b15350426479803b00ea1b4446485a109c200cc13a8261093205d40cb82790b02042428c8e4484f3065c1a588f3033200ec1c38a9b0566276c7b38a4313fa09dc41b8423002224e20bac7e502e909d6479803b0a16067a130c4b9097a28fa0ccc03b00ea1a6434e87d90fbe1f740cc86d1007a23241308a0b04ea00cc0ba849f09c209e4224427584fe12e40cc869d0d3e00ec38782b311e62a6c8278a750eda142c13a427f84c2282c0cc87dd007a232436887df0fb21a6401d803302ea1272130c03d03321f7434f803b00ea3e4413f870f07462eb4147826084ff3e4413dca9b007505d67a18175104109e61d188f30b4109d628c801484d70adc28c9196833300f40cc425f806204b4128419983321a7c01d825f254a282c7c8803b04c30e1c83b425f807613bc0cc87dd0fbe21dc12f8a6111c61704044425f8fbe1f7443b80110d3e1a64397872b1282251c4a48e1719ca0f141eb8dd705ea3622044c01101123c4a0ccc295007501063108040827321a40cc403d8702117c01d807500ce0a4405e803d13de3e445468fb51dea32fc5fe928904be1a6c34f88ef069604e441b86a30d5e4294848403d8076019c135803d04ea4b04130427580760a445fe8fed04e9098601e826b00760a441c0858708be02f4033807504f209845058f91151a32fc944869b04ed09e601d845f017a060a01ec26b00760a441c0858708be02f403a869f197e276c7c888e314ba00f413a8261030509d6277900484c312f41d18260807b00ec34f8cbf1ece27f43ec869d05220e042c3845f017a494c15986d1026609d44ee8821007a0bc445681ad078109de477834b10d220da135c03b08be02f414883810b0e41e44ed82750d3204cc52186c10d2a00f40d683bd115a208441187e510c641d201ec03b0522117c00b8165007a3b54135427580760a4422f801704720cf4135c2a7015d098601986d10e1e0a4424d84e10e9222b412583bc84bf00ec1488067070201d465f8bfd050a1c141d182af056214943c940bd852202f44f78f911f6a32fc34f8f7e848713bc24f419f80ce067c12c4191937632420c7c4890e2e1afa0bac8770b560cea027c29711720aac66240438e1e3f241d1848909164382020c03b002e184c30c861d0fda013c0c7817508be010447986df0086475436882610e2206441c182c904be090c3768f2284c3005c23f823910f2206a12fc8f315f6218458b424b836a05f205ec1b712b5010e05e80430a1629743c08854808300ec03a804082eb013c01d807502ea010629280bd008105d636f88f3031e231c988804f0fda00ec0198067021e0e1c12c86d113b6413c0ba88e3206a29d42708f010a16005425c849b0d322084105c2290675063e027803b00ea063c364820a8473005c96d420b8076019c159870b158e436c04c820d06fe0e54187828d05223e444f78f36831f019c0c741f1861e08320bac71102e9) (ReplayFast.packedGroup 6 0x6664e18df4817304dc01e8041045e013c03a8197017203ec29081670331069e09b803d008208bc477804f00ea02340a7819701f614840ccc18102f2060c0b8c8690cba428c70b414f83b2386a09bc04f002e0604242817c821f013c00b8ed5009e05f4087803d008208bc477804f0076060c0da8c1310d219747128e1b112218c43f59280821f00f4020822f009e00ec05c80fb0c261854327838302fa060c0da81dd074216d460140fb807a0104117804f026e248c90487e6817300f4020822f0c0e03ea020c03d009e3f34197823908be010443280b9112218a205cc04f0305010601e90db0082013c7e6845f04720cbc09b803b021e23cc0a78f6101722494327865502f5053e08788f3007a41140278fcd1f823be422f803b00ca011415b851903724b3a087c03d208a013c7e68fc11df2117c19788b7061e00ec019817d036a16dc4f340b9916e389c46e8637182638340da922e816f0c742d8815881270edc1de830f115a206a027c04f021e053c04980b900ea02dc3e081710f361b7443287db11de00f409e803b00ce1c2c15983411af229b4535828f14863d9c41b932f051a0dfc1fc830d149a069c187831f0ade23ec44985b109423a2a0b8c19710ca23bc01e8017069a224c15983f71acd02de0a780b9032e1b7408788650fb623bc00b819902e20d2441b8a95148a0acc1fb83411ad2359c4a380b682e306640a780b90dba043c3ed803d027a013c01d803100ce1c2c15982170d6a1a9c3a484e10d9216c404d8170842f0c341bf828d0d92496a0ccc14f0172043c43288ad033102de44880b683331f6c36485b1042d02e6049810f029e21943ed803d027a013c01d803100ea1c3c1d18199061e094445683e5079e1b242d8926f10121384540874d151a1a9c79880b884a306641878075009e0e8c3878093021e053c43287db007a04f401d80310d9216c44048a81150e2a342a580b9093e0d24270874f0e921a9c11d419980ea013c1d1870f0126053c087803d027a00ec01881990d9216c412884e109e213dc24f8a0b1f222a3405c83491812293435786a70fe61fd41bf83930e96019c311828f0a420a14157879284a301d4027819907461c3c0a7810f007a04f401d874f0e920a3c35380671812285c1a4837f01722a542a59023149e0a1425c82b1033d066603a804f0746024c087814f10ca1f6c01e88ad033204541a486c90b6249c405c4199829e23bc08782510a6e024c027881f115a01d4087814f10ca1f6c49185210c9e1b242d881991bee128470142518126013c40f810f029e23bc23082511246193c0c4810f029e21942d688910b6a3aa2128c865031216b44488eb6848b1b240cc4093821e053c01d845f116e0c740db8251012635c422f88ef048a35ca128c03b036e043c45b845f029e2194477823904a2388c7128245913a0912128c377068e09bc449424588be23bc46e86070c6e248c609414f821e00f409e803b006241147e0809921b60dfc4c9814f0b62091422f88b7036e279a122c10f009e00f404c8fc121b6302409e90451326053c2d886c900ea0e8c387837f007600c400b83cb079e0c9418f874f0e961384366849f1416152c7c889a9150e0914158804511fa4b1434f886d031109160cf863b1d69053e1bf803b11e61b7c033870b05660a344ed904f11c629d4780850b0a32005425c8a4e821f013c087803d038a1fac09e803b002e117c0db847f052202bc153832d1812285c86d928311de4824609824503be18341d0412f8a1643ba087c03d2099013e01e803b009e1fac0978a6713f2043c048c297012104be01d86c709de4014087c03d009e0ca43f5803b027a043c2b98a16821f00f401d82950e12043c02787eb00ea067c15892ab13b6277c7c88a431f1227bc02292c501224c441c7812e812304f40db85a4809f053c1bf80910fb61f6434f88b30d8a00ec018803d208a04f486d820d1326013c80b823b079a0f3c1e189db1f220a546548beb198a2a1452e840303621ca461a894f101a07d40a48250809f00ec00b845f11c208e4027414f81221f6c01e8098812300ec048814e844f1c1c95341998b6240fc527409191661b140488a0b11c613bc53082951e2228420a7c03d029e218c43588650b82043c5b0414f84be00ec03a901713b62a140cc801106fe22cc362803103d6200c0a7901713be3e440338709052a49f44d28a5d00fe138439480ed044d097e01e825f150e2a5409e809903d60c3c52683490171097e01d854b043d090e0c481b102a908a60c480ef0105087e36280310b62090a0ccc5ad1dbd01de27784c0807b01dc01e803b0d92019c563407780ee00f401d84ef098200cc4598199030616a416641eb91661b1440588050b5a218c43280110cd1047e3c987950db21ba4475834b0b6a32da03bc70f00ea01dc2928015023e001c0008009070e0e8c01e819903d64c7c10f81831e5e16a41668517055e22b45058f91050a0a3c3a586cd22ed07ae01e807500ee149400a811f000212e44f4854b149e2f9a08fc0770e1e00f401d81eb13d2019c08f812d0861047e08f803c80ef011403b89e9007601942a5803d007600cc2eb812d17cd082e142828f1759067e292801482731b1c107412f82720622084c431152900f61c3803d021101de0228076821300ec084806500ea04bc4f49023033e))))) (q (q (q (ReplayFast.packedGroup 6 0xaec08c82e908661e42028c0510582095a081d14d009e0e8c387801f0a4214740bf84fb0e9a1d2414e924f0206188c31788d10b3a060c08b85a9097a1974724412f83fe04d2081d0450916295a036c0fb003e013c022808d07461c3c27d850b00da1d340dc87f080db03ec046804f09f6005c39883a30e1e007c0bf850b0d461a9c36686d302061e442bb8901026e01b4097892b00220464586406d809e05fc04684fb007204f4604830d064248c41d08a49023201b4054413786b62a82081c08d0da61b3435486a701f6013c27d80170e62007c02283a3003205fc01c850b027a41143c6810312560b1c1868051005601b41d08183114616a425e816b1b46394420e87f08207005c27d803902320b5416b859d0152004434381a5097a079422e8c5481f7013c07d8117020645341ab90db11ee0372081c0fb01da007c28586c900d2011436f8b4719721f6c55140fb803e142c02286df01f6276c7e28e47096503ee00f808d009e13ec00c80fb06ae04f438580391f7a306c1bf8161149903ee034801707063ca4333859d13be1a1c7c481e5111502360468039003e013c82280190206026486d820d06fe453418788bd030612f42d480fb21ae04dc72782131146239c7df80750cf613e40e8859d1c9641a47248e2b182e045c3918a19043627c41dc41038206060c3ed86e10d8e12f42d488670b6a080491c412f897a02be2da80ae8207007c00c804f0306453421d84bd0b6a0d5c1bf906914323f147b38a6d02062a940cf4103825e007a046c6c709de023486d9287117a4532046c01f009e391c37082970a163c4c5058fdd20d212cc0038f33036a204200fc179097202341ab801f02060a3c0ee821704a23c4c5058f9117f90946046835703ba0cbc11cc7eb002e419a10bc43b002e05e425c88cf090e332a0eec08d0692436c0ee801e83e30a5c0da8f3283bb00cc0c186e10b6a3dc481b851683b3238c5f341038206060a0e9c2af0509069e159870b24b60a320ccc01717ca3d8c46083a08207007c033808d21b61b841ab834902f212e402785b502060a543848fdb08760dfc145909513b5040e2da80670dc205c47b88a950a963d1c08184b482e3005c3f5832f08761f0c1bf92b10e1d007e04690db0dc20d5c00b835b069205e425c804f027a41140b8801f21ae01140cc81830b6a12d450c8f471ece2a547b8905b0e1e1f0a0ccc08d06ae4114027835b02e2007c86b82b100d2011486d834902f212e414781830dc216d425a8a191e8e3d9c54a82851ee21e1200fc0171f7e05dc01c8179003e1ac435b80250916414c3c9890b1202449c41282d5058e49fc77781fd0bd6477a0cbc4fb0e9905c6046835721b623dc0bc84b9009e1c2c1358f6112d50376158838301ba3bf207ec6b50f3e1c3a046c183229a05e425c804f208a47848ee808d01fa0264193837f026e05f40a780332036145a0a7cc2f08fa11742d48b0521ad04de9778f1481fb1b7c8a685a90d9204f42da87db10ce0804404830f06121aec7ca80fc811b45342d486c902f212e409e808d0dc216d43ed88670402202418783090d7603f40228fd3096903f68a688670b6a411492890d6811b05e48f0914d0b521b2425c804f208a0264106832706fe0c3c07e86b70e1e023426e90d681fb1ba48a180171232262c2d3889a811b01a402287050e1e22f4149808d051628644ed8a852536202c03a869d096903668a6886701b2019c44a829108721c2c36f8fdd1f222a343b084ae81b305f42d985b51e16026410683271f720dfc187845d052206d407e404f8306013c06c84cb02f1013e02786df0a22060c25f835721b616d42578fc5021f29b487740d9809e144406c8f61030612fc09e914d02fa1eac08785b30b6a05ec4f288f4821f060c25f804f0dbe14442578fdd146645340be865b0b52177a027c0d9030612fc02783571e1605f48a685b30cb6132c0bc850b0b52177c5198a391fba152c25881038002145a057c34921b61b8493c84ae809f060c00b807501b212fc82284cb02f2142c2948103229a436c37084af1432282402790d70916171c591404f899605e4952804f015d040e0c184cb02f2142c00b807501b212fc36485a902063f3411786e1095e434c50c8001006645c418d920e820703640c1801700ea41142d486c9099605e428584bf01f6435c93980331416434c7c8869b0dc22dda07dc5a9163d03660c18513099605e429780b91442416406c82b10ac503660c184cb02f214bc05c8fdd146628645068a09097e0d5c44a914d0d9216a40468ffd0e1e02ec03a87af01b21f6c43388090bba196c08140d9897e262c21b88630aa6177205dc357116e21ac21a880d112207c205cc0450a2612fc78b8f9b096216cc03a810b002e2462057d1030e6102363848069027a3d9c9ac810721b61f4203ccf151e7e10ba03ac5b30b6a1ba4482810a809f1fac19791ac80831fac4439010807b22b41dd403ba06e127a00bc04f0176013c0be8137007a010411788ef009e005c21d8865017238944488182802f013c087807903a604dc01e8041045e23bc01d8075002e0f541e880af052a02340cb80fb02ce148438783a3030205e43a5806102e2131435386d312563022046c14f011a2e7c06c80ef033101e609b803d008208bc477804f007601d40d380b91826053c5cf80ef00f2) (q (ReplayFast.packedGroup 6 0x269c114409581de0622046c0450d92006c2d887db027a146478d91b901361c2c15a926b14d60d5c80c8a810eda20ac404406d827a0104364801b0b6200d43ed86e1002e21941ab838d203225745268f8110121ad43538a81150e152c24f84e100da0f94058874c80db1d248d883a28083232496386d1002e05c200fc01f00da005c07b804101f23c64046809502e31fac1948887103502563ed86c91f9d023607c86c10da21f6c7e7404181ee01b400b80410fb603dc3708011011a01b400b801f003604f482280350e3612ec3648a0b142a497450889a70e0a3c643d781990d521b340b8874f034a01348f280951c9639242ae8ba4834b3bb40c44171851e0a94274817083331ebc78c8be50e920a3c15284e102e347cc033808282c707f40d541618316092207bc08d003e006c26180f710ce293c5048a350b6a178a09bc70b202503de09e87eb0652285c0368017119e007c261801b006a02349a1858910c61b4427384870b6a417432b865b03ea04045ac408d803616ac0368017008216c400d406d803604f496385b11e1616cc09e92c70fb60d5c00d9019003e01b4432808d0cb2178451a8a0d0c05023600881890be6197c756406d9e1616cc09e820306ae4b1c00d9019071a007c2368f5b08a60abc16288eb0e1606fc36e8ffb1faa0a8454a85410aae4ca200fc01b027a411400f850b002a12e404680f706ae0e3496390191e16080c03683050b5a01842d9831f1faa065447588ed08f2114a08ac1ad036211e408689c4821f1a1c11f40fb8062054c2ef81ad0362195c23c810d233103de00d801f0a16023407d85b5002e005425c80350b561b1c24e8a09146a178c431886701ed03ee00d808d003e142c00a84b9020616d400b805700ce3ca478c80fb0e160acc2d590390bc61384519874f1f223db2081c86310ce1fac40e40fb8b56178c81c8a3909c2152c5278262811b007c2858015003612e46ca80170082293c505809b0312007c28580150bf6006c25c8d95002e01045278a151336282c4fd86c90b621f6c01a86e100223efc508925d1e3226144bd845b11d6015c121806703623cb41878009022a1eec1a482830502108a02bcf19054a05aa00fc01b003e14940cf84b900da005c02b86e1006a01043ed8a4f0b621b2450590d10bf628440048e8b1e32203c4008e8c80af007c2da819f00da005c7df8525003604f403080fb0fd607141948057032a285c1ad816d08f204343439113011a0e9c2568885057a0f441b740fb897216b443385e31472152c52740578fd6015a046c0610036039c08681950ff607141bc88671bfa350c2038c7a80db006c09e8357071a080c1628d95149a0184227831f009f0654235401f803604f436e801f06ae0e3496390191e16080c2d9870b009e01b42368f5b08a60abc475876d1f5a3fea036c8670b5a1f6c36e926d11da2a5454782a1148a28343b18947100d013e785813d258e0e6400d85bf0be6013c43288ed123e16c475b404f9e1604f42f9818b1b2a0e341ab8a4d063e0c944ae86a70d5e080c2368f5b05720afc13e87c90e05007e36e813d002e23dc38582b321de29b45358fc514863d9c00f91bb0083233c28d401f8b6a3fec25b87eb0652001c7d7401b80363f34117916f011a0d2400d8fcd045e01b444a801f009e1b7447b80170a16043c7e28a4320d220fc3ed84bd00810236036801b1f9a08bc44a801f0a1604f48228309149a1aec1bf870b056643bc5358f6711fa0a3403390d680db006c7e6822f112a007c285804f027a149402286e100da12dc50c8f67011a0d241848a4d0d4e0dfc1c9885f00d20ac49958198811b006c7e6822f003e013c370850b0a4a011403684b71e8e2a5450c8f67112a060c7b8843b06fe217c03482b1265605c2036c01b112a005c03a8182803701b41ab8183011a006c2d985b51f821ba48b0401b809e060c00f84bd00da0d5c8a685a90036036601986c9041102360c1806d06ae006c00f804f01f6023425e80d920d23cfc7dc408d8036007c285808c81f701b400d801f0a1616cc785808d82fa0ad4385829100ca03bc0da8255239901b60c1806d0036007c28580fb006626048278a7521de436c046914c81f7006c0368017003e142c03a8045097a08d425840af808a481a046c045175501b600d808d003e142c02785250dbe01b436086a90da200cc0c184bd0b52434c2d985b511ea436c0b1820c80db03ec00f804f011a005c794801b027a02bc0368571021a1d343a481b508ba0a3c45688cb006628140ec89f281f7007c02785250dbe006c28586ad1e0a06ec4ed88eb11ee3f14129810a815f007c02785250dbe006c2858fc1014323dc0dd406d803e013c292801b0206186c050806d009e023400f84bd01f6005c794850b0e92232c09b80af21b504de09e813587420c32081c0fb009e007c291851f1ec2023400b8f290036040c3a6874911a2188c03881fd01c20b5409a8c0906560a9a09ac01f009e0fdc292412f80221672081c01f009e1494036801a81f7013c00f8525011a005c794801b0e2223043a4806d89c200cc1258ade8037023400f804f027a411427d806d0a3e148c86b806b1dde1adc354848b23be0e6400d88c117bd01b6027801f003205fc046813d01f61c3c1d1806d06ae0e6409781030d461a9c36687e918120c8402892311492) (ReplayFast.packedGroup 6 0x1c2c159805b0d8a01ec2d6810310c6012c552851905a2276c4ef904f150a3e2453a880d11161d9c3b681e30e421074616404b80a601ec01d805b01f2007c1c580990566436c10683cd063e3f0409e823b00363d840bd820503ea06541398265009601641648acb052a4152029c10310c6007c988801b00f616b401d805b01f20e2c00b80990b66014c32b868702e217840b0912d1465014e081801f108e16cc01d86df0716005c04c90db041a0f0c1e783cd06fe3f8c3cd8053008a14645a381d502e203b488240538076016c07c801f0dbe0e2c00b809921b608341e183cd1f8204f411d801b02c2045414a846500a610145f14161803600ec02d80f900f6007c08188630132436c10683cd1f8204f411d8eef097a469481c410380f600ec02d80f9003e4c44362838b01320acc38586df002e436c10683c3079e0e4c00d810302c223ac0cc89850f361d941188a6c8333170c2d980170cf61a1c98581711ec2272428f8073114105c636f80450a3207940ea41618e161b7c00b897f12fa24b4343879b008a14640f289b0820701ec01d805b01f2007c1c580170132436c10683c3079e0c7c7e0801b0f7242c447589070d621bb43738103130a1a1c0ca804b803e0e2c86d8fc100963f6402c806111ea0052081c03b00b603e400f838b01320acc38586df002e436c10683cd064a0dfc7e0813d0f361f2c3b28465049229ac01b8f67039501ee01d805b01f2007c1c580170132436c10683c3079e0c947e0813d00221704299898521621f243e586ed02c1016e01d801f0716005c04c90db041a0f0c1e7801b00b60044299898507ba3ca202dc4bd003e4c4400d803b0dbe0e2c00b809921b608341e183cf1f8204f411d805b00f60cc428885191e5200543a7857f130901ee00f805b00760e2c00b887b00f614648bb801480f7007c988801b00761b7c198405b803e00ec36f801b2622142c198403b803e0e2c00b90db1f8204f400d9311208a264c3748905021621642e088630076488425e88fb0a161a74198403b803e4c4400d86e90716005c482810b0b8216b42e185c51f82436c42c8099041a0f0c1e78393072a00ec02d844b097e005427385270c4601ec7f1877f1bc2368c2008d2880f718b4715405b803e436c31d8f610716005c7e086e9120a216443d810b0b86171404c820d07860f3c192813d208a3efc292819f00f63f8c3c7819d049219ec35b871700b6173a01dc01f2622006c374838b002e241408585c10b5a3f0486d885910c616cc04c820d07860f3c1bf8aa513b63f1451b80b91f7e3f8c32b85e0803f06ec1ab8199003604f480c838d03722a040b8801f020600ec07c8513008a1b143ed86e10f4e01a43848a7d097207ac23687b10312114407982af018106ee0818199007605c400f85130d8a1f6c3708e81135644720b8c171141606e601d8221033105c60b881990dc2023400f4171820606e44ae83570332006c09e9019071a00ec36280110b62087c384817118ea07b443188ad08da3efc4c241b98332006c2d881990fb6040c37080110076007c00d81b9008a06ea0e8c189037f03bc36141bb802e3efc3628035149e127c15884b909c201a474085930b3a26ac28592368373066400f851923750666081813d06524b1c00b8887119e125a081c03b003e006c081885f0432276a081c13d003616ac94e803b0d8a219c384810302e31f6c09e8a4d061e31a44044103827a4a7401d85b506921b847ed40b188d607dc8b140418a96070a01dc01f003604f40208103006a16ac05887d90fd616d401d8357203201b625e88fa80771fac35386b50206005c78c803b054a01b427084e917bd01b608186b50d4e1fac01d82b1051e005c3648069093e06ec5058a87152a3e4404d92ab050a1ebc34d837f00d900ee00b8f190d922f943a886dd265e138401d40b18082006c2d580350206007c09e904512ba005c058817109c206640dc87af037e2f945d686c10fb6127c505854b1f222a345438809061e264c50b834906fe3b9c41d41bf92ba005c09e801f0082006c01a85ab016205c4270819903721ebc081829b054a08ec158834906b60b1c0dd8a95107223ac3c88f450db220ec34c90cf0c8106ee2a59023154e127a0dcc10311ee06e40dd828f047610bc1a489db148620e20ddc6dd002e3c643a58bad0d821f6c90b932e8373005c3cd8f290682130c53681ab91c612620ccc5b5008105c6058895d0082006c2d58035003e06642da8170833302c44ae80171e32010400d85ab0206007c09e87af0e621d243a786cd053608ec158835b069a0b1c44b8d4e82e3005c78c80690dba23dc15b81710f363ca41a08d79098629b414788e30ea21b0424e41718e161d3c224828f257102c64ae8041003616ac00f870f0e220ad416885b5016224a43278d488163010400f895d0e1e0b4447b82b5003616ac6a9406d8fd61f6435a86af02063fec7b888eb06921e4452682af061e2a9c4044041803604f402086e1003e01a4022806d1e3203dc794805701621a9c36686d312ba05c415892c5031105c609e80410d92006c2d88035002226b44d588e3133e127c270874f0eaa0a3c14d823b01da01fc49581b1023503de02280350976144c0e740b180da3c6409e80410d92006c2d880350dc2007c0348f2900ae02343878be50e920a3c270849f142a))) (q (ReplayFast.packedGroup 6 0xd5c184832d002220c40488b15021d01463758050821f1c3c0bb84fb0746438403d891d0a42044c824410b80b60234048803b0fd601a43f4837f0e163ef44ed89df209e3f147c48a7501ef0ad40228f150dbe146484080c10ece13ec076879b00e9024605a801f003600c41488091007602343f5801f0522006c0db80b506ae04f4184830f0fd20dfc02d86d1134627d453f83b7115a3d0c52a8886816b16ac00d409980363ce400f408d80b600ec00d86c9011a1a743ed804500d203dc04c91410a1614649454099807602343ec80690fd20dfc3ed801b0b6200d400f831d031217040d98f35116e118c1dd89e713de3e44333408d8d92006c2d8801f063a016c01d8357208a026408580b5060a30241bf86b50d4e0114370808d074601b4008810f1016202445688b710c62962087c011006a2a1c545854b13f2127c2708755028606dc0d9811682170264364801b0b6200d405dc0450a261b8443840998d92006c2d8801f063a00ec04c837f00d202ec25e81890b8206cc79a88b708c6202c93383ba8177011401a88fb039e218c94740b58dc2023405a801b0b6200d400f831d00b61c3c1d1810b068e0a4405d410b8da6091c081c74b0e9a22b4270926e8177006c00f80b5036e00d418e8171141e46240c9886711f502d600d801f00b602d4370808d074601643699114816b006c02d801f0546445203ac4b9097a04ba02dc01f00ea484c00f801b1502042c02d4091941e062202dc9ef00b600ec00f82930122043c45e803b00b601d415a87e906fe3ef48278a7513de007c1498091021e1b1c505870706ae006c01a80bb093a127c25c871f03ae142c05a40bb80ea00ec00f801b0b562e8a05ac7690ece23ac36c86dd201d024603a801f0526297436390b280eb016c09e803b07320d5c00f801b00ea22e4149810313de2974540811b0fd20c240488a7f06fe0c3c0d681b3077207dc08b845b047e06240c3867d11ca02ec19686c708b61c2414988b9200a1ca4270894f01561c6415482bb08ae246444c8d65191602d45e940bb803e006c36285b10175046e45c87d90fd63f0418e86c510ca2012081cf91007601a421f87e90fd61b14081410f86ae04f4184830f0fd20dfc00f801b14fe0ee40d681b70366116c08b81f7021d01d600f803b0f62016c7df829306ae006c09e86c700ea004408189ef1502042c08d8533031e221a08dd17f12f606cc4568a7e82171b1c3f5818f1f81040e7c8803b06ae04f40348709087e1f4492e87d90fd101d6363801b006a016c01d801f00ea16ac25e81c30412282c9238f91052619b202dc05b01f200ec00d930514163f7496b80b90b823cd202dc4e70d8e007c45c87a3008a12ec7af875c80a7021c03f84e101da167201dc01b003e042c18e805b036e00c436485b102e200ec270849f037e28544cd80528077006c00f805b036e042c2d8831d1b42005c01d801b00b600c400f81b702160c742d886830d9205340b887af0e1e019452784b9008a145c008920d0b3a142c076847b00fe1a9c36686d325660a3c37087db0e9e22b4081818d135a0d1c5388c09023a046c4954171803616c400f831d160226820a6c06501e213a489f80808217016c032801b0062007c0db810b09d203c4040899d1fba1fac01d8017029602e47d2410b8fd6006c00f805b036e00c4032803b002e3efc085870f11961b4422487c321be138414780871342238c24c84bd110e476a085c065052e13bc79980871346273425e818908ba0794077821c80f71674013859880b700ec00b801b00f6016c08587eb029700d425d92d714322824982870f0f5e232c368886f0891042e03d801b00b64b5c1ef8a18820700447e28a85096e2944402405b80f6007c00d8103021612e4363805b031e40f4527405b803e05c40858019002200ec00b8fbf00b6166408b845d0232040c00d81c5110e11f44c288ad029a041a02dc10302161b1c00d80350972007c270805b0935042e081807b02161f6c37086c70036007c474818e8217042c01d8171008a01ec3708011002e3efc443814b0b26142c18b84b68297006c01a8171002e221c08186c7007601140088fbf003e13841c18069020e0a4c4ed8f9111c6263c4f78a5d093e05240a59003076e22b4887410b8206042c00f418f863a1f6c2d8915682e3040c03d803b002e006c36386e1008a15a425e807522f1016e02d8a0a82c31b8402284b4821728647b38106820701ec01d8017003e006c27d8731063a1f6c081806d90ce01b2081c01b003e00ec03d801709f61cc418e85b1020600d436986cd0d4e1b047df813d00221b840228755022e044c08c81b308ba24ac186830906fe0d1c4f3888f06e64bfa081c01709f61cc43ed82b10e1e3efc3a48059115a0a3c0348383050a276c54286c9101501ee01d8017003e006c8228fc121b608343748905061e403c42c810b10c621fc29985c5068e093c123818f00f648843d7852d00b101ee2d688bd0d8a07bc406405b9f22041a02cc70f032d014e0c485ab02a9012e8c8830d0fe624a201dc01f07063ef48278a7500761464877403b803e0e0c7de904f14ea277c7c489db1f8a0b4438582b7002e436c02286df0a323c544458f8b096e1d9c3b681e50ab6107434381890ba233da00fc01b027a411400f8fc10132436c988838b06fe264c11d803b0dbe) (q (ReplayFast.packedGroup 6 0x42d202ac01724421b7c86d801f1196112435685ef1dea16cc02a40438dc2007c01d80430a16028429240558076005425c801b003e06dc02d89db1f8a26ec02a40438086006c00f81b7007a16ac7f98ef4808700ec00a84b9002e006c00f81b7007a016c02180950e6216ac05a40958076005425c801b003e02460db8f3280ab1f3425a40438b5a0ed201ec05b0076007c00d803d00860c7402a801701220a440db80950a4a067c25c85b10d923c3c5279221142a1b844cd80b70012002c3dd40958036010c048801f052206dc02d805507060c7404a818908ba03d44c6409580ce02460c4801b008600ec2d8801f007a016c02a8383002e0c74008813d208a06cc22e89e7115a22f404884bb012e1c6c004800b142a073c4fc850b12ee00547b186a90d9a479a048c525011b3bbc792405b806a006a02ac03b1b2a00542858f0b0b8200f40cf85b300aa286425d8b2c80ab006c01d803d1b2a067c1ef80438076007c00d813d0fd601541ab8f0b061206242f9830f0366016c50c8f67137227c4021405b8076015478585b3031200f47d286e1011a000404c40558fd600ec00f801b002e0e0c443805b0526024400a80d7012a139c085845d0d8e4c149308a0b142a01ac7c889f9019e024c02a86cf0999042e06b801f00760a4c00d891509b1025604880d70076005425c801f007a016c1498017110e0e0c3f5801100363efc01a86c71de2126c5058a151f2227e40678095012611740fa819a81af00ec00f884b0035025635186a50f25024600b88870022009c2fe801f003600f402d850b007614940c4845d03660a4c1c187eb027a05cc184830f076e27bc7ee84bb0249016e00b906c807b006c00f803d063a016c50c89b9031206cc2d881548097007c3f4837f1e9900f602d8a1913e226e47b3803b003e006c09e87eb007a0d5c7858309031217cc18781b30087010c0058cc8807b005c44387eb00b628644f88a0900223a0c01e85fd0972009c0c48707003e115400b8887038a004401d8f61003600d436380890172127406b816d262a042c048403d803e062422e801b0366005c44381c50fd6004409e85c10b7e05cc184830d00960c3c1bf803d0121016e0c4805b003616c43f586df006a023400b88871d061c1c00f845503660714008803b1ec202542fe84b9004e035c98a8091021605b40de80b88217005c01d8f61027a05ec2f782050095024600b809081af005c3f5803b1ec2007c09e88ad117e47dc05c81fd02da04d205cc06b24fd025600d805b0b621b7c01a808d002e221c00f845d036607143f58011007604f42d985c10b7e05cc04c804b06120c34004830f06fe05444dd89f3077622b4048c97f12f60b9423e408d8036007c0d987eb007604f41ab8f0b061216cc2f9830f013200240038151136e26ec7c889f30085016e0c4808d00b6005c36f8011003e006c0d980910a1602540aa89b70f023e44159870b1e023bd43b388eb05261e6c8e4409b89c2126424f84bb0d8e13ea04ac09100b6005c01d8f61003e006c09e9045012a3f0486d820d0b8214cc858817b031a1ac406b8347049a00aa04ac0910d92142c503805a8123007c00d81b3011a00ec00a84b90122368452740918076005425c801f00b6117400d81b3002e3d840e28091115a232c46684550e0e47dc0358eef003a03940ed92451815024602d8017110e1fac8ed84b9003e006c0d9808d006a1b1c78f408d80b6005c36f803b003e006c09e830f063a432c11787eb110e0c241a480950312024404c84970b661c1c22a88f706fe005c4438011115a023422e8015097200d436391f7093a01ac7778a0b094a468a04cc4b70b7612d204ac6d12531024600f801b0366001c0008009027a432c1bf8153136e3e4409b408d804e17f202dc6df0076007c00d813d06ae3c2c6ca81890b6617042f980150366142c25b80090002001c0a989b713763e444f9809b0fd642fc021c01b003e06cc3f587e906fe10fc8ed88ad1196118c1dd403b807602343f587e906fe010c7de89db137602441ab813d06120c3c04c805b007602343f587e906fe010c7de904f14ea277c7c489db1f8a1c2c03480f680870244046803b06ae04f43f583090fd20e5c1bf805b0732007c00d8095008602e47ee8a33021e042c0a5410f897e41147e484cb163d042e25f85b51ed5010e387830f00d21b441d18043021613ec3988749102e262c43484bd167239345e1904100eb017c37284ce80870e8c38786d1208a03b402184fb0e6201ec3a48657102e262c2da886900ea17747e88160808703b41d1870f00d21b4401881b7052203bc05a873100f61d2433e8673102e077c0218869184502d62708087097a06ac4d0409580b61c3c048808d00760d5c09e87eb06120cb418780690fd20e5c1bf86d1038a0e6400f801b002220c405a83a3021e0254085c291036e00c423d8a63133a26840a18f9111c6138474840b5811a3e9402d803b06ae04f43f58309061e1fa41bf801f0036062407981b30a261c3c36892d70976052c50c8fdd08c6197c4f88a25076e0eec2b0828f13ad0246046803b06ae04f43f58309065a01a43f48397038a016c1cc801f003602d40088831012200d408580451f4a043c96b814b1432288451789d10292044c6c180b50311044e01d808d0fd602d4085813d0732016c0e287e9072e) (ReplayFast.packedGroup 6 0x408c1c3801711961b447b1828f226a0244008888715da240448587af130a1cc4387806d07ae125a036c831002e004444388cb130a3b441cd809700d644ac05184f500da188a04bc45b017a3b52048ca450122006c03f85b521de1b7c7a390230a324d2c04c4091802e232c3688f630f5e1c3c14784bd00fe006c37085b51e8e408c25784b50a16001c1c381d3023d01fe00b8042808301044de406d8276058a02dc76d0ece23ac934404d836e0452025c1b100fd00f6292819f058a2464073858f0f2900ee3f285b310e6028400f803b0fca21cc05086df097a010c07c92a5141628545048fdd133628d425a90690012001c02585ab0079012e25e801b02fa07c419d8a1c807b03ec14b809080771b7c43987e50b66006c022851900ca12dc0198a19247a28241308e82803f1f9443980a1003612f400f8f1514323d9c01d852f0996425c0eb403b8fca21cc050801f007616cc00d803d097a3c5450c8f671412146436f80350096070c97c81a8807b12f43f2887301423c54510905914323d9c28c8045003601a415a870b018203b40f9403b897a3c5450c8f67141221cc3f2801b007613ec0e18e7b22a100ee07c8e82806f13cc07c84f4805b135c29a401f897a007c3f2887301421b7c2e185c50b6600dc016803d0266469c42c92ed11d623fc01d8f610a16144405c84f309f207f4311403d9ec212f436f85b3006a16ac04d8a0b1fba12bc285851102de02e2016c4bd0dbe006c01680390b56026c5058fdd1f2212d425780070a16144412c8c2e806f01ac7b084bd0fca21cc05086df003600f40168039006e16ac026804b0a16144461780151dde133c07282670591012e2d5812d097a012a026c01b025a1364080850b095e434c50c86990d8e3e648c584d4807b01ac25e87e510e6028436f801b009a04b401a85ab007a13642d7850b06264c6425790e502b101363f2887301421b7c09991a710b24bb447588ff009a144401d404d826601ac77791df0912147c26f86b9009900f625e801b025a00d42d5803d002a142c025c4af21a628647ee86990d8e3e64519918b17f6015a01ec5ab006a006c096806b1ec2009c2658c2f1dde329c07280a7051e0abc0d68153136e26f44dd8f910a9627cc2b481c3268a2a9a00fc7e510e6028436f85c50b66006c00f80450a3212dc50c803d1ece4774025803500d248f2025c03902f214bc29a81190f96135c0378973014e39ec790403d8dbe14642d98045096e28647b38a0910e61f9400d8065266612f47898cc31fd5007e3f288730142006c01e801e808721cc3f28e82807b1b7c43984bd23ba005428584af143228247b38f1311961f1454d890908e225f200fc7e510e6028436f801f10b24bb447584bd23ba0054285803b895e3f145368f00803f1ac435990d7003e03e401a85ab097a477436382090029007e35686a3019d006e00d801f0076016c01e80430b5612f40258017012e09a413891dd002a142c0368fc121b608341a3887301421b7c05a86a30d5a02dc2d990d30d8e033e46587c5053a1d2a05bc03b0086025c02d803d003612f4025801f00da436c1388269041a0d1c00b887304e63d8487188ff0f7102d600b887301421b7c42c85ef11d616cc25790d31f8a1a5c5368efe81431ba4482885880db477400a850b002e12f42d586e100da16d425790d31f8a1b043638a6d11960a748778f62812f00ec01e8043097a012c00b801b0b5601ac02d8f61003e025c28580a103ea040407082af016e1b8403685b5016a12bc8698a190d8e282404d8730816f00ec02180a102023d8403581f501c2025c00c850b007a12f40258017003616ac09e90db02f616cc05b878d0f16403c1b58da3083a31aa05bcfc1055e005c36f870b05920cc425786ed10e63f1442c8a6d1b1d02d636f85b511ee2cb48698fc50d2e29b43b640a1812e006400f803d097a012c22e80a1003606541ba8379038a0c746b640a1807600f402184bd003616ac09e9045006e2c7c0264097807600f4021801b002a13648f082d280db0c7443387db11f5012e01d8f0b0b6600f400d80430b56016c036849d09321a5434b804b143228d425785df0a1614ec617404b86ae012c3f58c09061e1fa41bf803b040600f400d80430b5601ac02d8f61003e3d9c4dc91d702ae04040058095a66e0382036c35700961fac604830f00763c2c2d9803d0036010c2d5806b00b6007c5058a151fba266c8eb815709b204040049069039a4712025c03b1e1616cc1ab803d0036010c2d5806b00b6007c364806d18120dd41a3826d032a1364080850b238a12f436f90d28087010c00d801f036e00f402d85ab09d2130c24c8a15134e0a448f740438096019c02140558a16149425e8fca80970a4400f40438036007c0db803d007604f402183571e16080c2d985ab00da30241878155136e3e44025805480db00f400f801b0fb21fac7e0831d00d9015629282c501fa3e1c92380e701da471c08640438036007c0db803d0076010c187822f00aa1b1c79984950cdd0156021830f0036007c18e82388087006c01e803b0086015428585250dbe025425e8330812b411400f80431f823be400d805b012a06dc277927c812b005c4398e8280ab010c00b801b003e06dc01e805b0076005404b80951e5216ac05a8054812f007c86d820d003600f48f0834704da)))) (q (q (ReplayFast.packedGroup 6 0x1bc15a800f11d6006c1c286df0a324cfa037c00f003a005c48c88eb00d61c2c36f806f1dde006c1018c2f1ec20e1428580e1055e1db45368a6b1f8a3d9c143828d051e001c6538055019901be00e80171232003c36f88eb0a221c2c3d0876314da3f14539909314d63d9c03789bb0036062407e818280df14443d086df002e1c2c03586590986159c259801b04063d840768007070a0252020c4631cb637941728a40801f027c037801d002e24643858041123623ac36f80a50f421d8c5368a7311c6424c00780ed020212ec4f0400f80d628c41528ca70e36003c26487130a55029604f804100de01ac518801d002e246438582a511d606a477780ab02ba329c05681ad02ce004c981812d001e00642ce879b0ec60644536409f80de01ac02082a5003a005c48c850b0a223bbc653800f801e12b422680e48133055c187809e80df007400b89190a320104152806f0f363d5400e801712320ad447580890e16465a037c01d002e0104152806912320ad402288eb0ed229cc7c480c101da02ac79082c30035010600e8017123202943ce88eb0082452c25e80110972146436f87070eca29b47e28045096e16cc8ad801d002e246402080a50f3a23ac044914a8083010400e801712321b7c38388eb0f3a02943b28a6b14d229b47e288e30386004406e822710ee35e400380990b6601bc00c85fc81bb010400e801712321b7c38388eb0f3a02943b28a6d11c6070c07c8eef00d60a3c05480cd8026029e2e08988814b007400b891901f20ad4777806b055e3d8410180e080df03e400b8c2e808300e400e8017123203e403591e91dde2a44053846305262aaa00ec8eb1212241c47f89050226046c01c801d02f2142c020806f014a1cb4653828f1dea413c36f9172814b01ac0bc8eef01a6033407c82b314620e0c29584bb0912187c67f839f14b501be482811b006e044c00e81790a16241c48488eb00de006c00586df0a561b243ee84fb0e0e3c743b6406f920a0acc4844041822600740bc811b120a241c48488eb005a05e402080a51462015c0378530814b05e42978f2901ba1a1c08b859c80831c1c02286df04d6043c25e8a6d002214cc7e283170165007648480410972044c08d8905121223ac00e8a6f014a04bc09a40a580723c8453783870d9201ac36f813701f23c6415280a501fe133437d86ff0e961adc35c90d6826f3c8401c80570e0e492415989db039504d602b870704d5007625c811b0226241447f89090036060c00e80450dbe3c5428c8a19240e3e647f8401d8702132c00c8eef23c2477426c801d08ba053c23e839f15f104be3ee86c9008a145425c8a82823f00cc28b411d838e0fba08dc11b00361f74364890512121b7c13a411b8082242208cd0cd254904562ea85330209044e482870b1212241400d800b0d92002c3ee86df26ba18fa087c2b7021714643b640fb858a149477780e481af0c641ac8826819f0dcc77240c7a1520a6205bca811f2239ea044c01b008a12e425e80110b82060c2d8882d063204b43ee86c9006a2f6c404407f8036286499a818280db031c19f40638d4617fa020c01b001701040c68017001602dc06b806d1e9e03e4020818b01f60044439807f119e033c031827c80ff005c005887300fe02dc03680410312060c09687e507020c4c0d9845d01fa26dc4de89bb1f6a152c4f982f707762bbc45686a3011103f601a890c819f21cc3f288cf019d02267a780f910e61f9486f881b0d8e00d424f808909c23bbc60e40fb8f9208aa06bc6ed06ca17ba067c6d50672206a031c4770f962612020c00b002e21cc0209151016e010403f817d08ba0e0407d8f61097a002c00b8f4f0dbe01b438386c701fa27f406b92a509de04e40f88297036a28544718007134e27e453084b3010a0edc39580ed05e21d6403180ce81af04cc7b0806d002e3d3c07c803900d63bbc8d385ef1f1e035a07ecf671ded03ee05b804100fe05f40998f6100da002c00b8f4f01f221cc50c8a211412280c952803900d63bbc8d385ef1f1e45441c0845d01af0d24067c14508490106096800b00da010401a85ab1f0a005c43988cf16ae055a05bc00b016e170205ecaff15fa435a05bc017001605cc01d407f80da01fc50c80b59ece41f203fc00b008a005c439807f0dbe146478a84b7097216cc25e8104814300c4032898e80ff002c00b88730fca3d3c05085c106ca01fc00b8f4f0b664b7c7df8905097a41a40bc879523ba0b1a059c4b5059612da03fc387025a02cc036400b80da01fc09691690015025e5058fdd02c1002e005807f025a01b41c3931f13d2152c982809681470044300409780da005c7df8525033e12e436380350936127477885ab00210246505849c80ff01fc0c1400b870e01b436386dd0e0e1f7c4b6931f0016069a03fc6e10b6a01b436384bd14a6286425a8009143501b600b88cb00da27a404880a3016a01fc3ef834b012d02d61c380a38122005c75d4091812201b454a801710c621cc47b86dd00361f7c839409796ae0be2048c0170086006c00b87af11961b447b1806d152a27a43ef86e10696024441f883b11d6218c4be8497061e3dec1eb4091803616d40088887130a125c1b983d723c6060a036c01711961b4404888870fc63d1c811801711960e1c036870b05662a6c12c8287000e0a3c840816a80db) (q (ReplayFast.packedGroup 6 0x16a49398683141603347c88198810b005c29284dd244100be00d808d001616a400d808d00060e1c0cd858b033a005c0d3802f0f5e1c3c9108f19019a142c29480d3010a11e432d80f510b64d5454e8748810b005c00d808d00060e1c0cd858b033a00bc910850b1e321ebc0d3800f12fa3f8c4318657010a28a43ad817c810b195c0cd808d0006162c0b1402f834e019c00d808d00060e1c0cd858b032e05c40058709052a050c27589e313b6277c7c89093134a29743958f110f4a22c445d817d206a1b6c371865b01ea020c0428561000a00bc0d784ab0a1a143c17e89d304ba27520d3c0670036023400183870336162c0ce800b002e14940749221055e0a5414289db11c6047a0cec17106961b842da8d7d0229066e00d83ff0015055e096815683330abc03382848007065c046801b001616a425e86df02e24b048d880030121065e00d86c90015064e34a90351f8a21f400484b2822b002c1a592a2811b060c00d808d0b820452046c01b025a002c37093470036002c1c3934d13d204b404680451605023600d801100160e1c9a689e9011a0d2c2a581e10036002c2ea8014811b29148118017153643bc285851101190036032800c822b002c00b853300fe0d2408a4191806613bc5168ee1093d063e439801b0016138a0c3c70f0f5e44e20c2c6c70e0e1b740c292bd25523e440f4843b00ce10fa0c2c4ef00661b1c38386dd030a16a424f8a0b03d2006a0c2c6c70dba3ea43ef84bd041d05de09688ad119206dc1c2831305220efa0b7c16f038e4bd20b9c513008a42b47ee8a250ac23fa42f441718fba002a0b7c4c302db196c3ad416b8cae196c8c341679e7a190a0a7c6c90fb6219c78385a920ad02fe096803100ca003405088d713d626b4157934d138202fc1bf814e82c728dc2f34159802e0abc15b80cc829f078c1a48458815b1b444648bad015a1d420a6cfa70b1e075a0a5c79b232a3ca20a4c00f04650516007933882870a544e541418dc23d2a09fc6c51eed04f67968182820f041c0a041378dba49b209ad2f31e4100ee01d85c080b30e8c02c412f8cda0b12095c8cf075d04760228b4e823703c41c44117801e4a4a089c0112391043e15a899082171ba48a140e58d8a459a06ec7330021033638785768197003c45540a584820a7a04fc00f1f650266007900e8127003c42c4063801e018a028c36100a1023e28f892080ff003c3dc4049942a288425d8513169900fe1b18045001e170403f87b91e2a022443b403d861e00c40db801b025a00f40228065130e3e4a01ec01b007e04b40db8031061e00f438587bf2276276a01ec2030fca43e419f9285007a21dc43a88790092006425d85ab236901ce46484ef0d8e4952016c6ef08d60472014c033130d008e38582b500dd00760db90c92699003e01184bd030600a400e80170d92008c25e89190dbe003c00d81890362023a014c01d002e246401184b903ae142c25e800f00521b7c4758877005a147c03980930c1e007400b891b0b821a12049c6d110ee004400e8017123644c42fe85b923a901ce3ce885514d629a47c6402d8046007400b89190972075c48d802d0a6a136c0078065003a005c48c870b056a027c144901d13020a3c36888c90ea1008e00e801712321b7c47580231e2a14649154023819a211c42885b3003a005c052800f12321c2c011817d124e00943ce930d1e25009600d80170da23fac0da8291070a1efc2318f9113de024a011c0cd10a2006c052800f003a005c48c812d004600dc0654023803604b400e801712321c2c06685c3108e21442d98203014a00a448988eb021a03740c280370132142c0eb8efb095a133c011802500e61bec37f870d0cfa20642cc4099803604b405285ab003a005c48c870b019a211c2d9800f00661b7c25790d314321b1c7b389b90f7e026206ec10d0dbe00843d48efb055e142c7d59068819b3d8400e80170406029400780330052246436f891b122623ac4c4812b004204cc09f813b0b5600dc3f2870b01963bec086850b0a3e038431182af087a19f43b6823f14da06b430240cb8e1616ac01980170cba06c41998153136e266c7c88a3d0f7e179c464886323b50296052801d002e003c48c804500fe3c52052c01d002e246438585c103120d8c0078033014e060c09581b1006e1f9443b90b10d464bac4db89bd1f22152c3df8f13119244c201bc0d7101d00a6007801d002e246c48c80290a56182c26b81f9006e03d427484bb0032032c7174037803a029475884bb003a005c48c85110f421b7c4758036814b007400b89190a221e8436f88eb0cb212fc01bc2370acd00a600e80171232075c28887a123b2132c01480110199003e00e8017123624640078037014a03742958fc303ad037600e800f014a005c48c8037123614ac00e80171232075c052800f0fde1e8428884cb019b3ac474a40a5801e007400b8919014a160c2b881d6815b15bc2c081d6814b029400e80171232075c25c800f09f61e744758c2f056a452a052c01d002e246400784fb0d8e1e7438384e111d6142c052806b0dbe21545368a6b137629a43b590bd0e5622b445c828f0036080c7b080e1088a10f41f683f1061e0cec0d6812d015700d40a840a5803a005c48c800f123600b204fc01d002e2464475904f14ea01be36f810a801f007400b89190e16) (ReplayFast.packedGroup 6 0x144404984b90062006c09686df003e000c10187df0b6a3f7c03c844b095e11b478c8a191e8e3f147cc899f152a29b406d805b004e0abc073811b00be032426984e10dfe3da2015c09300621b7c001801b00c21c1c060803b01ae1f742d686c525fa00aa01dc00306c600ea060c02309721b7c00d87df027101860608060808716b402140c18e16024c794801f009a008c25c8031003604b400187df0b6a01e478c85ab08da054c4cd8a3d0bbe178c32b8863130902f63ce930d2549024e05e8061804612e401886df003601843ee80b480c3008c00183630fca018426787010dea024a05ec0230972006c2da886921422a5c4cb917480471b7c001801f0406006c00a850b018203e43858067017a008c2368f1901aa003c1b1845308ae0dfc157828d13b6413c81a8a75269a21cc02d40d5818212fc00f80150a161b7c2da84af1432282406a40db8b6a006c09686df0006007c1018f6524963fec1a488eb08a5035601885ab25ed008e05e80c101f21c2c25f801f002a142c00d80b9004616b47ef80428183007c00a850b017a007c0268031003604b436f85ab097a054c4db89bd1fba152c257811f0b6616d40c740bd803e005428580670e1600c400d812d0dbe000c00f82030b5612f405c8be9001e0d8c05e846b036219740a989b713363f7451e84af0bce16cc431807e817b1c2c36f845708a60abc1bf828d13b6413c51b8a750ece1db449d89350bcd02e600d8313036e3fcc65f40af800604ec8cf40a3803604b418985db0c85024653989a50349023678c890307221c448944079825a0c4c65f83851ff101be36e801b0fbe007c7b08003040623b44348137106e16cc272403f80ce006c1488cbf036a4c4a011c12d062632fc810887c803f000c00d80230972007c07c85150e160ad4034803f0dbe3c5403c8a1914423f141478f6720b229b47de89690ece0dfc1c280f30f420724239808c807f007c03482b5004612e407888af1e29007e0488183004612e4001801b00de1c1c36f80450a323c547e28a6d0172028c1b1803f003e1c1c05740b9804612e478a811900df024401184b900360ad403480450a323c545109059018205f407784fb00dd02d62d4802d8d9200b2048c0230972006c096803500d2024200fc01f031d024602287971e29008e00181d70a5e008a016d1b10121008e011802d0305008e0118707008a1b7c00181d70a16006c0518363007e12f478a8fc514da02d401dc03b031d02d6383850b015f1e7480640a38fbe16d425b8a190d8e3e72011c045005a008c00181d70a16006c27d806f1c8e3c52037c70b007228645108f6720b23ef484e838501da3b8a016c0230006075c285801b025a1b7c02280b50e0e02e43ef80a3005a1b1c6c5863f1d96176450f89ed14da12dc05782b50ece01bc3cd8833138204aa016c00303ae142c01186df003604b405a8707005a02e6022800306c600fc36391410b8221dc03f40b5808a1c2c0348035133228bc5108a75135603da057c01b01fa0622016c02d0e0e1b7400d87df0006075c28586c70b5600d47658a2d13b629b4770849f056a1d9c391842e81471b7400181d70a16204c00d402d80361f7c011800303ae142c15a801700ae190c1c28b4a8047008c0168182811b3c641f8408580060612016c02d097a0ea4952403f808a006c04487dd0d8a29f2016c0450dbe008c032800303ae142c25e82b51e2a01e401980af14322884148833b11923d9c82c802d01de0302011c00303ae14bc018801b025a000c0eb850b0dbe0114006933513d629cc50c89ab096612dc83585b3010a00fc3ef80230e0e40ec51686c50145008e36f870b0046052c47588ed106627040894085803604b40188065008a175c4de800d13be000c14c85cd0b6a1bbc0a9800f06c606c4996402f8d8a16c40c8402b82ae006a00bc70b0dba006c3ef88ed0eda29b452185b5026d001636385ab0321000e00d8017011a000c0cd8133005e00e41c380051ec2162c0ce802b010a132c05c810b01d21adc06d4085803200ae00d808d000600bc1c3819b000a162c0ce80390266469c0358f61016a005c0bc819f017a060444f897100561aac0428adb057a1dfc0bf8311197902160cd808d000600142c5801b005e0e1c0ce800f00d604cc01c8f61033e02d405e889f12e200ac35c8181234e005c15787910cea1ed40bf8cbc801716a409f92e501c9001600d800b016a066c0468045010a041c4ed8f9113de00bc1c3813302e2058c06a92c3206a238c17e80050a2d03560058315117a4c2205ac01b000600bc1c3819b011a005c3d7870f097a067400792210a1602d478c82a500ae1d2c3a786a90d5613d486b852d01aa191c46940b5802e000c00d808d070e066c25e819d2442142c1cd817d016a035602281e51f063df205ac0170006006c046802f070e066c25e819d2442006405e402f8336000c046801b002e00bc0228085022a02d425e922102b20e1c28584b30d36035447e40b5833605f40a1802f008a006c2858a71016a26aa0b1c19b02f9050e001801b011a066c0178045010a005c91082b101aa041a08ac01b011a066c0178045010a000c00b8a191ece0454285907d244104565109059033600bc0228224810b1b842da81151e9202ca017c19b0006065c046801b0016005c1c3858b033a00bc18a8291010a))) (q (q (ReplayFast.packedGroup 6 0x2400d80010cf20004004801b0e161f7c03c80211e32000c236851100221b7c443812b12fe1e6c47580910ec500863858009107a0004048400980361c2c3ef807900021b7c001803b03620024794812b002f1b248424009801223b400d870b0fbe01e401d81b10062008c00b816900422324000801f1ec2000c101802d03ae03ac07184c7098a0afc156814d0e9e0634569402d8276000441886df0006007c101804314da26ec46486d1003604b4000801f1ec2000c0c5818d1ffe00b435781e68087148c28588c90da2023c38580110eda052c15787a9055a1d3c3a486bd0d6a18e41f18820804721946124017801223b400d870b0fbe01e409680010dbe000c021802306920d441b0883f152a2a3c7a38f9920d20bec0eb830f098e131400b86f08047000400f8f610006080c0bd85f10045010e00d870b0fbe01e446488ed007606c4018812d00021b7c00f8f610006080c2d9817b031606341a48361005a26dc5468fb5008320dc17d886316ad00b646486d122fa3ffc44480178d6a2b4c0564009803e12e400a850b11da006c38587df00f200ec0d8803100ce000400886df1ec2000c1018017001200b41a488c9004600840208491091e010c7b3899f137202040aa80ed05da0252021c8ed14d62a3c3b68763106a0abc4a689410f520ab473e40419192007c00a850b00361f7c033870b0002004436f800324ba1a847ce899d152a29ac41a814b10c6014c76b828f015900ee0008188805b4ab4364815a80131c2c033801700361f7c018812d00021b7c41f8a95152e1a842ec80088047006c38587df00f22324368801f002a142c018812d00ce000400886df1ec2000c101817b031217cc0d891db22fa1ad44db89bd015a1e044d1828f0296014a00bc01b006204b400084a9005229e44db8d8b0013124409e40018dbe007c7b080030036005c0998009000201ac01c809d234e00fc0118707005a0d8c0be84bd095e28647ee8a330292197401d87dd1f3d00b600080230e0e00fc00d84bd0d8e3f7a011c001007e007c00b81330072469c7b0806b013a002436f80030406006c25e870b005a0d8c0be84af14323f747b38a330292196c32e8022807f007c0019264805b1c2c00b84bd000200e4099801f1ec2000c101801b24ee28647a38f67152a01bc01184cb0002002400b801f002a00b45918b2121ad00b6326852b004b185c2e3402380d63bbc27d805701c2329c1c282af0c49000600d802300021c1c012803b0fba1b1487692a8804b005c04280018046002400b86df0006007c101801b097a1c2c0008511095e28647b38cbf08da00941b18144804b008c00d870b0dbe00042888017097a00242578a191ece32fc78c800308da3f745128a091fbe047c19d816e8013005c099801f000616cc2da89888003008c00b81330006007c101808f1e5200042368f19001200940078363131217247f184530b8619ec2be40258b6a006c3ef800300463ca4000846d1e32002400f801702fa12f436f8203006602d4368833b004a05fc01684cf0e024542016cde318da08541088e5313922e9a012cf970b8d002648786711fc50006011801702661b7c00f80030036330c1c289db206a3f14000803b13121f7418a93010555000600d8cc313be26944ed8a371f8a40d41c28023002e05f40da82911e52019c38584bd0dbe1f7c2da8ecb096a002400082fd007e021c18a80ed09c201ec32b84930bbd008e05e801702661b7c00f8003003612f401185110cb21e845f4898902fa16cc07a8f53095d008e01180170266007c0018203011e00944c485c90b6617142e181c1005a188c493833b0fca46b2016c0712339009600b84bd0266000c00d85b510d22fa4037850b152e075c4cb85e30b520cec46480df092d008e3858017097a04cc00f800300360a44661838513b63e445218a3713de01bc4c4817d0b6606d432e87ff0bca1f944318024802f000c00d812d0046005c07c84bf0a221c2c020802d0b6a49dc7ef806114323f747a386c1054a11b478c8f99137228cc54a8f5d01b606b40e4865b015617941878206805b010400b80f9097e1b7c00d804300761f7401a802c80c3005c25f80230006006c3ef816724ed010600b80f90e16144425f80230dbe007c7b080030406006c3d08be9001e0d8c26580350b56010400a82a500b60abc069876714da238c7e2809b095e329c2d980131311016e035845701c211a423580ff0329010618987a10e16144425f806b0dbe132c015810101c20abc3b38a6d11c6064c2b4402b8cb2068c0204017803e008c03586df1ec2000c101801b185e3bbc07082af0e16005c015805b001e0d8c01d87dd0d8a0154350846d13d2114c1bf934c80b71b1c24a4055825a0c4c14983851ff20a1a015c02b00ad005e001801f1ec2008c03582031dde038438582af185e142c36f80170f3a08b43b340178006007c011806b1dde1c2c61785230a3e13ec00b802b054a02bc2e4815d0152188c00985c3131100ae2d5801b06260e140018f6100d6080c77780e1055e30bc00d812d006a47e48118f47051a001c02a40178006007c7b0802300d6080c77780e1055e30bc28580168047006c0968003003e080c049802b01f21c2c0338023001e0d8c021803b0172035c3ee846d08a6115c1bf82af05fa40841464023805603e4033870b0046) (ReplayFast.packedGroup 6 0xd8c36887e501323fac13188c9013e05f443184e10b661974019817520b90046004800700021c3c00183a30fee0114087928b0a16006c14883851e1a4c72004c00700021c3c00183a30fee011408780692516142c1b1801b025a00c4050800d11ae276c4f580ef001202c41bf934d041500261489032800f000400180070266002401c80111ec20b1403591a701f64b2c8e281870202197c0d1812121ae060c000858b09962c92008c011000e060a008c007002a130c00f80110042004c0be4021800e00240c082a50002000c8288be50d9a225a008c01f002a16d400d831510ce130c3ef8001000616a43649257101222b445b8a890f621ebc0b58010803f00540038009007204cc00d84cb003e3c8419d8164803f130c1c285b502f207ec04582eb1b8a1934012852c802b002400d801510ce16a42da84bd02c228647ee8a330bba007c02b865d0351007e7cc8a091f76145a00ac00909f600041d18069000e006c3ef870f0006014436884bd0e62132402c8869070a0a3c37085b5008a058400a8a190a163d9c0a0817f050a23ac15787910dca06045244009800e00240c14015816628647a38f67152a0a1492688348027219c32c88910346132c72e4009800e002400980010b6a12fc00182c504061c3c00a850b165a3f740be8a2502d9004e0048013006616a436480ba8027002400384e9098603c400080030036004c4648173023a1ec43d7816a802f158499e8a28802700cc0338291070a020c4ce89a11f22238c83c85848013000438780030746002410182c50a4a067c3c9807501cd00464cb85dc801300242da84bd012e047a004c001000e12f41d180670e1e000c01980090676098c4648bad09c20a3c2da8161143228247b3899f0936020c09a92f501de11aa004c2910066001c25e85b502c228644cf8a12800f006c3ef80010006001c00480110026005c03591c5020211bc00f831910ca3e0200fc001000601ac96591c50202197c09085290a4e142c387801b0da212ec013823d003e0a940578bad226e44043bb86be803f0c4c2318d7b019e379200bc013003601a402292d7143200d491e401380120044003801b0fbe00041d184fb06023bbc0348045002e16c400d812d0d9229e400940178002011403484fb0746006c0968b0f14f227ac3214009800e0004001801b0012130c00b806b0b6a4b2c8e2850b02022cb432d846f1fba21a483240178012130c00d801710ce309200bc0070012130c00d87df00021c3c36880170c860a942648be509c221a432c85ab006a16d482e4017808e00260038001000600242928c2e801343dc034800709f600041d1801b0fbe1b4458780590c860e1414789e90a96408c14586970ad1001e00b8009000e19e400d40178012001c00d87df002e000400182c50406006c38784e923a6005400f87af0255005600a80e700be048c266401f8976019c28581890cbe088a00bc0670062006c096804513320122004c01b000e002418c814e8013006c3ef8177000e00c400080030b5613a42618499142a28244d38a351dda16d47b587b10f5e11cc0b5897d10c61772003c01b0fbe00041d18007002200242d88031003604b400086c900263b840068a4f0972067a009c01b06321f7c00189eb15124d344b7880b070a218c43288ad1591002600083a300ce1c3c001801b0da205dc3a484e10012080c1628525055a039a004c01b025a011409889a103a1001e87b80010746019c018801b0fbe1c3c00186d102ee1d2c3a4828f0b56138425e8499142a269c041808701da001c0d885f6800f00c400d87df02ee000438783a30da21d2427085ab097a1264505812d008a096a000c00300361b7c00080070e0e00241b185c10306057c03f88770bf61b1c06b87dd243a07aa004c0010306006c3ef800701f21c1c00080110dbe007c7b0800304060024035803f1dde0384157805500260c649ac86c50b620684535925d0f361e743b68a8108da23ac8ae880a8027006c001801f1ec200240358203000e03e477780e10fbe1c1c1578055007e000436f86c71026448c3cd812a8013006c3ef80070e0e1b7c0178031003604b43ef800701f21c1c00086df003e1b1c09c896324ba3e7425c89bd14ba29ac00a850b20760134443829902a201cc5ab40078002000c00f801b0012001c1b185c10306029c03f812d002621dc31e80d701860a9496940078002060c00b800700fa1c6a003c0090002004400f80031062001c15280af119200842368887011a25fc4878ed7099244dc39a4021800e232400482a50002005c25d801b025a1f7c01f86df11da466c5368a73206a3f145219093024a00841a4804080431e84000801f1ec2000c101817b0312004c32f89e1196a157a003c0010012005c25d801b0fbe00fc00f806b0e163d840018203070a190c4f490231e8e291484081252336001c443828d055e051c082401780121c2c36f801f00363bbc00b8021054a1cf436481ad2109008600480170b62007c7b0806b0006080c77780e1055e006c3ef83850c8627a48118fb70145005e00f8f61001201ac00182031dde03841578c2f0a4613ec047801b0fbe00fc385800100221b7c418807b029629b453590351d963d9c3218aa7015e13240ae9180801300040c1870b00021b7c001801b00120d8c0c485c1036201fc00b88768013)) (q (ReplayFast.packedGroup 6 0x4001806b01f6001c27386c700361f7c965850b09761c2494f400b80120004001800500d64b2c28591c5020203b47b080fb000e12fc32d800b026600e404e800d13120cfc2d9886309ce005a006c0050002000c0048f6100d603ec8e281010cb612fc965850b01da001c0068fdd144a004a005c0050002000c0048f6100d603ec8e281010cb612fc965850b01da0b1410180070036002c006800f06c61ba422c837f0022004e2738560802328945148fb5146e4d343f28148801b0024000800500063d8403580fb097e16d492f400b800a0024001800100d63d8407d80071432282451140098012060c00680030012000437485c101960224003801b0fba0d8c03f886302be22cc1224009800e004c362801b0fba0024099800b001a000c1b180050b520044273904b242a152c2d98a8700fe218c8048d848023004c2d4800d0006022400d87dd001206040008363000e05f400a8019003a16cc008810b0d6a110419f401d8dd201fc04f81170d6a226c0854015801205f400680130112001c00d87dd02f200542d985c3002241a47ee8a3311f2000c005846d00023efc0bc8521001a0d8c007800501a225f44c188d512e90056004800502fe002c0c08001001a1ba40018363001e014403f8063013e029435a80151f7e21ec8fe8790802b0034001836300fe218c004817d0026022400d87dd2592001a009c00b000a0024088401190d60052005c001001a1ba40018363000e006c00585c102be01fc06588b910c61f743628315016e2012005c00900020034374800306c6001c00d84bd00161f9404c809f117216cc2e2801302f200442e9808b0a5a139c47284d71c69004e006801b000e000400580030fca0cfc43a91768023001c00d8179002641a2006c00d0022060a00ac65d1dbe4c8c2ee401394323d9c73d4011800e1b1c00d800d0fbe011437085b5230602ca006c045003604b400386c700d229e43848d8a8013006c09680350cc6070c0034005800a060c0018005000e000400d80090dd217040af807701950026006800901ea1b8400d87df0062001c00684eb0d8e2ab2006c015000e0004001800d04060b142928013033d00360028183000a011400a801b025a02844d0818900620194077804a80130624002c009097e001c14a8067000a03d4006400582fa0004001801d058a080c004800700620014007836308b20dfc00f80110362142200fc003003a080c00082c5000a003c1b1845906fe00c40038009036e1422002c0070e12006c3ef86e1000900760048007002a03c403284c30019005614a80068013001c00080030012080c1628525033e0a54009c0e70972019c076800d806613bc8db8f12801300240be80ef00ca001c01984ef228e4a92004c0070006006c0968031003a00540078363008a00344ef80090026006c00e8065025a00c402280c6803b001c000800304060b14292819f052a039c25c8067021a06c4799401580ca006c3ef8031025a001c00080030dc216d4022800d266a261c08489df143226dc25b82990a1600249238869106a20ec47583490027004407781b109d9004600181f708d6115a004c0070002000c14a812e800f004c0c18011002600e40998003000e0004387801500123d84162806b0fee033404e87ad00d9002600484cb002a0024261801302f2174c2d4817d0cb6037472440158012130c0098001000e1ba400183630e1e026432c817d0996068c5938b251e45004e0048001000e1ba400183630036004c2e0807f0196218c3ee801480270044004800700060d8c00780010e1e130c00982031ec20b1403587f7019a47143cd84cb020200ac02d40138012130c003801b008a004c33b87e4802701a400d812d0012000400386e900060d8c04f85b3006a004a008c0110306001c00086e900060d8c00885c10036032c3ee807f10c6002400ac0d71f010046000800700120044392811d055e19640664011802200240018001000e43e4162817d019a03d40d1885b02fe04a2008c009000600040038363001e1c3c00880d70b5a005400e8203058a1fdc22c80cd08ae1eb432c886b08d20f0c093889b1b1100760048007001e000c00d80450a2603c405f40158006001c06b801b070a0072008c031003604b40048007097e019c00086e900060d8c00787e52382027c19f85b310f200440098203058a471422b805d009d004e022879725bd004600380010dd2000c1b187e500120cfc225809900360c4c01e8af115e63f22004c001000e1ba400183630e1e006c1d187f70012170403f80cb10c6022461281830013001c000800321f20144004801100260a940c080590da61b348784013802616a40038011097a002427d800100060e8c87c86e90e1e014400d925702fe22b445b874f0e920a8c35386cd06a609f2009c0110012001c000800321f2014436887e500b20cfc0bf82a310f221d413e4011801213ec00380010e1e000c1d187f7003604b400884c9011200da008c01b000e0004387800307461fdc02283130022022433b4011801213ec003800100064a2c1d1870f0fca009c224833f0b56205c25e8d768013001c000870f00060e8c3fb8045021e01a49458363003612f400485a90fba142c0198517240e0364505869b0b663e440148289051a018c179828f020500260088007001212f400080030dd2) (ReplayFast.packedGroup 1 0xc0008007000a00247b0806b01f6002c00686e90b82057c0c180c5019500360048f61000a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3159 := (m.upC 61 0 [60, 63, 57] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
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
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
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
  have Z5224 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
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
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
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
  have Z5527 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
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
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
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
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := Z989
  have u84 := Z990
  have u85 := (R u21 Z1023 21)
  have u98 := (R u34 Z1712 34)
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u75 := (R Z5876 u11 11)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s486340 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2959,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z764,Z3610,Z764,Z764⟩,⟨Z1558,Z5129,Z1558,Z1558⟩,⟨(R u45 Z2305 45),Z5731,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z269,Z3086,Z269,Z269⟩,⟨(R u21 Z1027 21),Z3842,(R u21 Z1027 21),(R u21 Z1027 21)⟩,⟨Z1655,Z5303,Z1655,Z1655⟩,⟨Z2478,Z5811,Z2478,Z2478⟩⟩,⟨⟨Z381,Z3239,Z381,Z381⟩,⟨Z1262,Z4514,Z1262,Z1262⟩,⟨(R Z1972 u98 98),Z5445,(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R u84 Z2674 84)⟩,⟨⟨(R u76 (R u75 Z594 75) 76),Z3314,(R u76 (R u75 Z594 75) 76),(R u76 (R u75 Z594 75) 76)⟩,⟨Z1448,Z4812,Z1448,Z1448⟩,⟨Z2068,Z5561,Z2068,Z2068⟩,Z2827⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z2997 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z801,Z3651,Z801,Z801⟩,⟨Z1574,Z5168,Z1574,Z1574⟩,⟨(R u109 Z2327 109),Z5749,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z292,(R u109 Z3139 109),Z292,Z292⟩,⟨Z1120,Z3866,Z1120,Z1120⟩,⟨(R u35 Z1770 35),Z5326,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z5834,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z401,Z3259,Z401,Z401⟩,⟨Z1317,Z4566,Z1317,Z1317⟩,⟨Z2011,Z5462,Z2011,Z2011⟩,Z2749⟩,⟨⟨(R u109 Z651 109),Z3375,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨(R Z1497 u85 85),Z4859,(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R Z2107 u33 33),Z5609,(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z2848⟩⟩,⟨⟨⟨Z88,Z3026,Z88,Z88⟩,⟨(R u113 (R u65 Z866 65) 113),Z3737,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1590,Z5217,Z1590,Z1590⟩,⟨(R u45 Z2395 45),Z5765,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z323,Z3186,Z323,Z323⟩,⟨Z1173,(R Z4164 u106 106),Z1173,Z1173⟩,⟨(R u35 Z1825 35),Z5369,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨Z2522,Z5864,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z449 65),Z3275,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1336,Z4708,Z1336,Z1336⟩,⟨Z2035,Z5484,Z2035,Z2035⟩,Z2777⟩,⟨⟨Z703,Z3420,Z703,Z703⟩,⟨Z1526,(R Z4885 u106 106),Z1526,Z1526⟩,⟨(R u75 Z2225 75),Z5662,(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z2878⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3051,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z1008 84),Z3813,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1616,Z5265,Z1616,Z1616⟩,⟨Z2456,Z5782,Z2456,Z2456⟩⟩,⟨⟨Z347,Z3206,Z347,Z347⟩,⟨(R u84 Z1221 84),Z4338,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1924,(R Z5401 u106 106),Z1924,Z1924⟩,⟨(R u49 (R u35 Z2589 35) 49),Z5885,(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨(R u76 Z497 76),Z3292,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u75 Z1384 75),Z4787,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2052,Z5504,Z2052,Z2052⟩,Z2807⟩,⟨⟨Z723,Z3525,Z723,Z723⟩,⟨Z1542,Z5073,Z1542,Z1542⟩,⟨(R Z2265 u12 12),(R Z5710 u106 106),(R Z2265 u12 12),(R Z2265 u12 12)⟩,(R u49 Z2913 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2970,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z777,Z3620,Z777,Z777⟩,⟨Z1562,Z5140,Z1562,Z1562⟩,⟨(R u109 Z2314 109),(R Z5735 u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z273,Z3092,Z273,Z273⟩,⟨(R u21 (R Z1046 u17 17) 21),Z3848,(R u21 (R Z1046 u17 17) 21),(R u21 (R Z1046 u17 17) 21)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5309,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2482,Z5816,Z2482,Z2482⟩⟩,⟨⟨Z386,Z3244,Z386,Z386⟩,⟨Z1285,Z4536,Z1285,Z1285⟩,⟨(R Z1976 u98 98),Z5449,(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R u49 (R u21 Z2688 21) 49)⟩,⟨⟨(R u76 (R u75 Z598 75) 76),Z3318,(R u76 (R u75 Z598 75) 76),(R u76 (R u75 Z598 75) 76)⟩,⟨(R u21 Z1464 21),Z4841,(R u21 Z1464 21),(R u21 Z1464 21)⟩,⟨Z2072,Z5578,Z2072,Z2072⟩,Z2831⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3003,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z806,Z3691,Z806,Z806⟩,⟨Z1578,Z5189,Z1578,Z1578⟩,⟨(R u45 Z2332 45),Z5753,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z296,(R u109 Z3147 109),Z296,Z296⟩,⟨(R Z1124 u85 85),Z3887,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u35 Z1774 35),Z5350,(R u35 Z1774 35),(R u35 Z1774 35)⟩,⟨(R u113 Z2509 113),(R Z5840 u106 106),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z405,Z3263,Z405,Z405⟩,⟨Z1321,Z4584,Z1321,Z1321⟩,⟨Z2023,(R Z5466 u106 106),Z2023,Z2023⟩,Z2756⟩,⟨⟨(R u109 Z663 109),Z3382,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1505,Z4863,Z1505,Z1505⟩,⟨(R u34 Z2150 34),Z5628,(R u34 Z2150 34),(R u34 Z2150 34)⟩,Z2865⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3032,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z921 84),Z3758,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1597,Z5221,Z1597,Z1597⟩,⟨(R u109 Z2411 109),(R Z5769 u106 106),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z329,Z3193,Z329,Z329⟩,⟨(R Z1177 u85 85),(R Z4228 u106 106),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R (R Z1865 u98 98) u99 99),Z5374,(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,⟨(R u49 (R u34 Z2530 34) 49),Z5868,(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩⟩,⟨⟨Z466,Z3279,Z466,Z466⟩,⟨Z1341,Z4757,Z1341,Z1341⟩,⟨Z2040,(R Z5488 u106 106),Z2040,Z2040⟩,Z2781⟩,⟨⟨Z711,Z3469,Z711,Z711⟩,⟨Z1530,Z4896,Z1530,Z1530⟩,⟨Z2242,Z5668,Z2242,Z2242⟩,Z2883⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3058,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u84 Z1012 84),Z3818,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1633,Z5269,Z1633,Z1633⟩,⟨Z2461,Z5787,Z2461,Z2461⟩⟩,⟨⟨Z351,Z3210,Z351,Z351⟩,⟨Z1232,Z4354,Z1232,Z1232⟩,⟨(R u34 Z1937 34),Z5411,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u113 Z2612 113),Z5889,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u76 (R u75 Z541 75) 76),Z3298,(R u76 (R u75 Z541 75) 76),(R u76 (R u75 Z541 75) 76)⟩,⟨(R u20 Z1403 20),Z4794,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2056,Z5508,Z2056,Z2056⟩,Z2811⟩,⟨⟨Z748,Z3559,Z748,Z748⟩,⟨Z1546,Z5079,Z1546,Z1546⟩,⟨Z2273,Z5714,Z2273,Z2273⟩,(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2976,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z785,Z3637,Z785,Z785⟩,⟨Z1566,Z5146,Z1566,Z1566⟩,⟨(R u109 Z2319 109),Z5741,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z284,Z3099,Z284,Z284⟩,⟨(R u21 Z1084 21),Z3853,(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨(R u34 Z1726 34),Z5314,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨Z2486,Z5825,Z2486,Z2486⟩⟩,⟨⟨Z390,Z3248,Z390,Z390⟩,⟨Z1292,Z4546,Z1292,Z1292⟩,⟨(R u35 Z1983 35),Z5453,(R u35 Z1983 35),(R u35 Z1983 35)⟩,(R u113 Z2712 113)⟩,⟨⟨(R u76 Z609 76),Z3323,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1477,Z4850,Z1477,Z1477⟩,⟨Z2076,Z5587,Z2076,Z2076⟩,Z2835⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3011,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u76 Z810 76),Z3716,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1582,Z5199,Z1582,Z1582⟩,⟨(R u109 Z2359 109),Z5757,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z300,Z3163,Z300,Z300⟩,⟨(R u21 Z1143 21),Z3892,(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R u35 (R Z1787 u33 33) 35),Z5360,(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R u113 Z2513 113),(R Z5847 u106 106),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3267,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1326,Z4630,Z1326,Z1326⟩,⟨Z2027,Z5472,Z2027,Z2027⟩,Z2760⟩,⟨⟨Z682,Z3388,Z682,Z682⟩,⟨Z1517,Z4871,Z1517,Z1517⟩,⟨(R u34 Z2156 34),Z5646,(R u34 Z2156 34),(R u34 Z2156 34)⟩,Z2869⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3037,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z934,Z3765,Z934,Z934⟩,⟨Z1601,Z5248,Z1601,Z1601⟩,⟨(R u109 Z2422 109),(R Z5773 u106 106),(R u109 Z2422 109),(R u109 Z2422 109)⟩⟩,⟨⟨Z335,Z3198,Z335,Z335⟩,⟨(R Z1181 u85 85),Z4270,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R Z1869 u99 99),Z5379,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u113 Z2553 113),Z5873,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z480 u12 12),Z3283,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u75 Z1373 75),Z4764,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨Z2044,(R Z5492 u106 106),Z2044,Z2044⟩,Z2785⟩,⟨⟨Z715,Z3475,Z715,Z715⟩,⟨Z1534,Z4900,Z1534,Z1534⟩,⟨Z2247,Z5682,Z2247,Z2247⟩,Z2889⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3078,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u84 Z1016 84),Z3823,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1641,Z5273,Z1641,Z1641⟩,⟨Z2469,Z5802,Z2469,Z2469⟩⟩,⟨⟨Z357,Z3219,Z357,Z357⟩,⟨Z1239,Z4382,Z1239,Z1239⟩,⟨Z1953,Z5420,Z1953,Z1953⟩,(R u20 Z2648 20)⟩,⟨⟨(R u76 (R u75 Z547 75) 76),Z3302,(R u76 (R u75 Z547 75) 76),(R u76 (R u75 Z547 75) 76)⟩,⟨(R u84 Z1429 84),Z4801,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2060,Z5540,Z2060,Z2060⟩,Z2816⟩,⟨⟨Z752,Z3599,Z752,Z752⟩,⟨Z1550,Z5091,Z1550,Z1550⟩,⟨(R u76 Z2277 76),Z5721,(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z2993 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z792,Z3644,Z792,Z792⟩,⟨Z1570,Z5153,Z1570,Z1570⟩,⟨(R u109 Z2323 109),Z5745,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z288,Z3103,Z288,Z288⟩,⟨Z1116,Z3857,Z1116,Z1116⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5319,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u49 Z2492 49),Z5830,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z395,Z3255,Z395,Z395⟩,⟨Z1298,Z4556,Z1298,Z1298⟩,⟨(R u35 Z1996 35),(R Z5457 u106 106),(R u35 Z1996 35),(R u35 Z1996 35)⟩,Z2734⟩,⟨⟨(R u45 Z622 45),Z3327,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1486,Z4855,Z1486,Z1486⟩,⟨Z2080,Z5604,Z2080,Z2080⟩,Z2839⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3022,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u76 Z816 76),Z3729,(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1586,Z5211,Z1586,Z1586⟩,⟨(R Z2381 u106 106),(R Z5761 u106 106),(R Z2381 u106 106),(R Z2381 u106 106)⟩⟩,⟨⟨Z310,Z3173,Z310,Z310⟩,⟨Z1163,Z4032,Z1163,Z1163⟩,⟨Z1818,Z5365,Z1818,Z1818⟩,⟨(R u113 Z2517 113),(R Z5852 u106 106),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3271,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1332,(R Z4664 u106 106),Z1332,Z1332⟩,⟨Z2031,Z5477,Z2031,Z2031⟩,Z2772⟩,⟨⟨Z694,Z3413,Z694,Z694⟩,⟨Z1522,Z4878,Z1522,Z1522⟩,⟨Z2218,(R Z5656 u106 106),Z2218,Z2218⟩,Z2874⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3047,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u20 Z1000 20),Z3773,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1605,Z5260,Z1605,Z1605⟩,⟨Z2452,Z5778,Z2452,Z2452⟩⟩,⟨⟨Z342,Z3202,Z342,Z342⟩,⟨(R u84 Z1214 84),Z4328,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R u109 Z1905 109),Z5389,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2575,Z5879,Z2575,Z2575⟩⟩,⟨⟨Z484,Z3288,Z484,Z484⟩,⟨Z1380,Z4775,Z1380,Z1380⟩,⟨Z2048,Z5500,Z2048,Z2048⟩,Z2795⟩,⟨⟨Z719,Z3519,Z719,Z719⟩,⟨Z1538,Z5062,Z1538,Z1538⟩,⟨Z2256,Z5701,Z2256,Z2256⟩,Z2893⟩⟩,⟨⟨⟨Z262,Z3082,Z262,Z262⟩,⟨(R u84 Z1020 84),Z3828,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1648,Z5288,Z1648,Z1648⟩,⟨Z2474,Z5807,Z2474,Z2474⟩⟩,⟨⟨Z375,Z3231,Z375,Z375⟩,⟨(R Z1257 u17 17),Z4470,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z1965,Z5441,Z1965,Z1965⟩,(R u84 Z2669 84)⟩,⟨⟨(R u75 Z558 75),Z3310,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z4808,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2064,Z5545,Z2064,Z2064⟩,Z2820⟩,⟨⟨Z758,Z3604,Z758,Z758⟩,⟨Z1554,Z5101,Z1554,Z1554⟩,⟨(R u76 Z2287 76),Z5727,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z2947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2967,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u75 Z767 75),Z3612,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1559,Z5132,Z1559,Z1559⟩,⟨(R u45 Z2311 45),(R Z5732 u106 106),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z270,Z3088,Z270,Z270⟩,⟨(R u21 Z1032 21),Z3843,(R u21 Z1032 21),(R u21 Z1032 21)⟩,⟨Z1656,Z5304,Z1656,Z1656⟩,⟨Z2479,Z5812,Z2479,Z2479⟩⟩,⟨⟨Z382,Z3241,Z382,Z382⟩,⟨Z1273,Z4516,Z1273,Z1273⟩,⟨(R Z1973 u98 98),Z5446,(R Z1973 u98 98),(R Z1973 u98 98)⟩,Z2675⟩,⟨⟨(R u76 (R u75 Z595 75) 76),Z3315,(R u76 (R u75 Z595 75) 76),(R u76 (R u75 Z595 75) 76)⟩,⟨(R u21 Z1449 21),Z4817,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2069,(R Z5567 u106 106),Z2069,Z2069⟩,Z2828⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z2998 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z802 u12 12),Z3680,(R Z802 u12 12),(R Z802 u12 12)⟩,⟨Z1575,(R Z5175 u106 106),Z1575,Z1575⟩,⟨(R u109 Z2328 109),Z5750,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z293,(R u109 Z3141 109),Z293,Z293⟩,⟨Z1121,Z3868,Z1121,Z1121⟩,⟨(R u35 Z1771 35),Z5327,(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨(R u113 Z2506 113),Z5835,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z402,Z3260,Z402,Z402⟩,⟨Z1318,Z4568,Z1318,Z1318⟩,⟨Z2012,Z5463,Z2012,Z2012⟩,Z2750⟩,⟨⟨(R u109 Z654 109),Z3376,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R Z1498 u85 85),Z4860,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u109 Z2121 109),(R Z5610 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2854⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3029,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3738,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1591,Z5218,Z1591,Z1591⟩,⟨(R u45 Z2396 45),Z5766,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z324,Z3188,Z324,Z324⟩,⟨Z1174,Z4214,Z1174,Z1174⟩,⟨(R u34 Z1829 34),Z5370,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u49 (R u34 Z2525 34) 49),Z5865,(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3276,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1337,Z4718,Z1337,Z1337⟩,⟨Z2037,Z5485,Z2037,Z2037⟩,Z2778⟩,⟨⟨Z705,Z3451,Z705,Z705⟩,⟨Z1527,(R Z4886 u106 106),Z1527,Z1527⟩,⟨(R u75 Z2231 75),Z5664,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z2880⟩⟩,⟨⟨⟨Z194,Z3052,Z194,Z194⟩,⟨(R u84 Z1009 84),Z3814,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1622,Z5266,Z1622,Z1622⟩,⟨Z2458,Z5783,Z2458,Z2458⟩⟩,⟨⟨Z348,Z3207,Z348,Z348⟩,⟨(R u84 Z1225 84),Z4340,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u34 Z1930 34),Z5408,(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u49 (R u35 Z2591 35) 49),Z5886,(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨(R u76 Z499 76),Z3293,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u75 Z1386 75),Z4788,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2053,Z5505,Z2053,Z2053⟩,Z2808⟩,⟨⟨Z724,Z3553,Z724,Z724⟩,⟨Z1543,Z5075,Z1543,Z1543⟩,⟨(R Z2266 u12 12),Z5711,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z2916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2971,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z779,Z3632,Z779,Z779⟩,⟨Z1563,(R Z5141 u106 106),Z1563,Z1563⟩,⟨(R u109 Z2315 109),(R Z5736 u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z275,Z3094,Z275,Z275⟩,⟨(R u21 (R Z1048 u17 17) 21),Z3849,(R u21 (R Z1048 u17 17) 21),(R u21 (R Z1048 u17 17) 21)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5310,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2483,(R Z5820 u106 106),Z2483,Z2483⟩⟩,⟨⟨Z387,Z3245,Z387,Z387⟩,⟨Z1286,Z4538,Z1286,Z1286⟩,⟨Z1977,Z5450,Z1977,Z1977⟩,(R u49 (R u21 Z2694 21) 49)⟩,⟨⟨(R u76 (R u75 Z600 75) 76),Z3319,(R u76 (R u75 Z600 75) 76),(R u76 (R u75 Z600 75) 76)⟩,⟨(R u21 Z1465 21),Z4844,(R u21 Z1465 21),(R u21 Z1465 21)⟩,⟨Z2073,Z5580,Z2073,Z2073⟩,Z2832⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3005,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z807,Z3694,Z807,Z807⟩,⟨Z1579,Z5191,Z1579,Z1579⟩,⟨(R u45 Z2333 45),(R Z5754 u106 106),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z297,Z3153,Z297,Z297⟩,⟨(R Z1126 u85 85),Z3888,(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R u35 Z1782 35),Z5352,(R u35 Z1782 35),(R u35 Z1782 35)⟩,⟨(R u113 Z2510 113),(R Z5843 u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z406,Z3264,Z406,Z406⟩,⟨Z1322,Z4588,Z1322,Z1322⟩,⟨(R Z2024 u99 99),Z5468,(R Z2024 u99 99),(R Z2024 u99 99)⟩,Z2757⟩,⟨⟨Z665,Z3384,Z665,Z665⟩,⟨Z1508,Z4864,Z1508,Z1508⟩,⟨(R u34 Z2151 34),Z5631,(R u34 Z2151 34),(R u34 Z2151 34)⟩,Z2866⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3033,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u84 Z922 84),Z3760,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1598,Z5224,Z1598,Z1598⟩,⟨(R u109 Z2412 109),(R Z5770 u106 106),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z330,Z3195,Z330,Z330⟩,⟨(R Z1178 u85 85),Z4256,(R Z1178 u85 85),(R Z1178 u85 85)⟩,⟨(R (R Z1866 u98 98) u99 99),Z5376,(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩,⟨(R u49 (R u34 Z2532 34) 49),Z5869,(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩⟩,⟨⟨Z469,Z3280,Z469,Z469⟩,⟨Z1354,Z4758,Z1354,Z1354⟩,⟨Z2041,(R Z5489 u106 106),Z2041,Z2041⟩,Z2782⟩,⟨⟨Z712,Z3470,Z712,Z712⟩,⟨Z1531,Z4897,Z1531,Z1531⟩,⟨Z2243,Z5674,Z2243,Z2243⟩,Z2886⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3064,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1013 84),Z3820,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1635,(R Z5270 u106 106),Z1635,Z1635⟩,⟨Z2466,Z5790,Z2466,Z2466⟩⟩,⟨⟨Z352,Z3211,Z352,Z352⟩,⟨Z1235,Z4356,Z1235,Z1235⟩,⟨Z1940,Z5413,Z1940,Z1940⟩,⟨(R u113 Z2614 113),Z5890,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u76 (R u75 Z542 75) 76),Z3299,(R u76 (R u75 Z542 75) 76),(R u76 (R u75 Z542 75) 76)⟩,⟨(R u84 Z1422 84),Z4795,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2057,Z5527,Z2057,Z2057⟩,Z2812⟩,⟨⟨(R Z749 u11 11),Z3560,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1547,Z5086,Z1547,Z1547⟩,⟨Z2274,Z5715,Z2274,Z2274⟩,(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2979,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z786,Z3639,Z786,Z786⟩,⟨Z1567,Z5147,Z1567,Z1567⟩,⟨(R u109 Z2320 109),Z5742,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z285,Z3100,Z285,Z285⟩,⟨(R u21 Z1085 21),Z3854,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u34 Z1729 34),Z5315,(R u34 Z1729 34),(R u34 Z1729 34)⟩,⟨Z2487,Z5827,Z2487,Z2487⟩⟩,⟨⟨Z392,Z3250,Z392,Z392⟩,⟨Z1294,Z4548,Z1294,Z1294⟩,⟨(R u35 Z1984 35),Z5454,(R u35 Z1984 35),(R u35 Z1984 35)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u76 Z610 76),Z3324,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1479,Z4851,Z1479,Z1479⟩,⟨Z2077,Z5593,Z2077,Z2077⟩,Z2836⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3018,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z811,Z3725,Z811,Z811⟩,⟨Z1583,Z5204,Z1583,Z1583⟩,⟨(R u109 Z2363 109),Z5758,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z302,Z3169,Z302,Z302⟩,⟨(R u21 Z1144 21),Z3990,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u35 (R Z1788 u33 33) 35),Z5361,(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R u113 Z2514 113),(R Z5848 u106 106),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z3268,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨Z1327,Z4632,Z1327,Z1327⟩,⟨(R Z2028 u99 99),Z5473,(R Z2028 u99 99),(R Z2028 u99 99)⟩,Z2762⟩,⟨⟨Z683,Z3390,Z683,Z683⟩,⟨Z1518,Z4872,Z1518,Z1518⟩,⟨Z2189,Z5649,Z2189,Z2189⟩,Z2870⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3038,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u84 Z967 84),Z3767,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1602,Z5253,Z1602,Z1602⟩,⟨(R u109 Z2423 109),Z5774,(R u109 Z2423 109),(R u109 Z2423 109)⟩⟩,⟨⟨Z336,Z3199,Z336,Z336⟩,⟨(R u20 Z1201 20),Z4272,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R Z1870 u98 98),Z5382,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2555 113),Z5874,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3284,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1374,Z4766,Z1374,Z1374⟩,⟨Z2045,(R Z5493 u106 106),Z2045,Z2045⟩,Z2786⟩,⟨⟨Z716,Z3510,Z716,Z716⟩,⟨Z1535,Z4901,Z1535,Z1535⟩,⟨Z2248,Z5683,Z2248,Z2248⟩,Z2890⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3079,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1017 84),Z3824,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1642,Z5281,Z1642,Z1642⟩,⟨Z2470,Z5803,Z2470,Z2470⟩⟩,⟨⟨Z362,Z3220,Z362,Z362⟩,⟨Z1241,Z4384,Z1241,Z1241⟩,⟨Z1954,Z5426,Z1954,Z1954⟩,(R u84 Z2661 84)⟩,⟨⟨(R u76 (R u75 Z548 75) 76),Z3304,(R u76 (R u75 Z548 75) 76),(R u76 (R u75 Z548 75) 76)⟩,⟨(R u84 Z1431 84),Z4802,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2061,Z5541,Z2061,Z2061⟩,Z2817⟩,⟨⟨Z753,Z3601,Z753,Z753⟩,⟨Z1551,Z5097,Z1551,Z1551⟩,⟨(R u76 Z2278 76),Z5723,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2994,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z793,Z3645,Z793,Z793⟩,⟨Z1571,Z5161,Z1571,Z1571⟩,⟨(R u109 Z2324 109),Z5746,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z289,Z3104,Z289,Z289⟩,⟨Z1117,Z3858,Z1117,Z1117⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5322,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u49 Z2495 49),Z5831,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z397,Z3256,Z397,Z397⟩,⟨Z1300,Z4558,Z1300,Z1300⟩,⟨Z2001,Z5459,Z2001,Z2001⟩,Z2736⟩,⟨⟨(R u45 Z633 45),Z3328,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1494 u85 85),Z4856,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2081,Z5605,Z2081,Z2081⟩,Z2840⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3023,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z819,Z3730,Z819,Z819⟩,⟨Z1587,Z5214,Z1587,Z1587⟩,⟨(R u45 Z2383 45),Z5762,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z320,Z3175,Z320,Z320⟩,⟨Z1164,Z4034,Z1164,Z1164⟩,⟨(R u35 (R u34 Z1819 34) 35),(R Z5366 u106 106),(R u35 (R u34 Z1819 34) 35),(R u35 (R u34 Z1819 34) 35)⟩,⟨(R u113 Z2518 113),Z5853,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z3272,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨Z1333,Z4694,Z1333,Z1333⟩,⟨Z2032,Z5480,Z2032,Z2032⟩,Z2774⟩,⟨⟨Z699,Z3415,Z699,Z699⟩,⟨Z1523,Z4879,Z1523,Z1523⟩,⟨(R u75 Z2219 75),Z5658,(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z2875⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3048,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u20 Z1004 20),Z3774,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1606,(R Z5261 u106 106),Z1606,Z1606⟩,⟨Z2453,Z5779,Z2453,Z2453⟩⟩,⟨⟨Z343,Z3203,Z343,Z343⟩,⟨(R u84 Z1215 84),Z4330,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u109 Z1911 109),Z5392,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u49 (R u35 Z2578 35) 49),Z5880,(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩⟩,⟨⟨(R Z485 u12 12),Z3289,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u75 Z1381 75),Z4780,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2049,Z5501,Z2049,Z2049⟩,Z2797⟩,⟨⟨Z720,Z3521,Z720,Z720⟩,⟨Z1539,Z5063,Z1539,Z1539⟩,⟨Z2259,Z5704,Z2259,Z2259⟩,(R u49 Z2895 49)⟩⟩,⟨⟨⟨Z263,Z3083,Z263,Z263⟩,⟨(R u84 Z1021 84),Z3829,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1652,Z5289,Z1652,Z1652⟩,⟨Z2475,Z5808,Z2475,Z2475⟩⟩,⟨⟨Z377,Z3234,Z377,Z377⟩,⟨(R Z1259 u17 17),Z4472,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z1966,Z5442,Z1966,Z1966⟩,(R u84 Z2670 84)⟩,⟨⟨(R u75 Z564 75),Z3311,(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R u84 Z1438 84),Z4809,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2065,Z5546,Z2065,Z2065⟩,Z2821⟩,⟨⟨Z759,Z3606,Z759,Z759⟩,⟨Z1555,Z5104,Z1555,Z1555⟩,⟨(R u76 Z2288 76),Z5728,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z2949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2968,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u75 Z768 75),Z3613,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1560,Z5137,Z1560,Z1560⟩,⟨(R u45 Z2312 45),(R Z5733 u106 106),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z271,Z3089,Z271,Z271⟩,⟨(R u21 (R Z1044 u17 17) 21),Z3845,(R u21 (R Z1044 u17 17) 21),(R u21 (R Z1044 u17 17) 21)⟩,⟨Z1657,Z5305,Z1657,Z1657⟩,⟨Z2480,Z5813,Z2480,Z2480⟩⟩,⟨⟨Z383,Z3242,Z383,Z383⟩,⟨Z1282,(R Z4528 u106 106),Z1282,Z1282⟩,⟨Z1974,(R Z5447 u106 106),Z1974,Z1974⟩,Z2681⟩,⟨⟨(R u76 (R u75 Z596 75) 76),Z3316,(R u76 (R u75 Z596 75) 76),(R u76 (R u75 Z596 75) 76)⟩,⟨(R u21 Z1452 21),Z4838,(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨Z2070,(R Z5569 u106 106),Z2070,Z2070⟩,Z2829⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2999,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z803 u12 12),Z3689,(R Z803 u12 12),(R Z803 u12 12)⟩,⟨Z1576,Z5183,Z1576,Z1576⟩,⟨(R u45 Z2330 45),Z5751,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z294,(R u109 Z3143 109),Z294,Z294⟩,⟨Z1122,Z3880,Z1122,Z1122⟩,⟨(R u35 Z1772 35),Z5329,(R u35 Z1772 35),(R u35 Z1772 35)⟩,⟨(R u113 Z2507 113),Z5836,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z403,Z3261,Z403,Z403⟩,⟨Z1319,Z4570,Z1319,Z1319⟩,⟨Z2013,Z5464,Z2013,Z2013⟩,Z2754⟩,⟨⟨(R u109 Z659 109),Z3378,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1499 u85 85),(R Z4861 u106 106),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2133 u106 106),Z5612,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z2856⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3030,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3741,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1594,Z5219,Z1594,Z1594⟩,⟨(R u109 Z2409 109),Z5767,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z325,Z3189,Z325,Z325⟩,⟨Z1175,Z4216,Z1175,Z1175⟩,⟨Z1861,Z5371,Z1861,Z1861⟩,⟨(R u49 Z2527 49),Z5866,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z459,Z3277,Z459,Z459⟩,⟨Z1338,Z4720,Z1338,Z1338⟩,⟨Z2038,Z5486,Z2038,Z2038⟩,Z2779⟩,⟨⟨Z708,Z3460,Z708,Z708⟩,⟨Z1528,Z4894,Z1528,Z1528⟩,⟨(R u75 Z2234 75),Z5666,(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z2881⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3053,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1010 84),Z3816,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1629,Z5267,Z1629,Z1629⟩,⟨Z2459,Z5784,Z2459,Z2459⟩⟩,⟨⟨Z349,Z3208,Z349,Z349⟩,⟨(R u84 Z1226 84),Z4350,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u34 Z1931 34),Z5409,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u113 Z2602 113),Z5887,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z510 u106 106),Z3296,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u75 Z1387 75),Z4789,(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨Z2054,Z5506,Z2054,Z2054⟩,Z2809⟩,⟨⟨Z732,Z3555,Z732,Z732⟩,⟨Z1544,Z5077,Z1544,Z1544⟩,⟨(R Z2267 u12 12),Z5712,(R Z2267 u12 12),(R Z2267 u12 12)⟩,(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z2972,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z780,Z3633,Z780,Z780⟩,⟨Z1564,Z5143,Z1564,Z1564⟩,⟨(R u109 Z2316 109),(R Z5737 u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z276,Z3095,Z276,Z276⟩,⟨(R u21 (R Z1049 u17 17) 21),Z3850,(R u21 (R Z1049 u17 17) 21),(R u21 (R Z1049 u17 17) 21)⟩,⟨(R u34 Z1723 34),Z5311,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨Z2484,(R Z5821 u106 106),Z2484,Z2484⟩⟩,⟨⟨Z388,Z3246,Z388,Z388⟩,⟨Z1287,Z4540,Z1287,Z1287⟩,⟨(R u35 Z1978 35),Z5451,(R u35 Z1978 35),(R u35 Z1978 35)⟩,(R u49 (R u21 Z2700 21) 49)⟩,⟨⟨(R u76 (R u75 Z601 75) 76),Z3320,(R u76 (R u75 Z601 75) 76),(R u76 (R u75 Z601 75) 76)⟩,⟨Z1474,Z4845,Z1474,Z1474⟩,⟨Z2074,Z5582,Z2074,Z2074⟩,Z2833⟩⟩,⟨⟨⟨Z35,Z3006,Z35,Z35⟩,⟨(R u76 Z808 76),Z3701,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1580,Z5195,Z1580,Z1580⟩,⟨(R u109 Z2357 109),Z5755,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z298,Z3158,Z298,Z298⟩,⟨(R Z1127 u85 85),Z3889,(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨(R u35 Z1783 35),Z5358,(R u35 Z1783 35),(R u35 Z1783 35)⟩,⟨(R u113 Z2511 113),(R Z5844 u106 106),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3265,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1323,Z4606,Z1323,Z1323⟩,⟨(R Z2025 u99 99),Z5469,(R Z2025 u99 99),(R Z2025 u99 99)⟩,Z2758⟩,⟨⟨Z671,Z3385,Z671,Z671⟩,⟨Z1509,Z4868,Z1509,Z1509⟩,⟨Z2152,Z5643,Z2152,Z2152⟩,Z2867⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3034,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u84 Z923 84),Z3761,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1599,Z5242,Z1599,Z1599⟩,⟨(R u109 Z2419 109),(R Z5771 u106 106),(R u109 Z2419 109),(R u109 Z2419 109)⟩⟩,⟨⟨Z333,Z3196,Z333,Z333⟩,⟨(R Z1179 u85 85),Z4266,(R Z1179 u85 85),(R Z1179 u85 85)⟩,⟨(R (R Z1867 u98 98) u99 99),Z5377,(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,⟨(R u113 Z2549 113),Z5870,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z476,Z3281,Z476,Z476⟩,⟨(R u75 Z1370 75),Z4759,(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2042,(R Z5490 u106 106),Z2042,Z2042⟩,Z2783⟩,⟨⟨Z713,Z3472,Z713,Z713⟩,⟨Z1532,Z4898,Z1532,Z1532⟩,⟨Z2244,Z5676,Z2244,Z2244⟩,Z2887⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3073,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1014 84),Z3821,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1636,Z5271,Z1636,Z1636⟩,⟨Z2467,Z5791,Z2467,Z2467⟩⟩,⟨⟨Z353,Z3216,Z353,Z353⟩,⟨Z1236,Z4366,Z1236,Z1236⟩,⟨(R u34 Z1942 34),Z5414,(R u34 Z1942 34),(R u34 Z1942 34)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u76 (R u75 Z544 75) 76),Z3300,(R u76 (R u75 Z544 75) 76),(R u76 (R u75 Z544 75) 76)⟩,⟨(R u84 Z1425 84),Z4796,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2058,Z5532,Z2058,Z2058⟩,Z2813⟩,⟨⟨(R Z750 u11 11),Z3561,(R Z750 u11 11),(R Z750 u11 11)⟩,⟨Z1548,Z5087,Z1548,Z1548⟩,⟨(R u76 Z2275 76),Z5716,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2983,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z787,Z3641,Z787,Z787⟩,⟨Z1568,Z5149,Z1568,Z1568⟩,⟨(R u109 Z2321 109),Z5743,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z286,Z3101,Z286,Z286⟩,⟨(R u21 Z1086 21),Z3855,(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨(R u34 Z1730 34),Z5316,(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u49 Z2490 49),Z5828,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z393,Z3252,Z393,Z393⟩,⟨Z1295,Z4550,Z1295,Z1295⟩,⟨Z1987,Z5455,Z1987,Z1987⟩,(R u113 Z2718 113)⟩,⟨⟨(R u76 Z617 76),Z3325,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1480,(R Z4852 u106 106),Z1480,Z1480⟩,⟨Z2078,Z5597,Z2078,Z2078⟩,Z2837⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3020,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z813,Z3726,Z813,Z813⟩,⟨Z1584,Z5206,Z1584,Z1584⟩,⟨(R u109 Z2364 109),Z5759,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z308,Z3170,Z308,Z308⟩,⟨(R u21 Z1145 21),Z3992,(R u21 Z1145 21),(R u21 Z1145 21)⟩,⟨(R u35 (R Z1789 u33 33) 35),Z5363,(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u113 Z2515 113),(R Z5849 u106 106),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3269,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1330,Z4640,Z1330,Z1330⟩,⟨(R Z2029 u99 99),Z5475,(R Z2029 u99 99),(R Z2029 u99 99)⟩,Z2763⟩,⟨⟨Z685,Z3395,Z685,Z685⟩,⟨Z1519,Z4873,Z1519,Z1519⟩,⟨(R u35 Z2197 35),Z5653,(R u35 Z2197 35),(R u35 Z2197 35)⟩,Z2871⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3044,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z969 84),Z3769,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1603,Z5258,Z1603,Z1603⟩,⟨(R u109 Z2424 109),Z5775,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z340,Z3200,Z340,Z340⟩,⟨(R u84 Z1209 84),Z4322,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u45 Z1873 45),Z5385,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2557 113),Z5875,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z482 u12 12),Z3286,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u75 Z1377 75),Z4769,(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨Z2046,Z5498,Z2046,Z2046⟩,Z2787⟩,⟨⟨Z717,Z3512,Z717,Z717⟩,⟨Z1536,Z4902,Z1536,Z1536⟩,⟨Z2253,Z5698,Z2253,Z2253⟩,Z2891⟩⟩,⟨⟨⟨Z247,Z3080,Z247,Z247⟩,⟨(R u84 Z1018 84),Z3825,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1646,(R Z5285 u106 106),Z1646,Z1646⟩,⟨Z2472,Z5805,Z2472,Z2472⟩⟩,⟨⟨Z368,Z3226,Z368,Z368⟩,⟨Z1242,Z4428,Z1242,Z1242⟩,⟨Z1960,Z5435,Z1960,Z1960⟩,(R u84 Z2664 84)⟩,⟨⟨(R u75 Z550 75),Z3306,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z4804,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2062,Z5543,Z2062,Z2062⟩,Z2818⟩,⟨⟨(R u75 Z755 75),Z3602,(R u75 Z755 75),(R u75 Z755 75)⟩,⟨Z1552,Z5098,Z1552,Z1552⟩,⟨Z2285,Z5724,Z2285,Z2285⟩,(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2995 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z798 u12 12),Z3647,(R Z798 u12 12),(R Z798 u12 12)⟩,⟨Z1572,Z5163,Z1572,Z1572⟩,⟨(R u109 Z2325 109),Z5747,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z290,(R u109 Z3134 109),Z290,Z290⟩,⟨Z1118,Z3860,Z1118,Z1118⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5323,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 Z2496 49),Z5832,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z399,Z3257,Z399,Z399⟩,⟨Z1307,Z4560,Z1307,Z1307⟩,⟨Z2006,Z5460,Z2006,Z2006⟩,Z2742⟩,⟨⟨(R u45 Z634 45),Z3372,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1495 u85 85),Z4857,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2082,Z5606,Z2082,Z2082⟩,Z2842⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3024,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u76 Z821 76),Z3732,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1588,(R Z5215 u106 106),Z1588,Z1588⟩,⟨(R u45 Z2384 45),Z5763,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z321,Z3176,Z321,Z321⟩,⟨Z1165,Z4036,Z1165,Z1165⟩,⟨(R u35 (R u34 Z1820 34) 35),Z5367,(R u35 (R u34 Z1820 34) 35),(R u35 (R u34 Z1820 34) 35)⟩,⟨(R u113 Z2519 113),Z5859,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z3273,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨Z1334,Z4696,Z1334,Z1334⟩,⟨Z2033,(R Z5481 u106 106),Z2033,Z2033⟩,Z2775⟩,⟨⟨Z700,Z3417,Z700,Z700⟩,⟨Z1524,Z4880,Z1524,Z1524⟩,⟨Z2221,Z5659,Z2221,Z2221⟩,Z2876⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3049,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u20 Z1006 20),Z3810,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1609,Z5263,Z1609,Z1609⟩,⟨Z2454,Z5780,Z2454,Z2454⟩⟩,⟨⟨Z345,Z3204,Z345,Z345⟩,⟨(R u84 Z1219 84),Z4332,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u109 Z1912 109),Z5393,(R u109 Z1912 109),(R u109 Z1912 109)⟩,⟨(R u49 Z2586 49),Z5881,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u76 Z486 76),Z3290,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1382,Z4782,Z1382,Z1382⟩,⟨Z2050,Z5502,Z2050,Z2050⟩,Z2801⟩,⟨⟨Z721,Z3522,Z721,Z721⟩,⟨Z1540,Z5064,Z1540,Z1540⟩,⟨Z2263,Z5708,Z2263,Z2263⟩,(R u49 Z2902 49)⟩⟩,⟨⟨⟨Z267,Z3084,Z267,Z267⟩,⟨(R u84 Z1022 84),Z3830,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1653,(R Z5294 u106 106),Z1653,Z1653⟩,⟨Z2476,Z5809,Z2476,Z2476⟩⟩,⟨⟨Z378,Z3236,Z378,Z378⟩,⟨(R Z1260 u17 17),Z4474,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z1970,Z5443,Z1970,Z1970⟩,(R u84 Z2672 84)⟩,⟨⟨(R u76 (R u75 Z592 75) 76),Z3312,(R u76 (R u75 Z592 75) 76),(R u76 (R u75 Z592 75) 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z4810,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2066,Z5549,Z2066,Z2066⟩,Z2822⟩,⟨⟨(R u75 Z761 75),Z3608,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1556,Z5107,Z1556,Z1556⟩,⟨(R Z2289 u106 106),Z5729,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z2950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2969,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z774,Z3614,Z774,Z774⟩,⟨Z1561,Z5138,Z1561,Z1561⟩,⟨(R u109 Z2313 109),(R Z5734 u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z272,Z3090,Z272,Z272⟩,⟨(R u21 (R Z1045 u17 17) 21),Z3847,(R u21 (R Z1045 u17 17) 21),(R u21 (R Z1045 u17 17) 21)⟩,⟨Z1658,Z5306,Z1658,Z1658⟩,⟨Z2481,Z5815,Z2481,Z2481⟩⟩,⟨⟨Z384,Z3243,Z384,Z384⟩,⟨Z1283,Z4534,Z1283,Z1283⟩,⟨(R Z1975 u98 98),Z5448,(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u76 (R u75 Z597 75) 76),Z3317,(R u76 (R u75 Z597 75) 76),(R u76 (R u75 Z597 75) 76)⟩,⟨(R u21 Z1458 21),Z4839,(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨Z2071,Z5577,Z2071,Z2071⟩,Z2830⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3002,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z804 76),Z3690,(R u76 Z804 76),(R u76 Z804 76)⟩,⟨Z1577,Z5186,Z1577,Z1577⟩,⟨(R u45 Z2331 45),Z5752,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z295,(R u109 Z3145 109),Z295,Z295⟩,⟨(R Z1123 u85 85),Z3881,(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R u35 Z1773 35),Z5341,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u113 Z2508 113),Z5837,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z404,Z3262,Z404,Z404⟩,⟨Z1320,Z4572,Z1320,Z1320⟩,⟨Z2019,Z5465,Z2019,Z2019⟩,Z2755⟩,⟨⟨(R u109 Z660 109),Z3380,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1500,Z4862,Z1500,Z1500⟩,⟨(R u34 Z2145 34),Z5627,(R u34 Z2145 34),(R u34 Z2145 34)⟩,Z2862⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3031,(R u35 (R u1 Z104 1) 35),(R u35 (R u1 Z104 1) 35)⟩,⟨(R u84 Z920 84),Z3756,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1596,Z5220,Z1596,Z1596⟩,⟨(R u109 Z2410 109),(R Z5768 u106 106),(R u109 Z2410 109),(R u109 Z2410 109)⟩⟩,⟨⟨Z326,Z3191,Z326,Z326⟩,⟨(R Z1176 u85 85),Z4220,(R Z1176 u85 85),(R Z1176 u85 85)⟩,⟨Z1862,Z5372,Z1862,Z1862⟩,⟨(R u49 (R u34 Z2528 34) 49),Z5867,(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩⟩,⟨⟨Z465,Z3278,Z465,Z465⟩,⟨Z1340,Z4753,Z1340,Z1340⟩,⟨Z2039,Z5487,Z2039,Z2039⟩,Z2780⟩,⟨⟨Z709,Z3467,Z709,Z709⟩,⟨Z1529,Z4895,Z1529,Z1529⟩,⟨(R Z2236 u99 99),Z5667,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z2882⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3055,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u84 Z1011 84),Z3817,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1630,Z5268,Z1630,Z1630⟩,⟨Z2460,Z5785,Z2460,Z2460⟩⟩,⟨⟨Z350,Z3209,Z350,Z350⟩,⟨(R u84 Z1227 84),Z4352,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u34 Z1936 34),Z5410,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u113 Z2603 113),Z5888,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u76 (R u75 Z539 75) 76),Z3297,(R u76 (R u75 Z539 75) 76),(R u76 (R u75 Z539 75) 76)⟩,⟨Z1389,Z4790,Z1389,Z1389⟩,⟨Z2055,Z5507,Z2055,Z2055⟩,Z2810⟩,⟨⟨(R Z745 u11 11),Z3557,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨Z1545,Z5078,Z1545,Z1545⟩,⟨(R Z2268 u12 12),Z5713,(R Z2268 u12 12),(R Z2268 u12 12)⟩,(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2973,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z781,Z3635,Z781,Z781⟩,⟨Z1565,Z5144,Z1565,Z1565⟩,⟨(R u109 Z2317 109),Z5738,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z283,Z3097,Z283,Z283⟩,⟨Z1076,Z3852,Z1076,Z1076⟩,⟨(R u34 Z1724 34),Z5312,(R u34 Z1724 34),(R u34 Z1724 34)⟩,⟨Z2485,Z5823,Z2485,Z2485⟩⟩,⟨⟨Z389,Z3247,Z389,Z389⟩,⟨Z1288,Z4544,Z1288,Z1288⟩,⟨(R u35 Z1982 35),Z5452,(R u35 Z1982 35),(R u35 Z1982 35)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u76 Z604 76),Z3321,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1476,Z4849,Z1476,Z1476⟩,⟨Z2075,Z5585,Z2075,Z2075⟩,Z2834⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3009,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u76 Z809 76),Z3706,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1581,Z5197,Z1581,Z1581⟩,⟨(R u109 Z2358 109),Z5756,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z299,Z3159,Z299,Z299⟩,⟨Z1129,Z3890,Z1129,Z1129⟩,⟨(R u35 (R Z1786 u33 33) 35),Z5359,(R u35 (R Z1786 u33 33) 35),(R u35 (R Z1786 u33 33) 35)⟩,⟨(R u113 Z2512 113),(R Z5845 u106 106),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3266,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1324,Z4608,Z1324,Z1324⟩,⟨(R Z2026 u99 99),Z5471,(R Z2026 u99 99),(R Z2026 u99 99)⟩,Z2759⟩,⟨⟨Z673,Z3386,Z673,Z673⟩,⟨Z1515,(R Z4869 u106 106),Z1515,Z1515⟩,⟨(R u34 Z2154 34),Z5645,(R u34 Z2154 34),(R u34 Z2154 34)⟩,Z2868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3035,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z924 84),Z3764,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1600,Z5247,Z1600,Z1600⟩,⟨(R u109 Z2420 109),(R Z5772 u106 106),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z334,Z3197,Z334,Z334⟩,⟨Z1180,Z4268,Z1180,Z1180⟩,⟨(R (R Z1868 u98 98) u99 99),Z5378,(R (R Z1868 u98 98) u99 99),(R (R Z1868 u98 98) u99 99)⟩,⟨(R u113 Z2550 113),Z5871,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z478,Z3282,Z478,Z478⟩,⟨Z1371,Z4760,Z1371,Z1371⟩,⟨Z2043,(R Z5491 u106 106),Z2043,Z2043⟩,Z2784⟩,⟨⟨Z714,Z3473,Z714,Z714⟩,⟨Z1533,Z4899,Z1533,Z1533⟩,⟨Z2245,Z5679,Z2245,Z2245⟩,Z2888⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3077,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1015 84),Z3822,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1639,Z5272,Z1639,Z1639⟩,⟨Z2468,Z5792,Z2468,Z2468⟩⟩,⟨⟨Z355,Z3218,Z355,Z355⟩,⟨Z1238,Z4374,Z1238,Z1238⟩,⟨(R u34 Z1943 34),Z5416,(R u34 Z1943 34),(R u34 Z1943 34)⟩,(R u20 Z2646 20)⟩,⟨⟨(R u76 (R u75 Z545 75) 76),Z3301,(R u76 (R u75 Z545 75) 76),(R u76 (R u75 Z545 75) 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z4797,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2059,Z5537,Z2059,Z2059⟩,Z2815⟩,⟨⟨(R u75 Z751 75),Z3598,(R u75 Z751 75),(R u75 Z751 75)⟩,⟨Z1549,Z5090,Z1549,Z1549⟩,⟨Z2276,Z5720,Z2276,Z2276⟩,(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2985,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z791,Z3642,Z791,Z791⟩,⟨Z1569,(R Z5150 u106 106),Z1569,Z1569⟩,⟨(R u109 Z2322 109),Z5744,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z287,Z3102,Z287,Z287⟩,⟨Z1096,Z3856,Z1096,Z1096⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5318,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u49 Z2491 49),Z5829,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z394,Z3254,Z394,Z394⟩,⟨Z1297,Z4552,Z1297,Z1297⟩,⟨(R u35 Z1995 35),Z5456,(R u35 Z1995 35),(R u35 Z1995 35)⟩,(R u113 Z2719 113)⟩,⟨⟨Z618,Z3326,Z618,Z618⟩,⟨Z1485,Z4854,Z1485,Z1485⟩,⟨Z2079,Z5603,Z2079,Z2079⟩,Z2838⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3021,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u76 Z814 76),Z3727,(R u76 Z814 76),(R u76 Z814 76)⟩,⟨Z1585,Z5210,Z1585,Z1585⟩,⟨(R u109 Z2365 109),Z5760,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z309,Z3171,Z309,Z309⟩,⟨Z1149,Z4030,Z1149,Z1149⟩,⟨(R u35 (R Z1791 u33 33) 35),Z5364,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u113 Z2516 113),(R Z5851 u106 106),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3270,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1331,Z4648,Z1331,Z1331⟩,⟨Z2030,Z5476,Z2030,Z2030⟩,Z2768⟩,⟨⟨Z688,Z3412,Z688,Z688⟩,⟨Z1521,Z4875,Z1521,Z1521⟩,⟨(R Z2212 u11 11),Z5654,(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z2872⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3046,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z988,Z3771,Z988,Z988⟩,⟨Z1604,Z5259,Z1604,Z1604⟩,⟨Z2435,Z5776,Z2435,Z2435⟩⟩,⟨⟨Z341,Z3201,Z341,Z341⟩,⟨(R u84 Z1213 84),Z4326,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u109 Z1899 109),Z5386,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R Z2574 u98 98),Z5877,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨(R Z483 u12 12),Z3287,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u75 Z1379 75),Z4774,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2047,Z5499,Z2047,Z2047⟩,Z2790⟩,⟨⟨Z718,Z3517,Z718,Z718⟩,⟨Z1537,Z5058,Z1537,Z1537⟩,⟨Z2254,Z5699,Z2254,Z2254⟩,Z2892⟩⟩,⟨⟨⟨Z261,Z3081,Z261,Z261⟩,⟨(R u84 Z1019 84),Z3826,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1647,Z5287,Z1647,Z1647⟩,⟨Z2473,Z5806,Z2473,Z2473⟩⟩,⟨⟨Z373,Z3229,Z373,Z373⟩,⟨(R Z1256 u17 17),Z4430,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z1964,Z5438,Z1964,Z1964⟩,(R u84 Z2667 84)⟩,⟨⟨(R u75 Z557 75),Z3307,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u84 Z1435 84),Z4805,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2063,(R Z5544 u106 106),Z2063,Z2063⟩,Z2819⟩,⟨⟨(R u75 Z756 75),Z3603,(R u75 Z756 75),(R u75 Z756 75)⟩,⟨Z1553,Z5100,Z1553,Z1553⟩,⟨(R u76 Z2286 76),(R Z5725 u106 106),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z2946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2996 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z799 u12 12),Z3649,(R Z799 u12 12),(R Z799 u12 12)⟩,⟨Z1573,Z5164,Z1573,Z1573⟩,⟨(R u109 Z2326 109),Z5748,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z291,(R u109 Z3137 109),Z291,Z291⟩,⟨Z1119,Z3861,Z1119,Z1119⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5325,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R u49 Z2499 49),Z5833,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z400,Z3258,Z400,Z400⟩,⟨Z1315,(R Z4564 u106 106),Z1315,Z1315⟩,⟨Z2007,Z5461,Z2007,Z2007⟩,Z2748⟩,⟨⟨(R u109 Z648 109),Z3373,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1496,Z4858,Z1496,Z1496⟩,⟨(R u45 Z2084 45),Z5607,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2843⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3025,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z827,Z3733,Z827,Z827⟩,⟨Z1589,Z5216,Z1589,Z1589⟩,⟨(R u45 Z2386 45),Z5764,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z322,Z3185,Z322,Z322⟩,⟨Z1172,Z4146,Z1172,Z1172⟩,⟨(R u35 Z1823 35),Z5368,(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R u113 Z2521 113),Z5863,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3274,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨Z1335,Z4706,Z1335,Z1335⟩,⟨Z2034,Z5483,Z2034,Z2034⟩,Z2776⟩,⟨⟨Z702,Z3418,Z702,Z702⟩,⟨Z1525,Z4881,Z1525,Z1525⟩,⟨(R u75 Z2222 75),Z5661,(R u75 Z2222 75),(R u75 Z2222 75)⟩,Z2877⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3050,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1007 84),Z3811,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1610,Z5264,Z1610,Z1610⟩,⟨Z2455,Z5781,Z2455,Z2455⟩⟩,⟨⟨Z346,Z3205,Z346,Z346⟩,⟨(R u84 Z1220 84),Z4334,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1920,Z5395,Z1920,Z1920⟩,⟨(R u49 (R u35 Z2587 35) 49),Z5884,(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩⟩,⟨⟨(R u76 Z496 76),Z3291,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u75 Z1383 75),Z4784,(R u75 Z1383 75),(R u75 Z1383 75)⟩,⟨Z2051,Z5503,Z2051,Z2051⟩,Z2804⟩,⟨⟨Z722,Z3524,Z722,Z722⟩,⟨Z1541,Z5072,Z1541,Z1541⟩,⟨(R Z2264 u12 12),Z5709,(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R u49 Z2908 49)⟩⟩,⟨⟨⟨Z268,Z3085,Z268,Z268⟩,⟨(R u21 Z1025 21),Z3837,(R u21 Z1025 21),(R u21 Z1025 21)⟩,⟨Z1654,(R Z5296 u106 106),Z1654,Z1654⟩,⟨Z2477,Z5810,Z2477,Z2477⟩⟩,⟨⟨Z380,Z3238,Z380,Z380⟩,⟨(R Z1261 u17 17),Z4476,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R Z1971 u98 98),Z5444,(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R u84 Z2673 84)⟩,⟨⟨(R u76 (R u75 Z593 75) 76),Z3313,(R u76 (R u75 Z593 75) 76),(R u76 (R u75 Z593 75) 76)⟩,⟨Z1447,Z4811,Z1447,Z1447⟩,⟨Z2067,Z5550,Z2067,Z2067⟩,Z2823⟩,⟨⟨(R u75 Z762 75),Z3609,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1557,Z5128,Z1557,Z1557⟩,⟨(R u45 Z2297 45),Z5730,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2958⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p486340 ok486340)
