import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s529205 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224555201) (lf 57349) (lf 57349)) (node (lf 12684992677) (lf 1144031961552699416) (lf 12684992677) (lf 12684992677)) (node (lf 15906480325) (lf 1080976068271833164) (lf 15906480325) (lf 15906480325)) (lf 110016382146554406048989228)) (node (node (lf 81604190059559036492267526) (lf 3293509) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12282290327) (lf 8265042151815214858270) (lf 12282290327) (lf 12282290327)) (node (lf 132505178546321) (lf 1769560) (lf 132505178546321) (lf 132505178546321)) (lf 141303419363505)) (node (node (lf 118209782210711) (lf 3342721) (lf 118209782210711) (lf 118209782210711)) (node (lf 35738356244535) (lf 9371954891426951331886) (lf 35738356244535) (lf 35738356244535)) (lf 1810643) (lf 140204310421719)) (node (node (lf 53330676293657) (lf 9150666003643397701648) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933595545760) (lf 8855364999165921312826) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 942183) (lf 9445872510601273245884))) (node (node (node (lf 1204359) (lf 3260675) (lf 1204359) (lf 1204359)) (node (lf 105015105872015) (lf 8265006121918684200988) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040845519) (lf 1144027563506171982) (lf 16040845519) (lf 16040845519)) (lf 8855504637150434525356)) (node (node (lf 927837191354310790) (lf 3359067) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 105016045559963) (lf 9371873817837565493278) (lf 105016045559963) (lf 105016045559963)) (lf 65426915254295) (lf 8255365235)) (node (node (lf 10671579283) (lf 1135039055815114787) (lf 10671579283) (lf 10671579283)) (node (lf 96114251527134608856891438) (lf 8855401024664405458996) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 15101305037) (lf 136905775554777)) (node (node (lf 1008894837821505680) (lf 1008893184392282136) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125358017413317) (lf 9298086860234290741312) (lf 125358017413317) (lf 125358017413317)) (lf 7852564549) (lf 140204578889919))) (node (node (node (lf 1368199) (lf 3293461) (lf 1368199) (lf 1368199)) (node (lf 12282405011) (lf 8264916051025648255006) (lf 12282405011) (lf 12282405011)) (node (lf 62127843418185) (lf 1080981565829988436) (lf 62127843418185) (lf 62127843418185)) (lf 110621361578709332299202606)) (node (node (lf 7674638256168252850312) (lf 3309933) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 33539064438813) (lf 8855364991469339918380) (lf 33539064438813) (lf 33539064438813)) (lf 1777753) (lf 112434676557187077582389332)) (node (node (lf 34636831121423) (lf 7084333429808762830864) (lf 34636831121423) (lf 34636831121423)) (node (lf 105015911243935) (lf 7896125297933001785398) (lf 105015911243935) (lf 105015911243935)) (lf 14966972575) (lf 9445854496202495295672)) (node (node (lf 1035927981531652230) (lf 1008906378532012056) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 126458200129670) (lf 9298239982621621616704) (lf 126458200129670) (lf 126458200129670)) (lf 1908967) (lf 70927023808609))) (node (node (node (lf 13758734469) (lf 3195197) (lf 13758734469) (lf 13758734469)) (node (lf 12685058213) (lf 7527091324072197799966) (lf 12685058213) (lf 12685058213)) (node (lf 123709085573325) (lf 9372081014206750490710) (lf 123709085573325) (lf 123709085573325)) (lf 9372026984762366017742)) (node (node (lf 10182981059645553131524) (lf 3211639) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 106115557187741) (lf 9150503890549486485550) (lf 106115557187741) (lf 106115557187741)) (lf 103971162662587912732344344) (lf 69827109511255)) (node (node (lf 8191210140627843104918) (lf 8855355968876922372112) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96718788228421268019740704) (lf 9150548930943806783542) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 123709890961569) (lf 141304224768245)) (node (node (lf 15772016813) (lf 1117004865827602456) (lf 15772016813) (lf 15772016813)) (node (lf 13893214411) (lf 1135017065582329928) (lf 13893214411) (lf 13893214411)) (lf 16040960235) (lf 116061638510497148659695680)))) (node (node (node (node (lf 548869) (lf 141303419248833) (lf 548869) (lf 548869)) (node (lf 1433647) (lf 1135039055815114776) (lf 1433647) (lf 1433647)) (node (lf 61029271347279) (lf 8855446073854818779212) (lf 61029271347279) (lf 61029271347279)) (lf 132507057873101)) (node (node (lf 81605370723245044590043142) (lf 3211601) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 9076653869361651826838) (lf 918821191039942686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8855446076609906966672) (lf 2015350) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 141303419347121)) (node (node (lf 963870385950048390) (lf 1144016568389681187) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738356146207) (lf 9372062977818008420398) (lf 35738356146207) (lf 35738356146207)) (lf 1827019) (lf 9372063017957968363702)) (node (node (lf 87046201075363972785569808) (lf 9372080975723843518480) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 565315) (lf 7527172407557188288576) (lf 565315) (lf 565315)) (lf 942115) (lf 70927023726655))) (node (node (node (lf 1122437) (lf 3350935) (lf 1122437) (lf 1122437)) (node (lf 4362477613) (lf 900805693018800156) (lf 4362477613) (lf 4362477613)) (node (lf 8781650092566125297806) (lf 9298122896727891165262) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1957999)) (node (node (lf 44533509398543) (lf 3375457) (lf 44533509398543) (lf 44533509398543)) (node (lf 16845873339) (lf 9298122870339612098590) (lf 16845873339) (lf 16845873339)) (lf 119311441748119) (lf 2007283)) (node (node (lf 4093911069) (lf 79170474541072) (lf 4093911069) (lf 4093911069)) (node (lf 96114251522628260181950494) (lf 9298276004821570879540) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 14832738461) (lf 136905775325369)) (node (node (lf 1008911880453062800) (lf 927836086473162776) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125358017388676) (lf 1080969471202066496) (lf 125358017388676) (lf 125358017388676)) (lf 16443613413) (lf 140203773386943))) (node (node (node (lf 13490004101) (lf 3227927) (lf 13490004101) (lf 13490004101)) (node (lf 16308986039) (lf 7527055295275178770462) (lf 16308986039) (lf 16308986039)) (node (lf 62127843418129) (lf 1117015860944044116) (lf 62127843418129) (lf 62127843418129)) (lf 140203907735783)) (node (node (lf 1237139) (lf 3244399) (lf 1237139) (lf 1237139)) (node (lf 35738221912093) (lf 9371765740242601426990) (lf 35738221912093) (lf 35738221912093)) (lf 66526963769431) (lf 112434676543674628493180980)) (node (node (lf 105014166282395) (lf 9371729694952907980816) (lf 105014166282395) (lf 105014166282395)) (node (lf 140200551768223) (lf 7896134305132256542774) (lf 140200551768223) (lf 140200551768223)) (lf 70925010280529) (lf 16980599019)) (node (node (lf 1908903) (lf 105558753935384) (lf 1908903) (lf 1908903)) (node (lf 14027399365) (lf 9372081002112122585152) (lf 14027399365) (lf 14027399365)) (lf 2023655) (lf 70927023611969))) (node (node (node (lf 112161729937540) (lf 3211583) (lf 112161729937540) (lf 112161729937540)) (node (lf 134702859460773) (lf 8264961087021922041886) (lf 134702859460773) (lf 134702859460773)) (node (lf 132505178595529) (lf 9372063005305799114848) (lf 132505178595529) (lf 132505178595529)) (lf 9372026984762097385646)) (node (node (lf 47830836387863) (lf 3309943) (lf 47830836387863) (lf 47830836387863)) (node (lf 139100906021021) (lf 8855364992568851546158) (lf 139100906021021) (lf 139100906021021)) (lf 103972048137830297449857048) (lf 113039213253971786519593046)) (node (node (lf 1318945) (lf 8855364976076177129488) (lf 1318945) (lf 1318945)) (node (lf 141300197744829) (lf 9150593966940080570422) (lf 141300197744829) (lf 141300197744829)) (lf 141302345441441) (lf 141304224719085)) (node (node (lf 15704899756) (lf 1080977167783411736) (lf 15704899756) (lf 15704899756)) (node (lf 1679437) (lf 9150593976835685220424) (lf 1679437) (lf 1679437)) (lf 16040943819) (lf 141304359002361)))) (node (node (node (node (lf 548871) (lf 9482770506746634698944) (lf 548871) (lf 548871)) (node (lf 16040468655) (lf 7526983236581629083676) (lf 16040468655) (lf 16040468655)) (node (lf 131405666967755) (lf 9298239989218691383372) (lf 131405666967755) (lf 131405666967755)) (lf 132507057823949)) (node (node (lf 113810124972175) (lf 3342673) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622839) (lf 9150503881753393463326) (lf 16711622839) (lf 16711622839)) (lf 16309215443) (lf 9445818464107210014928)) (node (node (lf 5972893719) (lf 1080973869248479299) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705591) (lf 9150503893848021368884) (lf 69823216705591) (lf 69823216705591)) (lf 2056403) (lf 9372058511608756486326)) (node (node (lf 106113677910161) (lf 1008892084880637976) (lf 106113677910161) (lf 106113677910161)) (node (lf 97926681115943860034904130) (lf 7600977398250670227520) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 1990885) (lf 141304358985975))) (node (node (node (lf 13221798021) (lf 3260687) (lf 13221798021) (lf 13221798021)) (node (lf 11879702673) (lf 8265105201110486532124) (lf 11879702673) (lf 11879702673)) (node (lf 62127843434573) (lf 9298167932724164952142) (lf 62127843434573) (lf 62127843434573)) (lf 62129856700463)) (node (node (lf 14026940559) (lf 3195235) (lf 14026940559) (lf 14026940559)) (node (lf 1532059) (lf 9298167906335885885470) (lf 1532059) (lf 1532059)) (lf 14564384919) (lf 2056435)) (node (node (lf 12684861595) (lf 6420178585559972954128) (lf 12684861595) (lf 12684861595)) (node (lf 106115691372719) (lf 7896071254737473241142) (lf 106115691372719) (lf 106115691372719)) (lf 15101321431) (lf 136905641107641)) (node (node (lf 12148056197) (lf 1008901980485435416) (lf 12148056197) (lf 12148056197)) (node (lf 15503909065) (lf 8855401031261475225664) (lf 15503909065) (lf 15503909065)) (lf 16443547813) (lf 9445881521099197104318))) (node (node (node (lf 10537279621) (lf 3424537) (lf 10537279621) (lf 10537279621)) (node (lf 133053122248850) (lf 8264925058224903012382) (lf 133053122248850) (lf 133053122248850)) (node (lf 62128917192721) (lf 1135043453861691476) (lf 62128917192721) (lf 62128917192721)) (lf 132507191861423)) (node (node (lf 3557007385) (lf 3342703) (lf 3557007385) (lf 3557007385)) (node (lf 68723570810909) (lf 9298023799943902789678) (lf 68723570810909) (lf 68723570810909)) (lf 53332287332425) (lf 1135043461982863588)) (node (node (lf 105014166282383) (lf 8265006115321614434320) (lf 105014166282383) (lf 105014166282383)) (node (lf 9371810785588751483038) (lf 963870381587464246) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 106389051217826615441096736) (lf 17114816699)) (node (node (lf 1515697) (lf 1144019866924613656) (lf 1515697) (lf 1515697)) (node (lf 14564335817) (lf 8855355999663247949896) (lf 14564335817) (lf 14564335817)) (lf 16175145189) (lf 70926889525345))) (node (node (node (lf 1171471) (lf 3326271) (lf 1171471) (lf 1171471)) (node (lf 65425170161687) (lf 7600923336363444011038) (lf 65425170161687) (lf 65425170161687)) (node (lf 132505178595473) (lf 9372081032898448162936) (lf 132505178595473) (lf 132505178595473)) (lf 62129856946257)) (node (node (lf 84023517438318590189256710) (lf 3219847) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 139100905971869) (lf 1135002771931168814) (lf 139100905971869) (lf 139100905971869)) (lf 136904298930377) (lf 113039213253971785714155574)) (node (node (lf 53328528793625) (lf 1080943082922999824) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557171361) (lf 9372026953419035902006) (lf 106115557171361) (lf 106115557171361)) (lf 9445746397716005191840) (lf 139104664527069)) (node (node (lf 12685025453) (lf 123151745450008) (lf 12685025453) (lf 12685025453)) (node (lf 13758980293) (lf 9372026963314640552008) (lf 13758980293) (lf 13758980293)) (lf 1941613) (lf 141304358969569)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 16040452263) (lf 819740899725983772) (lf 16040452263) (lf 16040452263)) (node (lf 131405666967695) (lf 9372081008709192351820) (lf 131405666967695) (lf 131405666967695)) (lf 139104127590605)) (node (node (lf 783713206245908614) (lf 3227993) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1116998273120780468) (lf 8265069173412979130398) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 5973385285) (lf 9445818464106941382832)) (node (node (lf 2080612379) (lf 1080977167783411779) (lf 2080612379) (lf 2080612379)) (node (lf 69823216672815) (lf 963869282075836468) (lf 69823216672815) (lf 69823216672815)) (lf 2056347) (lf 70926621139033)) (node (node (lf 123705863938193) (lf 918821190502694936) (lf 123705863938193) (lf 123705863938193)) (node (lf 97926681115943859833552900) (lf 7896134310629814681664) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 133056612319460) (lf 141304358953183))) (node (node (node (lf 10134610055) (lf 3178773) (lf 10134610055) (lf 10134610055)) (node (lf 12953460881) (lf 9150666010240467468316) (lf 12953460881) (lf 12953460881)) (node (lf 62128917192783) (lf 9372026966613175435342) (lf 62128917192783) (lf 62128917192783)) (lf 110621361578709332567834702)) (node (node (lf 10805715081) (lf 3178861) (lf 10805715081) (lf 10805715081)) (node (lf 35738222026797) (lf 9372026940224896368670) (lf 35738222026797) (lf 35738222026797)) (lf 16577716439) (lf 68727597867061)) (node (node (lf 990895282853224602) (lf 8855148803294062952464) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 140200686117039) (lf 9371810780636921724982) (lf 140200686117039) (lf 140200686117039)) (lf 14967038159) (lf 9445854497302812360888)) (node (node (lf 11745419399) (lf 963869282075574296) (lf 11745419399) (lf 11745419399)) (node (lf 14430101639) (lf 9150593972437638709312) (lf 14430101639) (lf 14430101639)) (lf 7449944167) (lf 70927023841401))) (node (node (node (lf 13758603409) (lf 3293473) (lf 13758603409) (lf 13758603409)) (node (lf 4094107701) (lf 9371729702649489375262) (lf 4094107701) (lf 4094107701)) (node (lf 101553901350691461298487312) (lf 9371954913417183887446) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 140203773452495)) (node (node (lf 10182836931263069306884) (lf 3277173) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 95509714830349899919687708) (lf 900815588623450158) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 66526963769417) (lf 1135041812513980596)) (node (node (lf 122606218043535) (lf 7600959357463881646096) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738356260897) (lf 1135007169977679926) (lf 35738356260897) (lf 35738356260897)) (lf 123710025179297) (lf 70926889558077)) (node (node (lf 1908921) (lf 112155823800344) (lf 1908921) (lf 1908921)) (node (lf 14564270217) (lf 8265069196502723313736) (lf 14564270217) (lf 14564270217)) (lf 16175145161) (lf 70926621089857))) (node (node (node (lf 43432789811215) (lf 3178821) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802505339063) (lf 9150449838557864919070) (lf 135802505339063) (lf 135802505339063)) (node (lf 132506252353741) (lf 1540156) (lf 132506252353741) (lf 132506252353741)) (lf 141303419363565)) (node (node (lf 84023517546408279781031942) (lf 3211649) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9298023808194401632412) (lf 9371909855430677545006) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1117015867454570696) (lf 140204444672231)) (node (node (lf 53328528777241) (lf 8855446040869469945872) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197695649) (lf 8855301948771138011194) (lf 141300197695649) (lf 141300197695649)) (lf 843877) (lf 9445872513900345131196)) (node (node (lf 15906349229) (lf 139646433132568) (lf 15906349229) (lf 15906349229)) (node (lf 14832771277) (lf 9150512914241415659596) (lf 14832771277) (lf 14832771277)) (lf 68726792429613) (lf 141304224751857))))) (node (node (node (node (node (lf 90117) (lf 141303956250849) (lf 90117) (lf 90117)) (node (lf 130304812884133) (lf 1080987063388209176) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906611405) (lf 1117004865827668044) (lf 15906611405) (lf 15906611405)) (lf 110016824881924623630434348)) (node (node (lf 81605370651179753903570950) (lf 3342661) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 16577388711) (lf 8855337962174994251806) (lf 16577388711) (lf 16577388711)) (node (lf 8855446076609906966728) (lf 1933420) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 141303419347177)) (node (node (lf 819742003734659206) (lf 927820693310300176) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356244527) (lf 9150666020136072118318) (lf 35738356244527) (lf 35738356244527)) (lf 1810635) (lf 135805995245751)) (node (node (lf 87045020344130017658339344) (lf 9298239956233342550032) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 9445602264933595480224) (lf 8855446063959214129210) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 843843) (lf 2089087))) (node (node (node (lf 9798992004) (lf 3285391) (lf 9798992004) (lf 9798992004)) (node (lf 131403384938639) (lf 8855301932278463594524) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966972559) (lf 8265105228598277226574) (lf 14966972559) (lf 14966972559)) (lf 9298240007368015970476)) (node (node (lf 1187857) (lf 3440987) (lf 1187857) (lf 1187857)) (node (lf 1548475) (lf 1116979577060229150) (lf 1548475) (lf 1548475)) (lf 65426781003799) (lf 16577896691)) (node (node (lf 12550660251) (lf 1144046255204073507) (lf 12550660251) (lf 12550660251)) (node (lf 96114251527134608856891422) (lf 8855446060660679245876) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 16980386013) (lf 141303956299993)) (node (node (lf 1008911880453079196) (lf 1080950779503951896) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 112163609419908) (lf 9371873836529263165504) (lf 112163609419908) (lf 112163609419908)) (lf 15906709733) (lf 140204310388959))) (node (node (node (lf 1677860873) (lf 3326229) (lf 1677860873) (lf 1677860873)) (node (lf 16308953269) (lf 9297933719155262193694) (lf 16308953269) (lf 16308953269)) (node (lf 44535388905489) (lf 1117010363385823316) (lf 44535388905489) (lf 44535388905489)) (lf 110621361574202983892762670)) (node (node (lf 1204243) (lf 3342701) (lf 1204243) (lf 1204243)) (node (lf 68723570860077) (lf 8855401020266358947884) (lf 68723570860077) (lf 68723570860077)) (lf 53332287348821) (lf 112434676557187077582389300)) (node (node (lf 34636696838159) (lf 7600842263873569800208) (lf 34636696838159) (lf 34636696838159)) (node (lf 140200551866543) (lf 8265060179407863906358) (lf 140200551866543) (lf 140200551866543)) (lf 17114587295) (lf 8523849851)) (node (node (lf 89464347826477860477239304) (lf 1080963973643681816) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 126458200178822) (lf 9372026958916594040896) (lf 126458200178822) (lf 126458200178822)) (lf 16577847527) (lf 70927023808577))) (node (node (node (lf 13758734493) (lf 3244349) (lf 13758734493) (lf 13758734493)) (node (lf 16443220149) (lf 7600878300367170224158) (lf 16443220149) (lf 16443220149)) (node (lf 132505178595533) (lf 9150666047623862812768) (lf 132505178595533) (lf 132505178595533)) (lf 9372026984762366017710)) (node (node (lf 10182981059645553180676) (lf 3228023) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 139101174472891) (lf 9371864819434403758126) (lf 139101174472891) (lf 139101174472891)) (lf 103972048137830297584173080) (lf 66528440148023)) (node (node (lf 8191210140627843104910) (lf 927820693713305616) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 96718788228420168508112928) (lf 9298122883533751631926) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 123709890896033) (lf 141304224768237)) (node (node (lf 15772115119) (lf 113255335444504) (lf 15772115119) (lf 15772115119)) (node (lf 15772262603) (lf 1144024264971288648) (lf 15772262603) (lf 15772262603)) (lf 16846266603) (lf 116061638510497148659564608)))) (node (node (node (node (lf 90119) (lf 9482770506747171700960) (lf 90119) (lf 90119)) (node (lf 61027123585039) (lf 1144046255204073496) (lf 61027123585039) (lf 61027123585039)) (node (lf 61028331806735) (lf 9150593979034708475980) (lf 61028331806735) (lf 61028331806735)) (lf 139104127639757)) (node (node (lf 81605370723245044522893318) (lf 3244369) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 4362543129) (lf 7896125284738862252062) (lf 4362543129) (lf 4362543129)) (node (lf 8855446076609906933904) (lf 2097280) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 132507057660081)) (node (node (lf 963870386419851398) (lf 918844280247222307) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 69823350956079) (lf 9372080992216517935150) (lf 69823350956079) (lf 69823350956079)) (lf 2056415) (lf 9372063017957968232630)) (node (node (lf 88521357631633) (lf 711654505045000216) (lf 88521357631633) (lf 88521357631633)) (node (lf 680003) (lf 8265042170506912530496) (lf 680003) (lf 680003)) (lf 106994141370981130044981282) (lf 69827243663423))) (node (node (node (lf 13221568645) (lf 3162383) (lf 13221568645) (lf 13221568645)) (node (lf 4362477585) (lf 8855355975473992138780) (lf 4362477585) (lf 4362477585)) (node (lf 1712209) (lf 9371909873022863589454) (lf 1712209) (lf 1712209)) (lf 62129856929871)) (node (node (lf 10035389090458612408328) (lf 3514795) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 1564859) (lf 9371909846634584522782) (lf 1564859) (lf 1564859)) (lf 14967054551) (lf 16846348531)) (node (node (lf 6241624093) (lf 963849490866044944) (lf 6241624093) (lf 6241624093)) (node (lf 106115691405487) (lf 9372062981116543303732) (lf 106115691405487) (lf 106115691405487)) (lf 16980353181) (lf 141303956283609)) (node (node (lf 12148121765) (lf 963864884028997656) (lf 12148121765) (lf 12148121765)) (node (lf 14430101705) (lf 1135012667535818816) (lf 14430101705) (lf 14430101705)) (lf 15906676933) (lf 9445881521099734106334))) (node (node (node (lf 13490069641) (lf 3277079) (lf 13490069641) (lf 13490069641)) (node (lf 16308953235) (lf 7600842271570151194654) (lf 16308953235) (lf 16308953235)) (node (lf 62128917192777) (lf 1117024657037197396) (lf 62128917192777) (lf 62128917192777)) (lf 132507192058063)) (node (node (lf 14161207443) (lf 3260783) (lf 14161207443) (lf 14161207443)) (node (lf 68723839311917) (lf 7600923345159537033262) (lf 68723839311917) (lf 68723839311917)) (lf 53332287348761) (lf 112434676557187076642734132)) (node (node (lf 88521357582479) (lf 7896026197850478526480) (lf 88521357582479) (lf 88521357582479)) (node (lf 7084410014100092207262) (lf 8265069186607118663734) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 53332287299617) (lf 16980598971)) (node (node (lf 1450149) (lf 963875879145439256) (lf 1450149) (lf 1450149)) (node (lf 14564270277) (lf 918844280784126024) (lf 14564270277) (lf 14564270277)) (lf 1892519) (lf 70926889590897))) (node (node (node (lf 112161730035856) (lf 3244351) (lf 112161730035856) (lf 112161730035856)) (node (lf 1098981675520925860) (lf 8855256897381701435422) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 114912858284177) (lf 9298276037806919712880) (lf 114912858284177) (lf 114912858284177)) (lf 9372022478413690945710)) (node (node (lf 47832447000599) (lf 3342711) (lf 47832447000599) (lf 47832447000599)) (node (lf 139101174472885) (lf 9150512897748741242926) (lf 139101174472885) (lf 139101174472885)) (lf 123709622509769) (lf 113039213253971786519593014)) (node (node (lf 35736342749213) (lf 9298086833846011674640) (lf 35736342749213) (lf 35736342749213)) (node (lf 141300197744825) (lf 9371954895824997842998) (lf 141300197744825) (lf 141300197744825)) (lf 141302345375905) (lf 141304224719069)) (node (node (lf 15704998060) (lf 1135020364117164056) (lf 15704998060) (lf 15704998060)) (node (lf 59928820162629) (lf 9298167929425630068808) (lf 59928820162629) (lf 59928820162629)) (lf 1958123) (lf 141304359002353)))) (node (node (node (node (lf 155659) (lf 9482770504547611443392) (lf 155659) (lf 155659)) (node (lf 105015240155279) (lf 8264852999531353325596) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966989007) (lf 9372026965513663807564) (lf 14966989007) (lf 14966989007)) (lf 132507057823917)) (node (node (lf 113811198713999) (lf 3195219) (lf 113811198713999) (lf 113811198713999)) (node (lf 12953526453) (lf 9298077834343338311710) (lf 12953526453) (lf 12953526453)) (lf 14430134419) (lf 9445818464107210014896)) (node (node (lf 48930482233367) (lf 1080976068271767619) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638576082975) (lf 927840484922605620) (lf 34638576082975) (lf 34638576082975)) (lf 1728667) (lf 2039929)) (node (node (lf 123705863954577) (lf 783713199668314136) (lf 123705863954577) (lf 123705863954577)) (node (lf 97926090784102505085681668) (lf 8265060184905422045248) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1925351) (lf 141304358985967))) (node (node (node (lf 1105927) (lf 3293455) (lf 1105927) (lf 1105927)) (node (lf 16174686383) (lf 8855401011470265925660) (lf 16174686383) (lf 16174686383)) (node (lf 44535523155985) (lf 9371954909019137376334) (lf 44535523155985) (lf 44535523155985)) (lf 69826438324303)) (node (node (lf 97317584773263) (lf 3228003) (lf 97317584773263) (lf 97317584773263)) (node (lf 2056379) (lf 9371954882630858309662) (lf 2056379) (lf 2056379)) (lf 135804250415255) (lf 1990867)) (node (node (lf 12684894365) (lf 7084261372214724771856) (lf 12684894365) (lf 12684894365)) (node (lf 106115691372703) (lf 8265006136212335362102) (lf 106115691372703) (lf 106115691372703)) (lf 15101321423) (lf 141303956185305)) (node (node (lf 15369412773) (lf 1080959575597105176) (lf 15369412773) (lf 15369412773)) (node (lf 14430052487) (lf 9298122889031309770816) (lf 14430052487) (lf 14430052487)) (lf 15369543845) (lf 9445881518900173848766))) (node (node (node (lf 11611021445) (lf 3522847) (lf 11611021445) (lf 11611021445)) (node (lf 133053390684306) (lf 8855220868584682405918) (lf 133053390684306) (lf 133053390684306)) (node (lf 101553901350691461298487368) (lf 1144050653250650196) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 140203773485263)) (node (node (lf 5704491033) (lf 3178869) (lf 5704491033) (lf 5704491033)) (node (lf 68723570745373) (lf 9371810776238875213870) (lf 68723570745373) (lf 68723570745373)) (lf 66526963769429) (lf 9298276040563618513076)) (node (node (lf 87421577519247) (lf 8855301925681393827856) (lf 87421577519247) (lf 87421577519247)) (node (lf 9371810785588483047582) (lf 1008906378532257846) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 106390194929471084095537184) (lf 9372081034555501134010)) (node (node (lf 1450121) (lf 918844280247222296) (lf 1450121) (lf 1450121)) (node (lf 15638077641) (lf 9150503904843137646664) (lf 15638077641) (lf 15638077641)) (lf 16712016101) (lf 70926889525313))) (node (node (node (lf 17043571204107) (lf 3350935) (lf 17043571204107) (lf 17043571204107)) (node (lf 12416639127) (lf 864777995511398430) (lf 12416639127) (lf 12416639127)) (node (lf 123709085556937) (lf 1163278) (lf 123709085556937) (lf 123709085556937)) (lf 70926084202577)) (node (node (lf 84023517546408279848181778) (lf 3539325) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 7084401006900703232156) (lf 1144009971320127534) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 123159866687688) (lf 113039213249465437307715638)) (node (node (lf 35736342749201) (lf 8265105194513416765456) (lf 35736342749201) (lf 35736342749201)) (node (lf 106115557105825) (lf 9372062982216054931510) (lf 106115557105825) (lf 106115557105825)) (lf 9445746397716005126304) (lf 139104664527037)) (node (node (lf 1450157) (lf 131948912214040) (lf 1450157) (lf 1450157)) (node (lf 15906480331) (lf 9372062992111659581512) (lf 15906480331) (lf 15906480331)) (lf 68727060930637) (lf 141304358969537)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819226767) (lf 8855256896282189807644) (lf 12819226767) (lf 12819226767)) (node (lf 16040714443) (lf 963883575726997582) (lf 16040714443) (lf 16040714443)) (lf 130307497500845)) (node (node (lf 927828394321764486) (lf 3277145) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1531963) (lf 8855364983772758523934) (lf 1531963) (lf 1531963)) (lf 7852466261) (lf 9445818463007429755056)) (node (node (lf 10671595675) (lf 139646433132579) (lf 10671595675) (lf 10671595675)) (node (lf 69823216672799) (lf 1008905279020630068) (lf 69823216672799) (lf 69823216672799)) (lf 9224371956932425629850) (lf 70926621122649)) (node (node (lf 123708011454621) (lf 927828389891653656) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840344261) (lf 8265069192104676802624) (lf 125907840344261) (lf 125907840344261)) (lf 1876069) (lf 141304358953151))) (node (node (node (lf 1171591) (lf 3195157) (lf 1171591) (lf 1171591)) (node (lf 16174817457) (lf 9298239962830412316700) (lf 16174817457) (lf 16174817457)) (node (lf 53331750412305) (lf 9372062995410194464846) (lf 53331750412305) (lf 53331750412305)) (lf 110621361578709332567834670)) (node (node (lf 11879587985) (lf 3195245) (lf 11879587985) (lf 11879587985)) (node (lf 35738222026781) (lf 9372062969021915398174) (lf 35738222026781) (lf 35738222026781)) (lf 14967038103) (lf 66528305913909)) (node (node (lf 1302559) (lf 9150296708473952649232) (lf 1302559) (lf 1302559)) (node (lf 140200686117023) (lf 9371846809433940754486) (lf 140200686117023) (lf 140200686117023)) (lf 17114587351) (lf 9445854497302812229816)) (node (node (lf 15503581351) (lf 864791188308672536) (lf 15503581351) (lf 15503581351)) (node (lf 126458200178888) (lf 9298167925027583557696) (lf 126458200178888) (lf 126458200178888)) (lf 7986864231) (lf 70927023841393))) (node (node (node (lf 13758734481) (lf 3326241) (lf 13758734481) (lf 13758734481)) (node (lf 4094074917) (lf 7379508364282998194206) (lf 4094074917) (lf 4094074917)) (node (lf 101553901350691461298454544) (lf 9298239994716249522262) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 140203773452463)) (node (node (lf 10182981046451145162756) (lf 3309941) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 95509714830349899516968988) (lf 8855337970971087274030) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 53332287234073) (lf 1135043461982748852)) (node (node (lf 122608365592719) (lf 8855337954478412857360) (lf 122608365592719) (lf 122608365592719)) (node (lf 70922862583869) (lf 1144014369366638646) (lf 70922862583869) (lf 70922862583869)) (lf 123710025113761) (lf 70926889492541)) (node (node (lf 1908873) (lf 963882476215304216) (lf 1908873) (lf 1908873)) (node (lf 119311039013061) (lf 8855365006862502707272) (lf 119311039013061) (lf 119311039013061)) (lf 16712016073) (lf 70926620958785))) (node (node (node (lf 43433863553039) (lf 3195205) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819292327) (lf 9298023791147809767454) (lf 12819292327) (lf 12819292327)) (node (lf 123709085556881) (lf 1556542) (lf 123709085556881) (lf 123709085556881)) (lf 132507192107217)) (node (node (lf 100615985488019) (lf 3244417) (lf 100615985488019) (lf 100615985488019)) (node (lf 9298010295745849426076) (lf 8855446057362144362542) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 136354476007624) (lf 140204444672215)) (node (node (lf 35736342732817) (lf 9150593946049359642640) (lf 35736342732817) (lf 35736342732817)) (node (lf 141300197630113) (lf 8265042167208377647162) (lf 141300197630113) (lf 141300197630113)) (lf 876645) (lf 9445872513900345000124)) (node (node (lf 1941677) (lf 1008923970718318616) (lf 1941677) (lf 1941677)) (node (lf 15906513101) (lf 9298086866831360507980) (lf 15906513101) (lf 15906513101)) (lf 68726792233005) (lf 141304224751841))))) (node (node (node (node (node (lf 155653) (lf 141303956250817) (lf 155653) (lf 155653)) (node (lf 15906218149) (lf 1117015860944044056) (lf 15906218149) (lf 15906218149)) (node (lf 8707854109071898132676) (lf 8265105227498765598796) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 110016824868412175078228012)) (node (node (lf 81605370723237347941498886) (lf 3539279) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16577388695) (lf 9298059819944828796958) (lf 16577388695) (lf 16577388695)) (node (lf 8265082710607389065360) (lf 1949806) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 132507057856721)) (node (node (lf 963857191810515078) (lf 927820693310562320) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 35738356211759) (lf 9298239972726016966702) (lf 35738356211759) (lf 35738356211759)) (lf 2056413) (lf 140204310192311)) (node (node (lf 87046201075363972919820312) (lf 9372026932528314974224) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 9445602264933327044768) (lf 9150593969139103825978) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 843811) (lf 70927023792239))) (node (node (node (lf 1089541) (lf 3293443) (lf 1089541) (lf 1089541)) (node (lf 131404458745999) (lf 9298023790048298139676) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040714383) (lf 8855401038958056620110) (lf 16040714383) (lf 16040714383)) (lf 9298226494919463764140)) (node (node (lf 44531361898505) (lf 3490139) (lf 44531361898505) (lf 44531361898505)) (node (lf 12685107355) (lf 8265105202209998159902) (lf 12685107355) (lf 12685107355)) (lf 65427317907479) (lf 16846332147)) (node (node (lf 837756402579759250) (lf 1144046255204073539) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 96114251527134608856825886) (lf 9371954894725486215220) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 15101304989) (lf 141303956299961)) (node (node (lf 8265006124671624773776) (lf 1134993975837704216) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1026932878649892996) (lf 963875879145603136) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16443580645) (lf 140204310388927))) (node (node (node (lf 9731907719) (lf 3162391) (lf 9731907719) (lf 9731907719)) (node (lf 12550840467) (lf 7084333437505344225310) (lf 12550840467) (lf 12550840467)) (node (lf 62128917192781) (lf 1144031961552699476) (lf 62128917192781) (lf 62128917192781)) (lf 132507192090831)) (node (node (lf 188435) (lf 3162479) (lf 188435) (lf 188435)) (node (lf 68723570860061) (lf 9372026947921477763116) (lf 68723570860061) (lf 68723570860061)) (lf 48934106603545) (lf 112434676557187077582258228)) (node (node (lf 86441664234464075638292494) (lf 8264925050528321617936) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 105015642808479) (lf 8855355989767643299894) (lf 105015642808479) (lf 105015642808479)) (lf 9371954918370892693662) (lf 17114833147)) (node (node (lf 1450151) (lf 102260219002904) (lf 1450151) (lf 1450151)) (node (lf 1646665) (lf 9298276011418640646208) (lf 1646665) (lf 1646665)) (lf 1958119) (lf 70927023743073))) (node (node (node (lf 94568470151300) (lf 3326269) (lf 94568470151300) (lf 94568470151300)) (node (lf 16443154597) (lf 819741999237611550) (lf 16443154597) (lf 16443154597)) (node (lf 114912858316945) (lf 9298240000213807661152) (lf 114912858316945) (lf 114912858316945)) (lf 8855513644349823500462)) (node (node (lf 1237015) (lf 3252619) (lf 1237015) (lf 1237015)) (node (lf 103916399665309) (lf 927837186387722286) (lf 103916399665309) (lf 103916399665309)) (lf 103972048106303450790821912) (lf 69826975260759)) (node (node (lf 8191210140627843072142) (lf 7896134284241535614992) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691421881) (lf 9371909859828724056118) (lf 106115691421881) (lf 106115691421881)) (lf 141302345441489) (lf 141304224768189)) (node (node (lf 12483674284) (lf 963883575726948376) (lf 12483674284) (lf 12483674284)) (node (lf 15772278987) (lf 8855401035659521736776) (lf 15772278987) (lf 15772278987)) (lf 1941739) (lf 116061638510497148122693696)))) (node (node (node (node (lf 155655) (lf 9482770506747171700928) (lf 155655) (lf 155655)) (node (lf 12819243183) (lf 6715326497336932417564) (lf 12819243183) (lf 12819243183)) (node (lf 12322920488879339945998) (lf 9371954907919625748556) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 139104127639725)) (node (node (lf 87420906365063) (lf 3260753) (lf 87420906365063) (lf 87420906365063)) (node (lf 12416639157) (lf 8265060166213724373022) (lf 12416639157) (lf 12416639157)) (lf 8855446076609772716176) (lf 141303419314385)) (node (node (lf 7896026205551422750854) (lf 918844280247222339) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 69823350956063) (lf 819754093865517108) (lf 69823350956063) (lf 69823350956063)) (lf 1826971) (lf 9150697582724241866934)) (node (node (lf 106113677910173) (lf 864776894657298456) (lf 106113677910173) (lf 106113677910173)) (node (lf 1613893) (lf 8855337980866691924032) (lf 1613893) (lf 1613893)) (lf 1892581) (lf 69826975227967))) (node (node (node (lf 1351813) (lf 3211535) (lf 1351813) (lf 1351813)) (node (lf 11879702701) (lf 8855364982673246896156) (lf 11879702701) (lf 11879702701)) (node (lf 44535523156041) (lf 8855446074954330406990) (lf 44535523156041) (lf 44535523156041)) (lf 69826572574799)) (node (node (lf 10805715087) (lf 3539297) (lf 10805715087) (lf 10805715087)) (node (lf 16845889723) (lf 8855446048566051340318) (lf 16845889723) (lf 16845889723)) (lf 122610110881943) (lf 16577880275)) (node (node (lf 10805813403) (lf 1008885487810838544) (lf 10805813403) (lf 10805813403)) (node (lf 106115691405471) (lf 9372080995515052818484) (lf 106115691405471) (lf 106115691405471)) (lf 1135030266232406172) (lf 141303956283577)) (node (node (lf 11611185285) (lf 927837185984806936) (lf 11611185285) (lf 11611185285)) (node (lf 15503843529) (lf 1144019866924777536) (lf 15503843529) (lf 15503843529)) (lf 15906676901) (lf 9445881521099734106302))) (node (node (node (lf 1812062219) (lf 3293463) (lf 1812062219) (lf 1812062219)) (node (lf 102266796671122) (lf 783713202218582046) (lf 102266796671122) (lf 102266796671122)) (node (lf 53331750363153) (lf 1135039055815114836) (lf 53331750363153) (lf 53331750363153)) (lf 140203907735759)) (node (node (lf 1269907) (lf 3285391) (lf 1269907) (lf 1269907)) (node (lf 68723839311901) (lf 8265006131814288850990) (lf 68723839311901) (lf 68723839311901)) (lf 66526426882121) (lf 139104933028083)) (node (node (lf 105014166282391) (lf 864770298930003984) (lf 105014166282391) (lf 105014166282391)) (node (lf 9371810785588751548590) (lf 8855364996966898057270) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 70925010280481) (lf 17114816755)) (node (node (lf 1515685) (lf 1008911876090232856) (lf 1515685) (lf 1515685)) (node (lf 15638012101) (lf 7896125307828606435400) (lf 15638012101) (lf 15638012101)) (lf 16175145191) (lf 70926889590881))) (node (node (node (lf 112161730035844) (lf 3277119) (lf 112161730035844) (lf 112161730035844)) (node (lf 1499191) (lf 9371765731446508404766) (lf 1499191) (lf 1499191)) (node (lf 132506252353743) (lf 9372063014101892137072) (lf 132506252353743) (lf 132506252353743)) (lf 1974385)) (node (node (lf 47832447049751) (lf 3449251) (lf 47832447049751) (lf 47832447049751)) (node (lf 139101174472877) (lf 9371873826633658515502) (lf 139101174472877) (lf 139101174472877)) (lf 136904298930391) (lf 113039213253971786519461942)) (node (node (lf 18144022437905) (lf 9371873810140984098832) (lf 18144022437905) (lf 18144022437905)) (node (lf 141300197744817) (lf 9150666024534118629430) (lf 141300197744817) (lf 141300197744817)) (lf 9445746397716005191888) (lf 141304224719037)) (node (node (lf 15704998062) (lf 1144027563506122776) (lf 15704998062) (lf 15704998062)) (node (lf 59929625468997) (lf 9371954905720602493000) (lf 59929625468997) (lf 59929625468997)) (lf 2056427) (lf 141304359002337)))) (node (node (node (node (lf 286731) (lf 9482761497348356702400) (lf 286731) (lf 286731)) (node (lf 12819226791) (lf 8855220867485170778140) (lf 12819226791) (lf 12819226791)) (node (lf 16040730831) (lf 9298276018015710412876) (lf 16040730831) (lf 16040730831)) (lf 139104396091597)) (node (node (lf 96217938911367) (lf 3178841) (lf 96217938911367) (lf 96217938911367)) (node (lf 16711622837) (lf 9371864810638310735902) (lf 16711622837) (lf 16711622837)) (lf 133055269986450) (lf 8892402629997261095088)) (node (node (lf 5972959257) (lf 113255335444515) (lf 5972959257) (lf 5972959257)) (node (lf 69823216705583) (lf 7896134304032744914996) (lf 69823216705583) (lf 69823216705583)) (lf 2056395) (lf 70926621139061)) (node (node (lf 123708011454623) (lf 819741997224149016) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926681079912863791333380) (lf 8855355995265201438784) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1990887) (lf 141304358985919))) (node (node (node (lf 1543626759) (lf 3326223) (lf 1543626759) (lf 1543626759)) (node (lf 12953460909) (lf 9371909845535072895004) (lf 12953460909) (lf 12953460909)) (node (lf 53331750412361) (lf 9150666037728258162766) (lf 53331750412361) (lf 53331750412361)) (lf 69826438291503)) (node (node (lf 114909770817679) (lf 3260771) (lf 114909770817679) (lf 114909770817679)) (node (lf 1548349) (lf 9150666011339979096094) (lf 1548349) (lf 1548349)) (lf 16577650899) (lf 2007157)) (node (node (lf 14832378013) (lf 7895918111459421437968) (lf 14832378013) (lf 14832378013)) (node (lf 140200686117047) (lf 8855301946572114755638) (lf 140200686117047) (lf 140200686117047)) (lf 17114603743) (lf 141303956054201)) (node (node (lf 1026919682631049348) (lf 1144009971319816216) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15503794311) (lf 9371909865326282195008) (lf 15503794311) (lf 15503794311)) (lf 9003074085041038983332) (lf 9408965512754617893054))) (node (node (node (lf 13758505093) (lf 3178785) (lf 13758505093) (lf 13758505093)) (node (lf 133053390700690) (lf 9150368773764572102686) (lf 133053390700690) (lf 133053390700690)) (node (lf 101553310987325458780586000) (lf 8855446079352376918102) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 140203773485231)) (node (node (lf 5704687641) (lf 3195253) (lf 5704687641) (lf 5704687641)) (node (lf 95507501207548606221221916) (lf 7527172397661583638574) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 53332287332377) (lf 1135043461982863540)) (node (node (lf 105014032031887) (lf 9298023783451228373008) (lf 105014032031887) (lf 105014032031887)) (node (lf 1581121) (lf 1080963973643927606) (lf 1581121) (lf 1581121)) (lf 123710025179345) (lf 2072701)) (node (node (lf 1908913) (lf 109956800512024) (lf 1908913) (lf 1908913)) (node (lf 14027399305) (lf 9298077857433082495048) (lf 14027399305) (lf 14027399305)) (lf 15638241481) (lf 70926889394241))) (node (node (node (lf 25839664226315) (lf 3522881) (lf 25839664226315) (lf 25839664226315)) (node (lf 16577405111) (lf 8265006123018195828766) (lf 16577405111) (lf 16577405111)) (node (lf 132505178579145) (lf 1228822) (lf 132505178579145) (lf 132505178579145)) (lf 70926084186193)) (node (node (lf 84023517546404981246148614) (lf 3383707) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9298023808194401697964) (lf 8265105211006091182126) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 136354476007638) (lf 140204444672243)) (node (node (lf 53328528793617) (lf 8855401004873196158992) (lf 53328528793617) (lf 53328528793617)) (node (lf 141300197728433) (lf 9372080996614564446262) (lf 141300197728433) (lf 141300197728433)) (lf 9445746397715736690848) (lf 139104664395965)) (node (node (lf 1417381) (lf 136347495596056) (lf 1417381) (lf 1417381)) (node (lf 130306155323589) (lf 7896134317226884448332) (lf 130306155323589) (lf 130306155323589)) (lf 68727060930605) (lf 141304358904033)))) (node (node (node (node (lf 1106053) (lf 3227907) (lf 1106053) (lf 1106053)) (node (lf 16040583343) (lf 7600923335263932383260) (lf 16040583343) (lf 16040583343)) (node (lf 13893197967) (lf 1080977167783460942) (lf 13893197967) (lf 13893197967)) (lf 9298240007368016167116)) (node (node (lf 927837190414786694) (lf 3293529) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1414197357364863002) (lf 9150512888952648220702) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 7852433477) (lf 1990771)) (node (node (lf 10537361555) (lf 1080981565829988387) (lf 10537361555) (lf 10537361555)) (node (lf 69823216607263) (lf 1080962874132299828) (lf 69823216607263) (lf 69823216607263)) (lf 6510321749) (lf 141303956300021)) (node (node (lf 123708011454609) (lf 86867055984664) (lf 123708011454609) (lf 123708011454609)) (node (lf 112713432342661) (lf 8855365002464456196160) (lf 112713432342661) (lf 112713432342661)) (lf 7852630117) (lf 141304358887615))) (node (node (node (lf 11208417415) (lf 3227925) (lf 11208417415) (lf 11208417415)) (node (lf 16174686353) (lf 9372026939125384740892) (lf 16174686353) (lf 16174686353)) (node (lf 62127843434513) (lf 9372081009808703979598) (lf 62127843434513) (lf 62127843434513)) (lf 110620845065368920025317422)) (node (node (lf 14027071633) (lf 3244397) (lf 14027071633) (lf 14027071633)) (node (lf 68723839311931) (lf 7896026213243641315372) (lf 68723839311931) (lf 68723839311931)) (lf 16577650839) (lf 68727329300533)) (node (node (lf 18144022421519) (lf 9371657637358869921808) (lf 18144022421519) (lf 18144022421519)) (node (lf 105015911309487) (lf 7600977392753112088630) (lf 105015911309487) (lf 105015911309487)) (lf 14967038111) (lf 9187586568371679461560)) (node (node (lf 12282290311) (lf 100061195714584) (lf 12282290311) (lf 12282290311)) (node (lf 117661570236550) (lf 9371954901322555981888) (lf 117661570236550) (lf 117661570236550)) (lf 7449927719) (lf 70927023841377))) (node (node (node (lf 11611119749) (lf 3424553) (lf 11611119749) (lf 11611119749)) (node (lf 7852236853) (lf 7527082316872943042590) (lf 7852236853) (lf 7852236853)) (node (lf 101553901350691461164236816) (lf 9372026971011221946454) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 131407143362735)) (node (node (lf 10182981059645553180690) (lf 3342709) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 106115557187765) (lf 9298059828740921819182) (lf 106115557187765) (lf 106115557187765)) (lf 66526426767385) (lf 2023543)) (node (node (lf 7010483411371519295630) (lf 9371846788543219826704) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 70922862583841) (lf 8265105215404137693238) (lf 70922862583841) (lf 70922862583841)) (lf 123709890961617) (lf 68727329366077)) (node (node (lf 8560118009300832780424) (lf 1008918473160097816) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 8560262142083443753096) (lf 1008916274136907848) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1925227) (lf 70926084087873))) (node (node (node (lf 43432789794827) (lf 3227973) (lf 43432789794827) (lf 43432789794827)) (node (lf 12819292311) (lf 9371810767442782191646) (lf 12819292311) (lf 12819292311)) (node (lf 132506252353737) (lf 1605700) (lf 132506252353737) (lf 132506252353737)) (lf 132507192107185)) (node (node (lf 118208171532435) (lf 3277185) (lf 118208171532435) (lf 118208171532435)) (node (lf 9298023808193998979228) (lf 9150593962542034059310) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 104576584825608356753915930) (lf 140204444672183)) (node (node (lf 35736342700049) (lf 9298167898639304491024) (lf 35736342700049) (lf 35736342700049)) (node (lf 7121298999747529801888) (lf 8265060181606887161914) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 942181) (lf 9445872513899808129212)) (node (node (lf 130304812916909) (lf 1080981565829988376) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306960629957) (lf 963882476215369804) (lf 130306960629957) (lf 130306960629957)) (lf 110016824881924623630630988) (lf 141304224751809))))) (node (node (node (node (node (lf 286725) (lf 141303956119745) (lf 286725) (lf 286725)) (node (lf 15906349229) (lf 1144037459110920216) (lf 15906349229) (lf 15906349229)) (node (lf 1695823) (lf 8855401037858544992332) (lf 1695823) (lf 1695823)) (lf 110016824881924623227781164)) (node (node (lf 81605370723245044590043146) (lf 3178833) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 135802505322663) (lf 9371846796239801221150) (lf 135802505322663) (lf 135802505322663)) (node (lf 8855378520966094717072) (lf 1998964) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 141303419347153)) (node (node (lf 963870386419851410) (lf 79170474631184) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 69823350956087) (lf 9372026949020989390894) (lf 69823350956087) (lf 69823350956087)) (lf 1810587) (lf 9372063017957968363734)) (node (node (lf 87046201075363972919787536) (lf 9372062961325334003728) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 9445602263833815416992) (lf 9371954898024021098554) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 942187) (lf 70927023792191))) (node (node (node (lf 565253) (lf 3318163) (lf 565253) (lf 565253)) (node (lf 8781505959783715618958) (lf 9371810766343270563868) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131406606491791) (lf 9150548944137946316878) (lf 131406606491791) (lf 131406606491791)) (lf 9298240007367613317292)) (node (node (lf 44532435656719) (lf 3318163) (lf 44532435656719) (lf 44532435656719)) (node (lf 12685107355) (lf 8855401012569777553438) (lf 12685107355) (lf 12685107355)) (lf 14564384979) (lf 16443662547)) (node (node (lf 1286173) (lf 711647907975200784) (lf 1286173) (lf 1286173)) (node (lf 96114251527134608588390430) (lf 9372026952319524274228) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 16980353229) (lf 136905775456473)) (node (node (lf 1008911880453079184) (lf 1144001175226662936) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125357748953220) (lf 1008911876090396736) (lf 125357748953220) (lf 125357748953220)) (lf 15638241477) (lf 140204310257855))) (node (node (node (lf 13490004103) (lf 3211543) (lf 13490004103) (lf 13490004103)) (node (lf 12550856851) (lf 7379481342685233922078) (lf 12550856851) (lf 12550856851)) (node (lf 53331750395921) (lf 1080987063388209236) (lf 53331750395921) (lf 53331750395921)) (lf 132507192090799)) (node (node (lf 10403111059) (lf 3211631) (lf 10403111059) (lf 10403111059)) (node (lf 35738221977629) (lf 7896026214343152943150) (lf 35738221977629) (lf 35738221977629)) (lf 53332287348809) (lf 112434528969722038816768052)) (node (node (lf 88521357615247) (lf 8855220860888101011472) (lf 88521357615247) (lf 88521357615247)) (node (lf 140200551833759) (lf 9371864823832450269238) (lf 140200551833759) (lf 140200551833759)) (lf 1843297) (lf 16980599027)) (node (node (lf 1515687) (lf 927847081589604376) (lf 1515687) (lf 1515687)) (node (lf 48933703852101) (lf 9372062987713613070400) (lf 48933703852101) (lf 48933703852101)) (lf 16040911015) (lf 70927023743041))) (node (node (node (lf 112160656195716) (lf 3162431) (lf 112160656195716) (lf 112160656195716)) (node (lf 134702859493557) (lf 7896026205547059920926) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709085573321) (lf 9372026976508780085344) (lf 123709085573321) (lf 123709085573321)) (lf 9372026984762365821102)) (node (node (lf 30238650343447) (lf 3277175) (lf 30238650343447) (lf 30238650343447)) (node (lf 139100906021045) (lf 8265069182209072152622) (lf 139100906021045) (lf 139100906021045)) (lf 103972048137830297584074776) (lf 65428660084791)) (node (node (lf 8191210140077751713934) (lf 8265069165716397735952) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691421857) (lf 8855446061760190873654) (lf 106115691421857) (lf 106115691421857)) (lf 123709622460577) (lf 139105067245805)) (node (node (lf 128655344124076) (lf 1008919572671741976) (lf 128655344124076) (lf 128655344124076)) (node (lf 128656686547147) (lf 8855446071655795523656) (lf 128656686547147) (lf 128656686547147)) (lf 16846282987) (lf 116061638501487749844697152)))) (node (node (node (node (lf 286727) (lf 9482770506747171569856) (lf 286727) (lf 286727)) (node (lf 11879702671) (lf 7084261378811794538524) (lf 11879702671) (lf 11879702671)) (node (lf 14027448523) (lf 9150666036628746534988) (lf 14027448523) (lf 14027448523)) (lf 139104396091621)) (node (node (lf 96217938927759) (lf 3293521) (lf 96217938927759) (lf 96217938927759)) (node (lf 12953526455) (lf 8855355976573503766558) (lf 12953526455) (lf 12953526455)) (lf 102158438002440724053245970) (lf 141303419117745)) (node (node (lf 2214797335) (lf 1080973869248479267) (lf 2214797335) (lf 2214797335)) (node (lf 34638576148511) (lf 9371810779537410097204) (lf 34638576148511) (lf 34638576148511)) (lf 1728715) (lf 9372063017957162926262)) (node (node (lf 123705863954589) (lf 963856087935844376) (lf 123705863954589) (lf 123705863954589)) (node (lf 46734412161093) (lf 9371846814931498893376) (lf 46734412161093) (lf 46734412161093)) (lf 1925349) (lf 69826438225983))) (node (node (node (lf 1613957) (lf 3244303) (lf 1613957) (lf 1613957)) (node (lf 12953460911) (lf 1144000075715477532) (lf 12953460911) (lf 12953460911)) (node (lf 53331750412365) (lf 9150593980134220103758) (lf 53331750412365) (lf 53331750412365)) (lf 69826572574767)) (node (node (lf 11879456911) (lf 3162467) (lf 11879456911) (lf 11879456911)) (node (lf 12819325083) (lf 9150593953745941037086) (lf 12819325083) (lf 12819325083)) (lf 16577667287) (lf 2023667)) (node (node (lf 103914654638235) (lf 1080943082922508304) (lf 103914654638235) (lf 103914654638235)) (node (lf 140200686117051) (lf 9150422830154240180278) (lf 140200686117051) (lf 140200686117051)) (lf 6375989279) (lf 136905641238745)) (node (node (lf 15369347237) (lf 95663149137944) (lf 15369347237) (lf 15369347237)) (node (lf 13893181575) (lf 8265105220901695832128) (lf 13893181575) (lf 13893181575)) (lf 16443547845) (lf 9445881521099733975230))) (node (node (node (lf 5033287691) (lf 3326231) (lf 5033287691) (lf 5033287691)) (node (lf 133053390700724) (lf 7895990176750040891422) (lf 133053390700724) (lf 133053390700724)) (node (lf 62127843385361) (lf 1144046255204073556) (lf 62127843385361) (lf 62127843385361)) (lf 140203907735727)) (node (node (lf 1728659) (lf 3309935) (lf 1728659) (lf 1728659)) (node (lf 68723570810925) (lf 8855301942174068244526) (lf 68723570810925) (lf 68723570810925)) (lf 48934106505241) (lf 139104933028021)) (node (node (lf 122606352326807) (lf 7896071233846752313360) (lf 122606352326807) (lf 122606352326807)) (node (lf 9371810785588751548574) (lf 9371873831031705026614) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 70925010214945) (lf 17114816747)) (node (node (lf 1351817) (lf 1135012667535654936) (lf 1351817) (lf 1351817)) (node (lf 13490495625) (lf 8265060189303468556360) (lf 13490495625) (lf 13490495625)) (lf 16712016103) (lf 70926889590849))) (node (node (node (lf 918828892453732484) (lf 3309887) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 65425170178103) (lf 7379562407478526738462) (lf 65425170178103) (lf 65425170178103)) (node (lf 123709085573265) (lf 9372081028500401651824) (lf 123709085573265) (lf 123709085573265)) (lf 70926084202605)) (node (node (lf 84022336846697872777953286) (lf 3187075) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 139101174472861) (lf 963865983540953134) (lf 139101174472861) (lf 139101174472861)) (lf 136903762043081) (lf 113038991888536552793096246)) (node (node (lf 35736342749209) (lf 963849490866536464) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197744801) (lf 9298239977124063477814) (lf 141300197744801) (lf 141300197744801)) (lf 8302034753247350751392) (lf 141304224653501)) (node (node (lf 1417261) (lf 117653516222488) (lf 1417261) (lf 1417261)) (node (lf 14027432139) (lf 9298239987019668127816) (lf 14027432139) (lf 14027432139)) (lf 1925323) (lf 141304358969585)))) (node (node (node (node (lf 548875) (lf 3162371) (lf 548875) (lf 548875)) (node (lf 11745419407) (lf 9371729701549977747484) (lf 11745419407) (lf 11745419407)) (node (lf 14027448463) (lf 9372062994310682837068) (lf 14027448463) (lf 14027448463)) (lf 132507057627309)) (node (node (lf 113811198828687) (lf 3211609) (lf 113811198828687) (lf 113811198828687)) (node (lf 16711688377) (lf 927828390294700062) (lf 16711688377) (lf 16711688377)) (lf 64327403610181) (lf 9445818464107209818288)) (node (node (lf 84628054252200188107210760) (lf 1080977167783411747) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 69823216705567) (lf 8855364995867386429492) (lf 69823216705567) (lf 69823216705567)) (lf 1663131) (lf 66528440393817)) (node (node (lf 106113677893777) (lf 864777994168942616) (lf 106113677893777) (lf 106113677893777)) (node (lf 97926681115941660810297348) (lf 927847081992372288) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1990891) (lf 141304358953199))) (node (node (node (lf 1122439) (lf 3440913) (lf 1122439) (lf 1122439)) (node (lf 16174686381) (lf 8855446047466539712540) (lf 16174686381) (lf 16174686381)) (node (lf 44535523123217) (lf 9298239990318203011150) (lf 44535523123217) (lf 44535523123217)) (lf 69826438094895)) (node (node (lf 114910844559503) (lf 3309923) (lf 114910844559503) (lf 114910844559503)) (node (lf 35738222026805) (lf 9298239963929923944478) (lf 35738222026805) (lf 35738222026805)) (lf 14430134423) (lf 68727597867093)) (node (node (lf 14832607389) (lf 8264852992934283558928) (lf 14832607389) (lf 14832607389)) (node (lf 106115691307167) (lf 9298023804341949300790) (lf 106115691307167) (lf 106115691307167)) (lf 15101321375) (lf 9445854497302812360920)) (node (node (lf 12282355879) (lf 98961684070424) (lf 12282355879) (lf 12282355879)) (node (lf 15503909071) (lf 8855446067257749012544) (lf 15503909071) (lf 15503909071)) (lf 1892455) (lf 2105473))) (node (node (node (lf 11611119761) (lf 3244321) (lf 11611119761) (lf 11611119761)) (node (lf 1482805) (lf 9297942726354516951070) (lf 1482805) (lf 1482805)) (node (lf 101553901283135817486237712) (lf 9150593984532266614870) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 131407411798191)) (node (node (lf 5704687645) (lf 3228021) (lf 5704687645) (lf 5704687645)) (node (lf 95509714830349899919687724) (lf 7600959373956556062766) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 48933972287513) (lf 1117027414004498612)) (node (node (lf 105014031999119) (lf 9371810759746200797200) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356260913) (lf 1116992771199762486) (lf 35738356260913) (lf 35738356260913)) (lf 141302345490649) (lf 70926889558125)) (node (node (lf 1515657) (lf 1080973869248479256) (lf 1515657) (lf 1515657)) (node (lf 15638143177) (lf 927851480038883400) (lf 15638143177) (lf 15638143177)) (lf 16712081641) (lf 70926621089889))) (node (node (node (lf 25840603766799) (lf 3547567) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015777091735) (lf 8855301933377975222302) (lf 105015777091735) (lf 105015777091735)) (node (lf 114912724066449) (lf 1310752) (lf 114912724066449) (lf 114912724066449)) (lf 132507192107241)) (node (node (lf 84023517546408279848181766) (lf 3178881) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9298023808194401697948) (lf 8855401021365870575662) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 136354006221000) (lf 136905775538391)) (node (node (lf 18143888220177) (lf 9371909838938003128336) (lf 18143888220177) (lf 18143888220177)) (node (lf 141300197728417) (lf 8265006138411358617658) (lf 141300197728417) (lf 141300197728417)) (lf 9445746396616225063072) (lf 9445872513900345131228)) (node (node (lf 1548461) (lf 138546787287064) (lf 1548461) (lf 1548461)) (node (lf 14027432133) (lf 8855365009061525962828) (lf 14027432133) (lf 14027432133)) (lf 62129722466349) (lf 141304358772929)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 16040452239) (lf 864776895999770652) (lf 16040452239) (lf 16040452239)) (node (lf 131405532717199) (lf 1117005965339295822) (lf 131405532717199) (lf 131405532717199)) (lf 9298240007368016167084)) (node (node (lf 927837191354318991) (lf 3342681) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12819341499) (lf 9298086841542593069086) (lf 12819341499) (lf 12819341499)) (lf 1761367) (lf 7986913395)) (node (node (lf 12550643867) (lf 1080981565829988419) (lf 12550643867) (lf 12550643867)) (node (lf 96111964126363120197550110) (lf 1144013269855010868) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 8389369941) (lf 136905775554793)) (node (node (lf 864779649745649808) (lf 963857187447488536) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907840311429) (lf 9150512907644345892928) (lf 125907840311429) (lf 125907840311429)) (lf 7315693637) (lf 140204578889967))) (node (node (node (lf 1237127) (lf 3277077) (lf 1237127) (lf 1237127)) (node (lf 12550856885) (lf 9372062967922403770396) (lf 12550856885) (lf 12550856885)) (node (lf 53331750395977) (lf 1008923970718318676) (lf 53331750395977) (lf 53331750395977)) (lf 110621361578709332567638062)) (node (node (lf 114910844690577) (lf 3260781) (lf 114910844690577) (lf 114910844690577)) (node (lf 33539064504349) (lf 8855301941074556616748) (lf 33539064504349) (lf 33539064504349)) (lf 9076798002144061571222) (lf 68727329169461)) (node (node (lf 34636831121431) (lf 7600833256674315042832) (lf 34636831121431) (lf 34636831121431)) (node (lf 105015911309471) (lf 918834385179476022) (lf 105015911309471) (lf 105015911309471)) (lf 17114587343) (lf 9445854497302006923448)) (node (node (lf 15503646887) (lf 963870381587218456) (lf 15503646887) (lf 15503646887)) (node (lf 126457663258758) (lf 9150666030031676768320) (lf 126457663258758) (lf 126457663258758)) (lf 16577798375) (lf 70927023808625))) (node (node (node (lf 13758603397) (lf 3506491) (lf 13758603397) (lf 13758603397)) (node (lf 16443187381) (lf 8264952079822667284510) (lf 16443187381) (lf 16443187381)) (node (lf 114912858317001) (lf 9372062999808240975958) (lf 114912858317001) (lf 114912858317001)) (lf 140203773255855)) (node (node (lf 10182981059645284696068) (lf 3162487) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 106115557187757) (lf 9371846805035894243374) (lf 106115557187757) (lf 106115557187757)) (lf 103972048137830297584173128) (lf 66528440377431)) (node (node (lf 8191075032088930599054) (lf 8265060158517142978576) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 70922862567457) (lf 8855401025763917086774) (lf 70922862567457) (lf 70922862567457)) (lf 141302345474265) (lf 114852675792889672658419804)) (node (node (lf 12550791341) (lf 1080976068271767576) (lf 12550791341) (lf 12550791341)) (node (lf 5302231115) (lf 1117002666804412488) (lf 5302231115) (lf 5302231115)) (lf 7449976939) (lf 116061638510497148659695712))) (node (node (node (lf 43433863667727) (lf 3260741) (lf 43433863667727) (lf 43433863667727)) (node (lf 16577454263) (lf 900806792530427934) (lf 16577454263) (lf 16577454263)) (node (lf 123709085524113) (lf 1704016) (lf 123709085524113) (lf 123709085524113)) (lf 141303419363537)) (node (node (lf 100615985488007) (lf 3309953) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564735) (lf 9298167915131978907694) (lf 1564735) (lf 1564735)) (lf 1827037) (lf 136905775308983)) (node (node (lf 53328528744465) (lf 9371954874934276915216) (lf 53328528744465) (lf 53328528744465)) (node (lf 9445602264933595545776) (lf 8265069188806141919290) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 876647) (lf 9335178535360133824700)) (node (node (lf 15906250925) (lf 1135024762163740696) (lf 15906250925) (lf 15906250925)) (node (lf 14832738501) (lf 1008918473160163404) (lf 14832738501) (lf 14832738501)) (lf 110016824881924623630630956) (lf 141304224686305))))))
set_option maxRecDepth 524288 in
private def p529205 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x108c1e14d33800600042058d329a731a8c38e87089a6f050c63d4d35827a03ba699c1430416022a698c1f718f134be47788449a5b00ec21283c2815b02b46394d2b8a4215b2694c4970b420e42693c69f0e2e1ba266ec5dd10311dbe34f8cdc8bcb19c42ef863883f317943b781f90c3d349630b860903d1348e10f81ef0bd607a2690c2090bd61992683c005000600040788d070115347e2a48d1d8cea114a413c8271139346e21889e69a0317242578d009023204464548139026322a68cc859114e23fa68bc187108a23bc42a4d15919a223233dc67b19051c863908c809a1733f42c68d0a9a2723bc4154d1191de22523cec79d18f5343e2d58c8287970f2c25883c09a1b0fc41f3447188e20302419c833114e233a685c407081631fc1e483be9a1319fc63f471184fe1c42679c407081633f463f858d19e5341e417884991ca2122427c829109d34163888c889a0702ec11b80649a030f2c1e04cff8b4e16cc0ee4cbf83ee32fa67ec40b18fe0fdc1e483a499f71d543ab82f706d2322a67cc3e90bf933de2388c7e99eb0aac4584cf387920eea678c75b0fc122c62f581ec90371a7c2ce881b1162162a677c0bd07ee019a676c49f094232041e583ba909b209c4264ceb8bca2062674c8271065339e08880de99cb1e34105864299c70084670c26d04e2094466fc6af1911337638b86ee807f00fc63a4cd399a631d266dc5970da133660568151034d038e2f281fb03d10376071800501b9335e062810f01b90dbe1b78c768e471c8c6444cd58bc219e430f4cd3807231ca668c2371995333e6678cd1185e1f645cd4cd18fae1f745cf4ccf986a30b43ed8b9c86a70d4c63d4ccd8da2321a01ec03d18e9332e2f281e88ad315a463b495992b2113c2288bd892b3259c225895886f31cd42b483791025331e40884f1101932e61518c78996f170c65d4c91803a1004034481f84be09940ee42d786b61d6416b4819843632da0adcc750076105c0ad8c890b920f0c1df849f095e0f141e48c8118fa324440f8819197132fe14f81e4903309b41c48209043631ec35789f9018a04440138499072e21e443d887f1032206c4118867112e20fc27280db01be1c4c12b8709049e1e0c14d82a3064a0b1c63c481f98ea32440ad8c890076105c2e483c3095e320424f881f022203ca343c687190532ee3578598996b1e241ad8326903f32ec63d8c75192200ec20b815b191217241df83c918fa0f0c2578c81078a12e44d38c85108a212440c881f10f221ac65c8209196a32fc0f5829b06521e2464580b10136048c0b0856b198e320c2cf8cbd193233261f48068998f0fec3438488998b1a8c2d48598997f00ec20b815b191217241df8879078a0f2463e83c3095e320463a81fb1906167c65e8023018600ec20b85c9077e0f141e184af19020f2463e88790b3e32f40588839198a019c1f48cbe998b049c08880271987126406d4cbf8b3e21e464c4cbd8712009424c8396996b32e401d841702b632242e483bf079231f41e283c3096a12e42cb85ed0bde07844fc80b1013632d40b0851b07f204d40354cb58712048408d802300d600941f483949923105c01d813b196a028410d8c7a93f3166c2cf857d8b32144e2f28c8282b7144c36e8417007631d4136827118f60aac10d80a103da056c2c9859707860efc12a83d1019e12fa289cc750076105c289857d0b2632f41df457d98ea144c2be810f18ed15f601d841718ea144c65d89f9041232f463d8cb51982269c64280b50afa159c648457d8f1a16ec24584850cda15f40f5829b065221ac436881f1046238c46586f30b0e18ea2bec3e90cda16ec0f786171906177c31d88c51192206440f88b911c618042be86f2997b0f44648c1111901002e005801301f127e620b803b18ea326c05081ed016a048c63b8161022614f465f49a7882e32bc2e2821f0bd6326c24086648a2731d465d8c7b196a144c642821f0bd632f40f6451398ea00ec20b8cc101e6213441388e91092207c464886b18f61b7431485bb0f1a1bcc37685870d3a1a7c3898c871986144c25583d1077e164c64883270c760d5433687d91916159440988150e8a1ed2289c6dd19021c646458513134e14ec3da8511097d144e640853d097e144428987b502c227e42b584d3140d330e1e1899f140226fc2c685cb0a860a243da825f0e8a1b4a660c49f094232fe1de83d1190132f663d8417007631d464d80a1016a048c0b0853d0a860ef41e183d10b8a320464284a10f1a280265dc21b197302c464d4cb7855607b265ac417007604ec09f809b016a31da07bc32910d6207c42480f381e6003407b46ed8dda16043784cb387460e9c29385ab0efd1b163aa849b0d821b142ce825d1963320c3b78c78995f00ec21285c5077d32b62db85bb190a109401d83be99570f2c6404ca98afa161c302410d84fa03240864ca78d5e095414186af04aa094c13a826103b932362ef8671191932960588488994708240f44ca1854e07aa64fc0330002172464e83bf0782105c25e8c73006a31d264ec3c507920f4463e8c81092e0e5a64dc03b082e027264cc38909320e4264bc35902820c9264ac039016a052c04d4c9385360a140648254992308240f6809d014202d40918160991f028c05880bd18e631dc10580898282021e043800b011132362cf83eb0bf9) (q (ReplayFast.packedGroup 6 0x3214639841918fd00ee01d8c7285130bfc36e80e505110dee645837b18ed0db6645836d18f51a3e645868f18fd1a266458689190533466688c8286e731e41b98c76816731dc0598c72841b083463d468b99061a2c63f40bb817631da05fcc77017e31fa05bcc7f016e31ca057c0af18e50dd6645837518f1084e63d821318e5083e1078c72901f203c64546d38da6321a36cc6d9190d1b6e36d8c868dab1b546434ca79916321466a8c8285f30be463c42f785ee31e217ac2f518f1187e30f8c828c4b1894641460d8c1a320a30bc617190507c60f88c78840731e41018c8283fb320c0fe8c7883ff07fc6414201840231e2102c205190509861308c7884c731e41318c86903f207c64342e785ce31e2178c2f118f109ae15a86b504d50b961728c788293052463d437198ee0dc463c40ad815a31da0c5c18b18ed04ce63c813318ed158e63f856318ed15ae6458c770ad631fa2b3cc7718fe159c64040b598ee31cc05a8c7e992b31dc63a8c73192a31fa27ac4f51901040e0818c74820b041463a410b821631d239ec4c10d6a1b7439e45b59912329c63c438d8d6a17c41c685b487bb13041c6842b07b913ce2798c8099670ad463e86b51965122e2458c7e89f713ec64044f789ee32021d2c3a518f90e8e1d18c7c874f0e9c63e45bf8b7e32222e1cc850b8632222e3c5c71909327e6448c9f18fd1a8e64386a319111e966448c7b0f4a321265bcc85196e3222259cc75191212cc64044bd98ea12f46444721990e1c846444d0f9b3e3202152c2a518f109ce1398c7484ff322413f8c7a821b31ec0868c748ccb1994642437998ee322c1bc8c808c3b187464146238c46320a310c621190512262448c7e994b31cc6528c7e890f121c63f46098c12320a305c60b1905118e2318c7e88c3118463f446588ca31fa22fc45f18fd11ee23d8c7e88f311e463f43ff87fe31f21fecc7d07fa320a1f8c3f118f90fd663e8c7f07ea320a201c4031905186e30d8c828c331864641447788ee31fa1f9c3f319050fbe1f78c7e880b17c41c6842b08090fee64183fb18fd100663e840119050e6e1cd8c7c87ef31f41fb8c7e88eb11d463f447388e631fa3d9c7b70c521b7417f87b29943328463c4207840e320a155c2ab18f5206663d881918e50a7e63c829f18f5086e10d8c7a83f707ec641421d98f6087464245eb8bd632120adc0e518e6056c63f4cab9a1e31f2015c02b18f90e761ce8c7c805f00bc63e45af990e16bc63e4c939912324c63a4707995631f2257c59307ca146c3a784af0e0d37060178c7d0b3e09743ae869f0d9134fe14781a6854734fc42241f783ee0a8c0f24da38bd6368a6dfc01d0b820f026dec3d1091936ee06280ef1b22036a6dcc01f1b6f095c12e8db584a61aa63548c869b6703140878dab1b22037a6d8c0c5027e043c0774daf803a17041df4dad803a0f4c1df45c5803a17141e14dab818a043c69a4d958cda15946ca8483080e323a6d4c5bb0f1a18ea04cc09918e50a1663a82851911369e13a828303b93696146826a9b4708440f44da187120e6421f83969b3f12bc644484381be20a641488429b3b095c1284d9b80a601842464d99868e1ebc28c81629017202c6454d9799023656336866f091a159464542d185a2037a27cc4f919010ab61568c7a9b27031406d80f51b2334bc41c42d185a217fa6c7c035018a043c6c6c13d01e134de104821d1a6e021a6c5c5bb0bc934761f58d1c8c23184434d4d399a7232226c4c75b1b090bf617e8c789b0f0d7409f81849b0b177c33785fc9b0723bc40b4a258eb60d7c51247098e123222197c32f18f5360616686c89aff10e42178bd09afb04ec04d4d7b8e0e32226bcc5df0cde1d6c2ff4d4788d2351a386c70d191135de08a84e08cc332143308c8a86830d0463d4109821231d2195c32b18f535d6139828103b90bee17d8c788f4332243d08c7a9ae714fc29d83ba8b5700bc2d583a48c4f00bc2d583a8840f081c63c43a1874231f2311c6270b1e188a6b8c01f00c9025604a8022807300e40114d6f84fa0932387c5930b96089c11681ea8e17164c2cb87068cff1c2c2ca870e8cc319fc3304d6d882e0efa6b5c49f09420f0c2e4c5c91911041e2a1853b020d35a61f0853f0a35047e08f81ec9acf09fc127464b8bb211a434a86450c9616626b1c4f11ac5302e0838c748fb31f6460787db18111f663ec87dd18151f0e3e18c6d0f92318a3e1c7db0f86319a51cca3d0f8628e26b2c13b013e31cc6b2894700fe25a26b2c07900ee2ba26b1c4670ad9358609d810718ea03a40738b50820f041c010810a9a6b00d469a421b843631ca6afc7bd0f762f9a6aecc7118d21f4463644a989521a9c24a4d5b846a0e1a196c32d18f5336e66d861c9ab30334067851a8da31b4436c82950e7d355e35485989aab137c6a9c87b11e2225a1b4c36918f51e763ce8c849aa322f446bc8e511ad20d641488349a9f1c443634823904620c2153c2a9054e146a002c0050002044c09f80ee9a9b19846424d4b96ce1bf46314d498a6a34aa6a3c2370d29351629386d09a87130c6264d118f0a319a39dc5c519091cde39b81d90e75026e04d8c728e2321fc46688d88d2f344442246918d2e075434846af8d5e1c420a4c14918ed350646f8d3f91de21e269ec8cd10d922fe41188be9a7731cc01d85c90972) (ReplayFast.packedGroup 6 0xd261a48c7a86870d0c63d4101820231d2380c70119111bee37d8c8889db13b464044eb89d6320225bc4b718e912fe36e84c101ca12fa253c4a7190112d625a8c88869b0d3463d474189821ad43db87408e731edc36e86b50e711cfe3db86dd09821cfa3f8c7f119151fee3fd8c8a9007200c64546ff8dfe322237cc6f919111cde26086b50dba1edc39b46f78dee322237ac6f5191113c62788c8089df13bc64046a58d4a321a353c6a7190d1b3e3678c868e6b322c39a8c808e5332043948c888e4b32243928c8a84cf31e41338c8684bf097c643472d990e1cb46454731990e1cc46404269990e09a463c426584ca321a018c03118f91a663db862908561a62113c62900e20bfc113412d825a31da097cc79025e31da09ac13518ed04de09b8c78826304c463c47e98fd2322a3ffc7ff19151fae3f58c8a8ecb31e43b28c8a8ec7322c3b18c828ef71edc35a82b50ef51d866458761190d1d9e643876719051dc66418771190d1b363668c8685d30ba463c476d98f2322c3b68c868eeb321c3ba8c788ee731e46418773190d32466418c9118f903f607e8c748197032c63a40c7818e31d2064c0c918e90bce1798c788daf1b5c643416382d201c417f816282bb05a4072807105fe0572140c28118e9086610c8c84842f085c6394223990a088c639472799021c9c644472f99021cbc643471f990e1c7c64443d387a631fa1e6c3cd18f9119e2338c7e88ff11fc63f43d787ae320223ec47d18fd33166418c87198a3222356c6ad19111aae3558c888c9319246424677990a19dc64146158c2a320a349c7b70c5217c434946918f6e17c421586290d211a6e3db842b0be21a6a234c46918fd11b62368c7e8d0b320c3428c7e873f0e7c63e460f8c1e320a2d2c5a5190d16c62d88c868b53321c2d48c828c27184c64145a38b46320a2d6c5ad190516ce2d98c7c8b4f169c63e43a9875231f21fcc3f918fd1a066428681191519f6642867d190508461088c84843f321410f8c728f3b1e746454411990a104463f46478c8e3212322c645190919ee642867b18fd12c663a84b119010f3e1e78c7c87b30f6464043d587aa31fa64ecc9d18fd0f2663e83c918fd0f4664083d118fd269e6428c73134e31fa656ccad18e5085610a8c7a844331ec1108c7287b7320463f83db18f9326e6398c9b18fd33066608c7e8d2b17c4314842b0d291dde3db85f10d6a1dda3bcc7b7056a1ad42f887788caf195c64246558caa3212329c653190917a62f48c848bc7178c64145e78bce32122f0cc850bc2320a1c3c7b7056a05a41c34333866631ea176c2ed18f10b7e16f8c78870b1edc0b482ff070920164028c8a900f201c64542eb85d631e216ec2dd18f10cee19d8c7a86ff1edc17f82b506fd06360c68c76832b065463b4335866a31ea1b5cc7b06d6322a1b2cc7906ca31ea3fbc7f719151fce3f98c8a85c70b8c63c437d82d20bfc15a837c87031edc0b482ff056a0e021c1c7b705fe0ad40b4838285df0bbc63c419b833631da1b3cc7918ee0d9c63d419d833a31da170c2e118f10cde19b8c7a9013202464548019002322a3fec7fd19150ce619c8c7a8347068c63b41a7834e31da0d2c1a518ed06a60d48c768343068463b448d891a31fa241c48318fd12162428c7e902b20546454797991632143cb8c888fdf1fbc6454569991615a464047f98ff2322a1bbcc8b18ee0ddc63c468d99161a3463f468399161a0c641471d9916322438e8c868ed3322c6418769190d1cae6458c810e56321a3b5cc8b0ed6321a399cc8b0e6632023cdcc7b19161e6c644472399161c8c64046799916321433c8c8286df322c1b78c7a86d3322c1b48c78996332c4645468799161a1c63f4cd9991634246424565991632042b28c7e86970d2c63d40a1814231ca25cc4b919111e66645879919111e8e64287a3191112ee25d8c74895b32042568c74829f31dc0a78c7482b331d40ac8c728f5332143d48c7a8f4f31ec3d38c888ab731dc2ad8c7e8ab332042ac8c76895712ac64045579916155c64045559902155463f47818f6e1ad415a85f10f011df63db85f1056a1df23bfc5f1056a1ad43bf4197832e31da0ccc19918ed023e0478c72811b02346394191832231da060c169085601c4060446f88de31fa05cc0b918ed11ae2358c7e8903120463f40bd98ee02f463f40b198e602c463f4cc79916331c640434f869e31ea09cc2b502d204e232cc659190919363268c84883f321420f8c72884f32142138c728837106c642465f8cbe321204bc09718e519463288c848cbb1974642442188423212214c0710c5210ac2144091812231ca049c09318e51056642841518fd1096642842518e5103e2078c7e882f31fc20b8c728827104c63f4423884631ca04ec09d18e50d461a88c7a8cc7198c64246678cce3212335c66b190919a63348c84813f027c6394ccb9996320a647cc8f18fd19fe33f8c888e0b1c1464447038e06322237ec6fd19110d1e1a38c7a84eb09d464440ff81fe31d213ccc8904f231ea13bcc7b04ee31d213ecc7b04fa31d219fc33f18f509ee13d8c7a85070a0c644428799120a1c63d4345868a31ea19ec33d18f50cc61988c7a901b203464546c58d8a322a657cc85195e31ca66acc7718e6336463d415198f631dc0a88c72883b1074639422598f632141128c728833))) (q (q (ReplayFast.packedGroup 6 0x22ec6e7c8f11111373662a80eb1405360e00d8d8310f1372e0fd81e89b431b0c3f08d6191aa23c447c4d4984761a625b0c5a90af92d660fa81dc96af0dbc2a58113027a26824dec0a708a9042e0858b570e460eac1d68841075e126c5ac89bd01912d6608489bd822226f25abc3ab075a2b1a4e0c3eb0ce22d12420c6a30e3a1c32410c8a710811c96410801a8be71e443558d048217337c08544c5847a1a62085c10b0e0e1c942f983ad0756341438687130e4213142d0849d004e368443c887f11de233446288d913822d5612b825d16a732e412749c18f06101c36386cb0b0e16043e886390c9a2d52262cda716a5042e39285f3021615245a984c513811c9666f872494cf233443f4a19826601aa392c5330be60eb41d5870d0bb613c46a485751a461414292870d0e4a1d0424d8295143226f40688b0c8e4b1c9424c89bb8b5e00bc1d447e9847a08cc04c4725967e26f46e68d610222053453245f382160eb41d5846708be11a420a83d114ce0f241e889bb16c2125c66f8d050e1a1c943f48b57167e2d642f98d45840e188a5abc49704ba2c345ac826b0eba06ac31149bb87a20f241e9871b092e2d845a98b5709961f743a0829713752d8624b8b5494cf1a8c6828a670e192d762d4861c94cf1c743898dcb0cde35142618b5482170eb41d58a670216119c234841507a60f445ae8b5f0fae19bc3ee8b6116620a5c3a08dcb8a263312085ca6707560eb40858dcb0a922d742998d230ada2d042828b51093637363518d050f62194c6cb8cc507d616ba6e5c3ad0756372c39086a30e19372e38383ab1b9312745a84a67875a0eac5338ac799be1c32533c3ab0e461c746e4853f0f361fc43cb87f30fde2d745988b5f14ce0f2424b8b5094cf11142288b4112960f84214809301222b1c1848a669b930eb41d58c8399be3412085c3ad0756042c3d286ae82170eac6e4810b1baa19cc6e68b5f046e1a441198c83158d042e1d5810b075a372c5ae85491ba5372e6e585330852140c1f283e10ada2d043cd87fb100634145b18b5f0b2217cc30e410b875e0eac2128dcf1bae37440ab810a9baf37246ea86731b9a2d7c11d823d137e2cc40be894a9b9f0eac2128dc9075a0ebc6e74dd58e461e6c33f4dcf9b9e084c6e68dd38f361aba6e8c113137d373e0a88099016637343cd836f06a53736339869916bd372e386867f16c21a8c38d879a9b93176c2ec867f16be19cc3cd4dc78b5e1b5a6e2cd051af6370e14885db0e8136f62f085e30f6136b638984fa9b4f12743904da58e9e1eaa178c52b0efe0bc2457c8ef115e162a6d1c5c90775367e39d83ba9b371ddc2f04d998b1a163c6a64d978cb2194c2cc485191da21426cac74f03cd35d61a387b30df935be24f84f29adb193440746a78d4e1a926b3c02f0071358e00e80649ab716546664d578a7e10a2215c5d108551a96352851a9a8f21f41ca4d3f848e008a69bc2ad0a350d061a0834504a919a666c848a8ccf19a42c9866699b713ac1d34c8b80760f02238c23d08e12206453888099131a8c6bd4c87878a0fa41c785aa990708246654c81807e12c40844c79846e08d440a44af991212bc64040e381c6320a63bcd3f18ed07de0fb8c78990b368c6424c7f990236f463f4c759b4e32223dbcdad18fd17162e28c848d6b322c6408d9518fd0ad615a86b51b491b766ba8c7482d3366c63f40718f6e05a436e80711b3131f66cb8c7e98f734dc642470f98f635bc63a470b9912359c63d4107820e31d2314c70b191112a66438c81095231d217fc62905fe01c43874c73990e336c641462798fa189c64146118f6e05a415a8d5a8b5731f42d58c8288571edc21586108be317c43148d46812b0254639403998ea00e46394d4b98fe35b4639464b8be2192a6a4c7b71ac519863308c7e9a8b352c6444d3b9aae321a65dccbb191134e66438d39191534966928c8283f3322c63c81f91905337663d8cdd18e534b66428d2d18e51b4669d8c8889831b743db8c8709821b42695c7b7098210ac6a44d2389821edc2158d2a9a43351464346af99121abc63d42a7854e31e21e5cc7519020f2c63e447182d201c42384d0d9a1a31f2679ccf318f9342e6858c7c9a07340c63b4cfd99fa31f2677cc7f18ee33bc63e4d01990232246808c7c99ff33fc63e4d0998e6348c6424cfb9a423212676cced18f933d663d8cf5190922c64588c84997f31e465f8c7a99d731ec67d8c788f5f31ec6418ceb18e515de26081690f6e10ac2bb418f831e31da0c9c19318ed053663b8c7b029a31d20abcc7518f6055c63940fb81f631d20a5cc7718ea052c63945738f6e10ac0b485728adb13043db842b0ad915c63db8169098215c22bac16909821edc215857482c31edc36e82ff0f5d03960b480e505fe05822b7c4c102d210ac2b7416781ca0bfc038816682bf05a4072807102bd05960b480e505fe01c40b245619902158463b455f9902157c645455d9902157463f419f833e31da3fac7f519151fb63f68c8a8f5b1edc31482ff0dba1eb23dac62905fe1b743da47b18f6e18a417f87b08f571edc31486dd0f55054e63a815318e5055663d815518e5051e63b814718e51e56645879518f51e46644879119151e4e645879319091e7e642879f19110abe1578c7a854331ec1508c7885530aa463c464f8c9e321232dc65b1909) (ReplayFast.packedGroup 6 0x6ba6fdc0050d460eb45b04df98ed233326fbc3ad000a37d42cf83eb00de0eac274838904ea0a0c3518407078a009c1ca887b11e2222468f85eb07b20f5c39088750cbe35ea6fac5e119891fa63f486989be7095c36c410b8d461e0c3c4810a9be317ac2cc4def8afe21e46f6c8ef118937ae2ec86951bd3074c1ee4de79a460ea26f2cd3103d1378e69881ea9bb704445014dd584661a626e6c6a30e3a1e6c6bd49b78a66348a447c8a7111d13a6351871d0f2e35ea085c71d1af50016037810b000a117c2358417082a0f24142827f0506050c01a849704da13a40358127004e26be0888dba89d3082c56389ae840308040f88c74839f1c6c3604005821601bc1d781cf1b9a00144db84e89633146c6ac8494936f00bc099849b022209740118241136d223601a814301dd20c66558513197513a60028dcd039e0f341e7810b00de0ebc20383c5005e189c2748425015a19c424d811100ca17c44f944e984fe09b401a81430936031408880ef1096211446688ef111a20c441c80230482091c58c84e91a66097406f46278802189a69ac36f035113a66988dd51bb60bca002c10b1b9a044c2a581cf079a0f3c037826d075a0ebc1d58407078a00bc13f828304ea04fc24d80c51bc613a444a889b112e23bc46688f1108a223441d8d35000a037c06d84250846097409380231baa03340fe85f101ca19c44d14de3893604fc66f81130e2635ec29f8023133a377e06680e49bab01b403283e9014611526e6c28500dd372e6588ca68407028c0998d7083fb07f410181dc9b8b00bc0114c858a4215ba4fac54b07120fac694887b11e2222422984550ce2029c69641cf839e176c642810b092e01bc1d683ab078a3714142811113e227d426489ee9b8b125c66f82851af6031408887ed1bae27d435c89f68c97069c2a5811302e726844e681731259073e037810b07ba01240e781d3190a0eb41d783c51b8a32ec2f584af10f621f447888e5111222f43258512935f125c08889ae8c97337c20383c507d619c43258c8d08a61d543ae85470a960ddc40a86fd102137162c7838d004607ec12381ea9b8732e410381ea990b042c03783ad0756370c66f827f1b8a2d642c785d507ba074c0e7838d190a197c6e54c858e36125c339869918952d6629f8cdf1976365c320c74f0f61042e03783c507a21c1c1ec83d702161bf414886410e452c760fd8ca28c83101c13f82830c8210943398789095e21e447788c50afe082458e4b558eae361258ec67310ea12742898691189d12be2d08389095d1906141827f050a16841c4826d0286009c24e839710f223bc46288670c7e17ac58c8875053632e4104835b063d18fe10586730f1215fe31f857f0c812c662f588b103d608b40fa8c74895f009c24e839682171c1c1eb83d907a201bc1d683af07560f140858cdf1af609d414184af0bd6197c43a44af8a7e09d4141827f19be16841c48027093a0e5c43e88e5117a008c1208247019a033c25781ed03d606bc563c1f3044d12be2d085dd0a2612bc1f58671191a18043aa875d03de04dc17d41af997607b40f581af041e077243ac1e903e62d62306c1ff040a0772265c151034d042e00f8cdf0216095c12e84679972094a085c025078a1c1c1c485a1093a0e5c43c88ef118a0eac1d6806f19be35ec3c183d707b20f44203810b0b0e16040168c7503e632142f2864303630824071410b804a0f1438383890b4212741cb887f119a20fc0378285018a03840938dd7021e236413a83d707b21b243aa810b047e06c41358c7503e20dcc17c410b804a0f1438383890b4212741cb887f119a23643648d4f00de09b414280c51bae043c43c88ef10ce0eac1d68cdf1af61e0c13f801f04a60a6c58c84f501d215a43e7832280df0eb41d58ac700de0eb41d5810b0d4621043908467093200ba233c01f004a367438983af075604241d683c5018a044406f883b11e2225c27485491bbe0f22085c4cb07560eb466f8d0500de007c233871302160ebc1e287070e4613c43068108899701bc00f83ab08ce0ebc1e28109018a04446eb802e88cf337c6ce406f82160eb41d583c51ad2132c037846708d22b1c38984f119be34145aa860d8f06009c1c4849d0b420e5c43f88cd11b221e447788c5018a101c6a78dd70d96161c2c080eb187e1f4431c864d188111a63918ac688cf132c1e2806f1ad2031408888751bad01be26580271ad203141d683ab080e0f1435188410e1a1c4c390811109322c74233845f08d611a420a8ddf01b6049c4f889f30cde1f440378cc50c1a27da58ec499078a1524274889b119a223468e8b60899735a408583ad07560f2438384cb0d4621042d78d050a7e365c1d486730a92348c6e685990d221822265c4cb10eb095c12e8cdf16a5132e1d784cb004517ce43b88748997337c1d583ad1a0a1c3438383cd079203340678b1d0be61e5c3f887ef099535a60648dd49a9f0e2424e80270b42353c1cb44cb893635a433884cb13e535a66558d6907fa0ea258ec49b0e82074414a8de31b2e193465586751639378e24d86730d322c726f0c8e510f9132e62084cb188d377e1c4883f119a21fc4fc83969bbb0ffc0364ddb8a920dda6ecc529075135a66b483a89baf0e2424e80270b42037c1cb8a67107d37561d783ab0211374e00080de9b9f11546e7887a9ba3)) (q (ReplayFast.packedGroup 6 0x1d8c0d64b5b8dd609b408447638a261ac4159859903d6094c12a85ad056a081a0d6c0c90046178c1eb83fd0f1a1ed40d6826d190106b60248513035a16b436e8b5a835b16645ad86dd049206b40f545e38a26083c0ff81e887fb055c08642ad800a092c2dd83af078a38543838cab0942387438b85e31a4e1dbc3c2878d04da0ab43b183fd093603140888e1f112e23c441d83a9004a007c4d780de913b04442a589fa8ec7108c20e8d59018a126c0888e1f135e225c478883b01be009401145e38e2e128447488a7113a387a156c5e30d620ab43b187950ea5387e24d811109c938761d68e129c3700bc3598d59004538560028e1504e21eba70cc8ef11bd38561258005075a0f1470a8e129c2f04444f74e15818a16ec34f84af10f223bc46f88670f5e144c0fd878d036207ac379829b19720ca412e80e91bad384e3548b609a7b34f44654b198d522c62708c78d02862aaa707c20703cd38362a5811309cd382e3958ccc84cf1cc413386da9c13086c6654e0791de219a702c5bb0ce6380e3c286389c031d443da4dfb8c1a01a26b6c0bb00d134463398c7b8e3215246314a658ce6152468849f58932045405389f5009624a24fac0a7022a152c1ee81d50bb203044fa8533125929861b781a6941b144c0fd8dfa9167239445949f5814e152c214850307ca0f842b789790ce219cc1bcc76916b90d2e2a084290a2e058a152c8d71191092e00283ad07560f1469682a504960de44fa86a9141a031408884a1006a101c1c4849907d6167c013839710f221ec47788f1108a222407a80f11b1e347c136827102760dbc155834a93eb0de41d686a913ea28362d78df093eb03241bc86a904960eb41d78df10baa0f7402480228d6700bc2d783ff07510de612582a507560eb46968005078a1a7c2ce871709360de401a84a1022203142728895112e23bc478884511aa03d40788d8f0d8e1b041368271027609743ab829f06ce1e741a7437987560ebc12583c5000a0a940648d69075a1a7c38b8ca71b8a126c20d840707120fac4fa8d291a9e21ec601825d11e2101429088890a4e347c1bb8d6d10290d2e1a5865f069d092e38382a507d60f142cf838907560eb400283d907ae092c013839510f623c4444887911de20ac422841b084234b42038a0d04da29846d58b590d66091c06688b102ce06dc32f865118f60a24051837918ee151c68e46b396b21acc5328cb905620acc0b3851b026a15840d181a109ea0a3c11c837f0e5529965ac86a904a622c412f81b7051129863548273050217ac6f888750b62084436e4a0d8e0e0a941f583c50b3e0e241d583ad000a092c013839510f223bc422841b084234b46b480c50d522d641388143111a37fc53084050a5229940698a0c9bff059c066812304a937060a68c0a88d704a40c1424b854a1c1c1eb83ad000a0ebc1e2846b07d6167c1c48027072a21fc46688d9093a17ac12580231b820e366988cb903d5092e123824b03d616640fa838c9bfb084443a4089814e0222352c29b04a911ae5ac83ab075e00141d68d2d08420a94383846b0836050c138849d0d4a059c53246a5893a0fac2838405167d0a961d685e1054a37da063c0c701961a942cc4dfb8b521dc420186249bef16a469d4de78ee6187a67ac77108062d72152c627054a2d6610e8cf4935f095c12e829f04991ace3598494854b00142f083ab075a34b45ac82a50e2e125c65389af0942310a653c5db05221cf24d7c497000a1c5c13685a107121a7c1d783ab080e0f1406480271a9e0e5c12b825d10f221fc10388ef119a20ac43388d90d821d5465189af027604124d7c087014e04cc17e82fb06aa0a6c18f42a596b209b42d08389000a1a7c2f083ab075a34b41e282a5006a050c013849d018a0e5c43c88ef108a219c4d749bd83a20a22152c3d707b22d642d0838908420eac1d68d2d000a0ebc1e280c904e60a04013849d072e21e443d887f11de23c4466886711122364082860d0d3e101c15287130e2a19e44de825d0d921d5465385910b5a077413582530246058c2b4837b102926f633c8cb1194e188c2d683e903ba0dd440a8547137a15a2152c13b0c1a1a7c36386c104ae09743aa8de7194e16442d6825303ba0a941ba816302660bf26f3c26d0f0e1ce46f382090cbe194419387d318d9379e2f0887496b316841c480050d3e17841d583ad1a5a0ebc1e28027093a0e5c43c88ef108a219c2358035028609c406289af81f207ec0f581e9053632e4104832904ba1b846a7446b819204220d7c5db0e7a075c1ee406f85221ce2002c06f04da001422f846b082e0f541e983c907a20a1413f828304ea050c01a81af024e009c24c89ae84831db41bb8814835f019c035802d03e60772002c0050d4601bc1d781af16b21c746e285af04821b5a5accdf71bf619c41d583ad000a01bc13f810b035e16bc38386910a922d646338533005e379a6fbc3ad000a06bc2d786a31be11b4e65c81e4835f37ec2cf83eb1bee19c42ef83ab075a0014037827f02160e243518407078a06bc38e8027072a21e443e88ef11ca231445e857f191a1804104875503de0794651823f0b1e1b4a0d7cdfb0b3e0fac1c48407078a06bc68f888b1a8f23940138d46835f37dc1d583ad000a01bc13f827505061a8c1ec83d70e4235ec29f8b590f62163c28a87510852) (ReplayFast.packedGroup 6 0x10042d54e6d9972081c735c51303d539a60a58c0a9ccf12cc1428c0a9b1b220442e48f1843607b2477c1131b1923b63ae86c891cb177c32148e38f2e1c8c6bd48d5818a049c09988cd821e036a465c5c30d561e7c6bd48b784ba375a45ac2b304a9229e3c688a69157165c12a48a784e21bca452c6a90db220441bd881e90e716bc1d4487190e621c2432c87310c9216e439885a8037229c00d4859914e21622c5c8cd0b151c96466872491472334465481d91ca207244cc8e5113120f6472883c91272394471438b91e20e2a43dc8f111a921de478887a90c323c4430483b91e220ea40bc8ef102d214e43b885289fb22ac27e41c391da070a2c5c8b50b15217645b858a89fb229427e4825914613f21c5c8930715070e42e81c28037209400d481d903a006a40bc817003539963ad86710d221df461b4e5b807e23d2721c5c911eb0f0400283c2914323d445084fc8d6b19bc35a42ff85fe1cea701ce5b102933ae72187208de316ec378446984da11a20b9c173034d01c62a1807098fb19c463e4c738b5231ca64fc75d19d500460088c9e99cb1aa46724ddd8b76380a462c785118918fe205863e96ab16745aa410b8f1a042a101c0a7040535fe0178ddc8e1f03243874cef805e33ba6bac5431ae934a621a8d7e9a170e246944cf3805e33ca67ec02f1a1533ee0178cfc997b082c67d448f997a00ba1cbc389072d0e4e1c48392872b0e241ca438b8716123a668c23319a10e661c4839887230e241c84e5799be395a459c0cd116513a62e184e88f6f17043db43cb807e0f2a696c73b1a59395e2e1827f1cad398e1298251053609b41904e61843208440ee4e5f8d52097c39886d690570fac2cf882a9cbb153c1af818886f319e42f0837885cb34c40f5806b05d20b9436a4e5b97822eec3eb8bc49cb3049c0354e578f4a1c2272ac5d90d35394e29c853f1af539462ed873e9c9f1e0c3e387c29c9b280c59180d5188d181e3ad86069a8f0fac2cf8d471179392e3a5877c9beb170c6fa4e4986aa069a723c7870dd533961318ce49c8b1d9c3b8851a9c871c4c39587870dd939060648e2a9c7f17ac10f81ec9c7b171c0e04d778a9635da701c5df0cde380a378c7190f0a1bc271dc1ef00d138e60fd80689c6f19bc31c4e358a2607ec3104e338b5e38c63548ccc9c5f1d8428d4e2d815a019a715ccd304fa055c0814e298192040a1feccd307f9389e3958e178d5237e62d48df89c27049c0334ce58b521dcc36c48bb91e222ea4fac37f1785237e0648cd3020923163c1878904fe19fa459c27f055e09522eac8b30b1516fe281856c875f37b445c43ad8baa16fc2cc43ab8f06203a0d6c2090c7900161e283ab000a06b41e483d1075a1a7c38b83af0192353c12b825d113b34c465c81eb0b2e094a43fc9af1a9d0ebe24b84a11c2d0eb60d683c90712001420a85bb07a2105c1d68407078a0ebc3548e130bbe167c24c8027072e21e447788c519ca2116064827d0be30aac12a43af835a0f241c483d1082e00141d683c5006a12843548e130b3e031424c8111004e0e5c43c887f11de2334422883f01ea037c136827104ae0aac12741ad835a0ebc2f8824a90fb16bc69d424b819237120d6ce27049606b433880051bd621f438b8497035e312a43ec3c5080e06b4125887d0b3e0fac1c48e270be200142dd83af075612644fa839110f223bc46285e50f1a0534086487d8be203240d6800504960ebc1d58407078a0ff43c68d8b1192239443e8e151b8917c612581ad0bbe00142dd83ad0756101c1e285f1006a389c25088df079a227438b80c50222387c44a88ef118a21142f28e051b1e03d407887830f1a0aac1b7826d1c2304ec1a7489d894219c42d78d3b07ca10a429985410a7e38441558111113a38ac3c2836f06a2083434a89fc91bf19c41f58deb180e0f8420284ff085117c612581ad0ce2177c00285bb080e0f1471384a10be21a7c2ce87170936387c44a889711de23c446288df11aa1794702863d0ede1b043c1878d041209b43ae829f06d20d322f8c4231c4e00142508e2904960eb41d585af1a7617c43c68e2b0e9e1ed22f8ce27049606b400284a11c5204441e6867107560aac10d81e50be227f2715c111140138a612581ad0ce20eac6f584991881389e12581ad0ce2177c00285bb080e0f1438383eb0b3e385443c887d11de239446288bd0bca18f4300878d1c4b08240f78e1d8556079270ac59f07d62ffe1c4882b804e0e520d6c005075a0ebc1e28e15019206b47098dc50e2e1a7c0fd851303d6353c12e8cb8835b385406481ad000a092c1d683af0756101c1e28707071238742d08e230f1a082c013849d072e21e447788c5105618fc2bf80890ad2041409d8541010e10a4224845107c22ffa711c0c91c4309f46404e1d819216a469d83e5085215040824e159c2a00142508e1d0c4e001438b83ab092e06bc6214e15835a001412583ad078a1c1c1c48e130b422d6c3c682710286082c013849d072e219e43c88ef10ce0ca46b4c51303f60a6c0f54b5b85560ab628981fb03d506b6002824b075a0ebc1d58423055a0ff43c681ad0e0e32ac7098717093635a46538c530f6a1d3c35885988ec7239447186ea835b001412583ab075e0ab41fe878d0192108c2dd83ad078a387434f84af10f223bc46f81ad0e2e2d6a0d6c0c9093a)))) (q (q (q (ReplayFast.packedGroup 6 0x1ac1f48f8f1d653dd6669814b1ee93e4e41c8ef99c323c1c01d83bd195a1a7c77c4f91852609aa7c7c69f1e0d3e3677d8f069f17149409c4e3f853638fa7a6c02f01620fdc71d4f2f9e5e334c059812904ba32bc7838cb3077a3a24656869f093e126c38b811501ba20e441d88211c32225c46d8eb109c61b1c362854b0b3a16847a64eeb8cda19d47754f2f821e0314059812904ba32bc7838cb300760ef4656869f0b26127c7c480271e5d3e266598f5d8b1a3d5a797c0d91072386445388189e27177c3c48f1299f3122c242866d19f1370e38984f88f6714440b0428d8f66142c3d640b3851a3cbc6578f07196600ec1de8cad0b1a127c7ae8dc301663e2c2b580b5090a0fa47c440b39b863d7479680b302b53e2e24f83eb1f133e243b68f329f1312743c680270b421a7c1cc88791c32349c4538e889f0f0a8c1cb4d3d9a7a0c927c2cca31d5234f669e863a9f0714d43d84f818af218027bfc56903513df63c387190dd93b1e2ce87571d8d3dee6558ebc9e5b334c7964f79805e0ffc1d14f77997238fa7bac21f01413dce39084f69afb175c34c48ff8f221e6428d418591fe06240c280a31af923fe42b8859107a23fc6f987550fc93dc6336866f1dc53dbe2d783a09ecf1aa47b34f6d8eda16bc7994f6b8e5613e27b4c5250add3d8e39184f89eb300bc7ac4ef5805e3bd2798ccab1e610a367ae803b051a3cb60a58f2a8de31a640e8873e851b056c6e18f5d00760ef424f8cb30b2a164c2c68f07195a32bc797867101660a3451c86f10e561db46664a3987d20e82378c5df0b3a1a7c45388e7114622fc6d4860103de328a146c2710f1a0444056828d1a4e1bb43b68a38886f04ec05040b3995e19c47838f2f04e200ec1de849f196617042e585950b1a1e3434886f109561ecc0598c3917e210dc4c24dc39966164c6e14a398e26098c36d428d84e223a44268d7d01e502ce3398f2f04e21e34059869916e230e45f88289086a0dc4146829118ce2f0c5938a0b0332034451c46f18ce604442a48f2d0de13d7601d83bd093e32cc2ca858d195e3cbc7838cad1eba3a247368f6301923d9e13184669ecb386441c4f638b3a126c0648cb91db13d861368f5f8192098c1284f5d8f1a04fc087827101e6213447488a70dda1a7c38982630dad3d6e0a8803b1e553d661fb83a29eaf00bc1d34f5587f61a1c3114bcb878e2f2a466c0c511993d4e2ca858d093212747054f51853e3b6a7a7c29f05f13d362c9858d0d0e0fd430e4f4b8b5e0e9a6b3c0c91acd3d260108f389e8f0a7c12a4f45893a27ca79cc29f04fe3ce27a1c0d904ae1b5a7a0c21b197d3cfe14f8db584c636d279ec59d0bf93cee00e809a9e73337c12a4f37853e337c1274f358e2a1a7c3744f3384c61aa436c4df39be60362798c3f507413cbe659859311e13cb638c88e91c32209c47b84e30fbe126c3aa84c09db7032476d4f2b815a026a794c66d0c3d39e60a88e789e4f00d47734f258a6215ba772cee501f10e061c081d1070539fe3ad8e7f1af1083643a820d03b93c8e2ef859f07d619c464682d30c013c862f6851a987b200461e4f1f8bc219e46a64f1d807e3c6e39d83be9e330dbc0d147818e561e0278bc5350ae13c56344861e9d631c6475848f1853e23c2789c66f0c753c463aa8d850ed93c3e2e48cc49e1b00fc25e83bc9e17164c6594f098f3634e2783c5c919650d3e1b28291069d32ce01d83be904b1d2c65941c38386209275bc29f1d6d3c161a6835104da04ec07c4f0391a634bc0784f018b1e07aa6a8cb551aa2073a77fc29306fd3bf605180bd027a021a77dc5bb0076086c1de8ef9893e229a0abccd30436055c0504ef78b1e0e9a0a4c14902493bd61fb83a49de721240784ef1817a0192777c84901f13bb611280a09d0b16347424eeb8f3a199a774c66d0915073e2ce81ce9dcf028c05e813d0101073e3ab81ce9dcb127c27b4e478e2a391a771c56b09153b8601d80229dbf3a841cc4edd8b521cec2f08d3a9db709f412a4ed98e2e1a7c129825504ae09b43638eb50edd3b5e2dd869f0e2a1d643c286c31d6a1ba273dc66d0cf21c543ac878706b639ec3764ed58d620582769c3e907453b462ce87570cde17fa767cd4d0cca1e0c10483289d9b1a1c0fc4ecb8b521c74764c7690db53b1e38d86ca9d7b170c75e4ec3870206547614ec58e4615a427d4ec386fe08ec11c848a9d8314f40724ebf8286020275ec5e119753aee105857e9d730aac1a74eb78bd608740f64eb590f62382759c5a107321c443644eb18f0a1ba2757c86511b93ab615581ec9d571594343848a9d53328c0f5829b06413a9e65583f50749354e6a984e49d4b17ac40c4ea38b6216947304ea19102230274fc3e909093a7605e806a9d371d743604165914623f20aec1650a1a057274cc5d511793a5e28c87b09953299c46c8de1117a1d7465486c89d2b14640b346698ad619a2749c5c91a1e0eea748c77b14f53a3e69780f29d1b0aac0f54e8b80ae06d2744c03f09620ef2743c3eb078e342a742c58f0cd53a0e2f086790f3a3532740c89310d539fe6c28e7d87d238ea73dc7e1112623ea241c6870aca120a73cc225013d39de2f581ea8f03159427d47798f0214143bc4e7599b215942454d0d87e234342c783a49ce708c41134e71893e128401f83bc9cdf19ac1198d4c8b57) (ReplayFast.packedGroup 6 0x3a4c2dd863d118e206c79f4917878e12645eb42af855e1c9610482ab005e3bdc0f642c589363d2a157cb5b0ce2177c01c840b055e005400b82c50b9e3a4c2dd881b118e18f2157cb5b0e4a07bc66186710bbe0abc0048007058a173c749875d0b3a16ec34f8e990bfd0b16155872500722d6c661840b058a044448b887d03c226b248bc49b13c50ebe01783a2858b00e40f781f3005e19c42ef840b0b1a16dc2e08a39074a18f434a8063118e28b45c088bb058a180a157c039006a2d6c157872503de330c0f98d37014e19c42ef840b018a245c1dd83bf093e00846bf85cf1d260ebc12e859d0886111c76b856917b135fe1558d7e875f177c2e78e930eba16ec30183af0c7935fe0628d7f0b07228c2c185850c7935fe08880c5107e212c07a826d049a095412b81530d51245e33885df0b6e170431e86951192246448b881c9a6f19c42ef8039081625a40428695105a33a42d388bb119e28e47c0863c9967031406c8d9101e11c961558cb28b07228c39285830c7932ce0178cb2855f00bc157805b07450abe1578ce784123872157c0a3005e34345ad8039081600d46738085010e005400b813b0746016472e83bf077600846bf8ecb096a12e477c82af1a6d3be60928f2103d53b2e33885df0b7618f4463881b0b9d39762c98e8c99cf330c0178b5b0ce2177c01c840b006a0314417882d1a2633a442488bb110e233c31e85790b6e16ec1dd8e93093e044407a826d1da611642fe85490eba3c22661c02f053e34c4659cef703d50ef633885df0072102c01a80c5077a028c05388998266210e69880648cd3082465f43bd810a0ef467485830cd10ef604283bd19d21614334c8cf0c790ef6042881d105d055e13182fc82a7031424d8ce68167095c14f82f2807300e4657405384ae210a01cc0b3007204a4796815b00a602cc01c8129015a054c7964053816600e40948f5a807300e46574051804e03140888cc28073014c66980510162027410b820f0cd2026c65983bd0b82165408080fd04a200e4014881e80a3014c796815719a6014404e82091132359a028c0531e5a02bc6b380510ce232cc74485c1078e045434a89d69133014433885df1e0e3a247388da9078e126446488991aed055e02981569be73784415405380a6056a3f3c3af1b090ae639584fa82ab39fc1d78f1280a7014c0aa81538cd201443d786711e9a177c0598f07196600ec3c682710b26027404d82090276054c6d481ef11a23e1443882b906511ebe1f585af1471061608d813882ab014c05980ad1f120d640c2858d1965014e3d780b11f2a014c1f487af01621214059821b013a027c00e81551f16019a3d7c05300a20fac7c4405380a6056a352c5af1de9014e02885df0cd202cc3388f890b3e1a9430088bd118220f442c803b19661634029821b0139014e01380c5014602b408788cd01b2014c24c82570d523bea352c1ef0d07086c70e45cf8b5e3d5a15ec327064a09b435241538bbe1e346d48271118e234445d88710c060c9c15e832880a3014405985cf19a602c41fd8f2d013612140a98f8b03f601aa2e7c05102b5161e24286170915099610f80e280a3014465740538252043c72e40518cd216a405987af04ca334c79680510136054c35480c9007200b401485e3141a07ec5b081390b0e1da4341825f0b9d01461328f2d0f5e19a42d480af019200e402a805300a2161c3b48f0b0c49161e059835902521f9a132c7af0b56009c33485a901661aa4132835906b602b43b486db0b0e20e46f68e190a26038c0fd8f291df1161e059835b06b20d5406286690b0e049c1638f7f01bd1b6e24c8e0a8b0f1da435485a91e5d09963d781b10cd216a40598265024e04a4056851301c607ec0f58065053600b40148f3b0276161c3b486db04be1a0a36dc7690b523b2c36d878d04e21cac0888df29ecb1da42d4825701a23b2c36d878d04e21cac6f9ce7101ed099601d85ab0f5e144c0fd81eb0536038c33485a9030a06c4013809b0276161c3b48df304be099412286830052008a2c3cf4d0f123d94192858710d6224c7c64f658f1219cc69e4f4d8b6e32ca0c2c0c5004e19a405180ad021e04fc0c18857107a00ec46680d91e0e1aa424c8257030a3bee39586d69df308247838efb0b0e36a26f9c769018a1aa42d48ecb0db61c4c39581111df23d946f94f2f818a3cbc6f947e787021f9a0c2c6730a9e1e140c247e78ce61f9c51145cf81921aa436d82510b9e1b72797cccd02221caa341c5e30a2607a430f82170d06077277cc78d04e239c43764e79819209423f3c6990b9a32ca334cf2f1e5a056c334849d004e3e4c2ce8f2f016609741f583991e5a220c65480c510523e3c070466981663e4c3ae8f2f04ba3be405a8f4d1f3239e471f866906b60b5c43088f907ee121c242866d0a8e159c38d87e69f333cbc77c80b51f2600bc77a83f70b4e121c2428069046e1a4c2b54ef9805e3be46574f7f82223dfa77cc0b31e5e3e4c3ae859d1eb63cb42ef86711f323be42ff4f999f2619c42ef80b31e5e1d742ce8f5b1e5a02b471d83e90bfa3be677c88b892b315a44ac4eeb8ce23baa7cbc82911b93e560a8821b013d3e4e65785ab093a168401387af1e5e02cc12e80ad1e5a07ec0628f9301c2049c03583e907323be443c4f8f824e3cbc056849d004e02cc12e81ef05a6)) (q (ReplayFast.packedGroup 6 0xbc01080c31ce20ebc1e283a90b5e032406683c90e0e00142c683c310e604445448eed015a3cac0338069013a04ec0c681df01e6272418089c49aef00bc01080c31ce20ebc1e283a90b5e032406683c90e0e00142c683c310e604445448eed108e34bc41d88951aee38b412e8efb01b92a2677681431dc634bc44a84e509c21c5c25c8167151210bc54b4e2d826638b277dc127025238b2386c5c30e193be60d58f909def04842a0816685ff001417f4ef18416021a776c49f0942390a771c143006a04440784ecb955a2a3c21f8a829d871e0c6824d0d907a20ba20fcf790b5600bc4718d050eae1e7c3d187770a36343420f84110c9a050c0b38675156d11ae1ac846a8f531e943d484be9d571c7433a869b0a9215b46ed4e8d80423bb263dc6750d3631ea738cb5919f3189c67c8e3787920eba67cc02f19f21c1c1d14cf981920dac017811110e638da1b5c02f06d633e42d383a49c6f19c44f94e0f800a1eba6f4c11113d133e62ec836a99870dbc0ce854918590dae34a8237047a01a213bc27706d60d4a660c73b11e921ce24d8872969f177c71b4ae587fe0fc428d4aa18b92256601d88f4922f1f645ca468b8bb237a434c45878bc2353217fc5c9097a00fc1e14189807201cc10582af05fe3c3401f8e89077e16342e58587122e16ac1fd81890932121c572868b044d245e17f8e89055e245c2d5458785fe3c347448bd7007e0efc06485950b7616ac24c8e0a890732e470742ff855e00e4039820b028639b417f85871d261e3413883fb09060d6c1468ba315422d3c1478ec28b0f00e42c3884b108e208c41d808703f6028c2d583fb1cb2014217fc03900e6050c157820b19823a4c3c6827105fe021c04481fb0146144c0f5829b065221b4451863f12b215fa17fc0730072082c0a18cc11d261e341388035018a20bc411884910da03e4194849f0536038c17f83ba998300e40398143018a0abc105811117ae161c683884b108e34bc4518823107618fc04381fb0146144c2d581eb1d321264028829b0b423d9406f4587807200d4062811119850abe67c8039081601cc1058e6d055e3c3401f8e890f1a0efc24c858d0b9606241fd84870d0e1a2c146822715e50abe7368039081601cc10580c5006a050c1578e9304e239c47558cb510d621246d580f90ace3304245858700821a2c1138cca9ce301cc73682af1d261e3401c814308160fec05e848302ba0d641c0828d14f90abe01c8073028600d40628cf9004e102c105811117ae12646c880f1017a0abc423884906b61e2441d886b064a014415f80de9c173d9c65c85a11db135fe103862499f300e42058f3097b31aa44224907917e20fa44fc49f18151b6e08a812901b60374061825704fa094231dca4d00f22b920c4c3fb093239c405180bd025204540c486871c69062638c854d06be138c0c4885b113d01ce039803f077e16544224585840e2862157c6871dc5060e2b581a680fb0aac12b870a80e73a346bf8b5b0bbe0abc0398e9300fa02f42b38f71090a0fe41f781831bda0aac31d4183890a0fa42cf802710f222e41cc8cf9093a1d6c3c0407d8072060c00a80731d2616ec7468d7f16b6167c2ef802707120abc0628129021e1b6c03e80a30556161236dcd2f115e363c3738daa80fb00e409e810f018a01f20c1c0731d263a346bf8b5b0b3e177c01382af0556060c05e85671ee212141fc83ef0db637b431dc63b0b2617b41df83bb004212ac2538bd88c77159c05e85bb03d607b403182090c761e1469a46db890a0fa42cf802710f222e41cc8cf90c0212743aa875b03de1aa478086da83073a4c06280390252043c0c185851a5e363c6d5849f198209b41dd80211c15161641c88b901b209746dc8e7f0f01060e01c813d021e00d406280a300fa34bc6898d8f1dce127c10483bb0b2607b203ec1291072215406c818304ba0d7c3c040739d1a2d6c2ef8d7f055e00e401a80c5022212645eb8d91017a3dc41688d2f01e2161403e807312c516162ef80391b2202f47b882d10222009c1c480c5120e1612168c59f1d3207bc1684585806a37b4697881701e2161448180770c79241e01c8d91017a1264088859f004e0e2401a80c51d9607bc48382d1893204442cf8027018a20e445c82d100a13b2e24c8111004e0e2401a80c51d32241e697881701e201e44834e998932009c41c887900a20e6409383e900d536460948d8f1b220142746cd7f055e0a7c69881eb0b2e164c0138039077e00740108f3f04a60ef424e82571b6604cc7784e5d8cda38d2459ccdf1165382e2ca82549b47098c17a4d7f855e3d6269bc58f03d9339e39084f8998703c45ebc49f1ce2368a0a4c58d074104be0978148877b09b42f842af8072102c5ad85df0ce20abc1c480270b3e0fac1de820917ae07bc30088b9117a37b46978de110560e641e38e931bba0aac24e803903da164c2c785970bde17b41dd83bf0db6127c25584a700421dac6c78bd98a3604b40a44bd799ce0ef65ad82af07d6167c1c486710bbe00e420583bd03de180445c88bd1bda378431e882b0b760f1c74943bd96b60abc1de8e8d00720fac2cf80270ce2177c205858f0b2e245c74985bb0c7a23244638de111760e64646849d0eaa1d6c70543bd9a622d6c1578027007219a41c486710bbe102c72e83bf003a00841de8015122e) (ReplayFast.packedGroup 6 0x17cc5d88c5d12ea27f40be878d02a2026a19fc2290302176c1b1844909be330401f855306da10f419f436d8a3a060219fccc1007e1714696843300f2029c19f840906da27f42008d030d35154e1b1844909be330401f82290302200c2a9833f13f9154e21e851c89bf16bc1e782290302176c2058aa109be39443fd88070fe2200c2a985f3887a18b44bb4553807623d42ca86d90b962a845d88c5b18ba18dc3c68f3315ee084c16581dd03562b0a26fc1d10e5a1a64339878512ea31742198d2b180d11261b182290a8e06042ed8713078a11242058aa10e7a1cdc14a87fb1006154c24d84de8aa71a7c2dd889511363864374862d0c662c8462d891d123e1af42c5444983023304224803e8a3b044449544498222126c4f74409831e04444cf436d80ce063c5454363830225944f2833f0452176c1b08803184a1124338840117e90d863398d4918490cfe1758cc085e31d0c738878d0ebe0d842f988f284530bc400281810452279426a8c1a85e308a40c0843905e227f426a8c4085e30604114843b085e0d8c1788549067e102c1b68aa0867f20143fc823d0bb606046608041007e04444ed89ff1396016c02c89ef1356263c24d833f0592077413482fc86db0604114842f0bb615243f7836d08760bc411e840b0d2a1e3420489db09aa2ff2204c6171c110db650084d518890d8e1148439087606042a4854b006e012c6608e4312ea102c3f7880509961e344bb433f852a1cb435f89b885e324ac26a896e845306042ed8005184608a462a843d12e6012c1ee82f1198219c431342f185d627ea114c9fb030208a4175c111007d08a61148005184606042ed8cc11c861bc42ed87ef18b218dc57a82330d2a189a114c005184627ec0c085db07ba00dc0258cc11c8625cc205868b100a1fbc5d78c5902fa1e3426541818bb613bc278818113f630fc38383d9000a308c178833f08161cec1758af50466191c24e872b045230fc24e8df685d730fc03f807b154a25cc11e80c103160baa19fc03b1a5a0cfc34c823d0466027219fc49d0e550bc66118c550862301421e897313f630fc02c82eb81a628c2114c6750d3631520c0c36d000a13bc2ed8713078a1c1c1ec82eb05e208a42a7894f19aa1cac39a84390d3e0cfc01d8d2d11ea16342e58181047a077434a802d040a37040da4181976206044fe433f8872253c2a780c108161a0466088ab16be00fc138879c84531c4c114833f0dde2bbc26281d10e621a7c1b18cc1004212746a78b5104e226ba1b1c40b0d323092114c03b1a5a23d42c982291cd209c440c422996622d244df8b51081210ec21c842f051614744a58b5f168208f434a86170d32185455e855316c608a445682cb0be60d8a377c33f0e722bbc26286ef0876102c2178cc10b8a010443f8b3116be252c5a087d5047a10ac02d8b6303ba1b3c0da487f84e22d62377cc1b13ca2e643ea80d518521b3c58a44c58192320219fc7130e562e946608021007e0cfc1388dc8867f1a7c43f42f185d60f64383836d000a13c427785db0e260f1414884c50e561a7c3778cc11a5a1cec2e28021008200fc144879d11560bc434081dd198e3a1433585971aea0cfc1298dc184ae353a6bac1a3034e0d4411f8e8a998f0d140d1813304ba353a178ce830f3a331c6a686670b2e179c1a2833d03460bc412948ab929e030434082310ccd1bbe2d0869f04da16ec37788e714ce22ac66a842f17fd33564f28181173122ae4558ba588163702455c03b1e5a335447a85cb05111316148854f15de0c143c288ab0876102c01d8ba518ba13144bb4ba59aea3caa455cc2518561a646ba823d034d0c166608041007e0a245ac42eb8e0e0db400284f109de176c39087231542172418286fd174a102c45582ea974b30ac3e48b98860b2bbc5d283051a931a446688698974b12746204aef88721f745cc42eb8a9e35342f086751df60baa455c4ef0e461724390870706da0c1437e849d174a1f24622430599be34143d2864f093a2e94577830516a10db600284ef0bb60a5c38383d906da0bfc3918e431542172401080411e9a22ac11d81dd0d3616b475e48ab8e423c8445587a30dfa1bd46a484391b83127460d4d49828637fc553436d86da153c7858d2d1a921e1433989fd18ba0a346e0833516bd3c2e7858f4d9a92102c3398c249e170a5c39c8cc10e760084020803f1e1608ec7a5c69b1db93c2e79088ab04e20a245a4843916bd22ae19c8335065e22ac332436d852e1cac3f987fd100a3c2c1b68f318e763c862f58d4c86db102c6128c2b08a21e344b2836d01820dba785c03b1a5a23d42c685930b963c2c60d8c25185630a4338878d0d7e187c1b68b1503560772785c43b087225d46208c5b18ba08e435f878d03ba2c841b481ab0eba187a46fc14b11bd3b0610e8ec09e1309b409d80e71815253e4a7843b02fe27924a7c54f12ca24ac21c818112ea20144a742eb8cea1d5c34d8c4113fa316c62e87790f922ec417580d516413c0629587769df71d5c62d877906e62ec43e48c5d0dfa1e943cf8b5f0eee0c142958af7046206a2760c2ab069938b634f8e2c9b8309b40a88dc101ce2a9a738c6710d2a3092716c78d0dd135de24f8cc0897b12f47214a899b8a271601780211ce20ebc1d4858d019203343838005078621cc08889c5027e3b044ce49c59aee))) (q (q (ReplayFast.packedGroup 6 0xfac22c43078aca15a41058089106a2344417884906b2155c0c482070852188c1f2866d10061fd4312857f0b1a1644183878d1af636ac25943418aca15a42a383c506c60d04053840b04160224689888708b61154336867107d20d4c1ac8cb11a890d4e1a083630aca102c00284f107361fdc3f68352873715941a083630816001427884eb07361e342e484498c5232ec204c58d0b2235ea1a0c4eb06822a821d8ccab0c390aa6154875286830d8c2ab85690abe0d043fb87b50a321d443a78de306b21c1c0948139093a287a1a0c3630f1a13c427583c50aca15a41a08359000a1c1c01d88f50b1a164c1cd83b1093a2eb21d8c5a107121e3434f85bb1012200420483b11236313c218862b1b1a0e42204cc7118da1d7421e861d0c3e016c4c343b18d761adc5968c6f052610f41be823913110e6e61d8c2117461adc61e43418f1a1a7c2dd8707071216841a088811cda177c24e891b10b90d8e2758d2d076213ac1b185690282159405384f109d6087400283d9073624d449e86e112750ec627585690f2e34b439d87071cb609c41d8888306810ec64278daa873b29e453986b714f50e6e0608231047a199a1b1c5c306c3337c4714353972e2e7c35b8ba086830f14257430b8b1a356a175c26304471aa436a421d8e7606040ae81e18962396a0c0ccaf09d634b20b7c16f140610bc4f4416f888a346a063c597018e008a000c001043a06041b08111000a1c4c1e2816f07d20f3c24c80271aa60e4a0b7c11102de126426f416f8092044443984de800306042ed83dd000226ec0008181000a0d8410e81110936137a000c18102de00141b08001043a176c1ee81e106160ec408883b3078a0e741cd82eb0446126c494843b13c5088e08887130e3a0d4c1a082230c96132c29e844904e212fc427849311d61bb43c1878d012a199a111c71d0e261fcc3fe836f04461124795422384e2213c47586ed114a1e34111866686831c7406281110e2600d41a087f30ffa0dbc1b1814304e203c442788eb0dda22943c6821886831c7417b864b035214f408d8dd9097e1a9c0b38493068212421a9c71d100a192c29e84bf0926008a175c1110e26139c20489f1112a280c24d8d2f100a1fbc38e864b05d61122185c3b10222176c2a489e7125a10242198a0313ba0e6c4f8849b06161cfc0e883530d323b72185c92d0866277437b86fb0b32182434d823b046626c4185807b0995137e49489e3086627620f0c18102de176c1ee83b31512176c0c083dd005e0d8408883c50e26151c27388951a5e05bc29883b1043a00041d980050736348c3f8880705d63cac22481af013a01940f08cba85d734bc062803501ea03c4136813b02863ae210ec00106c203140c081110bb605bc1d980050e260f14051804b07ba0ec426f82eb041208c4544805907d21004287854709ce225444d8d2f1a2a3b8c22a840b0439143e01a80c502221c4c1a9850f01e2212c6978823112a021c70f840b0bd621f2287c13b02863c621a9c5490d3619d450142eb806a0314088871305d6152427388951a5e03d4078826d0276050c1a989b100fe279a1a9c531033a15b41a985050a021bec3d587a885d7028c08887130a1e0bac2a387f11006139c333889b0816345422d89ad0c5e27b2175c1110a3a050c4cd899313420bac21789990bd6016c651451d86de147c0d1449182221c74248851c8a3f0164544451d9022199c3b4840b0ce227a2248c1110a761fbc3ce84bf081612444f489e30ce2126c5b0450f806a03140888713027614f40788d2f112a387c38e84bf0926371226fc00101590c2e4d889cd0616281a224c13b02a209c4079400186c206040b780050e260f147068895113634bc68a8d8f0002176c02583dd0146152c08883b3078a00bc54483e907fe100422e86750ce2112424d8f2513e1112638e8023092612fc29e8531134204fc746400186c2060438983c51c1a22546978d8f0a96031408885db02de0ecc002809b027614f404e80f1000211240178a8907fe10042b7840913e20254501849b092608cc25f8eaa8893225c41d889b14ce0f141ee84990726014402483e91c251026496843d13cd0db61bb81a486c71fcc4028667197a1e342058aec86c306042ed816f07660d841ee80490192008a1b0c16f0766092a19fc14d14c10bde284850f097d0bc627f850908090bae105840b14950a2e2ce8e9a84d317fc73e85fc8453166c65584970d8d084e24b8d551a1506be7b4818e82df001411481810bb606bc02583dd02de330439d803f04261fc44018f2084270444109823d0d36189a109c2130cea27f2109ccab0bc216646a686f50a6a1cdc67a856c82df176c0c081af00960f74114828b08162a840b786731ca21e140e8869918ba14d43d585050ad905be0c085db0096102c01d88f50b96164c2c68aa104521fec40387f1100605bc5da8c5d1402318433886310c3e2be40478115155606647848a3516ca0b3414881fc82df200c40387fb0096176c31686370f1a316c5d889fd15ee084c0478aa71e1205bc5af81990522329c19e8a3303ba0b3413482f6851727941b087fb1006309433882eb195623d42c9822b880218720d7c2290302176c19f83dd03a6075c01b8cc11c8606bc39f87fb100e1fc4401836312ca27946148b9918560a2c0be822b05e2147c60d43638816) (ReplayFast.packedGroup 6 0x16b463a867d04221992041cd0f0d7a050c04185590ac217840a486d91bea183443c8e07071a07ec73b875906b6328c14d82b105660c7c0b3877b01d62aa2306cf7b093a168401385e10b860e641f48e431976007401b80410b5a168c27b872903ba18346b646d9810615642f085c3198a337c2e18005028617842cc8cab093a2a5c0b3812303f639da35ec6bd02911afe35185988d7b343c6fa81430bc2170c7bd8cdf093a1af443581fb071a39dc651835b05360c7c192826d1d851af601380c5109220f444680df04ae338c72144a9963a021a041c51f0292151c053813d021e12a41ae818710aa34bc6d88d8f04da127c66f870d09e21c842ab80828953170c3d28d0f0d5d032e06584a88d6f0fac1a54681878a05ee70a8706829305ec0a48b588ad3009c24e86468acb16742cf85ce8abf1cec2c786628aaf101c6cf434b87d20eba0a4c34b02f6155c2b2870700e61adc0a484291eba322a0a4c5690abe155c0bd834b0d0204a438380730a2e10741f081390d7a05240f046bd821e1af235bc5690abe155c0bd834b0d0204a438380730962043c35b8517083a04e435ec15f027a262a35bc17b06961c1c03985650aae10a440c834b0b1e1ada340c5650aae05ec1a5870700e61a042c9858f07ca10a464586b7805e336a340c5650aae05ec1a5870700e61a04345c3e1075d1a063838073085223c21cfcd590b320e7c011464b8b221c1c1d0434b869616840bd85650ad21274013868107d619c42ef86471106378441488bd0c9618041b481ef1c4602ce062810f119a037c09380b28d0305ec5ad464b84ba04a407088cd01863882323c59f07d60e6231bc61f0c4a19b41f48458869705ec711834b06c118ae3b4830a8697389c395817b0aca15a42a3834b078a01cc31583b709ed18ae0398407018a0fac2cf85df0ce21cac013810f0d5218ac2dd863704ae098c09480d9107220fc6f688bf0c7a389430046378dae1b542c7875509ce029c40c462b9a1e37321a5c5650e5618ac1858755191a0d2c45e462b8aca0fac33885470c5618ce2a984528c5705ec2b28407081601cc01d84eb11e9154e445834b9bc238520bdc17b06960d8638385ce869705ec39585650ad20d2c2038361081600e401d845509d61e3447a830b0eda1ffc3b487ed10020d643388bc286c305ec2b285690aa606041e580a7028209c40878dab1a5e215423584de869705ec1a583610aa7343c27443618ad20d841e28565069632bc0a080a7079609c40878dab109634bc411885508d6154a1a5c5650c660fac1b083c50ad2151c338862b02f61cac2ab85650ad21a8c22a8d0f0b923a4c6bd814108520d2c3fa83e1151d18ae1f5859f004e18ac1cc878d1b16232446788c71092223c45d8363191a029c3aa8f5303c2322c09f810f04e2127c079462b90f221dc6f6888906c6029c31543618aca15a42a38361014e18cc1f58dcf1c2918ce0bd8e2686c305ec39583611c2d18c60d8878d0afe144c0fd8f288c5f1a8c66643618aca151c1f58e1510ee2224229867103010d063b682ea82f70d041b0817b195d18b612e82d88553179c3c987650d620aa210ec2df0c3d05ee10e855f0ad2155c1a0817b06c21154736878d0252178c2d5849d0c5a2eb450f87b50a3204e2316c49d04ba1fdc1be8293163d132e34f85a1093a009c36483990eaa0fa40fd8624843b15941a0821d06c2167422a869f195a1e342f288c9118e224c45d8491191616342c984cb0eba0e32315c4550be71e346c54361843a05ec1a085650ad2151c053814106c2082c0448d1310aa061c0878e89019200fc258834b02090d862a385690aca05ec1b0451f806a0f2e39d81e086c3029c1b040838282029c0c3885510ae344c41e80830aa6004c001812904ba03621b0c1410e760784087818710aa34bc6d58d8f04e2127c1b0421d82f60d042b28569080e00e4053840b02821cec10e83bf1e3a00dc0878927132e08e4060417b868215942b4817b080e00e4053840b02821cec10e8e93077e3c7401b8041021e09c44938995137a03020bdc56906b20d042b2817b0eaa32c42ce83cb0a3e0fac24e8027073221e46f08d13117a32346578553814e050418380868a3f0d041d7451d8262143e698806c879715a41ac817b19620d042ab85650abe143c01783ca8a1f101424e851707c200e40a08163152d0f2e1f4856906b205ec658859d0fda1d943ff8755068215942a383f1079600e4053850f1b320e9a287c6710bbe17f46e884588797155c2b2850f1ace10a439d83ca8a1f155c2b285690abe04fc08780c50a1e10a401a873b060e02246ac882f004621241dc80ef04e211a2287c59d0aca143c33885df0bfa115445c85bb0f1a37b431c450f868232ba273cc8d1ba20d8a0bdc56902f60d6426fc5eb07190c1e10485eb1bc905ee2b48359068215942a3830708aa16ec34f878d1cda167433885e51192233c4638de1112620f446b888f11761244645858d0b2a132c0bd86eb04da09c40648d671b3a1274363417b8b3a1ae435b817b07d6009c1cc417b9ace28e466b817b08b1132e2ef8671191a28e42fe44918b76127c45384b088ab343c55043078aca15a41058089106a23446898887014e151c18386710bbe0d8c2bf84591b521e0c51c87231a1e1022183c5570aca0624183839b87c210a21b1c67106a7)) (q (ReplayFast.packedGroup 6 0x378c2c985970bda1c243bb87850e2a31c241ac7fd0daa0cac15647478b22187431087470ef60bb2172c2e50b52020c36a847d08da38d2172c0830daa1ff419c846d0e86159c0a4866f05ca1e1455c813d17b10b9611786d506620ce4041847d0ace052435187210e1216342c982e50dae0e1e1498386901316dc0f047fd81061b5423687430aba0524404829f01c619bc3ad8e4b0ffa2c12404c0830daa11b43a18149100220240f685130cde19a43ad87fc901307b404186d508da1d0c2b381490b26144c3378a53027a0782400c6d50aba05240f685130e921df465f47fd930601dc55b47f78eae19bc582447d88e61184039446d88fa11b403946d58e8615742aa85670106052410581410daa1ff43d885110a2a14643a7874502c620043fb8a570eae189c24e8a4c9003058c0a0835d14f61d6415346d58292020c2aa86d510021ff43d88745061607823fec7430aaa159c0a480830ff6058c08d878906ba1ff43a185550ace052404187fb02c6046c3c4820b0fee2bcc50b880581a626d2400c14901061e242b3835d0e86082c2aa87210e620a343fd816302361ff41c28449047226d450b817712911ff64e88bad01a6289a36ac7430ace0504041820b0aaa05240ae87fb051a1ec435187450e420d7466686d50b52169433787fd14ee291411986928ffb0a4c1c28449021e08ec4d947fb82821e241ae820b14fa29643fbc449045e071c11346418c8218a2153c2a71bc51fce08789de8fe311cc23080388fdb11f423680388f531d443d8479384ae097479b4765968a03ac603402b87460e840158cfe8ebf1d143d8474387a2060620b80388107020c0c0473d8b523332396c5a91cbd1bde66f8d7b1a0a1c9c63a46f199fe3d5a377c25d05ad1b6620380388823017401143e787de10442f483e687030d740948381141d191e1ed8f588c6f0f6c352460787b63bd2041c08307951566036819900d1155e34f8e4688370a142ac417b81a627a2041c17b0b22020c3838f56810705ec06280830292106c2ab8d1514ce009c34e85910b2e05242a386a90d621c542d0849d07320e5c1c6825d0d8e236c41080e10252159c2b08443085a1dec0fd86368aaf1a742cb88d90d521c542d0849d0d821d641c6441b82f61aa42cf802702f61a7404181490e2a12743ab86c111a623646978a670c8e159c1e886bd093e363a100c12302cd05ee041851f0292151c0bd84f109da1b642ab873b19820eec00e80210082106c3778b590f0e09c410085610ba6167c33a83eb080a181c2b4873105122d143268b468ba717842cc85d30b521ce424e82950522367458646ef86c20e9c2e987390dd30a5414882508db305ec27684f10d7b1cec20a83ba82f70314041851f16b2050c138817b0d7a212477246bd810609c40a181490f0e21ac1a9867d86b6137a1a9c3270646082414d88b08403050c053810f06ba345c6d8417b87a2020c5ac82010e760d4c0bd85e10abf16a42cc417b810609c40a4878707d605ea1a9c3c5010608040a4869f0e2a353c108c25d09bd0806383827102921e1c2a385ab0b9e159434f87150eae08043ef87e30cea0d742b34201818a23dc47d8d2f11ae223436080d50d85006e1c480270035047e33a835281070844041856702ba05241ae82010d461c8409e855d0b86151c087811f0cfa34bc424885510d6361c09486bd064e1e0c38482750abd1af613186a304da2d4a33ecd8f1b56127c136870c823f0d741048307070204a42f58a0f023e04e2100c0830ace08043d2815d0f3e04f42ae81490aa61af433e83fb0eee043c4d246bd86ba0e04748467d8aa61e940ae879f027a0c1c33e867b0c9e1ddc52b467d8aa6057409e867d0eee2a4c55b85f71a62290a33ec5e10719154e3aa87570eb219ec1fd8d44873b09b464142018106159c0a4820109da04f42e18cdf1cae1c241ae815d04ea17ac1ce85530ef20c1c087855f932611244cb45538cf6154c331439d86ba0e742cc8385047611242af42018bd6020c10087290ace170c0a486bd0cfa19aa35ec08304021ca42b385c3029211b4331867d8422154e09e835d02ba11240878996889308bc1c242018b861122041c5c30292020c10084eb09e2154c314800507ae39bc34d8d4c8ab3337c38645538292020c33e8757040213ac27888cb078a19d42a386bd0e0e15642a9845d014e01ec2b08777093a2bc43278c4c8aa70f142a946bd810608041f587068cfb020c10084f109d6170c3518d7b0e1a1e0c3d2826d02f60fa4306c3eb137505ee0a184eb078a052433a854702f6114c22e807b0e0e33040108e1510f2381c193835b1ecd05ee1e2888b1bc205ea20fc7211911080674982111a1e18347ab8591005e0e8c1f885331a02008424a81491ef215cc02080370b4e163c04185cf0cea170c27b872919fe02ec33e85190f3e107c35e87790266080403246bd85661d4a33ec7570eee146c0968d03147631340698a088c0f19d443b8de1111222f422c80a300ce01a409981ef0c0d18360418d0f0aae1594660801d1d26106c1f581490cea151c30684590146029c2b0840500ce01a409981ef09ee1c842b4849d04ba32a2306c88b1bc215a47b945598292151c2a98d1c8107020c108412f854204ba108c7a50b86395c27686ae810717842e18083080e343c74983d707b213c466f8cbb0e1a) (ReplayFast.packedGroup 6 0x1994335809d0bb208f42784511810613d2240c4810986132460f4481984e134c60d4171880e12040c4867a81db05c437e8b370dea1be43a886111766396c076851114f505c63a881610a6a150c5dd8171034e1d4430881610a7e150c29a8bbb02e229ec5d087ad0c962f043278ad100fe34b20b8ca7b02e2273a325c75102c214fc5d08535177610e405e46118a76058437d460b8c1625444a987d112a9182e30587dd0faa260a305c9790fa625f2304c97f0fba26122b9c56f0105159e1058087106615fa2b0c73b1cb5081610286dc8abb00dc14345118a8637fa278c69b0f2d13b666f825288ff0eb41ee43c199fe32ea1c3c4a104e23df2199c225084a0272195c7070b550abe01d809a850f343c721415f880e0aba0a4c5bb0f1a082c472408389e207ec28885670aba057c1c38533010613c41f9814908fe101c2768ded11ee0ccc2b0832b0f0a19cc2a382870eaa1dcc3b3860b0f562b141e083b716321f9409682c9147913b63c28673036215fa1e0c32b09e237da143c28700760cac27885a9070e001430f85930b2e0f04276873c8acf13c40fd455d850e057c04184f100760ccc0a4847f0f0a18242ae86990fd207140e8823302960544146827103620a24564455d865613c42d485c11a7514461958333050e02b4035812d070e14cc2b0841d0d4e156400f84f10a22391425384948a230ccc14380ad00d6063c2ac801d09e20cac0af80830292188c39e872f0fd113c61438333015a1584195814901060e1c00285cf080e11fc0af86730bbe1ebc2b28ddd118e107445d8405191a18043ad81ef14310cce195814901060e1c002853308fe1e140af8673066615cc29084f10d221ebc60944f182920e1c299815f0ae60cac50644eb97e2313c6438c12870f020c0a4847f0f0a0cac143815f0ce600e427584f10a2216a42ae833300760f5c47a859506161b5c29187730ae60d7c29b809b0fd202bc1c38bc28abb1444143803909e2020c0a4847f0656057c33985470aba1d543b9803b1e5a02b43c28f2b013a04ec0a8820904e20d6c65a87e510e224022aec6a90e7915563a687670e791446041847f050e057c0a48511051a0ccc7ad4511810605240af86910bbe0a1c01c84f109d611fc3c285bb065619cc492892318da317436f803b06c223d42cf830b0baa1d5445e8c8c866714d43d585050ae50cae041814902be19cc2a3847f0666189c2ce8757065623f445f8d850e0e0d2a199c47f0292020c0af86730a8e12742d083330d3e1c541958d610d81139e01d809c88ff0a1c22a446f893a3072236c5d90d310e3e241829b03de1bba1b1c7151a75011e023804b013902660a8821b01310cce3ac87571cd90cae3c287150fbd0a9e3b9873c850f0ccc143815f0106102c0a48673054e0cac348875b0b9e1de461b868b06750a9e199828702be020c1538cab0a260624103853308520f84310864b090607ac2cc8233053e0cde2e58226854f0ccc14380830292057c3398691066e3dbc3ab82a706c614cc21485030eee0d2c608436382921d5c041815f0d220ccc143840b0ce630dc7bc8776854f142c28282a6866f148419b850b054f144428a85ed054d0cde29080830292057c3488333050e102c33983370b9e1d5c3bb8c37067714cc21443378a120f8403987890f6230e2199c15f0106102c0a4832b06661484202851507c20f8c732838c8667057c19583eb0106052434885df081619cc2a38bf70a6610a428a85030ae60ccc19b836309ce25844438757033a37b45ca8e050f9e1c846074337814634c450c43338eb61df4608432b83f639b4143815f01060624299842907ca0f84281851502920cac196c6210c461dec2d4432b850e020c0c4815f0a6610a40a483e503d208cc34c81c9044e2d6a143c15f010605242a384eb0e0e0f5c1438005078a102c339863f04161e2446782e5111e0a3422d84531a3a390c05183e9003a38e2143c707078a057c041840b0292151c14388cf111e34745ad42e58ce630e46ea8aec8037031400d428787b20f5c38384f109d60f140af8083081605243398547050e222445d82e50afe06c4334875b19190b9627884eb010623140a44287881619cc22d84531a3a028c1f481b10afe1e0c3c2867f1c860a1c13c801d1bf5057e1e8815e82fb0a7c6f1415f82be1b545ad415f81061b540b6815f08fa11b40a4866f075e05f45c682e5172905f604186d508fa0524337856706560ebc236817d065a0ccc1c789f28667020c36a847d08da277a196c0830daa11b40a4866f0ace0cac0be89d68657020c0a4866f0daa05b423e846d12b625844b8838f075d0b961c78ba882ef07ec311416d88fe11bc039415f8292020c36a846d08fa05dc2ae815f0b2a165c2c887471a75057e3a185670daa05b419683330aaa095476d812102bd05de36a81770cd2020c0a4866f0daa05b4196833306760cdc23685670eb62004637878503da07942c985970c220a5c38441778106052433786d502da0ccc19d833708da1d0c2aa8567128e2c1c3c289b302ee285408d815f096619fc39087f70ef20bba0b6c0830daa11b42b3814905ca20d4337832b0eae1de455b898302da2822195c6d50ffa0cc40418149106a19bc42b82e506560ce442a485781061b5423687430ace13b4605813d14d6268c0758aa690ab05243ab855d0106))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dc3838c8d0bbe167c1f586710c020b2c00286d5047609042948b90848301dc38380950bbe167c1f586710c02323416581ef000a1b5411d8269172207a42f7840483eb025403b8707191a177c2cf83eb0ce218041658f23000a28b450e823b0da9025603b870703ea025464641f580ee1c1c1c483c51a8d025603b870707d6167c00280a10ce2177c30080950daa08ec13484e700ee00140508179014e250c0d7c20b0cd105e60418147826606a204ac077010605ec00280a10ce225a461680fd02f21e243e68c39186a0a3439040778bbe01dc2cf83eb0ce200140a3840b035e090430081ef191a02540bd81f504063d9a120c3c5117a23046f0888f0e860e420fac75b00ee0fac2cf81af012a051c053840b000a0f1433885df0c020b2c64c8b9d10f20dbc4f48ded0292044417f4077835e02540a380a7081605ec00280a1078a19c42ef85af005e07d41f48c1d0bf630b42298887111237b445d8899048218f403b8a9b032a063c5ce8a2d05920b3430142418bbe15e42dd85fd1cfe18ba0fac147035e102c002867104822fda0d7c1f50daa08dc0e881c5028e37ac13485d9081605ec122802f079e06ba122c005076600fc24081110002130c4f141f58daa07440e281471bd60f3c13486910bb2102c00281f5076a0ecc01f811113ca279c43a8ced0fea200c31441f58daa08dc0e881c51bd600bc0bd83cf04d217640d7c02310ea07942c9859711ea127c00082451b8d051e00280a1007607d404a80050ce2051c21d85fb1839051e002867104f230b401d817b000a028415781af07d6051a13cc67104f20f8c08a8a0287c709e433883e31bb6052a1f1c03b000a028404d4279812a10cc01d80050142026c0d7c03b02f6001405083c50ce2177c29b81af04f2167c04e820907e21484370840502a20f8c70a88791bc237b445e8da90c021a8c0f78065009211fa1f8c06b00ce07bc2478ea10c0109e601d817b000a02840a3c5af0a6e06bc359802f00ce0fc42b6856f028e052c3538d6b000233343b08e1a812b0014050867108de116c205803b04f2026c04e85f907d602522fcc979000a00ec04d853712c21b840a58111125d116e237817b000a02841e286710bbe25a4481845b120a259c6f586910daa09a444787f510061ffc2d78237128625b44b5893f0c6a17e442e869d199911be00280a10ce211bc20589690daa09a411b894304163872237c005014219c413c896908de25c23a1c4530bf7134c2618001186909e601d8005014207d6134809c82f719c4050817b03ea0014157803b013a09a413c80950bf61c1c60089710876311c29b86e11e5a1be608889f2812b00bc1f489c5012917ee0bd849b0e0d11be21d84d3098600044c04279800a07d4050803b013a09a40bd87070ce2126c60e426984661b520fac17b0e0e0014050840b093607d405389628483102c0178707000a19c41f489c506d6008c6f4803e83eb05ec383849b005e00143388c1d0daa072c0e88d03026609741358b1282f70f141c48d470712001405083c50ce2177c646875d02f6102c01d809d004e20ac1048879110621dc6f68829112e05fc6d48f4082ff0f1417f8aa108aa127c0a986b91c3d05ee0bd86d5046608ec646875d0eaa0fac1c4800501420f14338882b10ee222422b84e70bbe1674338860103de029c0998cb905f105ee002867108dd05e6041872b185a09040bf89e881fb1d540418c2d01fa05e42a787d506ce2e720bcc0830e561d3a07ec75501060b2c161875b173a2e04395832f101503ae2ce875d04d10286050840b0e8619c400283c501fa1c1c1e6817b005e271401183b50766010401f80eb041639cc57440eb8ce21d0c050840b184a12845fb802f009603ac57482310182330c5ce81790ab204440b7417980ae34c40ef8a2d05762e02075c6710e8602842058c250096082433485fb03ea07cc0ee827902f203ac4f445fb805e2fdc0368ac103d217ec2c785ed186e37643be877f1b9905ee050840b0ce200143a18c1d00b228b4205867102f511760a18ef081fb19c4205891901460fac3a3845681431d0c33885df0df21174050803b050e1c1c02a80ad00b6008c17880c9019a033c08780fd0b26163c2cb85ed0bde256428d84ef1e8a348207ec1e9103208246d440a188ba1be43a186710bbe001401d8055015a016c011854b0d060284104808f1b520bfc368813f0dc22ab2050c03b014207a4090859312b214f407280fc88bb1be41f480a3078a19c446488cf1bc2223c22e86810a9602b23d6c7551e7a1db23a7c36910291d0e11e86d48c5f1c743aa862e8df319c405780ad0daa1be43a183eb0fe639023a3cdf311151d0e01d8cf91b891be637c83eb0e5f00bc4e28ee08df302bc36a80ad0ce200ec37c86d1097a0a1c09f854b151e302407285070add1be601d80050ce202bc36a8913015a0f142ef86f90412023c6d48a8f119204fc6f0882b1acd1be63c68c130142150c377c7b50e9e1d440f646d78222277a0bcc67102f208f4057840b000a2d320bcc6710daa00145a6840b015a1b5c4e0805905e2286c3708b6702f2270a370cc8501051b5e01d8707005e152c0118b67138a148402c85730aee286c29a85310a6e1b445b88b5f14d61b840b58b6d100e2cd236ac5d90d29192e205856689e300ec25e815b0b9217ac10f8caf084a) (ReplayFast.packedGroup 6 0x115c68f85470a96028c19f417b810a0f1c15c40db8112021403b867101b62b1c1138e73046605ec01f810b0f1a02a45f883c7049505ee0a1820d150624e41e3844d005e01a455683e10675036e105808900ee19c406d8adb023e1e340858143041a294a08fc20b080e15fc58388cf0a7e02a467484290216117428b83e10286110c0b38a8e81b7082c044808500ee047c3c680a915be0f1c06d411f8d22082c044808500ee042c0a1811f077205ec106c54102ce145c214417b949e291c26684c714aa200c528411f8216050c105808900ee390c29c84290a2e0f840b386b71491042e01f84bc81b71a441058089080e021433880db0b6e16ec0958e5b11ea042c08880c5003a15fc46488cf109233a4446811f04da2102085c783010a042c72d88f50222031400e811f105e21241ce888c823f022420380850ce2177c699845d014605e412e80eb120e054a06dc20b0112101c04286710bbe18f446488cf107a33a406d878d0b9204ac72d810b02f634cc12e815281b7082c3388089080e177c31e88d110e2233c67488c9107a1a440428077023e127c06d80a915be13342638b0910062c0206dc20b0b92390c72d801d00420444062814302f634cc16280db19be0af416380de823f082c3388089080e177c31e88c91092021408f85c90256390c72d8033022203140e1c14301e104ae1dc853908520f84544411f841619c404484070bbe18f44648893010a01dc69387af01522be45718539073502a629f87b50a2a10a2044c08500ee19c403980390416102c5eb80890b7605243c688c91bc2224c69380a5015203f408f8ae915da1a443fa87ef15ce1364575411f8f1a102c56382271ce608cc11789691582309461c8b9d02f214ec14687b505961d8461b40fd8082172c1df40a980ee00e42058073041619c45ed8ad70466089c0e48694814b0f1c70a4089810a01dc5eb8039081601cc10586710bbe3c342e48035022203140a183bf01e2341c00e884b108e34bc45188230b0618f42bf808908ba013c02685810b7a16e43c5878f014602941688898814b0294054883b058a036c06f81790256096412d838b0385021603b80851d260214106828700423ce404280fd1a1e172417584290a7e107c143803f0816020c03b82c31172047c1f48b5504f213e208fc0fd010a0a1c01f814305d610a42a0811f010601dc338830a85d703f40428287007e047c04180770ce2142428b83e105d6050c0b3830b86d63b2a175c20d010a3d2414342cf8a7e15041a8408585d6083433480fd00ee0b3c2dd867101fa102c2ef863d119e33a4464820d023e05e403b80850aca173c00a80170d3e1752167c083006a0b3a0bcc0a702f10bfe1b3813303490bae07e840b0292233c674820d023e05ec0418077059f12c427942b9805e032401f802282f7082c205808908ba05e6051802f1131047e106811f03c216547a880c9058621e42b48f66823f03f4106840b0ce2177c15c85bb02f2047c2b488791bda19a431e411f81fa0ae40bc820d0816020c08f8ded1bba362c1b4872b0eda0eaa08fc0fd07d6167c106840b0ce2221c45c8f11023e029c22c854f02f5047e07e840b041a0ae40bc8887023e177c1f5859f0ce222e430081ef1e2204cc7a7411f86d20d9c053854f023d05e607e820d081619c4105814302921e3413888d10ace21c405180a7064e0d540bc42b9810601dc68782cf058621e415c42cf850e00841068f38859b005404542798e261c8c2dd81490f1a09c434f87631191083603b820d058622e413c8c8d0eba1d6c164c72b010613ea13cc20d058622e403b86710bbe09e42b285cf0eba17f2161c0fd0416102c03b86710bbe37b46898da90c7e0224762427980ee0d2a134c75d0bbe17fc07581ef03d206e4739420d80ee19c42ef856504d2173c017875d041a3b4c2fe420d80ee09a407e840b0ce2177c45c8ded041a16ec392863c841b0a1c687855d0082020c7ab84f90b1e169c2d98729041909a603b808304d2343c2e48279191a22f46f082b98ad2339a13cc75d0eb63732134c07701fa1594205827904d2388a13cc5bb00ee01cc07e840b010619c42ef88b9117a37b46f08ddd0c7a0aac2b482090e5607b427c85ef0a7210a2134c5bb004e0fac33885df0c0217f479181ef0eaa1d743ad82ab0d5209e40f588c90b1e20f479740fd80ee00e422a82410ce2177c2b282690bfa1d5430081ef01fa101c13c88c911a2224c41e88710d060ae416181eb0b26163c2cb895903c2127c24882710d3e33ac66642c38f1a1d540f781e319721d74165875b0e563aa4185827103c10ae63aa81ef03d207942c9858f0b2e32e40f0875d05a61d6c2e780271e5d09e633885df0c7a1794104878d1c3909a603b8039080e020c45c8ded04d211546ee82b884d301dc07e8039080e22e46f685e5117a235c2b284550d3e1e347a0875d04ba1b2424e8819048b163c7ab424180ee1ada10dc72b1c6107d60ec86f082f71cac17540fd995a1152050c0e51acd0256017806880ef02840028095081600ec04e807701fa177c33888791bda02542058455041236a410d40fd80ee1a0204ac0770e0e0e241e28d47012a01dc38383eb0b3e020c0bd80050ce2177c64686010eaa1d6c16782c30e5607d45fb80fd162e2e0440582f10ea21ed411f85c91a1e21020fac1f5012a)) (q (ReplayFast.packedGroup 6 0x24e27f816080bb019402e80411c79022600e8069031601b202ec28100ba09ea030c1a700ae068a02ec143037a0194660849f006a09b42e385eb03d207b41588249048e08fc6f880231b8a166c012806100ba031404283eb01f20f1c42584ab14ce059c1cc8a1101ae2972042c0c51c2a0a8c07c407787d62a22032c0650082172c03b81c101b6022447a8539010a024c1e3802f0046124c25f828280ef036c04c8065038a072434a808501260f1c05082770112172c02088f50a7201dc33881b701d6107404b8221005e008c24984bf01ce0b14088899c81cf039c066851b11fe1aac3848b71100e0c3459a40e78636039c6ac8791141503ae345842881b705ec04940a1814219c40428065038a072434a8093188e135c50140a1810a024c26d84d10ce201940e281c90d2a27ca04cc08900ca172c02088f50a720214125842901d20432049c24100ca07140e4869500ee19c45e880990112172c02088f50a720f8421480850126359a04cc08900ca172c02088f50a720f8421480990a421012049c11113ad019604480db0846092c12c809900ca024c04880eb06d202841bb40eb811202440428077013200bc162842301d602840448091028d0286017884302620282075c1510a9604544f84093810a01dc06d8259013200bc162806500761adc1258089080e19c42ef80eb0146024c056854b022a1164544888711162224448805900b637b441e88bb10b61eb408e82fd04ae03740ab8a5102d62b320abc2451945047604281150a960224203835506d2061c09f89b102160c746c540eb810a036c12c8099005e019401d824b0112108c075854b1512055c6e28843023a0b846f185930bda25642498ae482af03ac08a817281d704cc1b6406581b6096404c8d67010a01dc06d8259013200bc162803b0ce2177c0888a8907fe055c0568065024e03ac2e7406581b6096404c802f010a00ec0888a8907fe055c056825b00ee19c4032892f089a275a032c0db04b2026401780ad00ca07cc03b81f484b7036c0428259013201dc088802f058a27c2075c25d01d6241c06e41578222152c09489910046047409c4099810a022420380770d6e19c41e381571d0e21dc44484530a96092c6f088bd191a1d741bb85df0b3e18040f7875508ae028c4418829004e026417e81a504ae054c0a54157810a0f1c2cf80770d6e092c04484070ce2177c24c80a510ee378444488bd08a63234300854b0eaa07bc04c8a291e460ddc0ab409980ee00ec35b8085078e19c40448407014a21dc44484570146114c2a58883105221e46f68127013201442f9810a84b301dc35b8089080e0214338854704b20f1c319425980ee096c06d825904961ffc40187f500760224211808504f20b0c38b849b005e359c0118eed019e12fc62142c38496200c3ff8e3284f300ec044841d0846172466f870900ee00bc1d183a70b1e0e7c69f875284b3036c044841d010a01dc33882590a421014017827902160b1437c427981b602242118259083a148420280770076021433882791dda00bc1628023019e12fc620427981b6359a12cc0770d6e02143388bd1078e096404280770ce20d2c24d8c0084ef01dc12dc521075d092e0448423010a01dc33886910496348c2b6852304b21d5c5f78c11078e0d2a12cc08500ee19c43d78bd1078e3dba125c0850a921a44044842300ee19c45f383c704b2092c12d82771b4a299213bc0850d2215243388ddb0215096e2d7825b0d7d092e04285490ce21a4403b8be7078e02243ab824b18ca149c1a58c0884b7299468887ab0e9a1cdc2d7859884b315241db827684971c6c3ab8c6318ca1cdc3bb87791542172437d86ab0e961d2437f8c670b321e242d3874106ca0d3c04b834c81b7022404280770ce2036c348854901d22f9c08684290a7209da086c0850a921a4404480770ce2145428183e118121ebc3ab877718c903a629985bf0675036e044808501d2036c19d82cf01120cec12c80890a660cec281857307c2151c20380850ce2177c2cf83eb08a6222c4448de11176123c30081ef0ab1036e074810d01b6022412d82c3059610a42a0827904950b2e04282cb059f0f1c12c42cb84b202241f2808500ee19c42ef859f07d62f3c0f481ef046e180434a88bd0bae37845e984d307210b0e0868089010a01dc11986950ba217342eb82c30a7210a41f282f70b321adc35183a109362f2a161c08500ee36fc1d283eb078e2f4c5e684c9179d096e074810d01b6022403b83e108521504178827904b608cc0fac69503b607d213ccb570109096e044824b85560b3a074c10d011201dc3388241049610a429c854104b62f9454180e913ad096e0448241049610a43388085067614e412d827798aa133c501425b810a19c426884c71881092e08680850ce202241f086d6821b036c1258089010a01dc338810d08520f8435b8bd1078e0eba086c03f011214e42a0810c8497092c01f80db01121a4412d84290a7214fc2a088f504ee164c2e0869503a621d212dc08907ca3ab212cc08907c20daa125c10b0b760224203808500ee19c42ef82090c7a231c12582330d2a17442e68e5b0a7210a41f083e50d6e09641e3836a84b316ec03b85df121a242c40d8d3a8497042c2dd86710112101c2ef82090c7a233c44788c701b6021403b817b1222243c40d87af08a6) (ReplayFast.packedGroup 6 0x1c1c17883cb028608ec20285150a2e05840b3893900b639dc1678ab50e421d5c3bb8da718990b3e3ed87cd14ee2adc3be82e285970f2c0a1810d0bd219542f08a5315f6150c0b384350a0e2b6c2028706858719d439d858685831e243398c66847b091c11dcf310f1219cc2058c3884731cec66083bf093e000211bc53104ed026e04d8146846b048c072828484630f1465741f1879200e20bace9502c105ce0b3810a81a7153c1518acc817f3c5c04140b787f204dc035409f8cea254c5ce843b176d026e04d82cf013608d411b80d302e619bc0f8875b17821d143be84ff0f61026e069817300ca19bc04d80bf02ea150c29f8231041602dc04f4231846208e411d8d6514a508c65678a45159608f404f8079128105d604d823101a502fe04d80d302e601941ae80bf02ea08c63d48d950f6105d61ae8355051a142c2a185350a7e14ec0d2809f041605d43ed87d5048224c452b8a55149e3c0439084c30c7505d604f894514a201e4573409b82e6034c118822f046619bc1658953013608b409982c117821d5c0ba87a91b4505d62a1853514ee05d45db42c185861d145db87b102ea150c53b422d8eb62f043a2852b0ef9026e1658abf1446358c04d87a9045a0b045bc409b8a8614d429f8a77034a050404d42cb86ba0d6c12d822d0a8614d40d2422d8f521ec43a282f881a71e240b9866f01a60b2c118822f045a08cc5e1825b00d50b2e069878902e6019433782cb05c201ac12d8c9b04162c1c11d8ad285c31e240b9866f046e08d45e182cf86b607c2165c0b7047a082c583425b86ba0d6c09940d382e60194069820b016e07161048c9a81a71e240b980650cde07440e280d3160e11e423a846316020b2c12d8e931d120a241388ac884b7134457940d38f1205cc032866f046208bc119898517860d7412d87f108c230e406980791571034e0c78a3d1416034c627425b8f1208bc0b9866f04662f0c1ad83e9059e08bc33782331786319c3ea823104b50b3e3c481730cde08cc1178bc318ce1f5463787c307d2101c2bf88c711762d543678b27189e0354505425b8cde31bc032848b078a0f441e4825b0b3e3c447508c9885972b7c1198bf0858714d43af42a3810615dc27f857484f72e240028b9084f32edc227843d171600145cd42779a46020a123cd2b010509167278245177e1f145dc42458f821efc5db42218e7635320fac4b3083507561e88e9282e705cc0a341d3936e020a0b9c5e303aa082c3c481d30442028c1228cd103ea09dc13c835b02e6091c151427983aa178c13b848b03fe144c125825b07a109de20582e4848f122c1e8851303a2394412d8f0e83eb334412281d30f12178c10582470a821fec13b81f5054605cc1b98bc30fae2ef213bc2450bc6091c2a087fb0442028c0e98e48849716a46f341f5848a178c12385410ff6088405181d303ea0dcc0d341f5848e142c27f82450f12178c10581f50ef61d64585822f179107d6123854103a607d429c800504961c842a48412849707540e8873f09e5091e1108cd1048a028c0e987890bc6082c0ff851303aa074413b824704f2117c13d861f04961dcc1ad817305461b3439f8599076e13ca0b9ccd1048a074c3c485e3041605cc1178b010fae2c1a0b9c35b19a209140e9878902e61f5c5e142a3978e08bc584424b83aa074439c8715049509ee0ea81d10b52186439c87151ab909e6002848c848f028c2898429055a0fcc28a8503065a091a13bc5e30f12091428981ff0216050c66581eb045e32e4158835b02ce29f212dc1d503a21c6c3a0824b98da31a458487dd045e2f1a122c1ff0a26091429f87b10ea207aa122c2450f621d441564245848a08cc117828d0442028c0e985130bc607540e885430496102c03c848b0b920f44662871b0e82126c551424b8a76150c66786fd049609665388a990fba2a6a125c5e30286302a122c1ff199508860e985e303fe144c665820b0f1208841468231045e08cc30587450f62150c122835d06b6069417481ea848b24cc120c143021508861108231045e08cc304895684432c044a4823d04722c1c3ee8ad283a71e242f1820b03fe144c041822103a609042d48245129208f43108b070ce611ea122c1ff0a2608c411989850c4219cc122424183aa07443a0871b130e08c45844221810607fc28985350f620884282874503ce15b411982450c45074e051808303fe178c0ea81d301c60ab411782330482091c1f9840107f60f7419d8188848f188c174806a848b1184239818884831e241ad8bc30ce6090429b82ad07f601ac0918163031d09063c4835b178619cc28987fb14fa158c03c8ba308c2188c196874b055908863a88f8283eb1e242f1820b03fe144c0b9822f0472079c4a28a51160201e43a88ae70a7e1ec20dec5430a82199a0b9c1ff0a26178c1ad81bd14ea05cc09181ea82e70d6c2f1851303fe06f453a8173028d06f60ea81d303a2072c0a181bd1cc21e245de81c1851a042a0dec143159a079c03f831d17362ef429f875102f70584085417386b61e245de828d0a861ec40b387510e9a324c5bb416b891a001424441478bd607140e881d3028d055e33a837f03b20a3c34d8b66828f07546fe411d806a3afa086c4070e7632f2075c5e701cf1cec33140db9456300406989de814317ac65d40998bd6198a04bc7450efa))) (q (q (ReplayFast.packedGroup 6 0xa8c3ad8bc1182206741f5802f00cd039e5ae83b10eb2125c62640a7810602642b6852300b619d40bb40998a6a14cc11d4077973610c45c940458136016c04c80a71a62011403b806900da03040994077803a39b433a80771811011604d81d7005201a403680450172012c12d8385173603462058f1a814f0d6c04c805b014e19d433982c31c6a07ec07182ad0b5216b465585a30c461d443bd852b00da00a412e8e61093a2c6c1498ba6814f016c04c80a706b6026c6048bb706fe0e0c0cb8293146e05bc0688b22814f029c0868675185a10cc60440a792f2259c218895e8133016c04c867501ce029c086ce3503f60ab42d4862300d61d2c295877a814f039c04c867500b6081c2c2862300d60d7405382ef12a1039e04c867501ce00142d540e7813219cc33a800501ce11040868bed0cbe038a086c09b0f8e1efc3dd8b8b17d22fac14b838506fe06441718a81062e2dea073c005013219d433985e100b62f3c1e3873b08420f2c0a18a8d03f6080477b815d032218845be80891726164418082870ba61f6204cc0e70f0e319c054865f0131039e0868065058214fc6de80e6821b026432b80e780b6039c15682dd0215039e60483eb1c1e00bc3ab8c650ef234c46f182e900d9026602d8c0915f60c1c071875b1c1e1de4632405b821a074c101805b01ce026432f853f0ca607b43a882dd02f50266073805b040604340e98c670f0e170c04c80e7021a074c02d878704b22d9c101865702ae0a1416ec143155a1504100415781360ab46f1835b02ae2eda12cc31b06222ab45c185410402042a073c05b0406043407382dd0cbe1e1c0e982e10a8214e455981410286096460542e18cbe1e1c33a81d3000a2fb420082ad078e0f2c0a182011565076e0ed81d70e321cfc63442dd8cea038a10ec787160214fc0b0874d0e8a365c57f85a90b461f4c3e58acd15fa0a5c39c40eb85c60872073c2030b8619d42f0805b021a074c04d800501ce03ac0d9c5c30bc232ec7bd85ad078e157468786f681d72fb46af82eb17d5039e20380050842197c33a810b1bea050c2f080e7089e12a441688610365039e0a1823d1501016e101810d080e1524073865f0a7e194c00283cb0286016c33a87d108a2112c254882d10c203ac0b08df5036707b41c78cca81d7050c28c874502ce2a1202dc2030a9204341f080e70a7e0f2c0a180050ca6196432f809b01d6016c0b085050a321d142028167156e1d5c1b0405b8796050c2ae8287004206cc541844d03d2016c49c41b380ba08040b38507080a337c12a8275078103ae101810d01ce14fc0758161036508f610081ec8367197c66f8d970c36332a075c6530cbe1d443a68d970c36079a073c20301d608242f580e681d7080c08680eb000a112c3ee84510f8a15242a7895d171e06445438143079503ae2a48203036603ac58387870f7a1f042e18b051606198c2938d9b0e4106ce1018549021a026c32b865d047a1e1c16e85410796157468782011dee337c65d86f70366094a16ec23d0f821ef43e487870406043432b85490136399c0a18a77156e2ad4394837f05c60bb40f54259813609640d081a718ee0b4e1bf813284b3026c02d80591cee068c147837f197108f6101810d0cae15242a78421000a0f2c5f88143089a2ae44c2820103222f0c1ad8de2840704340e983e101361e24339820b085214fc2a082c1160e2ae42a48227028606ec0f0410d813608f411d810d0ce6102c105828d185a2ba42a4822703720a1a086c23b047a043433a85e104b2170c65e866505a60b741708b7f05e21bf41018b4b061e2a62178cc2f0f9630c4175c6191975080e2e185e1198a2dfc37a86fd0b322d2c30d8619060230c45cd8759052e11240c8896704060952170c67508a2112c1208087105e37846fa84af1ef50b7611e810d0cea178412c85c304760b4c3d182eb198a19d465d8cdf050a186473c82e118621f4c3ac82dd17350b862a785490fa211443ee82e11ccd0bae0a1820115321f4465d8619153d0b4e3d1879f0b8619d42f08439087a042c0a182ad040224dc662840300b601645208a131cda1dec1698ab085cb050c2e185e101362fa4557804b02ce05740c8812117720d6c65d85a30b6909660868259059d0b864b5819117410b3e33a82ac84b3043433a823b047a1d440b085430a7615840a1827104b210e4534823f19723b7412e8a5e84b3026c54c825914c61f44147837f05c62a7a124ccdf050a032412a410d847a0434616854904760f2c0a18a9b0a86059c28c85070a2e048c0b08e930e0e1014156410d847a09242a4810d021600fc38c823918c5043611d823d021a09242a48afb0caa1cec04d8143155a150c0b385190a0e145c091812102c20b3c2028cbb19be0e7c12a8275050616cc2d3803703b90b3e662871b19be095437e8c62849308ec1e582cf04920b2e2a1816702460ab2124c2cf0e7608f411d82cb0796050c04d8aad086a10ec541893907ae0f6402d82e1156e18642cc8cdf04e229ac12482ac85c31d543ea87cd0c3e29dc55a85ad052e08e402081dc859f1cec11e823b05960f2c0a182cf1ae63a4c0b085190ea21d140b38de30eb62ada167c3cb028608f438382f1059e2ab40b385070a2e1012167c70705e208ec1e5814308760b3c28285070a4e05840b38ab70eae1f343908ab4859f) (ReplayFast.packedGroup 6 0x1cec0f0814307b2147c0418005078a01fc08f81fb00da01a412d80c10316065c53a842f14e1002e04d804500b601fc044846d0bb2002c085817b1dda00dc0bb417b8016026c022808908da016c03f8df50e36042c0a18549000a0f14000817b155e30bc62b8433097225ec10082e482f705d40a180450bb2026c2368a9d086624ec025817787ba3dea0bac5370ada141c0b3416f98762aec2198193130d002e04d8045011211b4073864f041200142ec805b00fe1e1c38c816f028600d41c382710942239c47480011046213461d800b086602020b7c005007e08e461d8433130e012c1ee862682af1c642a4873b000a076c63483dd000208e4676803e81d314d42b6850502c1039e04d804500b601fc07140d58a8605d2044c09b008a016c03f80d50f0e039c0748699041602a40e485d7044e2c2456f8719087e0222074c09b008a016c03f80d501ce194407140a7893e029a073c0450136026439d803281ab039c04d804500b601fc06a80e70136011402d807f01d20e9400e8e4302563dea074c10b0286026c022805b00fe07ec074843f078e020c2ae8287003a01a40368471032e062c12d8a7481d3042c01a81430136011402d807f03f6047c074828702ae01a4036854f032e062c12d8a6e81d3042c0a1809b008a016c03f81fb01ce15240ab8e430a7203a45408ef7004503a6074856d0bc2148c3124157806e01a403684710332062c540411f8216007414380c50a923bb424c811109c21a5c07840e78136011402d807f0b1a163c30985d10b5232ac34c8ca301ce047c00e8287077e12741e3865115b1047e073810b0286016c04d804500fe32ac2d486130b1a047c1df8e93006e12742a483c700d229fc5ee80c10325047e073810b0286026c022805b00fe184c2c78ca30ba21a642d4860f0842193432881b3148e2b740b387590a39039e04d804500b601fc309858f1956328c2e886990b1a1e1c019864d0ca22b7c21f83c70113020c5804033877e0eec78e8033093e050c053407f87d61a6c01783cd0ba20e9202dc0450136016c04c873b00fe1a6c0e481d90bb217446d783bf07763c741d28033093e050c04480831a1e09c41448085167a10d45a14089878e04444e9407f8136011402d80990e7601fc1df83bb1e3a00cc24f8143014e022407387830365029e062878704e203e442788eb0dda1c5476e407f8136011402d80990bc219dc39d83c501ce029c69d85990e2a1ac403f87370e7207843838291093a09c459f407f8f0e305c5fc864f02c22b842a1807f1521029e1e280e70b521c54022860f0b221e1c04d805b013219dc05382390e72008437440a78bc2305c60a864f014d039e04d804500b6026433b873b01121e0c07385910b5a16a4655811f093e343c2a4871b0425047e1e180db1a09039e04d804500b6035604c8ebc8113026c022805b01323af404d804500b6026439d85e101aa02240858143152a19dc309860f0b5a30643ac80e70a6e14f460683c30812152402080370e520772073c143152a32840b340d58216178433b873b0136193c3d18ebd0b22183c2d685a901aa1c141e180db806e31d206ac1431bfe2a4c053c75909050266032846d0311016e022809b00b6019434c8789041607242d185c1044e2b8c29f828d1b7a166435587b080b7016c022873b0c9a02643c38715182e175c39b873903c20a441388b468133011432886450c9a1cec002809b01321a6c2e88cba81333af430981b319462b5202dc04500b6191439d804501363d2c2e88d3a81131a8c6fa85990ba21a6a02dc0450136019434c8789041616a40e485c1044e2b8c29f828d1b7a1afa022c05b013201142a78549014e022469480d501b610fc2268bf712c2039c0328789023e304c739853f051a36f40dd8cc481cf10841e58143151e06440b38917172a146439087c902c2304a06dc08900b603540538bd10f5e16a471a40d785220a2206ac05b014e03540448c01093a0eba06ac099008a02240538447087e256c06a8089014e0264022805b1a522f6c2a4854f08420f2c0a18ecb0322059c5c684fb09e614643e4861117e1035604480a70132011421f84470f12192c5f88143038102260538099008a153c02d8089000a039c06a80db0ef2055c1f5842f026628b40178c1d0752035c2c78b1705ce378a0abc05b0132011405380db0a921c1c24e8c0081b700140448065014e026402285490a9e016c3068bf708760f2c4b08143151e062c06d40e780ca15242a787d50f9a1d6c3ab860d172a303c1b884ef0e420f2c182876513bd035661b842f1821022628980a7013201142a4805b011200145fb840b0e760f2c2c3814305962a3a044c005013201142178447014e25a40538099008a15242a7805b01aa081c310858d03c2050c54d81910112333c27788f481ab029c04c80450a92153c04d835b173a0dfc0c8828f1536050c26240a78132011402d84450fa2112c21c80a717aa00145fd40a780b6026402284450fba112c21c827b00b6026402284450fae1f742258439014e0b8c16740a784f6026c1bf82970526278460180d51621026602d8083013215b429180a701ce19d46a240e7814e020c04c856d0a46016c6a280e70eae126c62640e781ce30041f586b281cf126435940a7810602642b685230a4a016c1ad80a70106055c28980e682af)) (q (ReplayFast.packedGroup 6 0x380c3b381610a76150c082406f8056020c2a7835d01360e141428787177a0324339800b19a601bc082815902c21d4471f8b7680df00ac041854f06ba1e1c5de8673001613bc308810100721d4453a865f043a0c4c5bb404986ba00ac041854f0136011c1c28bb70016334c022826d019201243c38bbd00de042408184ef0c2200e45c587450122113c305406f81061e1c5de8bb717721f2c37187151c062ebc3b384ad02c1012606484b30211011e022809b008e00ac2a7835d01062edc339804900de0a541228bb9177a1f2c0838e030e8a05840fa406f81060a643948787177a012e73c81071da901260e681d903ae026c36e404785260e0c14780c91cf209342cb859101d501162a7835d0056020c04d8675176e0e1414980831c9900ae005809b0a9200ac2038039008a19d40238e5500920a8c0898a0280930114032800b0056101c056821f09cd011e04d800b0056101c022804700960a8c0248c7b0215012e005802b080e01140328f748093002c0158407007217640ec80450cea152404d835d05460e145db404780ca012401c4045801600ac2038039008a011c024c001093e34b2023c0450bc2002c2a4806f00921924044804701d2012c6698d7718ae14ec0b0874d0142157a025c4a118ae14ec3d984be808f01bc02280490c9e002c015840700721764025804707b9012e0228f7a8093011403f80450bc200ac20380990b8619ac005803900de17641e285491a5a127c05380491bea012c4bd843304263dea025c04b011e0f745578cab063616643818b688093011400586d10056101c01c806f0bb215b413b85251ef60f74024804b00cd029e0548df4813300ac203854900161e1c63482a31a5a14c42b682770a02149460b84bf147e05bc1ef81190a5e10340a28853110901be02285e10056101c11080450bc200ac0448099048e14d4037856d0a460ec424b8c4b0862300a04cc089008a002c04c853b1a5902662a480990143126c6244099808a16a46fa81610e8a1d346664089808a01fe38d87191be901be2b6827700fd0116005802b080e152404d87890ce60264022806f0b922a8436880a10f6214142b680c70e360222050c00b005619cc04d84070132011403786d10f1215241608c6d0ada09dc38d807f8a4631ca037c7890e320a346364045801600ac01d809b080e026401c85490002127c7768aa1051a39441608291054639a2015c04500ca00aa022c045018201fc005803b084a08e4050402b808a030403f8549013619cc146806f014231a4636800503a61a645f981c903b20f1c015406f808a0a34339807f014e1524005809b01ae1a6403782c118721dc4211856c81af19cc00585c10bae176c4ac82c1187213ac29c827680df011414680a70b521524005809b09821a642ca85970582256411b861c808b030403f80a7001600ec04d810b0d462a84368806f1dda15b413b8523008a035c39e80010df632bc339869909d5035e01d80650cea1a6c212823918690306053800b0e261c6435186d100de15b4291873d00ca13c2037c00b014e1a8c2e4806f084a01945b0408980ca0304160406f80161b442e4807f014e152404d803918660f140378089018336f4662407f814e002c01d854901361e243c38425195e08e436883c500fe1efc3dc80c100de02246fa40c18d4615b42918c37008a1a6c39e407f985e09dc6fa8bf90cea01fc61a40a7801600ec38d80a70f12109411c80d6814f1c6c005803b014e042c77680c1000a000406bc49b183d030600586d11542172438d8549013632bc06080c70df635f416040c78ce6019404d8c6918c61c046de86990ba21662060c67300ca002c01c871b0136074c2b685050f6213ac34c85d70153126c62940a78e361524005809b0e6e028421280050ce60a345f98c6d18d20f1c34c81d30392076401540a18a9230bc0748c3a811319d434d8be7000a30b2037c6a30a9200142ec8c2d075a19d433985e0808b1a8c2d2871f199900ce08381608017011404d800b085600cc037869b0d323af2037c04500de002c01985c9013610ac0e480890c8a32ea044c04500de002c1f080890066042c0a1809b0f12082c106822714b102266ab864c80df00cc2e480450136002c2158099014100ce022809b001610ac044873b1be200cc327874d02c235cc2ec869b1a4900ce04485eb0e76011404d800b08560d8c00580450f0e022403780a704e21cec2f5866b0432026c2158df100662dcc1448d3b04860764595869b00b70974736403381121cec2f5806f0cd60864022800b0f0e029c02d80a904e2050c104809b085637c434e83e90bae1a6c30b803303d60f14383829b065221ac6f088930dd615e45ff40a984e21e1c2a4871916d6035c63440a78e760f2c72d84bb1e3a09dc2ec815680df011404d800b0856022439d8df10bd61e1c1f081d3000a1084328806f007e0f2c2a4871917da31a41e3873707fe00bc063406f8f0e050c138823d14da34ec38a8abb0bae01ba044c7870016011404d80650d32082c04c80a90c2a07242eb81d3044e2c2458087cd1615016e0a18787010609dc0ba84a10a622aaa005c11f0f0e016c044800b01360114236873b03c2050c1ec851f01ce193c002807f03f6030405385c48183026c036806904b603040c5819714f9047e02d808900161c1c04d804508da) (ReplayFast.packedGroup 6 0x2f40d44071813201143c3800b179229ec5e2807101aa03ec07680bd035203fc2088e7681431d6c3c38b39012e2cda019c099008a1e1c015809b04da09c403f80c901261aa43ad837f04aa0944159809f00662f1a04fc6cf01da2f2204cc7130e321aa40444095810604ec0a080bd034d024e354825f04e639e2048c49f09e9022602287870056002c1e88089011e0f2c28f86bd04e2127c1a980c51dde21aa047c787041601244688871064e0af413880c88113020c0a184b109f10116005802b008a1a7c044404b8eae1c543c3866f00960122044c41700720f141e883c9093212bc38881ce808b011400580b10f0e00ac0448271082e0abc64d8039027608241e883271d020e1a044c6a905361e1c005809b01920954129827304c638fc3ad837f051a19bc5e48bc30d9e1fb43498bc70bb21c6427d4045801602c4015804510da228c64d8209043e01262dd8f12808b002c05881c50f0e0c84192826d04e204ec6698e28805739b4024800b01620114015878707f6026c0fd80e3042e043404a80690cda1a1400f802d0052022438a869f0eb209742d08da081131aa440f825102b61b72024cd690091012e0b287e0809300ac025826d04e20124044808d8b2e0e32044c0c91972095203fc2710d523d82024c02b00920a34025827104da06c40228787013601fc3548e7904be0dfc569822703762d8203fc02b008a06c4025826d04e2012403f85bb0f0e002c1fd808d14ce022467d815f071216840138c9c811b1e1c43688e7064a3cd409d889e8113228c72e857e80ff166c2c685910b5239e412b8ed700df127c72d4049801619ec20a80488097002c1fd804b00de178433d810d071901be022802b0f0e026c14680e30a26089c0e381b716720dfc1c6404b808a00ac3c381b1064221b4411800b07f6028c05e8141010e05c4025828d0ff60ab471a815d0246058c2c684bb1cb5012e00580a3008a00ac3c381b1064221b441180bd0282021c0b8840700931784015800b07f60ab40fd838d056638d419680931b310116005835d017a0122015c10b055a0acc289838d03f601bc015800b009602f40a0835d07f6057403f8789008901fe289800b0cf6188c196852b070101be015800b009602f404d83850706071c0374077806a042a037c20707f60ab407182e31ce619ec311404b805606c4120800b00de19ec2f085c300920fec20a8d4d090e12243c183d10a8e012c6fa871b1c0e154c47b87e280df0124015878900de082c00e810b1c860a1c01a804b018a127c0888ef310d501be00583fb1c710156033812700a1012e6b483248057002c1fd80b1005607ec04a402b8016105c015404980160fec1ae835b0b0900ae13281b10f12002c05883fb013600e41e2802b0cda1764024813b055a07ec0718217053601ac034825b005a00a4025832503ba15ec4358de1091e12bc396404b878a0c9469e886b0af2378424783d08093002c05883fb1e7638e2022c10f025227444cb898d0a86046c072402b80160fec65280b1008a16141ad802a808b002c1fd8ca504ca1e24058835d021a020c05883fb040e126405b806b0c4602fc1778bac8057020c0588c95022212644e4819503363cec033400b8056002c0228454808f0b4c0d04031806209840da4045808a00ac0058055001600ec0158083013609c4023804900ca19d46968425195e12ac11c8e5500dd0126023827100961e1c0158083013619cc1468b6b16e21a6423685d716762dcc21f87cd168e18545ba404784e2011c3c3809b051207240db81bf00ee01243398699051a144c241835b13e901260058959093e1e1c0158049195d01de015800b12b212ac04d80650d36109433286670bce0582023c0450056020c005809b03b2011c03286750d3600ec69683cb084a12ac138823900de0a3c056809f04b606a2037c78716e22d9c5b681610f9a1d145b7404783b2002c01d8047052201bc212823880df1e1c022802b0016026c3398699051a2dc413880558962237a023c1d90f0e00ac041809b008e012c3398699051a1f0c5e1404b8f0e00ac0058d2d079632bc24f827100930f143838edd0e2a1bb44738a67095d011e0ec80450056002c1b88293051e011c69683cb1c7e12ac138804902c21d143a882230e2a2cba024cd2d093e109439d85871cf63b72023c7870056026c3398699051a2dc463682710dc612c462e40458056020c005809b0a9e011403b81d90d36011c1498383052e0a3c22a80490e2a16a43b9826680931e1c02a804b18d1011e00580490136011403b81d90d36011c2a7835d0056020c0374077808e01142a7835d0056020c005809b070a012401c8e5500df00ec22a8d2d04721e1c2558bb9177a058438a85548093153c015808306ba011c022800b084e19343288bbd01a61e1c18c8315063a2ccc5bb823514e9011e022854f06ba00ac041800b01361e2434c81d9070a2ef41468454808b153c0158083008e01bc339802b0106153c023809b00920e1414b80550706011400585e1040e092c38a845480df043c5014055821e2812024c047027e153c1ae802b0106002c5db8a750ce60124048827912a1012609f8a75176e01dc5cd843d12a20154046808f004606f46ef40478056020c2a7835d0136011c1c2804916660a143c38bbd01922edc0058cd3008a01bc5dc87cb0e2a)))) (q (q (q (ReplayFast.packedGroup 6 0xd6c025803309322eac4a68b971c9601e4124816714e50186005802b011e02f403080950351025e24c875b0a32141c3be8baa812b002c015808f00c202f4008803301360dfc1498297051e068404a81210246093204ac1730f4614f433f40618056023c008800b07ce00cc04d8135025a01841bf8293052e0a3c02480950a361ab4386849304a102562e187a319be1c22024c5c30d560122030c02b0eb60d6c0308bbb139e13545d540618056023c0968135002200cc725877d1cee142c124816700c1023e3ad835b013605042a683830252023c5dd8a2114ea14ac0c2408f8252026c1c180950702289429b808e812b3e2c292850d0ae1023e29185708113007c0334071805600bc71d835b001609746778757024e0b6c022886311ae3b1a025c01100161052024c79f0e11004601980110056177c337804b0092082c7898ded00e2101c00588cf19d2323c00286a501121c842cf8413050e343c320801d02aa0e32044c59f02163a641688d3080e30124015804b04163c4c4648849006601dc008800b0136042c0ea81430222031407780f11dda2f5c020803719c60f4c40f404b801600ac33780330136042c038845480930044015866f0066002c04d810b0092012c038c4171e0e0f241e98693022212644f9404b80660044024810b005619bc005809b00e2101c0448041044e023c34983d317ae0444025408f8286082c3c48a53160e150c74b81668097026c0448041044e0074019810b0286082c03b8011009215e4015800b011e1a9401380c5093203c4425884714ce22fc41d839900a20fa4025812700da02f46c88d30811f19bc1e983b30d262bda044c071080e00cc085814300ee004402485b70af233f477683bf078a01fe0888027018a12647c380f080e300cc0858143041601dc0088049005619bc3c4857f0ace232446788c70146212467488bb0116004c0258eed1dc5012e2bc8011005600740108e7f1ecd012600580830e42011e1e88d0f09f10046015866f0f1200cc00587570b3a00441ad804b118e37b445d88f70fc21c4c38d8049008e104c22a82871a1e00743208268809300441ad802b0cde1e243ab804b1bda23dc3f0871b119e33a4019800b0092323c20381d4809301c401580110096231c45d8b5507d22184464883d00920d6c2ce87570066002c0aa806b004a049c12e804501c20b6466f80c5192501c601580110096231c45d8b5507d22184024835b0eae002c104820b03ca02c414d806b024e18b2025c04900220d6c015859d0eae19bc3c4800b00e23c4c0258b4f0412082c1e28407016202740f2801d1ac60a6c73f8069024e22f446188bf07d20fdc6f0886511fa0e4416c86bb0fc101c6015866f0f12002c0384049802200ac2ce866f0f12002c0f78d79117237b40248071808e105c2038eba809300441ad802b0cde1e243ab859d03de35e445f88fd0fc21c6c45c88bd1bc237b4005804b078a12bc1ed40119a6201fc015801100923c4c10486d28093101c01587570cde1e24019800b118e37b445d88f716aa0fa402487e10e360752008c07f00221e24015800b169e233c4638ce91176323c038407f802200ac33787890066002c0858047080e105c0a18d310ace028c75d802b118e22ec038ccc916a9011e2c0802b0bbe00cc00581d50936073c02388d903de22fc768404780561d5c33787891aa21c6c0e783e910f6012447c87e0802300ac012802f093a011c1f4801d0eae19bc3c480331a620124008887711f21f8438d8286802300bc24e801d00561674019800b095e0f1403885b70b02042c1438d4b002203140888eed039e050c78140719a6200ac012802f093a011c1f4801f0066002c04d804b119220f466f8cb903ee092412a81b711aa01ac11380b080971e247898b4f04161b62024c00b06ba096c74e40478b3a3b7c5aa40338056002c3c3803306ba0d6c02385bb051a177c024804b005e01c41c4859f093a1c5434f87570d82234c4578cb91211012e05e88988093011c2dd803306b600ac1818301009223244498557009601c600f8f66809700cc005835d017a0d6c44c40478cfa00ca022c49d0936191a019c02b008a00cc38a869f0eae1674025804704120c1c45885eb053607a40f7825d0d863abc16b404780560114019804b008e09c41e5802b008a00cc02587570e2a026c39b84df0ef209745e28eff1651011e01580450066012c34f87150f0e002c0238143064e21ac4498e470dda0e1c2db849f082a0f441dd404780560114019804b0b3a1d5c34f87150f0e002c02388e111d621ec43886c10d86095c0648e63093612742c88606808f1c5402383ca8097082c0254033808a1e1c01580990d5201c4019820b0cde023c02481431bda032447b8cf11ecd01c63548787013609b4138807f1cf20324049875b06fe095404f8bc7012e2f12019c033013201143c3802b0016026c02388eb1c3221c447b8353027605040a180bd0126137c3ad837f0fc6151c0d340478f0e1bb41c3849f0ac100ce04180450016026c0198071027605040a180bd0126011a038c0330d520114015809b011e137c1bf8731011100ce354800b008a00ac04a808f09be0114019802b0d52002c04a808f0f0e020c04c875b014201c404b8a7d178e1b3c58780a70efa392c28585191b6e059c06440a7810613fc283852b02c6) (ReplayFast.packedGroup 6 0x142098dc5004600a404a8227158e017c1ac8141064e21b445181490a26026412e806e812b09b43c6820b01c605244648893012a396c0f0849f0dda1bbc56f84dd136902562c985c110e9010e04a800b008615ac05e800d05021e3410580c9007e00142098023005200b402f82270dba25243468e0102d2079202fc56b017a0dec34781a900be123204ac00b008615ac05e800d04e60a04064803f004600a401687b703ba0dec34780878352017c2444043801a09b43c6820b011e0d640a0832710da21bc4118859010e11ac2038115007b0f4474440138466089a006c0c901a6003408387b4801b010c064800b011e003412e80130a2607ec0378cab1b8a1004310803d0d12089a037c49d0b421a7c3c685bb0416002c04a840b01361d54037887911a612bc26583c701d501be3c685bb1bda3864318858d03c201bc693409b893a168401386c91d66234c46c8ded14ce15fc22084ae812b1a7c34383fb1eaa18843aa858d0d92078403780e911a5004e047825d0f1a16ec06480650bbe1674022803f1b8a0e2448d809a801b010c3c6820b0016023c06486a904aa094414d81df03c6095c04c80650bbe025401f8dc50046167c0068407014e15ac05e8013119236a43368f7109120f4402f8499145d029e2ef878d0b76082c1ac8141192e34f4434886105b217d416a40139bc2009c064856b017a320424c848f07320f1474f400d804e00fc10580c902922324467883d19d2320408184990276038400680130115026600585a90ed2187c34483371a7502560478129024e032435482550562010c0ef80d3001601942b58cef017a009c2cf806b1ac60fa41f783f9013212641cc88791bda052420380950a3612dc08440958976025204cc0cb0206053c28d40438f1a082c04780c9013202d40a780a700862014579409b8d3e1d74022858b0135029e70080a68087026404780b50f1a082c5648a1704de063c0c6818b16022b4c4a489b506ae010c10580e300ca02ac41b8851022e135457940b58f1a082c09480b50a1a146408d87b5142d02d6094816309fe150c09c8a16814f095435887b4813300fc714408f8216035404780b5011e035404c810d10f237b4053811f02920f4408c411f811e0f2a053c08f014d043604780a7021a0114047811f079504860518087028202f208fc0d5021a167434f808f10120264064878d0416177c08f8389004e12bc1cc83c507d2046432188c9119e2274698883d0baa33a412b8019191e3964070411f81aa177c04c820b0f1a32e4086869f011e20241ed81190c86232444983db0f1a202404180c903c212c42ca825504da370c3754119880e3a22086c08f0192098c79f800b0e5604163b68222811f32e40474101804e167c1cb40e99c32349a047c0c901d2002c0738db501aa1674047806f1bc6137c2cb85bb1db1023e38b869f0b2a16dc39d825504a61e341368257011e1baa07fc1150a96138a076c3c91de903a60468f5081ab032407680e90c4e009c24c80ff0b2a164434e86a900de168406a827d135e353c36383c5078e234c04b8e190b763ac476640d581d2165c2c886a9040e002c65885a11b9618942dd8e2d07d2035207fc0ed0c4e126401380e901923d44005851302020fa408280ff0cf2081c6e5824b0b361a7c1cc8a6711b21b1c12b8466820b04041f485131ea2002c65880ed0c4e12640138099093e01bc2b0858d0f1a082c103861f0cda1a1c1e3840b1bde0e4a080c5131ea2002c65880ed0c4e1264064810101fe01bc2c68d7e82033d440058cb10cf2351207fc5bb1c1503ee1fa8cab07920e82076c099079607842c685930b2a3d440058cb9040e07e40f38689066d029e0538f5081d716340f040999cda02640328f7681cf126407340b580ca0f2a04cc0c91c5602642038039016a0f22073c49b1ed902d604c840701ce39b4075800b016a00e41e280270932167c1cb8877112e13943898717068103ae24f89590b260e32074c7130e2e1aa415340b5822a02d2073c099080e039a072ccb1040e3d5204cc0e50796039404c8e410016334c6bb80b5022a03ac07440b586ee02d40a5818281d30324354826304a603a4720800b0eda336420c89e513d227ac080899b01da271c16f89a90bea3d52076c309061a26b44f6865b0caa21f424c89e281d70f1424d871709ca02de44d8a67016d03a63548f5e81cf0f4401c40e58b7603247b38e6d0d3e16742ef841700720f141e883c909360e2425789151b19035e0ff820481ab35041cc40d38d6222d2063c25d093a0382060c3890b42127407088391052205c46e85890d9102fe660873b093e0efc1e2807f07a102de25783c8815302640a1803504e203e424f86bc814f16540f040a1810635bc07c409f810636b204dc8d90d91026620c8038812f105478e4095829e1512047ceb50d8d01863518061199901e60ad810a80e3170c6f8406189321c82025c02700720f1424c811115420abc1cb849f02763a3c43c40498eea14b2019c3c90d4900ae1fb89c4802309840ee400b801600cc02581d50022137c008800b134e00ac3ad80110066002c04d808f00c2158c038849900f20dfc1498297051e01243be82230e36314203cc07106b600ac04b807880e300ac04780110bd600cc65b800b07ee02f403885ae80f300ac047800b00c2156c2b180bd0eb6)) (q (ReplayFast.packedGroup 6 0xe400587a50f0605b405e835f0fc21f94389854d008d01562cf810b0072002c3d2866f00ca1e0c698875b1af222e445e88bf1bda378441e88fd0afe101c03981d5078a123c02a80bd0a9a0d7c3f240d38106127467340cb817a1232048c083012203e205ac3e90cda05aa03cc03d075d00e63cb879b0f06172401c8d0f0e4611a408584550286082c687808309f20f141e8870700ca017443384ae8073042c2e487970f321e6c3c1811100722a84721820b00ee050c03c8cdf016a09b44208dff0936267205ac1110286082c062888d1096211c4248823107621ac1938329016a037c06c82bb01cd02d6001802719e6022a03cc0210286031412b8ce3111a21244358329053613b201cc7970f361c040658039016a034c032807881a7126401383c502160444062805d095e375c441887704ba20a444b8cb102fe27da05ac08f00ca32ac2e4857c8073032c38085c9007202d40698cab0af9032e3828701093e042c08880c50f2e1e6c074884b108e208c41d80cb01aa035c1dc812b0056371206bc0770416042c08880c50b920efc0c4801d00ca0b1406b80df01ba000c0938ee7007a019a06bc0211b3903561d9803d1511032e3cd810b018a044407488471076212c533814300ee034c06583c500fe12bc2cf805c81a7042c06285c9004e1e5c3cc879b0f06101c00280d50932044406b849f0df603b406f80ef01d2034c4258065078e299c07540ef893202d402f805d04ba2f7c65886b917c103b60858111018a172441c883f1a5e299c07480b500be03ae257805c81d301dc0e140d78216044424c80c5004e2a8472180770286035c06f88391a5e03bc1368cdf1bfe267206bc01d0286082c062825719c636ec446812710962124411886b08ba0c9c05182c71085034e3cd87970416032c20380d301ab020c6878f6281a7042c0a180c5004e01dc3c184990222014406f812704ae034c721801d19c603bc4258849104621ac090832706520adc42140d38216044424c8143018a17240138077093e1c0438280f11096299c411812113f20e641f4808904a1032e08580c50b92009c1dd83bf1d261c043828021093204446ce80de804b0094013803d0749032613f87928187030c79c40c1810618142ff83e90cda31fa05ac03b195e01946a540af811e02ae0328cae814f020c7b54099871208c44154093882a198202ec05d0016385a02ecedd00ba239c00587130e561c743c6800d04e21284376405d80161da42d4821b1dba228c005800d0d5201742508b610126056c04c862a8137031442688211ba603d204cc00b0ed216a4000815f0c61024e006805d094209c43c6814304160ab414d811101ed0176354805c811f105c0f8406f87de01941f9403d87ee019420040238b861e5c384400d801a00f46b3805f00461264669808f021601bc796811506b2021c049809906fa272204cc20f015e0272043c25d0e2e1a7c6a7406f801a00f46b3805f0046042c212878d082e01940028499055a00fc5f1405f878a0f1c0c0405d80161c746fc403d8796020c00684b107fa002c01e80051ed6003401e841700ca023c25883fd00de0d64085878d03c21654064825d0bc61314139805f06fa094c01f8b0e807b0ae4047800d09620ff40378359001607842e585c10b2616340858cd3019200e401e83c507b2019402e808702110176041872b0ed2017440f8c791e29021e136878d095e21e470380d71d5101be00688de80bf08fc15a81ab1cd501762d48ec880871cac288403f8a7e3802011c00d1c8100662dd863d0c8619b43c28022801f0f141e385aa801b003c0068b5a801f003404780c9007e01742ef8043055621141248db70e1e165c34e86a90b761d742ce805f0712009c4578019001e005406081eb024e04a477c814d017a067a02fc00d108a164401f80ec808700fc04788d300be1a743548cdf008609743ae859d0d861c4c38b808307b613ea02fc00d108901760068b588087167c354809519bd00fe032800d011e00fc08583cb17b21c643ad877909361cdc628403f801a2f64032803f02160f2c6bb800d0f3a09f4047875d0b3a1a7c24d87170d82236c41380ff06de3b02016c5af00bd008e2b5816a801b010c0068edd0086024c354802d001a032401f8147010e008c2d885a500520774730805c808700b4085808f01921a7c02187170936026414588d914ce15a403740998216010c38b869f011e0974016800d0016178433c809911b2299c31383c7095d026624d86c704521b142d0822a812f002c164409584ba1a7c02288ec805b0034016809701261aa4006800b19b200142f580870b1a19941ea8ea2810f003402fc73b1be100b6016810b001a023c064825d0d3e01143ae859d0d922364533805f00df00fc6e2405f8b3a0e240138c9d012d00b6085800d0016023c1fd837904ba1a7c0168cab00861c5c6a783c5012d010e00683ca805b002c1fd8cd91c690036085808f01920034140802d00ca144c07181fb013239cc12e806f19223712016c05f001a09cc140820b0016023c064803f007a008c014802d0f6e0774021837b045e050405a81151325010e005800d04e60a04064803f004600a4016805f0f6e0774347803d0086028c04a856b010d02560648dc50932023c1ac81151391017e0068273050209b43c6820b0016023c0648407007e) (ReplayFast.packedGroup 6 0x19c65c876d1a620bea033c00d04e2002c03582c7057e02f42b58323090a1e3420a4057801a00d42508111018a00fc033869f0e2e167424d809b053e023413680f5108e34bc427887b112a23ac36381cf0d82138c3b7825706d21b1464f85470b760bd402b8063082a1212046c067007e026c046802b1dea16447a3408d801a00fc033809b0b3a0a7c24d87170d3e044401380cb04ae0234127409b801a126c2ce87170d3e1284088825d012a032c46d8027013600ac77a826d0b2217c2033c00d007e00d42508111018a1a9424c80270b3e019c3548263053e3cfc127801f04da03d46c9884b024e299c1cc83e90a1d019e006803f0d4a167c0138499006a128408880c51b2202f45ac82ab018e03d46c9884b108e049c533883b0732037c1f48db900cd031e00686a50942364401f859f00e6177c2038413001a09b435480bd004e126408880c5055603641278021019e095c25f80df11ea20e441f85931bda299c0f683990412031a065c00d018a032c06f40dd8d122032063c3e9003101de24f826d00f5016e1a38335034d004e2ce8012807f004c02e8b5a80272d6c156829b01c60824009805b0a26002c006838d04ba00fc1328679018e01dc2d0849d004e12bc1cc83c7085a110421f808305ba30b2063c0350286002c33c8271018a1a7c43c8a671a5e381c46c888d01f20ca418f873b0222127c3c183551e3e020c1958811000a1d5408a403f8a260e3412e8013001a09c406281fb055a1a7c02d878d01ba168424e803f10f2220c5338e07105223647548d81018d037600581fb0026144c65584010b5638d43128a890e0e1fe43f583b30e2e128462f403f8b42127401384af07320f141e3843f0312020c01f8b6b047e2c9203bccab080238d2030c107022e1baa009c0dd00ee00345ad800b0e46004c03040e59a1e172466f80d300da002c39140dd80b6003c00680c502221724289838d116e20c203bc10b08aa044406285c900b639b4418825d078e375a030c5c30036016c2898cdf1ef6395c03780610016050c78f80051ca60ab41c6823f0402097452d401380b6337c00980610b422d6c0a180770b9201b424f807f1a1d01861e385c91a1e01b2009c2ad01c632ac20085ab138a371471a81b900260cf41d98060819720a446e86c680b7016c5ad408784aa0cc41a281a680b7032c1e8805b00ba03ec06e83c5010d032e06580dd80160392065c00d00b609c406e80fb00161a1c02e8027093a09746d9856b07f6032a02dc05b1c86007408c83c91d4d046628980dd0016006c049805b1c86010408c8cb900ba144c06e800b0036024c02d8e430082127401380210b92042c343825d03f6332c1138e73045e072c0e8826b19c236cc2b5881105d605aa08cc1eb158e07b202dc0dd0216050c03b85c900ba127c6878cdf106227e4013807f078a03b402d8152822f1c4c27b41158b421b0c3648713092e13da05fc415017d044e03586da821b019435a40958b3a0252084cee70161031e01380c6820f12446874103821e3dfa07fc0651ee103de788877281df00d447740eb9e4e02c2073c5bb114d0266032809881271cec04940dd82b6003206cc271077900fe01f801a81a3101c06840d7835e0c1a06accdf0e15034e00d86ae80f7006c6824075803634e2037c01b0e1101b600d8d7a80c3006c33f40478b9220c201cc0c91bad006e01c800b0f4a006c032806c8037011c01c800b0f4a015400d847708ca01ca02ac46308ea01ca00dc03900161e9402383fb0cde0fe43d0801b00aa01bc03086690eb61df461b807b130501be01c800b0f4a011c1fc806f0f4e1e846ac4061808e0fec00d81d501a600e400587a507f211f403787a70f4201d40308e4280eb002c039866f00e9034e01c800b0f4a011c01e83e90d3a1a8c24b8d5080c300e400587a5008e0fec33783f908fa01bc3d387a10df612d428d80610eb61df46328c4d09a631aa03ac3b3092a146c030875b0efa31946a18c5a80c3002c150812f02621534092834915f5006e01c800b00aa101c01c800b0f4a011c01e83fb0b3e19bc1fc847d07d21e843c180770216034c440801b00060e6403a857f118e22ec5aa8d850eaa1d6c030858f02f901d6337800b0cd201d43ad877d1305034e337800b1182233c6c2857f0eb619a200dc59f0cde002c3c18ce901a619a43ad877d1242006a069c66f001615fc04588c7027604f445d8d850eb60bfa023c0390016011c036c0e306860ab2035c129119901a62ee817c808f00e400587a500ca38dc01c800b0f4a019402a810b0cde011c03480a302da02f403581d5050e33dc00e806d01a60d7c116832f06720792069c04700d200e400587a50216019402a80a302da02f40358287003a01b409381d5080e343c1e880270cd2034c4668d0d1df901ae09e866f00161e0c2a6811300d619a44d88349134101ae3ad835f0fca34640c34069808e167c01c800b0f4a01940358069024e00e4005805500ee042c3d387a10f4a00741438e431dda03140288e99096a20fc6978a6711de123c09a812d078a146c2078072808f07bc0234055882e02c464d8349055d011e2cf810b0072002c3d2866f00ca0154334875b1af207cc45e88bf107a23f402380d500fb009c06281110932037c66f807c81ab00e400587a500ca020c1e88d0f091a1a4c39384f8808f))) (q (q (ReplayFast.packedGroup 6 0x2c01a800f018a015405484151096013473a4055801a001c01f80530052234c04a80d70d3e050c01a800f0106177c016882f119204240458da9080e3ba2029c0070016003c164404f801a050c01a8ee4809b208c0844049801a01160a18035018a0282016c00d000e1e342dd8271001e224c0304029801a00fc0038271018a34bc6d580a9001a177c1058143006a37b468981491b52020420380a301fd00963ae825d004e12741f58eb2803300340628389004e360c70a400780a6001a009c065007d002600783d0800f2d64006800f07a2001c03481af0032011403984070b761a7c01a801302fa34c42c78607004a0e24004813d00520da405988391a260b344574029802600fc34f87570e2a377415286c08013003c0be85971a6232fc04180bd02660d9c0d28d71068a3d1a003c073080e0064022825d0b761a7c0078083007e004c2ef809511a6236c6f688211bba00a40048007115d00a600680c501c201ac09380bd1a69007604f86c280332d6400783d100e6103c2098049007e003c1e886370b3e006400e88c7117636243c0401d801a00640078637007e0aac1e880730826103c2038027006a3774395801d021e04f409484f7093e129c033401d80b2015200cc00d001e18dc01f859f0bbe1aa400e804d009e00541e880730826103c04183e900c6006446488c7109222ec6c780bd02d631f4016872b06de1a3434780290bfe1d544078795016e0aac007808300b60952016c2ab001e020c6bc8e7f03de007c04381e48033003400783d100e6104c00e8015009e013403183e90c6e00fc155840f080e16ec01380351bba00b400c872b109622fc04684a700ae043c09e812900cf32cc12b8db7044603343b58e2e80af01cc2038ddd0e5616ec02b863680c7003401f800f0c6e0fb41f483890b3e177c15585bb010612942518059119237b442485d511ee1a8437386e50dbe228427e8dab1152217c05e8551053a05ac63e8b87170a1fbc3ad87de80b3127c007803f00e6101c02c401d801e0f440398413081e0074024cf3f009217b40be40498106356409b83f900910076006800f07a201cc209840f0c6e00fc2cf8027071200d406286a9003a018c46488c71092224c40e88bb1b1e162405e80a70f01018e006809b018a003c31b8027007e0aac3548073080e00d46ee872b00aa043c09e8d8f0252212c42388231076019a02ac00f00e6101c01f8ddd0e560aac35485df0b76020c05e836f01820fe402a88130f061e543218d59041209540f2834700c60692060c073080e00fc6ee82ab0bbe003c31b859f010600640b58c7d10961a3434788bf0052180204dc00d018a003c31b8389004e00fc35485df0b76167c01a808307d2026c46488c71092224c40e88bb1b1e162405e816b18fa029c395836f0d1a1a3c01485ff0eaa203c3c187950de6036405bc089026a3562014c2ab0d5207bc71d81e5003e00a410a80af903e094a053c00d0b761e1473f86f3003e036204dc00d07d203140078637004e00fc15586a900e6101c2dd80351bba00b439580191096211c41188bf1076015c087813d0252019e0458f43041234da00cc00d00e6101c01f8ddd0bbe16ec01a800f018a363c05e836f003231f410486390f063c1200ec00f0c6e00fc1e88073080e167c00e80670eb61f9c6ee4067893e003c053401d87d2127c007863707a200fc2cf806711720aac04688cf19d200746bc80a6803b00340f781eb03ca164c10488f501d6007471d408d80e6101c007805880cf127c0398407007e003c6f680599bba029a02bc073080e177c2cf8083017a0dbc63e80c10c721d541d5402d8bbe07bc2fb81ad03c9003e0068111094200b402b871700b209c4033800f00ca08c470f80a511290166006805709361c5c34f802d0942019c007859d00ca08c470f889b112e299c43d803b0ad20a2c36386c106662a2414f825700b2327a007c00d00ce00b402b87170942003c70f889b14ce12bc0464067805a026c1e2805f015e019a04dc00d00ae1c5c01684a11c3e226c53384af011d019e1e2805f0b55015e006805700ba026c0168065046204442508271014a21e470a8066814b087c052409b801a015c02e8271005a026c04740a5801a34bc079803b084a10da02bc057014a02dc0328eb6816f015c67240a580ae00fc354829f04c63cfc127802b04da026e006802d016212840888499004e105c02f859f072e21e41578d2f027603ca02bc02d00ae00fc0328ea4811b10043974057805a1aa401f808f005a1264013841700be167c1cb88831052044c7ad405182a23caa016c00d09420444062805100ae09c4446884b108e213c533887b11d600b434f871709361dbc073857904221b1a016c6a900ba0194052802c80a7014c01f40678b5e1cec3548df080af00fc028805380ca2d62028c00d006a128402883c500ae014c0a1805d0792167c03f4057801a01441e284a10e2e02dc70f4053801a01441e2803509420444062803f00a603d44258a67079212640804053807e1aa41368051078a0f240068111018a1264013859f072e0aac4418053049d014600684a10222031402b8271111a211c427887b11d600fc028869f012a039c26f4051801a015c1388111018a2234425803f109221ac423883b14ce050c00586a50932009c2cf805101be0e64093825707d2) (ReplayFast.packedGroup 5 0x3bb406d807a803f000c0068011002a00642e185eb10fa006c3ae8143047a22c441289a4803b001c00a800b003217ac049401b8006004400c8f7a8023000c008801909e200fa008c017000e00340018015028600d401f859f0032002c2f58093078e01fc008849f09d1006600b8019002200fc03283c900f100460068003022209740628015004e16846eb8153078a03b401f84cd0eba004200cc00301ca005402e80650066005402e85df00ca000c006801500ba167c005871d0d46172403a806d04da127c00c80b1082e012a00cc003001a1264013801500ba167c08880c5001603a46c8884b1a5e02f42b58a6705a202d41cc401596b2000c072803f00ca0054047800d002a00fc032859f0932017c0138397110620a4035803b082e014200ac00319be09fc01f8065003203242ce875d002a0fdc4e285f0802b009c00a4019807e01940198003001a337c13f803f00ca03142cf82ab00fa095441c883f0b92008400f8d2f117e01d477680ef017a39fa00bc00301c90046006849b0022054a00ac003001a337c2e480e500de126c0a9871300233e5c365400f80060aac06a40078036000e0068003001e00fc008800707a21c1c00280651a5a026443c849f007609c410f80a5013a043c0564011807e001c001800f07a21c1c00280650132167c1f582251bc23bac45e8cdd1a121802004c0ab0301001e0038003015600fa003c1810007003400780c5000e09c40088003007e00541e2800900ca1c1c2cf83eb072a137c43c8d2f002e1a7c0124017801a050c00580350e56024200ac03f002a01940078565000e025c34f8017108e21ec26f825d0eba007200bc00d001e001c1388044802b003401f8007018a006400a80a909be211c43d8094802b003400c869f002200fc2b28017002a001c13885bb0416177c016858b1192212c6d481491b56101c05e80fe8033003401f800f0aca001c0a18271001600d406285cf0d521cac027884b1092228c41188bf10d6006420a8cd9017e1cec0a385eb1be203f47678021006e169414d80ae80330034005872b0aca050c13880830f1a082c2ef8da902920c9c336810d080e0d5440a83e9091603dc1ac80bc80230034003814304e2002c01a800f00220f140048707007e01940428019093e162426f802500850046006802900a61a7c01f800704e2003c02480d70022212c53388230ad205e408e4011801a019439d8007028609c40058035001e020c062888d1b5603e4027813306ee127c39a87330346040c66083bb0a82080405c80bb1a62010400882f28093159412e875d0092211c43d801c80530034003803f00a600a4469809501ae)) (q (ReplayFast.packedGroup 4 0x7f400d80110061003600c8005802e000c0068013001e044400483c5000a12bc66f887910ee34bc44b85c9154200ec24f8e1f0e2601bc13680f3027604fc79540098026000c00a8009008d006e63a837501b90056009800308aa005c009800d00be125c08889d48017002c007c003002611540018013007e0024550849f001e023c03280011cad003e00680130022000c01f8009078a044406180390022098c00740138006039400880150032004c26f401980220f2477a858f071900560018011001a03140888cdf0b92006400a88471076212c4118a670286005c24d8035004e16841cc84af02a623541f483c5078e095c65c82530042022405f83bf080e323a00ac00d0006005200cc003001a00442e480170936337c08880c51e7209fc459829f01a6032401080cf00de127c25c87130032211c697883b112a054c2718027151200ac01e8ae50a920aa200cc00d0022001c01a80ef01e20d9c70840178022000c131800f00161c7408240118006006400884f1003500460088016802b223403b80e88023000c00680150222337c062801d028600d400d80110032170c00585eb00e221f42cd85b30b4e1d7412e849b028e00bc01280f1108e20ec43d81530d961c4c011806d18ea12e401b83cf003e03441048d06804b00340018cdf093e) (ReplayFast.packedGroup 1 0x880131eee004c00184550012001400680650026000c008800b000e337c6558cb10b922a841e783cd093e000403782750506))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529205 : (runProg 6 (evenMask 217) (s529205,get4 s529205 0) p529205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z1006 := (m.lowC 19 0 [18, 17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [18, 23] (by decide))
  have Z1009 := (m.upC 19 1 [18, 27] (by decide))
  have Z1011 := (m.upC 19 1 [18, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 23] (by decide))
  have Z1013 := (m.upC 19 1 [17, 27] (by decide))
  have Z1014 := (m.upC 19 1 [17, 3] (by decide))
  have Z1016 := (m.upC 19 1 [23, 27] (by decide))
  have Z1017 := (m.upC 19 1 [23, 3] (by decide))
  have Z1018 := (m.upC 19 1 [23, 51] (by decide))
  have Z1019 := (m.upC 19 1 [27, 3] (by decide))
  have Z1020 := (m.upC 19 1 [27, 51] (by decide))
  have Z1021 := (m.upC 19 1 [3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [18, 17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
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
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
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
  have Z5225 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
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
  have Z5646 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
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
  have Z5876 := (m.poolC false [10] [] 0 0 (by decide))
  have Z5877 := (m.poolC false [15] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [20] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [24] [] 0 0 (by decide))
  have Z5880 := (m.poolC false [29] [] 0 0 (by decide))
  have Z5881 := (m.poolC false [30] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [33] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [34] [] 0 0 (by decide))
  have Z5884 := (m.poolC false [39] [] 0 0 (by decide))
  have Z5885 := (m.poolC false [43] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [53] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [54] [] 0 0 (by decide))
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h6 h10 h21 h25 h35 h76 h106
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u20 := Z989
  have u84 := Z990
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u70 := (R Z5873 u6 6)
  have u85 := (R Z5878 u21 21)
  have u89 := (R Z5879 u25 25)
  have u99 := (R Z5883 u35 35)
  have u69 := (R u85 (R u70 (R u65 Z226 65) 70) 85)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s529205 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3306,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u70 Z1119 70),(R Z5046 u76 76),(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨(R u70 Z1969 70),(R Z5798 u106 106),(R u70 Z1969 70),(R u70 Z1969 70)⟩,Z2757⟩,⟨⟨Z321,Z3639,Z321,Z321⟩,⟨(R u89 Z1381 89),Z5272,(R u89 Z1381 89),(R u89 Z1381 89)⟩,⟨Z2075,Z5885,Z2075,Z2075⟩,Z2875⟩,⟨⟨Z557,Z3892,Z557,Z557⟩,⟨Z1554,Z5502,Z1554,Z1554⟩,(R u109 Z2314 109),Z3037⟩,⟨⟨Z796,Z4898,Z796,Z796⟩,⟨Z1655,Z5683,Z1655,Z1655⟩,(R u49 Z2496 49),Z3210⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3323,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1172,Z5143,Z1172,Z1172⟩,⟨(R u99 Z2020 99),(R Z5822 u106 106),(R u99 Z2020 99),(R u99 Z2020 99)⟩,Z2783⟩,⟨⟨(R Z352 u69 69),Z3733,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1476,Z5291,Z1476,Z1476⟩,Z2199,(R u49 Z2904 49)⟩,⟨⟨(R u109 Z657 109),Z4713,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1575,Z5573,Z1575,Z1575⟩,(R u109 Z2357 109),Z3081⟩,⟨⟨(R Z825 u76 76),(R Z4932 u76 76),(R Z825 u76 76),(R Z825 u76 76)⟩,⟨(R (R Z1759 u97 97) u106 106),Z5730,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,(R u49 Z2530 49),Z3250⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3418,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u89 Z1264 89),Z5203,(R u89 Z1264 89),(R u89 Z1264 89)⟩,⟨Z2042,(R Z5839 u106 106),Z2042,Z2042⟩,Z2812⟩,⟨⟨Z404,Z3816,Z404,Z404⟩,⟨Z1508,Z5393,Z1508,Z1508⟩,Z2242,Z2967⟩,⟨⟨Z732,Z4802,Z732,Z732⟩,⟨Z1593,Z5619,Z1593,Z1593⟩,(R u109 Z2423 109),Z3104⟩,⟨⟨(R Z988 u81 81),(R Z4986 u76 76),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5748,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,(R u113 (R u99 Z2604 99) 113),Z3270⟩⟩,⟨⟨⟨(R u70 Z292 70),Z3599,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨(R u89 Z1319 89),Z5238,(R u89 Z1319 89),(R u89 Z1319 89)⟩,⟨Z2058,Z5862,Z2058,Z2058⟩,Z2834⟩,⟨⟨(R u10 Z484 10),Z3852,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1529,Z5478,Z1529,Z1529⟩,Z2264,Z3005⟩,⟨⟨Z773,Z4872,Z773,Z773⟩,⟨Z1631,Z5640,Z1631,Z1631⟩,Z2474,Z3185⟩,⟨⟨(R u85 Z1053 85),(R Z5026 u76 76),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R u109 Z1899 109),(R Z5772 u106 106),(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u113 Z2708 113),Z3286⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3310,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1129,(R Z5052 u76 76),Z1129,Z1129⟩,⟨Z1985,Z5807,Z1985,Z1985⟩,Z2763⟩,⟨⟨Z325,Z3690,Z325,Z325⟩,⟨Z1392,(R Z5278 u106 106),Z1392,Z1392⟩,⟨Z2080,Z5889,Z2080,Z2080⟩,Z2881⟩,⟨⟨(R Z562 u76 76),Z4509,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1561,Z5507,Z1561,Z1561⟩,(R u109 Z2319 109),Z3047⟩,⟨⟨Z803,Z4903,Z803,Z803⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5708,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2503 49),Z3220⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3328,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u20 Z1193 20),(R Z5150 u106 106),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2027,Z5826,Z2027,Z2027⟩,Z2787⟩,⟨⟨Z363,Z3758,Z363,Z363⟩,⟨(R u85 Z1482 85),Z5301,(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2219,(R u113 (R u89 Z2928 89) 113)⟩,⟨⟨(R u10 Z683 10),(R (R Z4744 u76 76) u106 106),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1579,Z5584,Z1579,Z1579⟩,(R u109 Z2364 109),Z3088⟩,⟨⟨(R Z829 u76 76),(R Z4944 u76 76),(R Z829 u76 76),(R Z829 u76 76)⟩,⟨(R (R Z1763 u97 97) u106 106),(R Z5734 u106 106),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,(R u113 Z2553 113),Z3257⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3425,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u89 Z1274 89),Z5213,(R u89 Z1274 89),(R u89 Z1274 89)⟩,⟨Z2046,(R Z5844 u106 106),Z2046,Z2046⟩,Z2818⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3821,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨Z1514,Z5442,Z1514,Z1514⟩,Z2248,Z2971⟩,⟨⟨Z753,Z4812,Z753,Z753⟩,⟨Z1599,Z5626,Z1599,Z1599⟩,Z2452,(R u109 Z3139 109)⟩,⟨⟨(R u84 Z1011 84),(R (R Z5005 u76 76) u106 106),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u99 Z1845 99),Z5752,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u113 (R u99 Z2615 99) 113),Z3274⟩⟩,⟨⟨⟨(R u70 (R Z296 u69 69) 70),Z3608,(R u70 (R Z296 u69 69) 70),(R u70 (R Z296 u69 69) 70)⟩,⟨Z1332,Z5242,Z1332,Z1332⟩,⟨Z2062,Z5867,Z2062,Z2062⟩,Z2838⟩,⟨⟨Z519,Z3856,Z519,Z519⟩,⟨Z1536,Z5484,Z1536,Z1536⟩,Z2268,Z3020⟩,⟨⟨Z777,Z4879,Z777,Z777⟩,⟨Z1636,Z5644,Z1636,Z1636⟩,Z2480,Z3195⟩,⟨⟨(R u85 (R (R Z1072 u69 69) u81 81) 85),(R Z5032 u76 76),(R u85 (R (R Z1072 u69 69) u81 81) 85),(R u85 (R (R Z1072 u69 69) u81 81) 85)⟩,⟨Z1924,Z5780,Z1924,Z1924⟩,(R u113 Z2719 113),Z3291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3314,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 Z1159 85),Z5064,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z2006,Z5812,Z2006,Z2006⟩,Z2772⟩,⟨⟨Z335,Z3696,Z335,Z335⟩,⟨(R u84 Z1429 84),Z5282,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u109 Z2121 109),Z2887⟩,⟨⟨(R u10 Z569 10),Z4575,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨Z1566,Z5556,Z1566,Z1566⟩,(R u109 Z2323 109),Z3051⟩,⟨⟨Z811,(R Z4916 u76 76),Z811,Z811⟩,⟨Z1733,Z5717,Z1733,Z1733⟩,(R u113 Z2508 113),Z3238⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3386,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1214 84),Z5178,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨Z2033,Z5830,Z2033,Z2033⟩,Z2797⟩,⟨⟨(R u70 Z383 70),Z3767,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u89 (R u85 Z1490 85) 89),Z5305,(R u89 (R u85 Z1490 85) 89),(R u89 (R u85 Z1490 85) 89)⟩,(R u99 Z2224 99),(R u113 (R u89 Z2937 89) 113)⟩,⟨⟨(R u70 Z705 70),Z4769,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1584,Z5602,Z1584,Z1584⟩,(R u109 Z2409 109),Z3094⟩,⟨⟨(R u84 Z923 84),(R Z4961 u76 76),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u99 Z1799 99),Z5739,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u113 Z2557 113),Z3261⟩⟩,⟨⟨⟨(R u70 Z284 70),Z3434,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R u89 (R Z1285 u81 81) 89),Z5217,(R u89 (R Z1285 u81 81) 89),(R u89 (R Z1285 u81 81) 89)⟩,⟨Z2050,(R Z5850 u106 106),Z2050,Z2050⟩,Z2823⟩,⟨⟨(R u10 Z471 10),Z3825,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1519,Z5462,Z1519,Z1519⟩,Z2253,(R Z2993 u106 106)⟩,⟨⟨Z758,Z4854,Z758,Z758⟩,⟨Z1603,(R Z5632 u106 106),Z1603,Z1603⟩,Z2457,(R u109 Z3147 109)⟩,⟨⟨(R u84 Z1016 84),(R Z5011 u76 76),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u99 Z1849 99),Z5757,(R u99 Z1849 99),(R u99 Z1849 99)⟩,(R u84 Z2667 84),Z3278⟩⟩,⟨⟨⟨Z300,Z3612,Z300,Z300⟩,⟨Z1360,Z5260,Z1360,Z1360⟩,⟨Z2066,Z5872,Z2066,Z2066⟩,Z2843⟩,⟨⟨Z534,Z3868,Z534,Z534⟩,⟨Z1545,(R Z5492 u106 106),Z1545,Z1545⟩,Z2285,Z3024⟩,⟨⟨Z784,(R Z4885 u106 106),Z784,Z784⟩,⟨Z1644,Z5649,Z1644,Z1644⟩,Z2484,Z3201⟩,⟨⟨(R u85 Z1104 85),(R (R Z5037 u76 76) u106 106),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u70 Z1957 70),Z5785,(R u70 Z1957 70),(R u70 Z1957 70)⟩,Z2734,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3318,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 Z1168 85),(R Z5120 u106 106),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z2013,Z5816,Z2013,Z2013⟩,Z2777⟩,⟨⟨(R Z347 u69 69),Z3727,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1443 u76 76),Z5287,(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R u10 Z2151 10),Z2891⟩,⟨⟨(R u45 Z622 45),Z4635,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1571,(R Z5566 u106 106),Z1571,Z1571⟩,(R u109 Z2327 109),Z3058⟩,⟨⟨Z818,(R Z4928 u76 76),Z818,Z818⟩,⟨Z1737,Z5726,Z1737,Z1737⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3243⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3412,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1225 84),Z5187,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2038,Z5834,Z2038,Z2038⟩,Z2808⟩,⟨⟨(R u70 Z390 70),Z3810,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1502,Z5309,Z1502,Z1502⟩,(R u99 Z2232 99),Z2959⟩,⟨⟨(R Z720 u74 74),Z4780,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1588,Z5607,Z1588,Z1588⟩,(R u109 Z2419 109),Z3100⟩,⟨⟨(R u84 Z968 84),(R Z4973 u76 76),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u99 Z1809 99),Z5744,(R u99 Z1809 99),(R u99 Z1809 99)⟩,(R u49 Z2576 49),Z3265⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3473,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u10 Z1300 10),Z5221,(R u10 Z1300 10),(R u10 Z1300 10)⟩,⟨Z2054,Z5856,Z2054,Z2054⟩,Z2830⟩,⟨⟨(R u10 Z480 10),Z3847,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1523,(R Z5466 u106 106),Z1523,Z1523⟩,Z2259,(R Z2997 u106 106)⟩,⟨⟨Z768,Z4860,Z768,Z768⟩,⟨Z1609,(R Z5636 u106 106),Z1609,Z1609⟩,Z2468,Z3171⟩,⟨⟨(R u84 Z1020 84),(R (R Z5022 u76 76) u106 106),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u99 Z1853 99),Z5763,(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R u84 Z2673 84),Z3282⟩⟩,⟨⟨⟨Z309,Z3632,Z309,Z309⟩,⟨Z1374,Z5265,Z1374,Z1374⟩,⟨Z2070,Z5880,Z2070,Z2070⟩,Z2868⟩,⟨⟨Z538,Z3888,Z538,Z538⟩,⟨Z1550,Z5498,Z1550,Z1550⟩,(R Z2293 u76 76),Z3030⟩,⟨⟨Z790,Z4894,Z790,Z790⟩,⟨Z1651,Z5659,Z1651,Z1651⟩,(R u49 Z2490 49),Z3206⟩,⟨⟨(R u85 Z1111 85),(R (R Z5041 u76 76) u106 106),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u70 Z1965 70),Z5793,(R u70 Z1965 70),(R u70 Z1965 70)⟩,Z2752,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3307,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1120,(R Z5047 u76 76),Z1120,Z1120⟩,⟨(R u70 Z1970 70),(R Z5799 u106 106),(R u70 Z1970 70),(R u70 Z1970 70)⟩,Z2758⟩,⟨⟨Z322,Z3641,Z322,Z322⟩,⟨(R u89 Z1382 89),Z5273,(R u89 Z1382 89),(R u89 Z1382 89)⟩,⟨Z2077,Z5886,Z2077,Z2077⟩,Z2877⟩,⟨⟨(R Z559 u76 76),Z4017,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1555,Z5503,Z1555,Z1555⟩,(R u109 Z2315 109),Z3041⟩,⟨⟨Z798,Z4899,Z798,Z798⟩,⟨Z1656,Z5698,Z1656,Z1656⟩,(R u49 Z2497 49),Z3211⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3324,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z1174,Z5144,Z1174,Z1174⟩,⟨(R u99 Z2021 99),Z5823,(R u99 Z2021 99),(R u99 Z2021 99)⟩,Z2784⟩,⟨⟨Z353,Z3737,Z353,Z353⟩,⟨(R u89 (R u85 Z1478 85) 89),(R Z5295 u106 106),(R u89 (R u85 Z1478 85) 89),(R u89 (R u85 Z1478 85) 89)⟩,Z2205,(R u113 Z2921 113)⟩,⟨⟨(R u109 Z660 109),Z4717,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1576,Z5577,Z1576,Z1576⟩,(R u109 Z2358 109),Z3084⟩,⟨⟨(R Z826 u76 76),(R Z4933 u76 76),(R Z826 u76 76),(R Z826 u76 76)⟩,⟨(R (R Z1760 u97 97) u106 106),Z5731,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,(R u113 Z2549 113),Z3254⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3420,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u89 Z1265 89),Z5206,(R u89 Z1265 89),(R u89 Z1265 89)⟩,⟨Z2043,(R Z5840 u106 106),Z2043,Z2043⟩,Z2813⟩,⟨⟨Z406,Z3817,Z406,Z406⟩,⟨Z1509,Z5404,Z1509,Z1509⟩,Z2243,Z2968⟩,⟨⟨Z741,Z4805,Z741,Z741⟩,⟨Z1594,Z5620,Z1594,Z1594⟩,(R u109 Z2424 109),(R u45 Z3108 45)⟩,⟨⟨(R u20 Z1006 20),(R Z4987 u76 76),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u99 (R Z1817 u97 97) 99),Z5749,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,(R u113 Z2612 113),Z3271⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3601,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u89 Z1321 89),Z5239,(R u89 Z1321 89),(R u89 Z1321 89)⟩,⟨Z2059,Z5863,Z2059,Z2059⟩,Z2835⟩,⟨⟨(R u10 Z485 10),Z3853,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1530,Z5480,Z1530,Z1530⟩,Z2265,Z3009⟩,⟨⟨Z774,(R Z4876 u106 106),Z774,Z774⟩,⟨Z1632,Z5641,Z1632,Z1632⟩,Z2476,Z3186⟩,⟨⟨(R u85 Z1064 85),(R (R Z5029 u76 76) u106 106),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R u109 Z1905 109),(R Z5773 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2712 113),Z3287⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3311,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1149,(R Z5053 u76 76),Z1149,Z1149⟩,⟨Z1987,Z5808,Z1987,Z1987⟩,Z2768⟩,⟨⟨Z326,Z3691,Z326,Z326⟩,⟨(R u20 Z1411 20),Z5279,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2081,Z5890,Z2081,Z2081⟩,Z2882⟩,⟨⟨(R Z563 u76 76),Z4553,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1562,Z5508,Z1562,Z1562⟩,(R u109 Z2320 109),Z3048⟩,⟨⟨Z805,(R Z4904 u76 76),Z805,Z805⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5712,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2505 49),Z3226⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3382,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1199 20),Z5161,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2030,Z5827,Z2030,Z2030⟩,Z2790⟩,⟨⟨(R Z379 u6 6),Z3763,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u89 (R u85 Z1484 85) 89),Z5302,(R u89 (R u85 Z1484 85) 89),(R u89 (R u85 Z1484 85) 89)⟩,(R u99 Z2220 99),(R u113 Z2930 113)⟩,⟨⟨(R u10 Z690 10),(R Z4745 u76 76),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1581,Z5585,Z1581,Z1581⟩,(R u109 Z2365 109),Z3090⟩,⟨⟨(R u84 Z920 84),(R Z4946 u76 76),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u99 Z1796 99),(R Z5736 u106 106),(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R u113 Z2554 113),Z3258⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3427,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u89 Z1277 89),Z5214,(R u89 Z1277 89),(R u89 Z1277 89)⟩,⟨Z2047,(R Z5847 u106 106),Z2047,Z2047⟩,Z2819⟩,⟨⟨(R u65 Z447 65),Z3822,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1515,Z5456,Z1515,Z1515⟩,Z2249,Z2972⟩,⟨⟨Z755,Z4832,Z755,Z755⟩,⟨Z1600,Z5627,Z1600,Z1600⟩,Z2453,(R u109 Z3141 109)⟩,⟨⟨(R u84 Z1012 84),(R Z5006 u76 76),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u99 Z1846 99),(R Z5754 u106 106),(R u99 Z1846 99),(R u99 Z1846 99)⟩,(R u113 (R u99 Z2617 99) 113),Z3275⟩⟩,⟨⟨⟨(R u70 (R Z297 u69 69) 70),Z3609,(R u70 (R Z297 u69 69) 70),(R u70 (R Z297 u69 69) 70)⟩,⟨(R Z1340 u74 74),Z5243,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2063,Z5869,Z2063,Z2063⟩,Z2839⟩,⟨⟨Z522,Z3857,Z522,Z522⟩,⟨Z1539,Z5485,Z1539,Z1539⟩,Z2273,Z3021⟩,⟨⟨Z780,Z4881,Z780,Z780⟩,⟨Z1639,Z5646,Z1639,Z1639⟩,Z2481,Z3196⟩,⟨⟨(R u85 (R (R Z1074 u69 69) u81 81) 85),(R Z5034 u76 76),(R u85 (R (R Z1074 u69 69) u81 81) 85),(R u85 (R (R Z1074 u69 69) u81 81) 85)⟩,⟨Z1936,Z5781,Z1936,Z1936⟩,(R u113 (R u85 Z2720 85) 113),Z3292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3315,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1163,Z5068,Z1163,Z1163⟩,⟨(R u99 Z2008 99),Z5813,(R u99 Z2008 99),(R u99 Z2008 99)⟩,Z2773⟩,⟨⟨Z336,Z3699,Z336,Z336⟩,⟨(R u84 Z1431 84),Z5283,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u109 Z2122 109),Z2888⟩,⟨⟨Z572,Z4607,Z572,Z572⟩,⟨Z1567,(R Z5559 u106 106),Z1567,Z1567⟩,(R u109 Z2324 109),Z3052⟩,⟨⟨Z812,(R Z4922 u76 76),Z812,Z812⟩,⟨Z1734,Z5720,Z1734,Z1734⟩,(R u113 Z2511 113),Z3239⟩⟩,⟨⟨⟨Z88,Z3388,Z88,Z88⟩,⟨(R u84 Z1215 84),Z5179,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2034,Z5831,Z2034,Z2034⟩,Z2801⟩,⟨⟨Z387,Z3769,Z387,Z387⟩,⟨(R u89 (R u85 Z1491 85) 89),Z5306,(R u89 (R u85 Z1491 85) 89),(R u89 (R u85 Z1491 85) 89)⟩,Z2225,(R u113 (R u89 Z2939 89) 113)⟩,⟨⟨(R u70 Z711 70),Z4773,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1585,Z5603,Z1585,Z1585⟩,(R u109 Z2410 109),Z3095⟩,⟨⟨(R u84 Z924 84),(R Z4962 u76 76),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u99 Z1800 99),Z5741,(R u99 Z1800 99),(R u99 Z1800 99)⟩,(R u113 Z2558 113),Z3262⟩⟩,⟨⟨⟨(R u70 Z285 70),Z3467,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R u89 (R Z1286 u81 81) 89),Z5218,(R u89 (R Z1286 u81 81) 89),(R u89 (R Z1286 u81 81) 89)⟩,⟨Z2051,(R Z5851 u106 106),Z2051,Z2051⟩,Z2827⟩,⟨⟨(R u10 Z472 10),Z3842,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1520,Z5463,Z1520,Z1520⟩,Z2254,Z2994⟩,⟨⟨Z761,Z4855,Z761,Z761⟩,⟨Z1604,(R Z5633 u106 106),Z1604,Z1604⟩,Z2458,Z3153⟩,⟨⟨(R u84 Z1017 84),(R Z5012 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u99 Z1850 99),Z5758,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u84 Z2669 84),Z3279⟩⟩,⟨⟨⟨Z302,Z3613,Z302,Z302⟩,⟨(R u89 Z1370 89),(R Z5261 u106 106),(R u89 Z1370 89),(R u89 Z1370 89)⟩,⟨Z2067,Z5874,Z2067,Z2067⟩,Z2848⟩,⟨⟨Z535,Z3879,Z535,Z535⟩,⟨Z1547,(R Z5493 u106 106),Z1547,Z1547⟩,(R (R Z2290 u76 76) u106 106),Z3025⟩,⟨⟨Z785,Z4889,Z785,Z785⟩,⟨Z1646,Z5651,Z1646,Z1646⟩,Z2485,Z3202⟩,⟨⟨(R u85 (R u70 Z1105 70) 85),(R (R Z5038 u76 76) u106 106),(R u85 (R u70 Z1105 70) 85),(R u85 (R u70 Z1105 70) 85)⟩,⟨(R u70 Z1960 70),Z5787,(R u70 Z1960 70),(R u70 Z1960 70)⟩,Z2748,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3320,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 Z1169 85),Z5123,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨(R u99 Z2015 99),(R Z5817 u106 106),(R u99 Z2015 99),(R u99 Z2015 99)⟩,Z2779⟩,⟨⟨(R Z348 u69 69),Z3729,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1447,Z5288,Z1447,Z1447⟩,(R u10 Z2152 10),Z2892⟩,⟨⟨(R u109 Z648 109),(R Z4669 u106 106),(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1572,(R Z5567 u106 106),Z1572,Z1572⟩,(R u109 Z2328 109),Z3064⟩,⟨⟨Z819,(R Z4929 u76 76),Z819,Z819⟩,⟨Z1750,Z5727,Z1750,Z1750⟩,Z2522,Z3244⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3413,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u84 Z1226 84),Z5188,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2039,Z5836,Z2039,Z2039⟩,Z2809⟩,⟨⟨(R u70 Z393 70),Z3811,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨Z1503,Z5311,Z1503,Z1503⟩,(R u99 Z2233 99),Z2962⟩,⟨⟨Z724,Z4781,Z724,Z724⟩,⟨Z1589,Z5616,Z1589,Z1589⟩,(R u109 Z2420 109),Z3101⟩,⟨⟨(R u84 Z969 84),(R Z4980 u76 76),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z5745,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,(R u49 Z2586 49),Z3266⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3475,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u10 Z1305 10),Z5225,(R u10 Z1305 10),(R u10 Z1305 10)⟩,⟨Z2055,Z5858,Z2055,Z2055⟩,Z2831⟩,⟨⟨(R u10 Z481 10),Z3848,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1526,Z5469,Z1526,Z1526⟩,Z2260,(R Z2998 u106 106)⟩,⟨⟨Z770,Z4864,Z770,Z770⟩,⟨Z1610,(R Z5637 u106 106),Z1610,Z1610⟩,Z2470,Z3173⟩,⟨⟨(R u84 Z1021 84),(R Z5023 u76 76),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1855,Z5764,Z1855,Z1855⟩,(R u84 Z2674 84),Z3283⟩⟩,⟨⟨⟨Z310,Z3633,Z310,Z310⟩,⟨(R u89 Z1378 89),Z5266,(R u89 Z1378 89),(R u89 Z1378 89)⟩,⟨Z2071,Z5881,Z2071,Z2071⟩,Z2869⟩,⟨⟨Z550,Z3889,Z550,Z550⟩,⟨Z1551,Z5499,Z1551,Z1551⟩,(R (R Z2294 u76 76) u106 106),Z3031⟩,⟨⟨Z791,Z4895,Z791,Z791⟩,⟨Z1652,Z5667,Z1652,Z1652⟩,(R u49 Z2491 49),Z3207⟩,⟨⟨(R u85 (R u70 Z1112 70) 85),(R Z5042 u76 76),(R u85 (R u70 Z1112 70) 85),(R u85 (R u70 Z1112 70) 85)⟩,⟨(R u70 Z1966 70),Z5794,(R u70 Z1966 70),(R u70 Z1966 70)⟩,Z2754,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3308,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u70 Z1121 70),(R Z5048 u76 76),(R u70 Z1121 70),(R u70 Z1121 70)⟩,⟨Z1971,Z5802,Z1971,Z1971⟩,Z2759⟩,⟨⟨Z323,Z3688,Z323,Z323⟩,⟨(R u89 Z1383 89),Z5275,(R u89 Z1383 89),(R u89 Z1383 89)⟩,⟨Z2078,Z5887,Z2078,Z2078⟩,Z2878⟩,⟨⟨(R Z560 u76 76),Z4019,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1558,Z5504,Z1558,Z1558⟩,(R u109 Z2316 109),Z3044⟩,⟨⟨Z800,Z4900,Z800,Z800⟩,⟨Z1657,Z5699,Z1657,Z1657⟩,(R u49 Z2498 49),Z3216⟩⟩,⟨⟨⟨Z35,Z3325,Z35,Z35⟩,⟨Z1175,Z5146,Z1175,Z1175⟩,⟨(R u99 Z2022 99),Z5824,(R u99 Z2022 99),(R u99 Z2022 99)⟩,Z2785⟩,⟨⟨Z360,Z3739,Z360,Z360⟩,⟨(R u89 Z1479 89),Z5298,(R u89 Z1479 89),(R u89 Z1479 89)⟩,Z2208,(R u113 Z2924 113)⟩,⟨⟨(R Z665 u69 69),Z4719,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1577,Z5580,Z1577,Z1577⟩,(R u109 Z2359 109),Z3085⟩,⟨⟨Z827,(R Z4935 u76 76),Z827,Z827⟩,⟨(R Z1761 u97 97),(R Z5732 u106 106),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2550 113),Z3255⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3422,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u89 Z1267 89),Z5211,(R u89 Z1267 89),(R u89 Z1267 89)⟩,⟨Z2044,(R Z5842 u106 106),Z2044,Z2044⟩,Z2816⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3818,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1510,Z5414,Z1510,Z1510⟩,Z2246,Z2969⟩,⟨⟨Z746,Z4808,Z746,Z746⟩,⟨Z1596,Z5621,Z1596,Z1596⟩,Z2433,(R u109 Z3134 109)⟩,⟨⟨(R u84 Z1008 84),(R (R Z4995 u76 76) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1818,Z5750,Z1818,Z1818⟩,(R u113 (R u99 Z2613 99) 113),Z3272⟩⟩,⟨⟨⟨(R u70 (R Z294 u69 69) 70),Z3604,(R u70 (R Z294 u69 69) 70),(R u70 (R Z294 u69 69) 70)⟩,⟨(R u89 Z1323 89),(R Z5240 u106 106),(R u89 Z1323 89),(R u89 Z1323 89)⟩,⟨Z2060,Z5864,Z2060,Z2060⟩,Z2836⟩,⟨⟨Z512,Z3854,Z512,Z512⟩,⟨Z1532,(R Z5481 u106 106),Z1532,Z1532⟩,Z2266,Z3011⟩,⟨⟨Z775,Z4877,Z775,Z775⟩,⟨Z1633,Z5642,Z1633,Z1633⟩,Z2478,Z3188⟩,⟨⟨(R u85 (R (R Z1070 u69 69) u81 81) 85),(R Z5030 u76 76),(R u85 (R (R Z1070 u69 69) u81 81) 85),(R u85 (R (R Z1070 u69 69) u81 81) 85)⟩,⟨(R u109 Z1911 109),Z5775,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u113 (R u85 Z2714 85) 113),Z3288⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3312,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1157 85),Z5060,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R Z2003 u35 35),Z5810,(R Z2003 u35 35),(R Z2003 u35 35)⟩,Z2769⟩,⟨⟨Z331,Z3692,Z331,Z331⟩,⟨(R u84 Z1422 84),Z5280,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2082,Z2883⟩,⟨⟨Z564,Z4555,Z564,Z564⟩,⟨Z1563,(R Z5514 u106 106),Z1563,Z1563⟩,(R u109 Z2321 109),Z3049⟩,⟨⟨Z806,(R Z4910 u76 76),Z806,Z806⟩,⟨Z1712,Z5713,Z1712,Z1712⟩,(R u113 Z2506 113),Z3229⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3384,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z1209 84),Z5168,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2031,Z5828,Z2031,Z2031⟩,Z2795⟩,⟨⟨(R u70 Z381 70),Z3764,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R u89 Z1486 89),Z5303,(R u89 Z1486 89),(R u89 Z1486 89)⟩,Z2222,(R u113 Z2933 113)⟩,⟨⟨(R u70 Z699 70),(R Z4746 u76 76),(R u70 Z699 70),(R u70 Z699 70)⟩,⟨Z1582,Z5586,Z1582,Z1582⟩,(R Z2381 u106 106),Z3091⟩,⟨⟨(R u84 Z921 84),(R Z4958 u76 76),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u99 Z1797 99),(R Z5737 u106 106),(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R u113 Z2555 113),Z3259⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3428,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u89 (R Z1282 u81 81) 89),(R Z5215 u106 106),(R u89 (R Z1282 u81 81) 89),(R u89 (R Z1282 u81 81) 89)⟩,⟨Z2048,(R Z5848 u106 106),Z2048,Z2048⟩,Z2821⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z3823,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨Z1516,Z5459,Z1516,Z1516⟩,Z2250,Z2973⟩,⟨⟨Z756,(R Z4852 u106 106),Z756,Z756⟩,⟨Z1601,Z5628,Z1601,Z1601⟩,Z2454,(R u109 Z3143 109)⟩,⟨⟨(R u84 Z1013 84),(R Z5007 u76 76),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u99 Z1847 99),Z5755,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u84 Z2661 84),Z3276⟩⟩,⟨⟨⟨(R u70 (R Z298 u69 69) 70),Z3610,(R u70 (R Z298 u69 69) 70),(R u70 (R Z298 u69 69) 70)⟩,⟨Z1341,Z5246,Z1341,Z1341⟩,⟨Z2064,Z5870,Z2064,Z2064⟩,Z2840⟩,⟨⟨Z531,Z3861,Z531,Z531⟩,⟨Z1541,Z5487,Z1541,Z1541⟩,Z2274,Z3022⟩,⟨⟨Z782,Z4882,Z782,Z782⟩,⟨Z1641,Z5647,Z1641,Z1641⟩,Z2482,Z3197⟩,⟨⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z5035 u76 76),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1941,Z5782,Z1941,Z1941⟩,(R u113 (R u85 Z2725 85) 113),Z3293⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3316,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u85 Z1166 85),Z5098,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u99 Z2009 99),Z5814,(R u99 Z2009 99),(R u99 Z2009 99)⟩,Z2774⟩,⟨⟨Z343,Z3725,Z343,Z343⟩,⟨(R u84 Z1435 84),Z5284,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R Z2133 u97 97) u106 106),Z2889⟩,⟨⟨(R u10 Z578 10),(R Z4621 u106 106),(R u10 Z578 10),(R u10 Z578 10)⟩,⟨Z1568,Z5560,Z1568,Z1568⟩,(R u109 Z2325 109),Z3053⟩,⟨⟨Z813,(R Z4924 u76 76),Z813,Z813⟩,⟨Z1735,Z5721,Z1735,Z1735⟩,(R u113 Z2512 113),Z3241⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3390,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1219 84),Z5182,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2035,Z5832,Z2035,Z2035⟩,Z2805⟩,⟨⟨Z388,Z3771,Z388,Z388⟩,⟨Z1500,Z5307,Z1500,Z1500⟩,(R u99 Z2229 99),Z2946⟩,⟨⟨(R u70 Z712 70),Z4778,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1586,Z5604,Z1586,Z1586⟩,(R u109 Z2411 109),Z3097⟩,⟨⟨(R Z934 u81 81),(R Z4965 u76 76),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u99 Z1801 99),Z5742,(R u99 Z1801 99),(R u99 Z1801 99)⟩,Z2574,Z3263⟩⟩,⟨⟨⟨(R u70 Z286 70),Z3469,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R u89 (R Z1287 u81 81) 89),Z5219,(R u89 (R Z1287 u81 81) 89),(R u89 (R Z1287 u81 81) 89)⟩,⟨Z2052,Z5853,Z2052,Z2052⟩,Z2828⟩,⟨⟨(R u10 Z475 10),Z3843,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1521,Z5464,Z1521,Z1521⟩,Z2255,(R Z2995 u106 106)⟩,⟨⟨Z764,Z4857,Z764,Z764⟩,⟨Z1606,(R Z5634 u106 106),Z1606,Z1606⟩,Z2466,Z3158⟩,⟨⟨(R u84 Z1018 84),(R (R Z5014 u76 76) u106 106),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u99 Z1851 99),Z5759,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u84 Z2670 84),Z3280⟩⟩,⟨⟨⟨Z303,Z3619,Z303,Z303⟩,⟨(R u89 Z1371 89),Z5263,(R u89 Z1371 89),(R u89 Z1371 89)⟩,⟨Z2068,Z5876,Z2068,Z2068⟩,Z2854⟩,⟨⟨Z536,Z3881,Z536,Z536⟩,⟨Z1548,Z5494,Z1548,Z1548⟩,(R (R Z2291 u76 76) u106 106),Z3026⟩,⟨⟨Z786,Z4890,Z786,Z786⟩,⟨Z1647,Z5652,Z1647,Z1647⟩,Z2486,Z3203⟩,⟨⟨(R u85 (R u70 Z1108 70) 85),(R (R Z5039 u76 76) u106 106),(R u85 (R u70 Z1108 70) 85),(R u85 (R u70 Z1108 70) 85)⟩,⟨Z1962,Z5790,Z1962,Z1962⟩,Z2749,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3321,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1170 85),Z5140,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R u99 Z2016 99),(R Z5819 u106 106),(R u99 Z2016 99),(R u99 Z2016 99)⟩,Z2781⟩,⟨⟨(R Z349 u69 69),Z3730,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R (R Z1473 u21 21) u25 25),Z5289,(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,(R u10 Z2156 10),Z2893⟩,⟨⟨(R u109 Z651 109),Z4677,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1573,(R Z5568 u106 106),Z1573,Z1573⟩,(R u45 Z2330 45),Z3079⟩,⟨⟨Z823,(R (R Z4930 u76 76) u106 106),Z823,Z823⟩,⟨Z1751,Z5728,Z1751,Z1751⟩,(R u49 Z2527 49),Z3246⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3415,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1227 84),Z5189,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2040,Z5837,Z2040,Z2040⟩,Z2810⟩,⟨⟨(R u70 Z394 70),Z3813,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1504,Z5346,Z1504,Z1504⟩,(R u99 Z2235 99),Z2964⟩,⟨⟨Z729,Z4783,Z729,Z729⟩,⟨Z1590,Z5617,Z1590,Z1590⟩,(R u109 Z2421 109),Z3102⟩,⟨⟨(R u84 Z970 84),(R (R Z4984 u76 76) u106 106),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u99 (R Z1813 u97 97) 99),Z5746,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,(R u49 Z2588 49),Z3267⟩⟩,⟨⟨⟨(R u70 Z290 70),Z3510,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R u10 Z1307 10),Z5226,(R u10 Z1307 10),(R u10 Z1307 10)⟩,⟨Z2056,Z5859,Z2056,Z2056⟩,Z2832⟩,⟨⟨(R u10 Z482 10),Z3849,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1527,Z5471,Z1527,Z1527⟩,Z2262,Z2999⟩,⟨⟨Z771,Z4867,Z771,Z771⟩,⟨Z1616,Z5638,Z1616,Z1616⟩,Z2472,Z3176⟩,⟨⟨(R u84 Z1022 84),(R Z5024 u76 76),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1870,(R Z5769 u106 106),Z1870,Z1870⟩,Z2681,Z3284⟩⟩,⟨⟨⟨Z315,Z3635,Z315,Z315⟩,⟨(R u89 Z1379 89),Z5267,(R u89 Z1379 89),(R u89 Z1379 89)⟩,⟨Z2073,Z5882,Z2073,Z2073⟩,Z2870⟩,⟨⟨Z551,Z3890,Z551,Z551⟩,⟨Z1552,Z5500,Z1552,Z1552⟩,(R u45 Z2312 45),Z3032⟩,⟨⟨Z794,Z4896,Z794,Z794⟩,⟨Z1653,Z5675,Z1653,Z1653⟩,(R u49 Z2492 49),Z3208⟩,⟨⟨Z1117,(R Z5043 u76 76),Z1117,Z1117⟩,⟨Z1967,(R Z5796 u106 106),Z1967,Z1967⟩,Z2755,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3309,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u70 Z1122 70),(R Z5050 u76 76),(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨Z1977,Z5803,Z1977,Z1977⟩,Z2760⟩,⟨⟨Z324,Z3689,Z324,Z324⟩,⟨Z1385,Z5276,Z1385,Z1385⟩,⟨Z2079,Z5888,Z2079,Z2079⟩,Z2880⟩,⟨⟨(R Z561 u76 76),(R Z4021 u106 106),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1560,Z5505,Z1560,Z1560⟩,(R u109 Z2317 109),Z3046⟩,⟨⟨Z802,Z4902,Z802,Z802⟩,⟨Z1658,Z5701,Z1658,Z1658⟩,(R u49 Z2499 49),Z3218⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3326,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1180,Z5147,Z1180,Z1180⟩,⟨Z2023,Z5825,Z2023,Z2023⟩,Z2786⟩,⟨⟨Z362,Z3756,Z362,Z362⟩,⟨(R u85 Z1481 85),Z5299,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u99 Z2217 99),(R u113 Z2927 113)⟩,⟨⟨Z671,(R Z4734 u76 76),Z671,Z671⟩,⟨Z1578,Z5583,Z1578,Z1578⟩,(R u109 Z2363 109),Z3086⟩,⟨⟨(R Z828 u76 76),(R Z4936 u76 76),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨(R (R Z1762 u97 97) u106 106),(R Z5733 u106 106),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,(R u113 Z2551 113),Z3256⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3424,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u89 Z1273 89),Z5212,(R u89 Z1273 89),(R u89 Z1273 89)⟩,⟨Z2045,(R Z5843 u106 106),Z2045,Z2045⟩,Z2817⟩,⟨⟨(R u65 Z443 65),Z3820,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1512,Z5437,Z1512,Z1512⟩,Z2247,Z2970⟩,⟨⟨Z752,Z4809,Z752,Z752⟩,⟨Z1598,Z5624,Z1598,Z1598⟩,Z2435,(R u109 Z3137 109)⟩,⟨⟨(R u84 Z1009 84),(R Z5004 u76 76),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1829,Z5751,Z1829,Z1829⟩,(R u113 Z2614 113),Z3273⟩⟩,⟨⟨⟨(R u70 (R Z295 u69 69) 70),Z3606,(R u70 (R Z295 u69 69) 70),(R u70 (R Z295 u69 69) 70)⟩,⟨Z1327,Z5241,Z1327,Z1327⟩,⟨Z2061,Z5865,Z2061,Z2061⟩,Z2837⟩,⟨⟨Z518,Z3855,Z518,Z518⟩,⟨Z1533,Z5483,Z1533,Z1533⟩,Z2267,Z3015⟩,⟨⟨Z776,Z4878,Z776,Z776⟩,⟨Z1635,Z5643,Z1635,Z1635⟩,Z2479,Z3189⟩,⟨⟨(R u85 (R Z1071 u81 81) 85),(R Z5031 u76 76),(R u85 (R Z1071 u81 81) 85),(R u85 (R Z1071 u81 81) 85)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5779,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u113 Z2718 113),Z3290⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3313,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 Z1158 85),Z5062,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨(R u99 Z2004 99),Z5811,(R u99 Z2004 99),(R u99 Z2004 99)⟩,Z2771⟩,⟨⟨Z334,Z3694,Z334,Z334⟩,⟨(R u84 Z1425 84),Z5281,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2107,Z2886⟩,⟨⟨(R u10 Z566 10),Z4573,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1565,Z5541,Z1565,Z1565⟩,(R u109 Z2322 109),Z3050⟩,⟨⟨Z807,(R Z4915 u76 76),Z807,Z807⟩,⟨Z1723,Z5716,Z1723,Z1723⟩,(R u113 Z2507 113),Z3231⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3385,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z1213 84),(R Z5177 u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2032,Z5829,Z2032,Z2032⟩,Z2796⟩,⟨⟨(R u70 Z382 70),Z3765,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u85 Z1487 85),Z5304,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u99 Z2223 99),(R u113 (R u89 Z2934 89) 113)⟩,⟨⟨Z700,(R Z4747 u76 76),Z700,Z700⟩,⟨Z1583,Z5595,Z1583,Z1583⟩,(R u45 Z2397 45),Z3092⟩,⟨⟨(R u84 Z922 84),(R (R Z4959 u76 76) u106 106),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u99 Z1798 99),Z5738,(R u99 Z1798 99),(R u99 Z1798 99)⟩,(R u113 Z2556 113),Z3260⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3430,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u89 (R Z1283 u81 81) 89),Z5216,(R u89 (R Z1283 u81 81) 89),(R u89 (R Z1283 u81 81) 89)⟩,⟨Z2049,(R Z5849 u106 106),Z2049,Z2049⟩,Z2822⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3824,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨Z1518,Z5460,Z1518,Z1518⟩,Z2251,Z2985⟩,⟨⟨Z757,Z4853,Z757,Z757⟩,⟨Z1602,Z5631,Z1602,Z1602⟩,Z2455,(R u109 Z3145 109)⟩,⟨⟨(R u84 Z1014 84),(R Z5010 u76 76),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u99 Z1848 99),Z5756,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u84 Z2663 84),Z3277⟩⟩,⟨⟨⟨(R u70 Z299 70),Z3611,(R u70 Z299 70),(R u70 Z299 70)⟩,⟨Z1348,Z5258,Z1348,Z1348⟩,⟨Z2065,Z5871,Z2065,Z2065⟩,Z2842⟩,⟨⟨Z533,Z3866,Z533,Z533⟩,⟨Z1542,(R Z5488 u106 106),Z1542,Z1542⟩,Z2276,Z3023⟩,⟨⟨Z783,(R Z4883 u106 106),Z783,Z783⟩,⟨Z1642,Z5648,Z1642,Z1642⟩,Z2483,Z3199⟩,⟨⟨Z1076,(R (R Z5036 u76 76) u106 106),Z1076,Z1076⟩,⟨(R u70 Z1954 70),Z5784,(R u70 Z1954 70),(R u70 Z1954 70)⟩,(R u113 (R u85 Z2726 85) 113),Z3295⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3317,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u85 Z1167 85),Z5101,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u99 Z2010 99),Z5815,(R u99 Z2010 99),(R u99 Z2010 99)⟩,Z2776⟩,⟨⟨Z346,Z3726,Z346,Z346⟩,⟨(R u84 Z1438 84),(R Z5285 u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2150,Z2890⟩,⟨⟨Z590,Z4633,Z590,Z590⟩,⟨Z1569,Z5562,Z1569,Z1569⟩,(R u109 Z2326 109),Z3055⟩,⟨⟨Z817,(R Z4926 u76 76),Z817,Z817⟩,⟨Z1736,(R Z5725 u106 106),Z1736,Z1736⟩,(R u113 Z2515 113),Z3242⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3394,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u84 Z1221 84),Z5183,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2037,Z5833,Z2037,Z2037⟩,Z2807⟩,⟨⟨Z389,Z3773,Z389,Z389⟩,⟨Z1501,Z5308,Z1501,Z1501⟩,(R u99 Z2230 99),Z2958⟩,⟨⟨(R u70 Z717 70),Z4779,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1587,Z5606,Z1587,Z1587⟩,(R u109 Z2412 109),Z3099⟩,⟨⟨(R u84 Z967 84),(R (R Z4972 u76 76) u106 106),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u99 Z1808 99),Z5743,(R u99 Z1808 99),(R u99 Z1808 99)⟩,Z2575,Z3264⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3471,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1288,Z5220,Z1288,Z1288⟩,⟨Z2053,Z5854,Z2053,Z2053⟩,Z2829⟩,⟨⟨(R u10 Z478 10),Z3845,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1522,Z5465,Z1522,Z1522⟩,Z2257,(R Z2996 u106 106)⟩,⟨⟨Z767,Z4858,Z767,Z767⟩,⟨Z1608,(R Z5635 u106 106),Z1608,Z1608⟩,Z2467,Z3169⟩,⟨⟨(R u84 Z1019 84),(R Z5017 u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u99 Z1852 99),(R Z5761 u106 106),(R u99 Z1852 99),(R u99 Z1852 99)⟩,(R u84 Z2672 84),Z3281⟩⟩,⟨⟨⟨Z308,Z3620,Z308,Z308⟩,⟨Z1373,Z5264,Z1373,Z1373⟩,⟨Z2069,Z5877,Z2069,Z2069⟩,Z2867⟩,⟨⟨Z537,Z3887,Z537,Z537⟩,⟨Z1549,Z5495,Z1549,Z1549⟩,(R (R Z2292 u76 76) u106 106),Z3028⟩,⟨⟨Z788,Z4893,Z788,Z788⟩,⟨Z1648,Z5658,Z1648,Z1648⟩,Z2487,Z3205⟩,⟨⟨(R u85 (R u70 Z1110 70) 85),(R (R Z5040 u76 76) u106 106),(R u85 (R u70 Z1110 70) 85),(R u85 (R u70 Z1110 70) 85)⟩,⟨(R u70 Z1963 70),Z5792,(R u70 Z1963 70),(R u70 Z1963 70)⟩,Z2750,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3322,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1171 85),(R Z5141 u106 106),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z2019,(R Z5820 u106 106),Z2019,Z2019⟩,Z2782⟩,⟨⟨(R Z350 u69 69),Z3732,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1475 85),Z5290,(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2189,(R u49 Z2895 49)⟩,⟨⟨(R u109 Z654 109),Z4679,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1574,(R Z5571 u106 106),Z1574,Z1574⟩,(R u45 Z2335 45),Z3080⟩,⟨⟨(R Z824 u76 76),(R Z4931 u76 76),(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1757,Z5729,Z1757,Z1757⟩,(R u49 Z2528 49),Z3248⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3417,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u89 Z1262 89),Z5191,(R u89 Z1262 89),(R u89 Z1262 89)⟩,⟨Z2041,(R Z5838 u106 106),Z2041,Z2041⟩,Z2811⟩,⟨⟨Z399,Z3814,Z399,Z399⟩,⟨Z1506,Z5369,Z1506,Z1506⟩,Z2238,Z2965⟩,⟨⟨Z730,Z4791,Z730,Z730⟩,⟨Z1591,(R Z5618 u106 106),Z1591,Z1591⟩,(R u109 Z2422 109),Z3103⟩,⟨⟨(R u84 Z971 84),(R Z4985 u76 76),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u99 (R Z1814 u97 97) 99),Z5747,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,(R u113 Z2603 113),Z3269⟩⟩,⟨⟨⟨(R u70 Z291 70),Z3595,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨(R u89 Z1318 89),Z5230,(R u89 Z1318 89),(R u89 Z1318 89)⟩,⟨Z2057,Z5861,Z2057,Z2057⟩,Z2833⟩,⟨⟨(R u10 Z483 10),Z3850,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1528,Z5472,Z1528,Z1528⟩,Z2263,Z3002⟩,⟨⟨Z772,Z4871,Z772,Z772⟩,⟨Z1622,Z5639,Z1622,Z1622⟩,Z2473,Z3179⟩,⟨⟨(R u85 Z1051 85),(R Z5025 u76 76),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R u45 Z1873 45),(R Z5771 u106 106),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u49 Z2682 49),Z3285⟩⟩,⟨⟨⟨Z320,Z3637,Z320,Z320⟩,⟨(R u89 Z1380 89),(R Z5270 u106 106),(R u89 Z1380 89),(R u89 Z1380 89)⟩,⟨Z2074,Z5884,Z2074,Z2074⟩,Z2874⟩,⟨⟨Z555,Z3891,Z555,Z555⟩,⟨Z1553,Z5501,Z1553,Z1553⟩,(R u109 Z2313 109),Z3035⟩,⟨⟨Z795,Z4897,Z795,Z795⟩,⟨Z1654,Z5682,Z1654,Z1654⟩,(R u49 Z2495 49),Z3209⟩,⟨⟨(R u70 Z1118 70),(R Z5045 u76 76),(R u70 Z1118 70),(R u70 Z1118 70)⟩,⟨(R u70 Z1968 70),(R Z5797 u106 106),(R u70 Z1968 70),(R u70 Z1968 70)⟩,Z2756,Z3304⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529205 ok529205)
