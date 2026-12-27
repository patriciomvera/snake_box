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
private def s529205 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16980598971) (lf 90119) (lf 90119)) (node (lf 128655344124042) (lf 900805692213190684) (lf 128655344124042) (lf 128655344124042)) (node (lf 13490495625) (lf 918820091528314908) (lf 13490495625) (lf 13490495625)) (node (lf 843811) (lf 9371864833728054919240) (lf 843811) (lf 843811))) (node (node (lf 96216999387271) (lf 70927023743041) (lf 96216999387271) (lf 96216999387271)) (node (lf 65425170178103) (lf 7526983229984559317008) (lf 65425170178103) (lf 65425170178103)) (node (lf 62127843434569) (lf 9372062969021915398174) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727060930605) (lf 1144050653250650196) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 819742003734659206) (lf 3195157) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 139100906021045) (lf 1143993478645710864) (lf 139100906021045) (lf 139100906021045)) (node (lf 122610110881943) (lf 8855337970971087274030) (lf 122610110881943) (lf 122610110881943)) (lf 62129856946257)) (node (node (lf 53330676293661) (lf 3473761) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356260897) (lf 1080976068271767576) (lf 35738356260897) (lf 35738356260897)) (node (lf 15101304989) (lf 1008906378532257846) (lf 15101304989) (lf 15101304989)) (lf 66528440377431))) (node (node (node (lf 107763146489989) (lf 141304224719085) (lf 107763146489989) (lf 107763146489989)) (node (lf 105015240155279) (lf 918839882200645667) (lf 105015240155279) (lf 105015240155279)) (node (lf 1053955576194228362) (lf 9372080982320913285148) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 7315693637) (lf 9150512914241415659596) (lf 7315693637) (lf 7315693637))) (node (node (lf 1140973577) (lf 141304359002361) (lf 1140973577) (lf 1140973577)) (node (lf 4362543129) (lf 9371720687753653223440) (lf 4362543129) (lf 4362543129)) (node (lf 101553310987325458780586000) (lf 7379517379178834346028) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 139104396091597) (lf 1228822) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10671579275) (lf 3277089) (lf 10671579275) (lf 10671579275)) (node (lf 35738356244511) (lf 810733698323546136) (lf 35738356244511) (lf 35738356244511)) (node (lf 48934106505241) (lf 8855446057362144362542) (lf 48934106505241) (lf 48934106505241)) (lf 132507057856721)) (node (node (lf 106113677893777) (lf 3211631) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197728417) (lf 1144031961552699416) (lf 141300197728417) (lf 141300197728417)) (node (lf 17114603743) (lf 9372062982216054931510) (lf 17114603743) (lf 17114603743)) (lf 140204444672215))) (node (node (node (lf 13490069641) (lf 70927023792239) (lf 13490069641) (lf 13490069641)) (node (lf 11879702673) (lf 1008923970718318627) (lf 11879702673) (lf 11879702673)) (node (lf 1062970472298815690) (lf 8855256897381701435422) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16577847527) (lf 9372026965513663807564) (lf 16577847527) (lf 16577847527))) (node (node (lf 7674638256168252850312) (lf 141303956119745) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1564859) (lf 8264961079325340647440) (lf 1564859) (lf 1564859)) (node (lf 132505178579145) (lf 9371846803936382615596) (lf 132505178579145) (lf 132505178579145)) (lf 69826438324303)) (node (node (lf 18144022421519) (lf 3506497) (lf 18144022421519) (lf 18144022421519)) (node (lf 69823216672799) (lf 1144001175226662936) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709622509769) (lf 9371846808334429126708) (lf 123709622509769) (lf 123709622509769)) (lf 16443662547)) (node (node (lf 12282355879) (lf 3211639) (lf 12282355879) (lf 12282355879)) (node (lf 11953940565911115702338) (lf 6862972507520915324956) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 106390194929471084095471648) (lf 9298077853035035983936) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 70926621139033))) (node (node (node (lf 1207006484530069514) (lf 140203773386943) (lf 1207006484530069514) (lf 1207006484530069514)) (node (lf 102266796671122) (lf 6346382602065745772560) (lf 102266796671122) (lf 102266796671122)) (node (lf 131406606508239) (lf 9150503881753393463326) (lf 131406606508239) (lf 131406606508239)) (node (lf 9150666052579048063176) (lf 9371954909019137376334) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1237015) (lf 3318163) (lf 1237015) (lf 1237015)) (node (lf 68723839311901) (lf 918813494458548240) (lf 68723839311901) (lf 68723839311901)) (node (lf 16309215443) (lf 9372062976718496792620) (lf 16309215443) (lf 16309215443)) (lf 132507191861423)) (node (node (lf 122608365592719) (lf 3244369) (lf 122608365592719) (lf 122608365592719)) (node (lf 105015911309471) (lf 963870381587218456) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827019) (lf 7896071254737473241142) (lf 1827019) (lf 1827019)) (lf 112434676557187077582258228)) (node (node (lf 1908901) (lf 3359103) (lf 1908901) (lf 1908901)) (node (lf 14430101639) (lf 819740899725983772) (lf 14430101639) (lf 14430101639)) (node (lf 141302345441441) (lf 8855446067257749012544) (lf 141302345441441) (lf 141302345441441)) (lf 141303956283577)))) (node (node (node (node (lf 286739) (lf 16846315707) (lf 286739) (lf 286739)) (node (lf 15906250925) (lf 1144000075715076124) (lf 15906250925) (lf 15906250925)) (node (lf 15638143177) (lf 9298086840443081441308) (lf 15638143177) (lf 15638143177)) (node (lf 942147) (lf 1117002666804412488) (lf 942147) (lf 942147))) (node (node (lf 113811198713999) (lf 70926889590849) (lf 113811198713999) (lf 113811198713999)) (node (lf 16577405111) (lf 8855148803294062952464) (lf 16577405111) (lf 16577405111)) (node (lf 62127843434513) (lf 7084333445201925619756) (lf 62127843434513) (lf 62127843434513)) (node (lf 68726792233005) (lf 9298239994716249522262) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 963870386419851398) (lf 3326229) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 139101174472861) (lf 8855446040869469945872) (lf 139101174472861) (lf 139101174472861)) (node (lf 14430134423) (lf 9371864819434403758126) (lf 14430134423) (lf 14430134423)) (lf 111225898279995991998988336)) (node (node (lf 87045020344130017658339344) (lf 3162467) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 96718788228421268288241696) (lf 1008919572671741976) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1135030266232406172) (lf 1144014369366638646) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 66528440279127))) (node (node (node (lf 1122439) (lf 141304224522429) (lf 1122439) (lf 1122439)) (node (lf 16040452263) (lf 927853678659469347) (lf 16040452263) (lf 16040452263)) (node (lf 7315529805) (lf 7527046288075924013086) (lf 7315529805) (lf 7315529805)) (node (lf 15638241477) (lf 1080976068271833164) (lf 15638241477) (lf 15638241477))) (node (node (lf 5436088337) (lf 141304358969585) (lf 5436088337) (lf 5436088337)) (node (lf 16711622839) (lf 7600842263873569800208) (lf 16711622839) (lf 16711622839)) (node (lf 101553901350691461164236816) (lf 7084387488397454164012) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 139104127393965) (lf 1605700) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 270365) (lf 3195197) (lf 270365) (lf 270365)) (node (lf 69823350956087) (lf 85767544340504) (lf 69823350956087) (lf 69823350956087)) (node (lf 48933972287513) (lf 9150666020136072118318) (lf 48933972287513) (lf 48933972287513)) (lf 141303419314385)) (node (node (lf 864779649745649808) (lf 3309935) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 9445602264933595545776) (lf 1117024657037197336) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 14967038111) (lf 8855355991966666555450) (lf 14967038111) (lf 14967038111)) (lf 135805995245751))) (node (node (node (lf 10403045515) (lf 115457138711704186097745982) (lf 10403045515) (lf 10403045515)) (node (lf 16174686381) (lf 1144037459110920227) (lf 16174686381) (lf 16174686381)) (node (lf 61029271347279) (lf 7600923336363444011038) (lf 61029271347279) (lf 61029271347279)) (node (lf 1892519) (lf 963883575726997582) (lf 1892519) (lf 1892519))) (node (node (lf 1237139) (lf 9482770506747171569856) (lf 1237139) (lf 1237139)) (node (lf 2056379) (lf 864770298930003984) (lf 2056379) (lf 2056379)) (node (lf 132505178579089) (lf 8855355984270085161004) (lf 132505178579089) (lf 132505178579089)) (lf 110621361578709332567834670)) (node (node (lf 86441664234464075638292494) (lf 3195205) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 96114251527134608856825886) (lf 94563637493784) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123159866687688) (lf 7896134304032744914996) (lf 123159866687688) (lf 123159866687688)) (lf 2056435)) (node (node (lf 15503646887) (lf 3309943) (lf 15503646887) (lf 15503646887)) (node (lf 125907840311429) (lf 7895990175650529263644) (lf 125907840311429) (lf 125907840311429)) (node (lf 141302345490649) (lf 8855365002464456196160) (lf 141302345490649) (lf 141302345490649)) (lf 113643749955257345633878072))) (node (node (node (lf 25840603766799) (lf 9445881521099197104318) (lf 25840603766799) (lf 25840603766799)) (node (lf 133053390700690) (lf 7379400270195359711248) (lf 133053390700690) (lf 133053390700690)) (node (lf 131405532717199) (lf 8855364983772758523934) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846266603) (lf 9372062995410194464846) (lf 16846266603) (lf 16846266603))) (node (node (lf 47832447049751) (lf 3195149) (lf 47832447049751) (lf 47832447049751)) (node (lf 95507501207548606221221916) (lf 9150503874056812068880) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 5973385285) (lf 9371756733043346669614) (lf 5973385285) (lf 5973385285)) (lf 140203773452495)) (node (node (lf 8191210140627843104910) (lf 3490133) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200551866527) (lf 927847081589604376) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056403) (lf 8265042165009354391606) (lf 2056403) (lf 2056403)) (lf 139104933028083)) (node (node (lf 1515657) (lf 3211649) (lf 1515657) (lf 1515657)) (node (lf 126457663258758) (lf 9371783744745506291740) (lf 126457663258758) (lf 126457663258758)) (node (lf 9445746397716005191840) (lf 9150666030031676768320) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 141303956054201)))) (node (node (node (node (lf 1138821) (lf 70926889558077) (lf 1138821) (lf 1138821)) (node (lf 130304812916909) (lf 86867056025630) (lf 130304812916909) (lf 130304812916909)) (node (lf 119311039013001) (lf 8855401011470265925660) (lf 119311039013001) (lf 119311039013001)) (node (lf 1925349) (lf 9150593976835685220424) (lf 1925349) (lf 1925349))) (node (node (lf 113811198828687) (lf 70926621089889) (lf 113811198828687) (lf 113811198828687)) (node (lf 12282290327) (lf 6420241635954756255760) (lf 12282290327) (lf 12282290327)) (node (lf 62128917192781) (lf 8264925065921484406828) (lf 62128917192781) (lf 62128917192781)) (node (lf 110016824881924623630434348) (lf 9298240000213807661152) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 48930482233367) (lf 3277079) (lf 48930482233367) (lf 48930482233367)) (node (lf 7084401006900703232156) (lf 9150666003643397701648) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9076798002144061571222) (lf 8855364992568851546158) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141303419363565)) (node (node (lf 87046201075363972919787536) (lf 3309923) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691421881) (lf 123151745450008) (lf 106115691421881) (lf 106115691421881)) (node (lf 6510338079) (lf 9298122883533751631926) (lf 6510338079) (lf 6510338079)) (lf 113039213253971786519461942))) (node (node (node (lf 1368199) (lf 139104127525053) (lf 1368199) (lf 1368199)) (node (lf 131403384938639) (lf 1117004865827602467) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871749) (lf 8264925058224903012382) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443547845) (lf 8265105227498765598796) (lf 16443547845) (lf 16443547845))) (node (node (lf 114909770817679) (lf 141304358772929) (lf 114909770817679) (lf 114909770817679)) (node (lf 1116998273120780468) (lf 9297942718657935556624) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 114912858316945) (lf 864785692092792876) (lf 114912858316945) (lf 114912858316945)) (node (lf 9298240007368015970476) (lf 1949806) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 103914654638235) (lf 3326269) (lf 103914654638235) (lf 103914654638235)) (node (lf 34638576148527) (lf 1144000075715018776) (lf 34638576148527) (lf 34638576148527)) (node (lf 66526963769369) (lf 9372080992216517935150) (lf 66526963769369) (lf 66526963769369)) (lf 8892402629997261095088)) (node (node (lf 1008911880453079184) (lf 3482023) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9445602263833815416992) (lf 7084261378811794538524) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1843297) (lf 9372026955618059157562) (lf 1843297) (lf 1843297)) (lf 9372063017957968363702))) (node (node (node (lf 1663115) (lf 141304358985919) (lf 1663115) (lf 1663115)) (node (lf 8855301943827497320592) (lf 711647907975200784) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 100949364644900102929465358) (lf 9371810767442782191646) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175145191) (lf 1144027563506171982) (lf 16175145191) (lf 16175145191))) (node (node (lf 5704491033) (lf 3162371) (lf 5704491033) (lf 5704491033)) (node (lf 35738222026781) (lf 9298023783451228373008) (lf 35738222026781) (lf 35738222026781)) (node (lf 132506252353681) (lf 1116987273641623596) (lf 132506252353681) (lf 132506252353681)) (lf 110621361574202983892762670)) (node (node (lf 88521357582479) (lf 3342661) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115691405471) (lf 927837185984806936) (lf 106115691405471) (lf 106115691405471)) (node (lf 136354476007624) (lf 1144013269855010868) (lf 136354476007624) (lf 136354476007624)) (lf 68727597867093)) (node (node (lf 1368229) (lf 3449251) (lf 1368229) (lf 1368229)) (node (lf 125357748953220) (lf 9371729701549977747484) (lf 125357748953220) (lf 125357748953220)) (node (lf 141302345490593) (lf 963875879145603136) (lf 141302345490593) (lf 141302345490593)) (lf 136905775554745))) (node (node (node (lf 81604190059559036492267526) (lf 70927023841401) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16443187381) (lf 8264843985735028801552) (lf 16443187381) (lf 16443187381)) (node (lf 131406606491791) (lf 8265105202209998159902) (lf 131406606491791) (lf 131406606491791)) (node (lf 16040943819) (lf 1144031961552699476) (lf 16040943819) (lf 16040943819))) (node (node (lf 84023517546404981246148614) (lf 3326221) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 95509714816837451367415836) (lf 8265069165716397735952) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1761367) (lf 864786791604420654) (lf 1761367) (lf 1761367)) (lf 9372026984762366017742)) (node (node (lf 18144022470681) (lf 3211609) (lf 18144022470681) (lf 18144022470681)) (node (lf 140200551768223) (lf 1144019866924613656) (lf 140200551768223) (lf 140200551768223)) (node (lf 2056347) (lf 7896125297933001785398) (lf 2056347) (lf 2056347)) (lf 136905641205941)) (node (node (lf 12550791341) (lf 918813493921341456) (lf 12550791341) (lf 12550791341)) (node (lf 48933703852101) (lf 7896071240443822080028) (lf 48933703852101) (lf 48933703852101)) (node (lf 843877) (lf 9372062987713613070400) (lf 843877) (lf 843877)) (lf 9187586568371679461560)))) (node (node (node (node (lf 1204363) (lf 141304224768237) (lf 1204363) (lf 1204363)) (node (lf 61027123585039) (lf 783720897659125804) (lf 61027123585039) (lf 61027123585039)) (node (lf 15772262603) (lf 9150666010240467468316) (lf 15772262603) (lf 15772262603)) (node (lf 1990891) (lf 9372062992111659581512) (lf 1990891) (lf 1990891))) (node (node (lf 7600842271574581174410) (lf 116061638510497148659695712) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 135802505322663) (lf 7527046280379342618640) (lf 135802505322663) (lf 135802505322663)) (node (lf 53331750363153) (lf 7084360466799689891884) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057873101) (lf 9372063014101892137072) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10671595675) (lf 3522847) (lf 10671595675) (lf 10671595675)) (node (lf 9298023808193998979228) (lf 9372080975723843518480) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332287348809) (lf 1144009971320127534) (lf 53332287348809) (lf 53332287348809)) (lf 141303419363537)) (node (node (lf 123705863954589) (lf 3260781) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197744801) (lf 139646433132568) (lf 141300197744801) (lf 141300197744801)) (node (lf 6375989279) (lf 9371954895824997842998) (lf 6375989279) (lf 6375989279)) (lf 140204444672243))) (node (node (node (lf 9731907719) (lf 9445872513899808129212) (lf 9731907719) (lf 9731907719)) (node (lf 4362477585) (lf 1080977167783411779) (lf 4362477585) (lf 4362477585)) (node (lf 130306960629957) (lf 9371729702649489375262) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986864231) (lf 9150593979034708475980) (lf 7986864231) (lf 7986864231))) (node (node (lf 792721505079378056) (lf 141304224686305) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 138001528627387) (lf 7379517363785671557136) (lf 138001528627387) (lf 138001528627387)) (node (lf 132506252353743) (lf 9150449846254446313516) (lf 132506252353743) (lf 132506252353743)) (lf 62129856929871)) (node (node (lf 990895282853224602) (lf 3309887) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 69823216705583) (lf 927828389891653656) (lf 69823216705583) (lf 69823216705583)) (node (lf 103972048137830297584173080) (lf 864790090139303988) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 1990771)) (node (node (lf 15369347237) (lf 3277173) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115943860034904130) (lf 7084324429206577840156) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 70925010214945) (lf 8855337980866691924032) (lf 70925010214945) (lf 70925010214945)) (lf 9372058511608756486326))) (node (node (node (lf 5167751185) (lf 141304358887615) (lf 5167751185) (lf 5167751185)) (node (lf 12550840467) (lf 1008885487810838544) (lf 12550840467) (lf 12550840467)) (node (lf 114912858300559) (lf 9298059819944828796958) (lf 114912858300559) (lf 114912858300559)) (node (lf 15638241481) (lf 9371909873022863589454) (lf 15638241481) (lf 15638241481))) (node (node (lf 1243039678521868306) (lf 3227907) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 35738221977645) (lf 8265042144118633463824) (lf 35738221977645) (lf 35738221977645)) (node (lf 8855446076609906966672) (lf 9371954890327439704108) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 140203907735783)) (node (node (lf 122606352326799) (lf 3490127) (lf 122606352326799) (lf 122606352326799)) (node (lf 140200686117047) (lf 864791188308672536) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810643) (lf 9372026952319524274228) (lf 1810643) (lf 1810643)) (lf 68727329300533)) (node (node (lf 1908903) (lf 3391869) (lf 1908903) (lf 1908903)) (node (lf 13893181575) (lf 810733700471226396) (lf 13893181575) (lf 13893181575)) (node (lf 123709890896033) (lf 8265105220901695832128) (lf 123709890896033) (lf 123709890896033)) (lf 136905775456473))) (node (node (node (lf 81605370723245044590043142) (lf 70927023808625) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 134702859493557) (lf 6346391609265000529936) (lf 134702859493557) (lf 134702859493557)) (node (lf 53331750412365) (lf 9150593953745941037086) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941613) (lf 1117024657037197396) (lf 1941613) (lf 1941613))) (node (node (lf 100615985488007) (lf 3260687) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115557187741) (lf 963849490866536464) (lf 106115557187741) (lf 106115557187741)) (node (lf 14564384979) (lf 9298023799943902789678) (lf 14564384979) (lf 14564384979)) (lf 9372026984762097385646)) (node (node (lf 35736342749201) (lf 3342681) (lf 35736342749201) (lf 35736342749201)) (node (lf 9371810785588751483038) (lf 927853678659469336) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 8389402717) (lf 7896134305132256542774) (lf 8389402717) (lf 8389402717)) (lf 1117027414004498612)) (node (node (lf 102266259734666) (lf 139646432731160) (lf 102266259734666) (lf 102266259734666)) (node (lf 99135754527527676485861384) (lf 9298023790048298139676) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 827427) (lf 8265060189303468556360) (lf 827427) (lf 827427)) (lf 8523833403))))) (node (node (node (node (node (lf 155655) (lf 17114816755) (lf 155655) (lf 155655)) (node (lf 1417261) (lf 918820090991108124) (lf 1417261) (lf 1417261)) (node (lf 14564335817) (lf 8855355975473992138780) (lf 14564335817) (lf 14564335817)) (node (lf 942187) (lf 8265069196502723313736) (lf 942187) (lf 942187))) (node (node (lf 113809185431687) (lf 70927023611969) (lf 113809185431687) (lf 113809185431687)) (node (lf 65425170161687) (lf 711647911599128592) (lf 65425170161687) (lf 65425170161687)) (node (lf 44535523123217) (lf 6641611587432091074604) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129722466349) (lf 8855446079352376918102) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 963857191810515078) (lf 3227925) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 139100906021021) (lf 8265105194513416765456) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577667287) (lf 9371846805035894243374) (lf 16577667287) (lf 16577667287)) (lf 70926084202577)) (node (node (lf 35736342700049) (lf 3490145) (lf 35736342700049) (lf 35736342700049)) (node (lf 70922862583869) (lf 1117004865827602456) (lf 70922862583869) (lf 70922862583869)) (node (lf 16980353229) (lf 1080963973643927606) (lf 16980353229) (lf 16980353229)) (lf 66528440377399))) (node (node (node (lf 1105927) (lf 141304224719069) (lf 1105927) (lf 1105927)) (node (lf 131403519221903) (lf 927847081589604387) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679437) (lf 6420241643651337650206) (lf 1679437) (lf 1679437)) (node (lf 7852564549) (lf 9298086866831360507980) (lf 7852564549) (lf 7852564549))) (node (node (lf 2214731791) (lf 141304359002353) (lf 2214731791) (lf 2214731791)) (node (lf 8120639513) (lf 7084333429808762830864) (lf 8120639513) (lf 8120639513)) (node (lf 101553901283135817486237712) (lf 7896026213243641315372) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507057627309) (lf 1310752) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12550660251) (lf 3293473) (lf 12550660251) (lf 12550660251)) (node (lf 69823350956091) (lf 864776894657298456) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332287332425) (lf 9150593962542034059310) (lf 53332287332425) (lf 53332287332425)) (lf 141303419347153)) (node (node (lf 123705863938193) (lf 3244399) (lf 123705863938193) (lf 123705863938193)) (node (lf 141300197695649) (lf 1080987063388209176) (lf 141300197695649) (lf 141300197695649)) (node (lf 15101321375) (lf 9372080996614564446262) (lf 15101321375) (lf 15101321375)) (lf 140204444672183))) (node (node (node (lf 900799099506311300) (lf 70927023792191) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16174686383) (lf 1008923970718318659) (lf 16174686383) (lf 16174686383)) (node (lf 1062970472097464516) (lf 9371765731446508404766) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1958119) (lf 9298276018015710412876) (lf 1958119) (lf 1958119))) (node (node (lf 936845490254913672) (lf 141303419248833) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 16845889723) (lf 8855256889685120040976) (lf 16845889723) (lf 16845889723)) (node (lf 114912724066449) (lf 7600977387255553949740) (lf 114912724066449) (lf 114912724066449)) (lf 69826438291503)) (node (node (lf 34636831121431) (lf 3522881) (lf 34636831121431) (lf 34636831121431)) (node (lf 69823216607263) (lf 783720896249823256) (lf 69823216607263) (lf 69823216607263)) (node (lf 136904298930391) (lf 918833285667848244) (lf 136904298930391) (lf 136904298930391)) (lf 2007283)) (node (node (lf 11745419399) (lf 3228023) (lf 11745419399) (lf 11745419399)) (node (lf 125907840344261) (lf 7084333436405832597532) (lf 125907840344261) (lf 125907840344261)) (node (lf 106390194929471083827036192) (lf 9371864829330008408128) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 70926621122649))) (node (node (node (lf 1207006484530167818) (lf 9445881521099734106334) (lf 1207006484530167818) (lf 1207006484530167818)) (node (lf 133053390700724) (lf 6420169578360718196752) (lf 133053390700724) (lf 133053390700724)) (node (lf 131405666967695) (lf 9298077834343338311710) (lf 131405666967695) (lf 131405666967695)) (node (lf 1925227) (lf 9150666037728258162766) (lf 1925227) (lf 1925227))) (node (node (lf 30238650343447) (lf 3326211) (lf 30238650343447) (lf 30238650343447)) (node (lf 68723570810925) (lf 7896125277042280857616) (lf 68723570810925) (lf 68723570810925)) (node (lf 14430134419) (lf 9372080991117006307372) (lf 14430134419) (lf 14430134419)) (lf 140203773485263)) (node (node (lf 7010483411371519295630) (lf 3260753) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 140200551866551) (lf 1008906378532012056) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056415) (lf 8265006136212335362102) (lf 2056415) (lf 2056415)) (lf 112434528969722038816768052)) (node (node (lf 1515697) (lf 3383707) (lf 1515697) (lf 1515697)) (node (lf 15503908999) (lf 7896026204447548293148) (lf 15503908999) (lf 15503908999)) (node (lf 141302345375905) (lf 9150593972437638709312) (lf 141302345375905) (lf 141302345375905)) (lf 136905641238745)))) (node (node (node (node (lf 548883) (lf 9372081034555501134010) (lf 548883) (lf 548883)) (node (lf 12684992677) (lf 783713199668355102) (lf 12684992677) (lf 12684992677)) (node (lf 14564270217) (lf 1116978477548601372) (lf 14564270217) (lf 14564270217)) (node (lf 942115) (lf 1135017065582329928) (lf 942115) (lf 942115))) (node (node (lf 96217938911371) (lf 70926889525345) (lf 96217938911371) (lf 96217938911371)) (node (lf 12819292327) (lf 9150296708473952649232) (lf 12819292327) (lf 12819292327)) (node (lf 53331750395977) (lf 7379481350381815316524) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824881924623630630988) (lf 9372026971011221946454) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7896026205551422750854) (lf 3162391) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 139100905971885) (lf 9150593946049359642640) (lf 139100905971885) (lf 139100905971885)) (node (lf 16577716439) (lf 927837186387722286) (lf 16577716439) (lf 16577716439)) (lf 111225898279995991730552880)) (node (node (lf 87046200935750735069642768) (lf 3195235) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 96718788228421268288176160) (lf 1080977167783411736) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 6510338135) (lf 8265105215404137693238) (lf 6510338135) (lf 6510338135)) (lf 66528440148023))) (node (node (node (lf 10134610055) (lf 139104664527069) (lf 10134610055) (lf 10134610055)) (node (lf 12819226767) (lf 1008918473160097827) (lf 12819226767) (lf 12819226767)) (node (lf 7315497029) (lf 7084333437505344225310) (lf 7315497029) (lf 7315497029)) (node (lf 16443613413) (lf 1117004865827668044) (lf 16443613413) (lf 16443613413))) (node (node (lf 88520417992841) (lf 141304358969569) (lf 88520417992841) (lf 88520417992841)) (node (lf 12953526453) (lf 8264925050528321617936) (lf 12953526453) (lf 12953526453)) (node (lf 114912858317001) (lf 7379562415175108132908) (lf 114912858317001) (lf 114912858317001)) (node (lf 9298240007368016167116) (lf 1704016) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 4093911069) (lf 3244349) (lf 4093911069) (lf 4093911069)) (node (lf 35738356146207) (lf 1008892084880637976) (lf 35738356146207) (lf 35738356146207)) (node (lf 66526426865689) (lf 9298239972726016966702) (lf 66526426865689) (lf 66526426865689)) (lf 141303419117745)) (node (node (lf 1008894837821505680) (lf 3342703) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 9445602264933595545760) (lf 1135039055815114776) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 17114587343) (lf 8265069188806141919290) (lf 17114587343) (lf 17114587343)) (lf 140204310323415))) (node (node (node (lf 1171595) (lf 115457138711701987074490430) (lf 1171595) (lf 1171595)) (node (lf 12953460881) (lf 1144037459110920259) (lf 12953460881) (lf 12953460881)) (node (lf 61028331806735) (lf 8265006123018195828766) (lf 61028331806735) (lf 61028331806735)) (node (lf 8121098345) (lf 1008919572671791182) (lf 8121098345) (lf 8121098345))) (node (node (lf 1269907) (lf 9482770506746634698944) (lf 1269907) (lf 1269907)) (node (lf 1548349) (lf 7896071233846752313360) (lf 1548349) (lf 1548349)) (node (lf 132506252353737) (lf 9371864818334892130348) (lf 132506252353737) (lf 132506252353737)) (lf 110620845065368920025317422)) (node (node (lf 88521357615255) (lf 3227973) (lf 88521357615255) (lf 88521357615255)) (node (lf 96114251527134608588390430) (lf 1008900880973791256) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 136354476007638) (lf 1008905279020630068) (lf 136354476007638) (lf 136354476007638)) (lf 1990867)) (node (node (lf 1035927981531652230) (lf 3342711) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125358017413317) (lf 8264925057125391384604) (lf 125358017413317) (lf 125358017413317)) (node (lf 123710025179297) (lf 9150512907644345892928) (lf 123710025179297) (lf 123710025179297)) (lf 141303956300021))) (node (node (node (lf 43432789811215) (lf 9445881518900173848766) (lf 43432789811215) (lf 43432789811215)) (node (lf 1482805) (lf 7526974222785304559632) (lf 1482805) (lf 1482805)) (node (lf 16040845519) (lf 9150512888952648220702) (lf 16040845519) (lf 16040845519)) (node (lf 15906726091) (lf 9372081009808703979598) (lf 15906726091) (lf 15906726091))) (node (node (lf 84022336846697872777953286) (lf 3244301) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 95509714830349899919687724) (lf 9371864802941729341456) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7852466261) (lf 7896026214343152943150) (lf 7852466261) (lf 7852466261)) (lf 140203773452463)) (node (node (lf 8191210140627843072142) (lf 3359063) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 105015642808479) (lf 105558753935384) (lf 105015642808479) (lf 105015642808479)) (node (lf 1728667) (lf 9371846809433940754486) (lf 1728667) (lf 1728667)) (lf 136905641320629)) (node (node (lf 1908921) (lf 3244417) (lf 1908921) (lf 1908921)) (node (lf 126458200129670) (lf 7379562406379015110684) (lf 126458200129670) (lf 126458200129670)) (node (lf 9445746397716005126304) (lf 9298239982621621616704) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 9445854497302812360920)))) (node (node (node (node (lf 1204357) (lf 70926889492541) (lf 1204357) (lf 1204357)) (node (lf 130304812884133) (lf 1144001175226703902) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560262142083443753096) (lf 9371909845535072895004) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1990885) (lf 9298167929425630068808) (lf 1990885) (lf 1990885))) (node (node (lf 6420178585566483398790) (lf 70926621089857) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16577388711) (lf 6862963493724590800912) (lf 16577388711) (lf 16577388711)) (node (lf 53331750395921) (lf 8855220876281263800364) (lf 53331750395921) (lf 53331750395921)) (node (lf 110016824868412175078228012) (lf 9372026976508780085344) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5972959257) (lf 3293463) (lf 5972959257) (lf 5972959257)) (node (lf 9298023808194401697964) (lf 9298239956233342550032) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1777753) (lf 9150512897748741242926) (lf 1777753) (lf 1777753)) (lf 132507192107217)) (node (node (lf 87046201075363972785569808) (lf 3178861) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 106115691421857) (lf 131948912214040) (lf 106115691421857) (lf 106115691421857)) (node (lf 6376054863) (lf 9371909859828724056118) (lf 6376054863) (lf 6376054863)) (lf 113038991888536552793096246))) (node (node (node (lf 1677860873) (lf 9445872513900345131228) (lf 1677860873) (lf 1677860873)) (node (lf 131404458745999) (lf 113255335444515) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510062301381) (lf 8855220868584682405918) (lf 121510062301381) (lf 121510062301381)) (node (lf 15369543845) (lf 8855401037858544992332) (lf 15369543845) (lf 15369543845))) (node (node (lf 114910844559503) (lf 141304224751857) (lf 114910844559503) (lf 114910844559503)) (node (lf 1531963) (lf 9371729694952907980816) (lf 1531963) (lf 1531963)) (node (lf 123709085573321) (lf 7896071249239915102252) (lf 123709085573321) (lf 123709085573321)) (node (lf 9298226494919463764140) (lf 1998964) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 121508719763613) (lf 3162431) (lf 121508719763613) (lf 121508719763613)) (node (lf 34638576148511) (lf 783713199668314136) (lf 34638576148511) (lf 34638576148511)) (node (lf 66526426767385) (lf 819754093865517108) (lf 66526426767385) (lf 66526426767385)) (lf 9445818464107209818288)) (node (node (lf 1008911880453062800) (lf 3178869) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 565315) (lf 9371657643955939688476) (lf 565315) (lf 565315)) (node (lf 70925010280529) (lf 9372062984415078187066) (lf 70925010280529) (lf 70925010280529)) (lf 9372063017957968232630))) (node (node (node (lf 5167751179) (lf 141304358953199) (lf 5167751179) (lf 5167751179)) (node (lf 12550856885) (lf 918813493921251344) (lf 12550856885) (lf 12550856885)) (node (lf 12322920488879339945998) (lf 7527172388865490616350) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712016103) (lf 8265105228598277226574) (lf 16712016103) (lf 16712016103))) (node (node (lf 5704687641) (lf 3187075) (lf 5704687641) (lf 5704687641)) (node (lf 68723839311931) (lf 9371810759746200797200) (lf 68723839311931) (lf 68723839311931)) (node (lf 8855446076609906966728) (lf 1144008871808499756) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 140203907735787)) (node (node (lf 105014166282391) (lf 3375433) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200686117051) (lf 1008901980485435416) (lf 140200686117051) (lf 140200686117051)) (node (lf 778333) (lf 8855401024664405458996) (lf 778333) (lf 778333)) (lf 68727597867061)) (node (node (lf 1450151) (lf 3506553) (lf 1450151) (lf 1450151)) (node (lf 125358017388676) (lf 7084360458003596869660) (lf 125358017388676) (lf 125358017388676)) (node (lf 123709890961617) (lf 1116998268757901376) (lf 123709890961617) (lf 123709890961617)) (lf 141303956300009))) (node (node (node (lf 81605370651179753903570950) (lf 70927023841393) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12685058213) (lf 8855139796094808195088) (lf 12685058213) (lf 12685058213)) (node (lf 8781650092566125297806) (lf 8855401012569777553438) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958123) (lf 1080987063388209236) (lf 1958123) (lf 1958123))) (node (node (lf 84023517546408279848181766) (lf 3162383) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 95509714830349899516968988) (lf 8855364976076177129488) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 65426915254295) (lf 8265006131814288850990) (lf 65426915254295) (lf 65426915254295)) (lf 9372026984762366017710)) (node (node (lf 18144022437905) (lf 3227993) (lf 18144022437905) (lf 18144022437905)) (node (lf 7084410014100092207262) (lf 918844280247222296) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9224371956932425629850) (lf 8265060179407863906358) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1135043461982863588)) (node (node (lf 15772115117) (lf 927820693310300176) (lf 15772115117) (lf 15772115117)) (node (lf 12101532535098593321028) (lf 8265006121918684200988) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 876645) (lf 9372081002112122585152) (lf 876645) (lf 876645)) (lf 9445854497302006923448)))) (node (node (node (node (lf 80273610948740) (lf 141304224768189) (lf 80273610948740) (lf 80273610948740)) (node (lf 12819243183) (lf 864785690750451747) (lf 12819243183) (lf 12819243183)) (node (lf 13758980235) (lf 9298239962830412316700) (lf 13758980235) (lf 13758980235)) (node (lf 133056612319460) (lf 927853679062138956) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 7600842271574581174406) (lf 116061638510497148659695680) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 135802505322647) (lf 7600833256674315042832) (lf 135802505322647) (lf 135802505322647)) (node (lf 62127843385361) (lf 7379508371979579588652) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104396091621) (lf 9372081028500401651824) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10537361547) (lf 3178785) (lf 10537361547) (lf 10537361547)) (node (lf 1564735) (lf 711654505045000216) (lf 1564735) (lf 1564735)) (node (lf 66526963769431) (lf 8265105211006091182126) (lf 66526963769431) (lf 66526963769431)) (lf 141303419363505)) (node (node (lf 106113677910161) (lf 3309933) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115557171361) (lf 1008923970718318616) (lf 106115557171361) (lf 106115557171361)) (node (lf 8523603999) (lf 9150666024534118629430) (lf 8523603999) (lf 8523603999)) (lf 136905775538391))) (node (node (node (lf 13490004103) (lf 9335178535360133824700) (lf 13490004103) (lf 13490004103)) (node (lf 7583703057) (lf 1135020364117164067) (lf 7583703057) (lf 7583703057)) (node (lf 8707854109071898132676) (lf 7600878300367170224158) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040927463) (lf 9371954907919625748556) (lf 16040927463) (lf 16040927463))) (node (node (lf 936836693155233928) (lf 141304224555201) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1548475) (lf 7527091316375616405520) (lf 1548475) (lf 1548475)) (node (lf 123709085573265) (lf 9298023798844391161900) (lf 123709085573265) (lf 123709085573265)) (lf 69826572574799)) (node (node (lf 120958896808090) (lf 3326271) (lf 120958896808090) (lf 120958896808090)) (node (lf 69823216705567) (lf 86867055984664) (lf 69823216705567) (lf 69823216705567)) (node (lf 103972048106303450790821912) (lf 9150449850652492824628) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 7986913395)) (node (node (lf 12148056197) (lf 3309941) (lf 12148056197) (lf 12148056197)) (node (lf 11953868503918762827842) (lf 7527046286976412385308) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 106390194929471084095537232) (lf 9371846814931498893376) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 2039929))) (node (node (node (lf 5167751197) (lf 140204578889967) (lf 5167751197) (lf 5167751197)) (node (lf 12550856851) (lf 1080943082922508304) (lf 12550856851) (lf 12550856851)) (node (lf 14966989007) (lf 9371846796239801221150) (lf 14966989007) (lf 14966989007)) (node (lf 16712081641) (lf 8855446074954330406990) (lf 16712081641) (lf 16712081641))) (node (node (lf 1243039680132481042) (lf 3252619) (lf 1243039680132481042) (lf 1243039680132481042)) (node (lf 35738221977629) (lf 8855337954478412857360) (lf 35738221977629) (lf 35738221977629)) (node (lf 8855446076609906933904) (lf 9150666019036560490540) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 132507192058063)) (node (node (lf 87421577519247) (lf 3539279) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115691307167) (lf 918834384642424856) (lf 106115691307167) (lf 106115691307167)) (node (lf 1810635) (lf 9372062981116543303732) (lf 1810635) (lf 1810635)) (lf 68727329169461)) (node (node (lf 1450149) (lf 3416479) (lf 1450149) (lf 1450149)) (node (lf 15503909065) (lf 8264952078723155656732) (lf 15503909065) (lf 15503909065)) (node (lf 141302345474209) (lf 8855401031261475225664) (lf 141302345474209) (lf 141302345474209)) (lf 136905775325369))) (node (node (node (lf 81605370723245044522893318) (lf 70927023808609) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 134702859460773) (lf 6420178585559972954128) (lf 134702859460773) (lf 134702859460773)) (node (lf 62127843434573) (lf 9150666011339979096094) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727060930667) (lf 1135039055815114836) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 118208171532423) (lf 3293455) (lf 118208171532423) (lf 118208171532423)) (node (lf 139101174472891) (lf 1008885487811330064) (lf 139101174472891) (lf 139101174472891)) (node (lf 135804250415315) (lf 9371810776238875213870) (lf 135804250415315) (lf 135804250415315)) (lf 9372022478413690945710)) (node (node (lf 53328528793617) (lf 3318163) (lf 53328528793617) (lf 53328528793617)) (node (lf 9371810785588483047582) (lf 112155823800344) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8389369941) (lf 8265069186607118663734) (lf 8389369941) (lf 8389369941)) (lf 1135041812513980596)) (node (node (lf 128655344124076) (lf 783712100156727324) (lf 128655344124076) (lf 128655344124076)) (node (lf 14027399365) (lf 9371810766343270563868) (lf 14027399365) (lf 14027399365)) (node (lf 876647) (lf 8855355999663247949896) (lf 876647) (lf 876647)) (lf 17114833147))))) (node (node (node (node (node (lf 548871) (lf 17114816747) (lf 548871) (lf 548871)) (node (lf 7315365933) (lf 927827290380066844) (lf 7315365933) (lf 7315365933)) (node (lf 15638077641) (lf 9371864809538799108124) (lf 15638077641) (lf 15638077641)) (node (lf 876611) (lf 8855365006862502707272) (lf 876611) (lf 876611))) (node (node (lf 96217938927759) (lf 70926889590897) (lf 96217938927759) (lf 96217938927759)) (node (lf 12819308727) (lf 7895918111459421437968) (lf 12819308727) (lf 12819308727)) (node (lf 62128917192783) (lf 6715398563727063498796) (lf 62128917192783) (lf 62128917192783)) (node (lf 68726792429645) (lf 9150593984532266614870) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 963870386419851410) (lf 3277077) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 139101174472885) (lf 8855401004873196158992) (lf 139101174472885) (lf 139101174472885)) (node (lf 14564384919) (lf 8855355985369596788782) (lf 14564384919) (lf 14564384919)) (lf 70926084186193)) (node (node (lf 53328528744465) (lf 3514795) (lf 53328528744465) (lf 53328528744465)) (node (lf 70922862583841) (lf 113255335444504) (lf 70922862583841) (lf 70922862583841)) (node (lf 14832738461) (lf 1116992771199762486) (lf 14832738461) (lf 14832738461)) (lf 69827109511255))) (node (node (node (lf 1543626759) (lf 141304224719037) (lf 1543626759) (lf 1543626759)) (node (lf 12819226791) (lf 1144019866924613667) (lf 12819226791) (lf 12819226791)) (node (lf 59928820162629) (lf 6715389548831227346974) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906709733) (lf 963882476215369804) (lf 15906709733) (lf 15906709733))) (node (node (lf 5435957263) (lf 141304359002337) (lf 5435957263) (lf 5435957263)) (node (lf 12416639157) (lf 7379481334988652527632) (lf 12416639157) (lf 12416639157)) (node (lf 101553901350691461298487312) (lf 8264961094718503436332) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 139104127590605) (lf 1540156) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 6862900449933387776138) (lf 3326241) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356211759) (lf 918820090991050776) (lf 35738356211759) (lf 35738356211759)) (node (lf 66526963769429) (lf 9298167915131978907694) (lf 66526963769429) (lf 66526963769429)) (lf 141303419347121)) (node (node (lf 123708011454621) (lf 3260783) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197630113) (lf 1117015860944044056) (lf 141300197630113) (lf 141300197630113)) (node (lf 14967038159) (lf 8265006138411358617658) (lf 14967038159) (lf 14967038159)) (lf 136905775308983))) (node (node (node (lf 1138699) (lf 70927023726655) (lf 1138699) (lf 1138699)) (node (lf 12953460909) (lf 1080981565829988387) (lf 12953460909) (lf 12953460909)) (node (lf 1062970472298815684) (lf 8855274911780210950174) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16040911015) (lf 9372062994310682837068) (lf 16040911015) (lf 16040911015))) (node (node (lf 1204243) (lf 9482770506747171700960) (lf 1204243) (lf 1204243)) (node (lf 12819325083) (lf 7379562399781945344016) (lf 12819325083) (lf 12819325083)) (node (lf 132506252353741) (lf 918828887621337132) (lf 132506252353741) (lf 132506252353741)) (lf 69826438094895)) (node (node (lf 34636831121423) (lf 3547567) (lf 34636831121423) (lf 34636831121423)) (node (lf 96114251527134608856891438) (lf 864785690750451736) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 136903762043081) (lf 9150503893848021368884) (lf 136903762043081) (lf 136903762043081)) (lf 16846348531)) (node (node (lf 15503581351) (lf 3252619) (lf 15503581351) (lf 15503581351)) (node (lf 112713432342661) (lf 7379481341585722294300) (lf 112713432342661) (lf 112713432342661)) (node (lf 106390194929469984315408416) (lf 7896134310629814681664) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (lf 113643491687329514818043960))) (node (node (node (lf 1207006484530167824) (lf 9445881521099734106302) (lf 1207006484530167824) (lf 1207006484530167824)) (node (lf 133053122248850) (lf 6641530507245635469328) (lf 133053122248850) (lf 133053122248850)) (node (lf 16040714443) (lf 9371864810638310735902) (lf 16040714443) (lf 16040714443)) (node (lf 7449976939) (lf 9298239990318203011150) (lf 7449976939) (lf 7449976939))) (node (node (lf 47830836387863) (lf 3350935) (lf 47830836387863) (lf 47830836387863)) (node (lf 68723570810909) (lf 8265060158517142978576) (lf 68723570810909) (lf 68723570810909)) (node (lf 133055269986450) (lf 7084360467899201519662) (lf 133055269986450) (lf 133055269986450)) (lf 140203773485231)) (node (node (lf 8191075032088930599054) (lf 3293521) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105015911243935) (lf 1080963973643681816) (lf 105015911243935) (lf 105015911243935)) (node (lf 1826971) (lf 8855301946572114755638) (lf 1826971) (lf 1826971)) (lf 112434676543674628493180980)) (node (node (lf 1450121) (lf 3506559) (lf 1450121) (lf 1450121)) (node (lf 126458200178888) (lf 8855256896282189807644) (lf 126458200178888) (lf 126458200178888)) (node (lf 9445746397716005191888) (lf 9298167925027583557696) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 136905641107641)))) (node (node (node (node (lf 9518817198302440800262) (lf 2072701) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 15906218149) (lf 918821190502735902) (lf 15906218149) (lf 15906218149)) (node (lf 119311039013061) (lf 1144000075715477532) (lf 119311039013061) (lf 119311039013061)) (node (lf 106994141370981130044981282) (lf 8855401035659521736776) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 113810124955787) (lf 70926889525313) (lf 113810124955787) (lf 113810124955787)) (node (lf 12819292311) (lf 9297870661063897497616) (lf 12819292311) (lf 12819292311)) (node (lf 62127843418185) (lf 7527055302971760164908) (lf 62127843418185) (lf 62127843418185)) (node (lf 110016824881924623630630956) (lf 9372081014206750490710) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 2214797335) (lf 3211543) (lf 2214797335) (lf 2214797335)) (node (lf 139100905971869) (lf 9298167898639304491024) (lf 139100905971869) (lf 139100905971869)) (node (lf 14967038103) (lf 7896134300734210031662) (lf 14967038103) (lf 14967038103)) (lf 111225898279994892218925104)) (node (node (lf 87046201075363972919820312) (lf 3228003) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 96718788228421268019740704) (lf 1144027563506122776) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 6510338127) (lf 8855401025763917086774) (lf 6510338127) (lf 6510338127)) (lf 113039213253971786519593046))) (node (node (node (lf 1171591) (lf 139104664527037) (lf 1171591) (lf 1171591)) (node (lf 16040583343) (lf 1080976068271767587) (lf 16040583343) (lf 16040583343)) (node (lf 114912724082885) (lf 783713202218582046) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676933) (lf 1135019264605585484) (lf 15906676933) (lf 15906676933))) (node (node (lf 114908697059465) (lf 141304358969537) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622837) (lf 8855220860888101011472) (lf 16711622837) (lf 16711622837)) (node (lf 123709085573325) (lf 7527136367765052981292) (lf 123709085573325) (lf 123709085573325)) (node (lf 9298240007368016167084) (lf 1769560) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 4093911069) (lf 3277117) (lf 4093911069) (lf 4093911069)) (node (lf 69823350956079) (lf 1080949679992307736) (lf 69823350956079) (lf 69823350956079)) (node (lf 66526963769417) (lf 9372026949020989390894) (lf 66526963769417) (lf 66526963769417)) (lf 9445818464107210014928)) (node (node (lf 1008911880453079196) (lf 3375473) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9445602264933595480224) (lf 1144046255204073496) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 14966972575) (lf 8855364999165921312826) (lf 14966972575) (lf 14966972575)) (lf 140204310192311))) (node (node (node (lf 13624270987) (lf 141304358985975) (lf 13624270987) (lf 13624270987)) (node (lf 16174817457) (lf 1144050653250650147) (lf 16174817457) (lf 16174817457)) (node (lf 61029271330831) (lf 8855301933377975222302) (lf 61029271330831) (lf 61029271330831)) (node (lf 7584161865) (lf 1080977167783460942) (lf 7584161865) (lf 7584161865))) (node (node (lf 1728659) (lf 9482770504547611443392) (lf 1728659) (lf 1728659)) (node (lf 35738222026805) (lf 8265006115321614434320) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709085524113) (lf 8855364991469339918380) (lf 123709085524113) (lf 123709085524113)) (lf 110621361578709332567638062)) (node (node (lf 88521357615247) (lf 3260741) (lf 88521357615247) (lf 88521357615247)) (node (lf 96114251522628260181950494) (lf 1144008871808172056) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 136354006221000) (lf 1080962874132299828) (lf 136354006221000) (lf 136354006221000)) (lf 2007157)) (node (node (lf 466993) (lf 3375481) (lf 466993) (lf 466993)) (node (lf 112163609419908) (lf 9150368772665060474908) (lf 112163609419908) (lf 112163609419908)) (node (lf 141302345490641) (lf 9298086860234290741312) (lf 141302345490641) (lf 141302345490641)) (lf 136905775554793))) (node (node (node (lf 43433863553039) (lf 9408965512754617893054) (lf 43433863553039) (lf 43433863553039)) (node (lf 7852236853) (lf 7600761199080276983824) (lf 7852236853) (lf 7852236853)) (node (lf 14966972559) (lf 9298086841542593069086) (lf 14966972559) (lf 14966972559)) (node (lf 1941739) (lf 1008923970718318676) (lf 1941739) (lf 1941739))) (node (node (lf 84023517438318590189256710) (lf 3260685) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 95509714830349899919687708) (lf 927820693713305616) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 7852433477) (lf 9371765740242601426990) (lf 7852433477) (lf 7852433477)) (lf 131407143362735)) (node (node (lf 8191210140077751713934) (lf 3490135) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551833775) (lf 1008911876090232856) (lf 140200551833775) (lf 140200551833775)) (node (lf 2056395) (lf 7600977392753112088630) (lf 2056395) (lf 2056395)) (lf 139104933028069)) (node (node (lf 1908873) (lf 3342721) (lf 1908873) (lf 1908873)) (node (lf 126458200178822) (lf 7600923335263932383260) (lf 126458200178822) (lf 126458200178822)) (node (lf 9445746397715736690848) (lf 9372026958916594040896) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 9445854497302812360888)))) (node (node (node (node (lf 1138823) (lf 68727329366077) (lf 1138823) (lf 1138823)) (node (lf 1062952877965025444) (lf 1144001175226966046) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 5302231115) (lf 9298167905236374257692) (lf 5302231115) (lf 5302231115)) (node (lf 1925351) (lf 9371954905720602493000) (lf 1925351) (lf 1925351))) (node (node (lf 7600770206283894702214) (lf 70926620958785) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16577388695) (lf 7084324422609508073488) (lf 16577388695) (lf 16577388695)) (node (lf 62127843418129) (lf 9297942734051098345516) (lf 62127843418129) (lf 62127843418129)) (node (lf 110016824881924623227781164) (lf 9372063005305799114848) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 84628054252200188107210760) (lf 3326231) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9298023808194401697948) (lf 9372026932528314974224) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332287348821) (lf 9371873826633658515502) (lf 53332287348821) (lf 53332287348821)) (lf 132507192107185)) (node (node (lf 88521357631633) (lf 3195245) (lf 88521357631633) (lf 88521357631633)) (node (lf 141300197744829) (lf 136347495596056) (lf 141300197744829) (lf 141300197744829)) (node (lf 8523604055) (lf 8855446061760190873654) (lf 8523604055) (lf 8523604055)) (lf 113039213253971785714155574))) (node (node (node (lf 4899086345) (lf 9445872513900345131196) (lf 4899086345) (lf 4899086345)) (node (lf 8781505959783715618958) (lf 1008919572671741987) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323589) (lf 9150368773764572102686) (lf 130306155323589) (lf 130306155323589)) (node (lf 9003074085041038983332) (lf 9371909871923351961676) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114909770817673) (lf 141304224751841) (lf 114909770817673) (lf 114909770817673)) (node (lf 12819341499) (lf 810727103401459728) (lf 12819341499) (lf 12819341499)) (node (lf 132505178595529) (lf 8265006130714777223212) (lf 132505178595529) (lf 132505178595529)) (node (lf 9298240007367613317292) (lf 2015350) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 103364831715482) (lf 3244351) (lf 103364831715482) (lf 103364831715482)) (node (lf 69823216705591) (lf 819741997224149016) (lf 69823216705591) (lf 69823216705591)) (node (lf 103972048137830297584173128) (lf 8855256909476329340980) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 9445818464106941382832)) (node (node (lf 12148121765) (lf 3195253) (lf 12148121765) (lf 12148121765)) (node (lf 1613893) (lf 6420241642551826022428) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 7527172407557188288576) (lf 53332287299617) (lf 53332287299617)) (lf 9150697582724241866934))) (node (node (node (lf 3020136465) (lf 141304358953183) (lf 3020136465) (lf 3020136465)) (node (lf 12282405011) (lf 79170474541072) (lf 12282405011) (lf 12282405011)) (node (lf 14027448523) (lf 8265042151815214858270) (lf 14027448523) (lf 14027448523)) (node (lf 16175145189) (lf 8855401038958056620110) (lf 16175145189) (lf 16175145189))) (node (node (lf 5704687645) (lf 3195139) (lf 5704687645) (lf 5704687645)) (node (lf 68723570860077) (lf 7527172381168909221904) (lf 68723570860077) (lf 68723570860077)) (node (lf 8265082710607389065360) (lf 8855401020266358947884) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 132507192090831)) (node (node (lf 122606352326807) (lf 3424585) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115691372719) (lf 1080959575597105176) (lf 106115691372719) (lf 106115691372719)) (node (lf 761931) (lf 8855446060660679245876) (lf 761931) (lf 761931)) (lf 66528305913909)) (node (node (lf 1515687) (lf 3187075) (lf 1515687) (lf 1515687)) (node (lf 14430101705) (lf 7379508363183486566428) (lf 14430101705) (lf 14430101705)) (node (lf 141302345474265) (lf 1135012667535818816) (lf 141302345474265) (lf 141302345474265)) (lf 141303956299993))) (node (node (node (lf 81605370723237347941498886) (lf 70927023841377) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16443220149) (lf 9297861653864642740240) (lf 16443220149) (lf 16443220149)) (node (lf 1712209) (lf 9371909846634584522782) (lf 1712209) (lf 1712209)) (node (lf 2056427) (lf 1117015860944044116) (lf 2056427) (lf 2056427))) (node (node (lf 84023517546408279781031942) (lf 3211535) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115557187765) (lf 9298086833846011674640) (lf 106115557187765) (lf 106115557187765)) (node (lf 12618104422856315822162) (lf 8855301942174068244526) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 8855513644349823500462)) (node (node (lf 35736342749209) (lf 3277145) (lf 35736342749209) (lf 35736342749209)) (node (lf 9371810785588751548590) (lf 109956800512024) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 6510321749) (lf 8855355989767643299894) (lf 6510321749) (lf 6510321749)) (lf 9298276040563618513076)) (node (node (lf 12550791307) (lf 927820693310562320) (lf 12550791307) (lf 12550791307)) (node (lf 12101460473106039078920) (lf 8855301932278463594524) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 942181) (lf 918844280784126024) (lf 942181) (lf 942181)) (lf 9445854496202495295672)))) (node (node (node (node (lf 13221568645) (lf 139105067245805) (lf 13221568645) (lf 13221568645)) (node (lf 11879702671) (lf 864785690951942188) (lf 11879702671) (lf 11879702671)) (node (lf 15772278987) (lf 9372026939125384740892) (lf 15772278987) (lf 15772278987)) (node (lf 1876069) (lf 8265069198701746569292) (lf 1876069) (lf 1876069))) (node (node (lf 7600842271574514024582) (lf 116061638510497148659564608) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 9076653869361651826838) (lf 8855211853688846254096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 62128917192721) (lf 9297969755648862617644) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057823949) (lf 9372081032898448162936) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12550643867) (lf 3211553) (lf 12550643867) (lf 12550643867)) (node (lf 35738356244535) (lf 774704900767711256) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287348761) (lf 8855401021365870575662) (lf 53332287348761) (lf 53332287348761)) (lf 132507191877809)) (node (node (lf 123705863954577) (lf 3342701) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115557105825) (lf 1080981565829988376) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101321431) (lf 9298239977124063477814) (lf 15101321431) (lf 15101321431)) (lf 136905775538359))) (node (node (node (lf 9731907717) (lf 9445872510601273245884) (lf 9731907717) (lf 9731907717)) (node (lf 11879702701) (lf 138546787287075) (lf 11879702701) (lf 11879702701)) (node (lf 990906280989769924) (lf 819741999237611550) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16577798375) (lf 9150666036628746534988) (lf 16577798375) (lf 16577798375))) (node (node (lf 936845489248256136) (lf 141303956250849) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12685107355) (lf 819734302656217104) (lf 12685107355) (lf 12685107355)) (node (lf 132505178595473) (lf 9371810775139363586092) (lf 132505178595473) (lf 132505178595473)) (lf 69826572574767)) (node (node (lf 120958896832669) (lf 3350935) (lf 120958896832669) (lf 120958896832669)) (node (lf 34638307647519) (lf 963857187447488536) (lf 34638307647519) (lf 34638307647519)) (node (lf 103972048137830297584074776) (lf 9298023803242437673012) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 16577896691)) (node (node (lf 15369412773) (lf 3342709) (lf 15369412773) (lf 15369412773)) (node (lf 11953940561512800755778) (lf 9297933718055750565916) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 106389051217826615441096736) (lf 7600977398250670227520) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 70926621139061))) (node (node (node (lf 1206988891270283274) (lf 140204310388959) (lf 1206988891270283274) (lf 1206988891270283274)) (node (lf 16308986039) (lf 1116971880478343184) (lf 16308986039) (lf 16308986039)) (node (lf 16040730831) (lf 8265060166213724373022) (lf 16040730831) (lf 16040730831)) (node (lf 16175145161) (lf 9150593980134220103758) (lf 16175145161) (lf 16175145161))) (node (node (lf 1243039680132513810) (lf 3260675) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 68723839311925) (lf 9371846788543219826704) (lf 68723839311925) (lf 68723839311925)) (node (lf 8855446076609772716176) (lf 9298239971626505338924) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 140203907735759)) (node (node (lf 105014031999119) (lf 3178833) (lf 105014031999119) (lf 105014031999119)) (node (lf 140200686117039) (lf 927841584031383576) (lf 140200686117039) (lf 140200686117039)) (node (lf 2056413) (lf 9372080995515052818484) (lf 2056413) (lf 2056413)) (lf 112434676557187077582389332)) (node (node (lf 1515685) (lf 3441021) (lf 1515685) (lf 1515685)) (node (lf 14430052487) (lf 9297969746852769595420) (lf 14430052487) (lf 14430052487)) (node (lf 141302345441489) (lf 9298122889031309770816) (lf 141302345441489) (lf 141302345441489)) (lf 141303956283625))) (node (node (node (lf 113809185431691) (lf 70927023808577) (lf 113809185431691) (lf 113809185431691)) (node (lf 1098981675520925860) (lf 6715326490739862650896) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 44535523155985) (lf 9298239963929923944478) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727060930661) (lf 1144046255204073556) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 118209782210711) (lf 3326223) (lf 118209782210711) (lf 118209782210711)) (node (lf 103916399665325) (lf 1080943082922999824) (lf 103916399665325) (lf 103916399665325)) (node (lf 14967054551) (lf 7527172397661583638574) (lf 14967054551) (lf 14967054551)) (lf 1974385)) (node (node (lf 18143888220177) (lf 3375457) (lf 18143888220177) (lf 18143888220177)) (node (lf 9371806279240076607646) (lf 963882476215304216) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15101305037) (lf 8855364996966898057270) (lf 15101305037) (lf 15101305037)) (lf 1135043461982748852)) (node (node (lf 128654538801290) (lf 810733698323603484) (lf 128654538801290) (lf 128654538801290)) (node (lf 14564270277) (lf 900805693018800156) (lf 14564270277) (lf 14564270277)) (node (lf 942183) (lf 9150503904843137646664) (lf 942183) (lf 942183)) (lf 16980599027))))) (node (node (node (node (node (lf 155659) (lf 17114816699) (lf 155659) (lf 155659)) (node (lf 12685025453) (lf 1080949679992365084) (lf 12685025453) (lf 12685025453)) (node (lf 14027399305) (lf 927827290783072284) (lf 14027399305) (lf 14027399305)) (node (lf 876579) (lf 1080973869248577608) (lf 876579) (lf 876579))) (node (node (lf 113810124972175) (lf 70926889590881) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416639127) (lf 8264852992934283558928) (lf 12416639127) (lf 12416639127)) (node (lf 53331750412305) (lf 6862972516317008347180) (lf 53331750412305) (lf 53331750412305)) (node (lf 68726792429613) (lf 9371954913417183887446) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 963870385950048390) (lf 3293461) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 139101174472877) (lf 9371909838938003128336) (lf 139101174472877) (lf 139101174472877)) (node (lf 135804250415255) (lf 9150503890549486485550) (lf 135804250415255) (lf 135804250415255)) (lf 111225898279995991999184976)) (node (node (lf 53330676293657) (lf 3539297) (lf 53330676293657) (lf 53330676293657)) (node (lf 70922862567457) (lf 963883575726948376) (lf 70922862567457) (lf 70922862567457)) (node (lf 16980353181) (lf 1135007169977679926) (lf 16980353181) (lf 16980353181)) (lf 69827109511223))) (node (node (node (lf 10134560903) (lf 141304224653501) (lf 10134560903) (lf 10134560903)) (node (lf 11745419407) (lf 918844280247222307) (lf 11745419407) (lf 11745419407)) (node (lf 5436448837) (lf 7084324430306089467934) (lf 5436448837) (lf 5436448837)) (node (lf 16443580645) (lf 1008918473160163404) (lf 16443580645) (lf 16443580645))) (node (node (lf 44532435656719) (lf 141304359002305) (lf 44532435656719) (lf 44532435656719)) (node (lf 12953526455) (lf 7527055287578597376016) (lf 12953526455) (lf 12953526455)) (node (lf 101553901350691461298454544) (lf 8855256905078282829868) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 130307497500845) (lf 1556542) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1286173) (lf 3178813) (lf 1286173) (lf 1286173)) (node (lf 35738356211743) (lf 927827290380009496) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332287332377) (lf 9371954891426951331886) (lf 53332287332377) (lf 53332287332377)) (lf 132507057660081)) (node (node (lf 123708011454609) (lf 3285391) (lf 123708011454609) (lf 123708011454609)) (node (lf 7121298999747529801888) (lf 1144037459110920216) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 17114587351) (lf 9298023806540972556346) (lf 17114587351) (lf 17114587351)) (lf 140204310421719))) (node (node (node (lf 122891) (lf 69826975227967) (lf 122891) (lf 122891)) (node (lf 11879686289) (lf 1080981565829988419) (lf 11879686289) (lf 11879686289)) (node (lf 1695823) (lf 7527136360068471586846) (lf 1695823) (lf 1695823)) (node (lf 2023655) (lf 9372081008709192351820) (lf 2023655) (lf 2023655))) (node (node (lf 188435) (lf 9482770506747171700928) (lf 188435) (lf 188435)) (node (lf 1532059) (lf 7527136352371890192400) (lf 1532059) (lf 1532059)) (node (lf 123709085556881) (lf 8265060173910305767468) (lf 123709085556881) (lf 123709085556881)) (lf 110621361578709332567834702)) (node (node (lf 34636696838159) (lf 3178821) (lf 34636696838159) (lf 34636696838159)) (node (lf 96114251527134608856891422) (lf 918828887084204056) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 136904298930377) (lf 927840484922605620) (lf 136904298930377) (lf 136904298930377)) (lf 2023667)) (node (node (lf 12282290311) (lf 3277175) (lf 12282290311) (lf 12282290311)) (node (lf 125907571875973) (lf 7600842270470639566876) (lf 125907571875973) (lf 125907571875973)) (node (lf 123710025179345) (lf 8265069192104676802624) (lf 123710025179345) (lf 123710025179345)) (lf 113643749955258445145505848))) (node (node (node (lf 1171471) (lf 9445881521099733975230) (lf 1171471) (lf 1171471)) (node (lf 133053390684306) (lf 7084252365015470014480) (lf 133053390684306) (lf 133053390684306)) (node (lf 13893197967) (lf 8265069173412979130398) (lf 13893197967) (lf 13893197967)) (node (lf 16040960235) (lf 9372026966613175435342) (lf 16040960235) (lf 16040960235))) (node (node (lf 47832447000599) (lf 3178765) (lf 47832447000599) (lf 47832447000599)) (node (lf 68723570745373) (lf 8855355968876922372112) (lf 68723570745373) (lf 68723570745373)) (node (lf 64327403610181) (lf 810743596075876398) (lf 64327403610181) (lf 64327403610181)) (lf 131407411798191)) (node (node (lf 8191210140627843104918) (lf 3342673) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551866543) (lf 1144014369366392856) (lf 140200551866543) (lf 140200551866543)) (node (lf 1728715) (lf 9298023804341949300790) (lf 1728715) (lf 1728715)) (lf 112434676557187076642734132)) (node (node (lf 1908913) (lf 3178881) (lf 1908913) (lf 1908913)) (node (lf 117661570236550) (lf 9371765730346996776988) (lf 117661570236550) (lf 117661570236550)) (node (lf 8302034753247350751392) (lf 9371954901322555981888) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 141303956185305)))) (node (node (node (node (lf 1106053) (lf 70926889558125) (lf 1106053) (lf 1106053)) (node (lf 15906349229) (lf 918821190502998046) (lf 15906349229) (lf 15906349229)) (node (lf 128107668971721) (lf 8265105201110486532124) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892581) (lf 8855446071655795523656) (lf 1892581) (lf 1892581))) (node (node (lf 96217938911367) (lf 70926889394241) (lf 96217938911367) (lf 96217938911367)) (node (lf 16577454263) (lf 9371657637358869921808) (lf 16577454263) (lf 16577454263)) (node (lf 44535388905489) (lf 7600842279266732589100) (lf 44535388905489) (lf 44535388905489)) (node (lf 110016382146554406048989228) (lf 9150666047623862812768) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5972893719) (lf 3227927) (lf 5972893719) (lf 5972893719)) (node (lf 139100905906333) (lf 9371954874934276915216) (lf 139100905906333) (lf 139100905906333)) (node (lf 16577650839) (lf 8265069182209072152622) (lf 16577650839) (lf 16577650839)) (lf 132507192107241)) (node (node (lf 87046201075363972919820304) (lf 3260771) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 96718788228420168508112928) (lf 117653516222488) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 8523620447) (lf 9150548930943806783542) (lf 8523620447) (lf 8523620447)) (lf 113039213253971786519593014))) (node (node (node (lf 1237127) (lf 139104664395965) (lf 1237127) (lf 1237127)) (node (lf 16040452239) (lf 1080976068271767619) (lf 16040452239) (lf 16040452239)) (node (lf 130306155323595) (lf 7895990176750040891422) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906676901) (lf 1144026463994544204) (lf 15906676901) (lf 15906676901))) (node (node (lf 97317584773263) (lf 141304358904033) (lf 97317584773263) (lf 97317584773263)) (node (lf 16711688377) (lf 9150368766067990708240) (lf 16711688377) (lf 16711688377)) (node (lf 132505178595533) (lf 7600923344060025405484) (lf 132505178595533) (lf 132505178595533)) (node (lf 8855504637150434525356) (lf 1933420) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 499741) (lf 3309885) (lf 499741) (lf 499741)) (node (lf 69823350956063) (lf 1134992876326060056) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332287234073) (lf 9372062977818008420398) (lf 53332287234073) (lf 53332287234073)) (lf 9445818464107210014896)) (node (node (lf 8265006124671624773776) (lf 3457393) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9445602264933327044768) (lf 6420178592157042720796) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 17114587295) (lf 9298239979323086733370) (lf 17114587295) (lf 17114587295)) (lf 9372063017957968363734))) (node (node (node (lf 1269899) (lf 141304358985967) (lf 1269899) (lf 1269899)) (node (lf 16174686353) (lf 702640708586242064) (lf 16174686353) (lf 16174686353)) (node (lf 12322920488879407095882) (lf 9298023791147809767454) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 8121032777) (lf 1117005965339295822) (lf 8121032777) (lf 8121032777))) (node (node (lf 3557007385) (lf 9482761497348356702400) (lf 3557007385) (lf 3557007385)) (node (lf 35738222026797) (lf 8855301925681393827856) (lf 35738222026797) (lf 35738222026797)) (node (lf 132505178546321) (lf 9298086849239174463532) (lf 132505178546321) (lf 132505178546321)) (lf 110621361578709332299202606)) (node (node (lf 105014166282395) (lf 3293509) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115691405487) (lf 819750793317302296) (lf 106115691405487) (lf 106115691405487)) (node (lf 1117015867454570696) (lf 1116991671688134708) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 68727329415253)) (node (node (lf 860209) (lf 3424633) (lf 860209) (lf 860209)) (node (lf 1026932878649892996) (lf 9297942725255005323292) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123710025113761) (lf 9371873836529263165504) (lf 123710025113761) (lf 123710025113761)) (lf 136905775554777))) (node (node (node (lf 43433863667727) (lf 2105473) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685090997) (lf 702640712344371216) (lf 12685090997) (lf 12685090997)) (node (lf 16040714383) (lf 1116979577060229150) (lf 16040714383) (lf 16040714383)) (node (lf 16846282987) (lf 1080981565829988436) (lf 16846282987) (lf 16846282987))) (node (node (lf 84023517546408279848181778) (lf 3293453) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 95509714830349899919622172) (lf 7896134284241535614992) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 102762974726248130400632900) (lf 7600923345159537033262) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 140203773255855)) (node (node (lf 1318945) (lf 3178841) (lf 1318945) (lf 1318945)) (node (lf 140200551833759) (lf 1135012667535654936) (lf 140200551833759) (lf 140200551833759)) (node (lf 1663131) (lf 918834385179476022) (lf 1663131) (lf 1663131)) (lf 139104933028021)) (node (node (lf 8560118009300832780424) (lf 702640709056036880) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 1646665) (lf 864776895999770652) (lf 1646665) (lf 1646665)) (node (lf 9445746396616225063072) (lf 9298276011418640646208) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 9445854497302812229816)))) (node (node (node (node (lf 1204359) (lf 114852675792889672658419804) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 783720896249823267) (lf 1433647) (lf 1433647)) (node (lf 13893214411) (lf 9371954881531346681884) (lf 13893214411) (lf 13893214411)) (node (lf 1990887) (lf 9372026963314640552008) (lf 1990887) (lf 1990887))) (node (node (lf 7600842263877932630150) (lf 70926084087873) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015642742935) (lf 7379472327789397770256) (lf 105015642742935) (lf 105015642742935)) (node (lf 62128917192777) (lf 9371729710346070769708) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091627) (lf 9298276037806919712880) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2080612379) (lf 3522841) (lf 2080612379) (lf 2080612379)) (node (lf 9298023808194401632412) (lf 9372062961325334003728) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 48934106603545) (lf 963865983540953134) (lf 48934106603545) (lf 48934106603545)) (lf 132507192074449)) (node (node (lf 106113677910173) (lf 3244397) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744817) (lf 138546787287064) (lf 141300197744817) (lf 141300197744817)) (node (lf 8523604047) (lf 9150593966940080570422) (lf 8523604047) (lf 8523604047)) (lf 113039213249465437307715638))) (node (node (node (lf 4899151881) (lf 9445872513900345000124) (lf 4899151881) (lf 4899151881)) (node (lf 4362477613) (lf 1080977167783411747) (lf 4362477613) (lf 4362477613)) (node (lf 130306960662733) (lf 9297942726354516951070) (lf 130306960662733) (lf 130306960662733)) (node (lf 1892455) (lf 8855446073854818779212) (lf 1892455) (lf 1892455))) (node (node (lf 114910844690577) (lf 141304224751809) (lf 114910844690577) (lf 114910844690577)) (node (lf 105016045559963) (lf 8855247882485865283600) (lf 105016045559963) (lf 105016045559963)) (node (lf 114912858284177) (lf 8855301941074556616748) (lf 114912858284177) (lf 114912858284177)) (node (lf 1957999) (lf 2097280) (lf 1957999) (lf 1957999))) (node (node (lf 120957017759898) (lf 3277119) (lf 120957017759898) (lf 120957017759898)) (node (lf 34638576082975) (lf 864777994168942616) (lf 34638576082975) (lf 34638576082975)) (node (lf 103971162662587912732344344) (lf 837768492375031860) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 9445818463007429755056)) (node (node (lf 11611185285) (lf 3228021) (lf 11611185285) (lf 11611185285)) (node (lf 46734412161093) (lf 6641602571436743295004) (lf 46734412161093) (lf 46734412161093)) (node (lf 70925010280481) (lf 8265042170506912530496) (lf 70925010280481) (lf 70925010280481)) (lf 9372063017957162926262))) (node (node (node (lf 5167620113) (lf 141304358953151) (lf 5167620113) (lf 5167620113)) (node (lf 16308953269) (lf 963849490866044944) (lf 16308953269) (lf 16308953269)) (node (lf 131405666967755) (lf 8855337962174994251806) (lf 131405666967755) (lf 131405666967755)) (node (lf 16712016101) (lf 9298122896727891165262) (lf 16712016101) (lf 16712016101))) (node (node (lf 1243022086335823890) (lf 3219847) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 68723570860061) (lf 7600959357463881646096) (lf 68723570860061) (lf 68723570860061)) (node (lf 8855378520966094717072) (lf 8855446056262632734764) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 132507192090799)) (node (node (lf 105014166282383) (lf 3359055) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691372703) (lf 1144009971319816216) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827037) (lf 9371954894725486215220) (lf 1827037) (lf 1827037)) (lf 68727329300565)) (node (node (lf 1368201) (lf 3219847) (lf 1368201) (lf 1368201)) (node (lf 15503843529) (lf 7600869292068403839004) (lf 15503843529) (lf 15503843529)) (node (lf 123709890961569) (lf 1144019866924777536) (lf 123709890961569) (lf 123709890961569)) (lf 141303956299961))) (node (node (node (lf 81605370723245044590043146) (lf 70927023841345) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 16443154597) (lf 9371648630159615164432) (lf 16443154597) (lf 16443154597)) (node (lf 44535523156041) (lf 8855446048566051340318) (lf 44535523156041) (lf 44535523156041)) (node (lf 1925323) (lf 1144037459110920276) (lf 1925323) (lf 1925323))) (node (node (lf 100615985488019) (lf 3244303) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115557187757) (lf 9371873810140984098832) (lf 106115557187757) (lf 106115557187757)) (node (lf 103367511432038939215151126) (lf 9150449847353957941294) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9372026984762365821102)) (node (node (lf 53328528793625) (lf 3293529) (lf 53328528793625) (lf 53328528793625)) (node (lf 9371810785588751548574) (lf 1080973869248479256) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6510321741) (lf 9371864823832450269238) (lf 6510321741) (lf 6510321741)) (lf 1135043461982863540)) (node (node (lf 15772115083) (lf 113254932439064) (lf 15772115083) (lf 15772115083)) (node (lf 12101532535098593320968) (lf 9150449837458353291292) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 827459) (lf 7896125307828606435400) (lf 827459) (lf 827459)) (lf 8523849851)))) (node (node (node (node (lf 13221798021) (lf 139105067180221) (lf 13221798021) (lf 13221798021)) (node (lf 16040468655) (lf 1144014369366392867) (lf 16040468655) (lf 16040468655)) (node (lf 13893197963) (lf 9372062967922403770396) (lf 13893197963) (lf 13893197963)) (node (lf 7852630117) (lf 8855365009061525962828) (lf 7852630117) (lf 7852630117))) (node (node (lf 1187857) (lf 116061638510497148122693696) (lf 1187857) (lf 1187857)) (node (lf 3825655833) (lf 9297933711458680799248) (lf 3825655833) (lf 3825655833)) (node (lf 101553901350691461298487368) (lf 7084369473998944649260) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 132507057823917) (lf 1163278) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671579283) (lf 3244321) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244527) (lf 783712100156669976) (lf 35738356244527) (lf 35738356244527)) (node (lf 66526426882121) (lf 9371909855430677545006) (lf 66526426882121) (lf 66526426882121)) (lf 141303419347177)) (node (node (lf 123708011454623) (lf 3162479) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197728433) (lf 1117010363385823256) (lf 141300197728433) (lf 141300197728433)) (node (lf 15101321423) (lf 9372026953419035902006) (lf 15101321423) (lf 15101321423)) (lf 140204444672231))) (node (node (node (lf 13490004101) (lf 2089087) (lf 13490004101) (lf 13490004101)) (node (lf 12953460911) (lf 139646433132579) (lf 12953460911) (lf 12953460911)) (node (lf 1062963875027697860) (lf 7896026205547059920926) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1908967) (lf 9298239989218691383372) (lf 1908967) (lf 1908967))) (node (node (lf 936845490254913678) (lf 141303956250817) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 16845873339) (lf 7896026197850478526480) (lf 16845873339) (lf 16845873339)) (node (lf 123709085556937) (lf 9298059827641410191404) (lf 123709085556937) (lf 123709085556937)) (lf 62129856700463)) (node (node (lf 1302559) (lf 3408193) (lf 1302559) (lf 1302559)) (node (lf 69823216672815) (lf 1008893184392282136) (lf 69823216672815) (lf 69823216672815)) (node (lf 103972048137830297449857048) (lf 9371810779537410097204) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 16846332147)) (node (node (lf 1026919682631049348) (lf 3162487) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11953940565910847266882) (lf 9371720694350722990108) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 106390194929471084095537184) (lf 8855355995265201438784) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 66528440393817))) (node (node (node (lf 1207006483456327690) (lf 140204310388927) (lf 1207006483456327690) (lf 1207006483456327690)) (node (lf 16308953235) (lf 5829873768000938803216) (lf 16308953235) (lf 16308953235)) (node (lf 14027448463) (lf 8855355976573503766558) (lf 14027448463) (lf 14027448463)) (node (lf 16712016073) (lf 9298167932724164952142) (lf 16712016073) (lf 16712016073))) (node (node (lf 1243039680132513816) (lf 3285391) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 68723839311917) (lf 7600977371862391160848) (lf 68723839311917) (lf 68723839311917)) (node (lf 5839167571) (lf 9372026947921477763116) (lf 5839167571) (lf 5839167571)) (lf 140203907735727)) (node (node (lf 122606218043535) (lf 3211601) (lf 122606218043535) (lf 122606218043535)) (node (lf 105015911309487) (lf 100061195714584) (lf 105015911309487) (lf 105015911309487)) (node (lf 1810587) (lf 9150422830154240180278) (lf 1810587) (lf 1810587)) (lf 112434676557187077582389300)) (node (node (lf 1351817) (lf 3539325) (lf 1351817) (lf 1351817)) (node (lf 15503909071) (lf 9371756723147742019612) (lf 15503909071) (lf 15503909071)) (node (lf 123709622460577) (lf 9371909865326282195008) (lf 123709622460577) (lf 123709622460577)) (lf 141303956283609))) (node (node (node (lf 87420906365063) (lf 70927023743073) (lf 87420906365063) (lf 87420906365063)) (node (lf 1499191) (lf 7084261372214724771856) (lf 1499191) (lf 1499191)) (node (lf 53331750412361) (lf 9372026940224896368670) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727060930637) (lf 1135043453861691476) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118209782145159) (lf 3178773) (lf 118209782145159) (lf 118209782145159)) (node (lf 103916399665309) (lf 1116971880478834704) (lf 103916399665309) (lf 103916399665309)) (node (lf 135804653084887) (lf 7600959373956556062766) (lf 135804653084887) (lf 135804653084887)) (lf 70926084202605)) (node (node (lf 53328528777241) (lf 3440993) (lf 53328528777241) (lf 53328528777241)) (node (lf 1581121) (lf 1008918473160097816) (lf 1581121) (lf 1581121)) (node (lf 16980386013) (lf 963870381587464246) (lf 16980386013) (lf 16980386013)) (lf 2023543)) (node (node (lf 128655344107658) (lf 837755296490479644) (lf 128655344107658) (lf 128655344107658)) (node (lf 15638012101) (lf 9298059818845317169180) (lf 15638012101) (lf 15638012101)) (node (lf 843843) (lf 9298077857433082495048) (lf 843843) (lf 843843)) (lf 16980599019))))))
set_option maxRecDepth 524288 in
private def p529205 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xee27b9c73b0f7e1e32792c73b1e49012e101804b1ee5209e38086650d8d19b63368827041e1ab204dc6a30d3207f204cc099002a026a7bcc0651eef266c477c97b11dd232e41383a111953dd64ea89929ee719cc0fe4f71842e19cc37a4f579eae01ca7b7c5b31edb1c1424f48e191c225da7b5c91312f627227b4c64707d20fb41e185a70f4e15cc402861a9e9b191c2818f4c9ecf232c75b48cd919a3ada79ccf391d4d3d960c8890b13aa246a7b1c9a712c51c4e3898eae8f9f1f3c7564f6193aa23ca7aec5f10ec5216642c8ea68c5b18b475743fd87fa14141f5402f805e3d7247dc8fb12f626a27afc44708963aac7aec3fb07d13d6630f8f589eb71c647554f598d1e1a2c101880d06311ee614787b89eaf23dc7aac9c5121d3d4e4e580f1122b239448a4f518f723ad27a7c1cb03dd3d361fe83ea9e9718a431981ee9e93270c4e289a29e8f20344078315072a3ada79dc6411e7512f625e8eaa93171cec30f88d791ae262c3064f4589e213cc75683fd07c93d0e47089129e8319b44694f3f802a19b416081fe9e7b238447d4f3b90be1bea79cc5f30be220fc42b86c70e063ada79bc10f01b53cd610b8f089e67211c10c86d09e63005c797c27f1e5b0a0c1328f2b8e8e3ad2794c24701793c9e4eb88f49e4b1efc3c94f13802a3c4a791c02f1d4100ae0158ea09e4318643b9439987323a8a3eac7d51d693c7e33387110d5900ae0158e9e9e3b037478dc00700c5238e47288e29e3300541248f129e2f093c05e4dcb9e2e372c72e88931b8d372e44888971b953c5e7318e5b112a37221bdc37b1d4d3c563b98eb29e2719b40fe4f119d423a9c7518153036117862f08ea29e1f09047874ad795ae126c24e8e029e1f00e404080bc95af2bc424b8ad69e1b1fa42f083a311993c2e4658547118d0aee15d8ea49e13029403a4ec784e209dc0f742eb870620441754b6787de111c278802d07cd2d76774842b12a2018c478c8e511e11c8e315872310421ab2469c04b04562d720b0c04b1d4200b422f81611d6a191c1f683e909e2140c1f783fb1d5a3aa47638b6711a63b140588ea31e0a253446f89051e0f044406384e902520362782c3fb1d520fbc7748b3d1df5234e13f83b3042e08ac7538747169e031c08784e9077e251c4a4894d11a6235c46f893312e2241429d80d901b61eec13587b104c620fc15982bb06920b6c7524b679d423b1c0b08eb5005a117c32383ed0a063ab42788b67021e03ba781c20500c53c063918eae9dff1d1c30d4efd908a0e0c1a54b67805a117c0b08eb50c8e0fa448588d3128e2d9c77dc3fb1d520ecc1f786471dd23abc77c8eb30c463b2277cc73d0c56186a77ac4e901b12d9e016845f02c23ad432383e907f63aa41f7866d16cd3b1e22f802d009604fc77a809d04563a9a5b3cee91d5d2d3e30e86211683186c59ec66d1d5d058659e877f08be00b40258ea104fe0a0c75382c10456027410081610c2a18641f683e904d2100c0668510967b3a84016845f167a2d0430a8ef907d12d067508b3d168204347514b41805a117c7508b3d169e2d9c10b8ef900963a9c77a8ef716823ac40588efb0bbe3b1a77dc8470c72136c26a86fd1df607fc159834d126a24dc46d88df138626943cb86030d913bee21186fd0c72080c3518eaf0cca1b244cf89a311a6236c4c989c30d1e17d43cb4ef988063b1e0878eac9d7b000400380f496cf117c016804b1d423b1404e82010162048c7518167022216a47634b4188be012c7768643045e19cc76284cf0de92cf60258ea1169e3a9c77a8b3d1d6208bc3398b6704012cf6750802d08be3bdc077891311c2272448788db134624d4753877f0d6e18e442387970f22180c39c873b0f763acc59e8b4109fa100c1f486151d7a0d2c364837f0dfa224c75b85dd119a233c3fd886c96831dfc75687c11d6e3be45a085a710da15a42884ef99d5a16a428885690ad621b40b38b990bc614945d34b3d87da2cf45d08b610c1e19242d7829d10da09c43fd87749def13c42798ec787ce100c7564b679d4e117c0168ea11d8a0274058812302ce16a42d783e707da100c3218ead1d6213cc4238ba0969f117c016804b04563b1404e80b1027e3a8c5b38ec707d213c41f784cf07f6100c7548ead022203bc48588d3128e3ba4757866d0dea0804758836906c22d3a5b3c61516bb0b041004b4f96ce2d3c3628b5c9deb117c016813f028602540588ea281df03bc00180f28f231e442fe87949de72034275875d0ec2187c1368ef19d5e209c7524eef814a10a475d4eed805a11bc32183e89dd718dc31c8eb108de00b41f44ee9876610ac773c62107793b961fe8eac9dc717d430186929dc303643aa80d69dbf0a34064810a9dbb18dc31c8eb108de00b41fe83e89db71cec3df84f30f213b661d9862309ce109c1dc4ed78e8e09a4149874704d2099c144827303dd3b5610186790886106402882bb03fd3ae633287011d713b4e10b82191da307f4767c04b1d3d3b3615e804f03fd3b2e01186471d920fa41f5845f0a1e3a7c0128ea09d930fbc1fd84031d523ab427383be9d8f0fb425b83ea9d8b00b422f80969d870ecc27483b89d8300ac058815101293afe1598295019209a275ec2170096080404b809d0162048c0b34ebb840a04bc0324079828a01de03b800100f13ae631084250d15) (ReplayFast.packedGroup 6 0xe7e75b839f1d49088675382211d3d087610e8e9e9193232475b47758eea3aca3bdc77b1d651df63be8eb28eef1ddc7594f1f9d6e3ac478f8eae862f0c5c7524315862a3a92189c3131d491ab63568eae8d671acc75746a98d523aba351c6a31d5d3ca603384751e51082e1058ea4841b0834757420984123aba103c2071d49084e75282131d5d084675782111d4909ce1398ea484eb3a9413a8eb29d8f3b1c759430186023a92185c30b1d490c361868ea484fb0b2c3a6827c85ff0bfc75242fd85fa3a920a7c14f1d4d0e6e751839b1d4906560ca8ea28bb33aac2ec8ea28bc73adc75185e31d55177e7518eab0bbe3ab2058cea31d3e02c47554ec19d463a8474f8ec11d55152e2a58eac82030404750410382063a82084c1091d411fc6289874d0efe1fc276bceb51dae3a9231ac74d0cf20ed431a44138a260ed423a84128a93152475644db89b63aaa2a8c5511d5915362a68eac879f0f3c75443cd879a3aa21e8c3d11d5118f631e8eb48c833ac43208eb48c8b19147584ecb9d6a3b2c755473d9d661cf475a485f9d6a3a9c42f8eb08a0f3a8475a85071d59143e750850f1d690a6e7508ea705363ad23e7ceb30f9e3ad2281c5031d5909be1378ea4850f0a1c750428f9d6a0a3c7534edf9d4e3b7c75046f58dea3ac2786cea31d6e3c3475646ab8d563aba0e6c1cd1d5d1abe3578eae89b3136475544d789ae3aaa34cc6991d5d12be2578eaa895b12b475544b189623aaa255c4ab1d55131e2638eaa898b131475544c989923aaa21ccea908723aba219cea908663aaa218cea908623aba216ceab085a3aa221acea91d5610d4757469d8d3a3aba76acea5076a3b5221bceaf086e3aaa217ceab085e3aba353c6a71d5d1a963528eae8987130c75544418cf211d42204445876a19e423a8444887719e41da847508750f0e1e18ea88983130475544bf897e3aaa10ac67905960852435c86f0d6e1dfc18d886a9d9b3b34752420f9d5e083c75242c185823a9a469cea711a63a7a15acea5056a3a9a115c22b1d4d08b6753822d1d6119ce3398eb082c3038474f81611d5518b63168ea8803b007475443c5878a3aa2318ceb30c623aa276ece9f1d523b747564ebf9d6a3afc7504ee59dca3aa280ac011001e08bc2318096a0270a9c0d84f939f26242a7fcc0110ce63fe2808c00f0c7e0faa807c0c701d63fb406c500d84d609b4805c2670e871d0c7595009839207bc31e829ca00f031c08690011fda036a802c0c7028604340755003801e18fc1f45001818e04347c24fff8c72211c364428585160a140f7409381263a7a14acea1052a3ad27fec289052607ba7fdc2a504f93fe610f81fc9fef0ecc1e0848b077d140e2818eb49feb036c472c8e512113fce13582648217042c75048c5918a3ada2a7c54f1d590b0e1618ea69fe3004410b81fc9fdf031c06c80f11fdb3e0c47f4feb802609fc1324fe9804a031c0868fe7828203b27c3c217045a3e1c03b4fe58c72209a7b6c4251ed93f8e34e87369f133e2475a431986323a927f0c6650dfe1a2a7efc9d511a13f76409838717f11ec63d88eb486a70d4c7534fdb890a11e46fd47af8f5e3ad27ecc6650dfe204c3464fa3896a3e8a3dac7b51d693f5e3de87628de3117420946b59d621bc475b436586ca3a9a083c1071d410d3e1a78ea68d630a1c14881ee879716ac2d383e487173aac39a84270cba0e261e58ea8809708bc02540bf817e079405d413d809e04740ff4135827a157c09a41cd8d6a1844358408f871207341c5408b811e022c00d47b7851a09823d9c6150c9208d411e81fe8e331ecc30b87b68de31c643784fd588be0fa27e9c4f109e60fb4323c6471d6904162d785a702093f4620b85ab0ae53f3e2ae855710d219044334bb3855e22b41d44baf9f9e2ebc5e8832b17652ebe196832f175d3f3e5fd8bc306862ec222cc42d08b210820f9c1f30c35046e08d811d04013f3614782629f97032c08e82668db7197425a87310daa1b6c30d4fc58a8e3f127e4c1051d4138e671c8e3d112a38da71cc893112e38e243ec87d1d32220c747487d912a21f47494c19983a21f460c4fc7827e026474f8fc7155a01bc5794fc780d601a46884fc5896617926a5cd4d112e352a7e1c13f020a3a8407280e31afd0416082801702113f0601186470a06117c1f64f85804a3e127dfc20305d108ae1158e9e9f7b21d44398e0e9f773a7474a888b1d313ee612283b086a30d447534b6796ce3a7a790cf210d553ede06580cd0ae51dce3b9877b055a1fca7dac7430c353ece29a8fb19292275c4b84395872a3a9a42cc8591d613ebe4cb89b7938a26da7d6c8e511f93eae7cd876291bf237c47c42bd857e0af42b948db921e062c46d891e9f531bc47584fa79b2a1e8c7474fa58b423dfa7d1c2490e613e862c187729f3f210474946438c863ac23f7c7410ef51fae3f581eb0fdd025604a8e9e9f3b1d747cdc94d134e26e27ccc57d0bca158422047b98b0611042b688328e671ccc0f3872c8e8f1d1c3dc414f829e3a8a7cbc6430e22199c3794f95937e3e4e4ea89469f23269c49b4f759eea242a7c7c8df13313e3674f802d0c8e142c23683ec9f170c541898127040601927c4c73d0f961ec27c3c1471d4d3e160a080ea9f0727544854f81805a11bc1f64f7f8afa17927bec6fb095e1bca7bdc4e70c46)) (q (ReplayFast.packedGroup 6 0x3adc4128eb2905f3acc4178ea490633a944188eae861f0c3c752482d9d4a3abc4168eb2903f3a9440f8eae8e473acc75b8eaf0e463aaa064c0c91d410c461888ea48ef31de4759416982de019c18d816882c705bc07080670636058a09bc16f026d04d6165816f02690a461488ea0845308a47584227844e3a7a14bcea7052e3a82118ceb104623a7a3eccead0fb23ad23eeceb70fba3aca3f1cead0fc63aca3e6ceb30f9a3ad2013c0271d4110162028eaa87ff0ffc75444b389663aaa266c4cd1d55104675684111d5510262048eac881f3ab42078eaa8997132c7554ef99d5e3acc77c8eb48e8b1d1475a46d98db23ac2387ceb10e1e3aba34bc6971d5d1a863508eae8e5f21bc35b86790e5d1cce437867908ea1adc399473790de11d433c8736896b12d475544b989723aaa390ceaf0e423aaa38bceb10e2e3aaa1e4c3c91d511db63b68eb28ee31dc4759469b8d363aba313c6271d6518ae759862b1d5d1a7e34f8eae8c4b1894757462f8c5e3aba1e3c3c71d5118ce3198ea88c5318a475443d387a63aa231dc63b1d611c6e758871b1d6d1c5675887151d5d087e10f8eb0845f3ac41178e9e90b3216475b44579d62115c75546d78dae3ac236ac6d51d611b4e3698eb08e273ac43898eaa8a0b3a842828eac88031004754440b88163ab2203c4071d553b267648eaa87f73aa41fd8eaa88073ab42018eaa9dd73bac74f4225844a3a9a206cead1d5610347544ec59d3e3b147554ef79dee3aaa396c86f0cf21adc23a872c8e6319e435b84750e6120ce43786790e9a20ca41ac86f05961d3433c88348dcf1b9c75846e58dca3ac2371c6e31d6119c63388eb08cd719ac75746698cd23aba337c66f1d61199e75886671d5d3c1675a8f051d553bee7558efb1d690ec643782cb02de0ec21abc3571d4d0c1e1838ea485ef0bdc75243af90de05bc18d83ae917f22fc75b48c191823ada182c3051d490bd617a8ea4875321bc18d82cb0751065e0cb8ea2833f067c751435986b23a9a1c8cea507223a9a458c8b11d6d22b64568eb685f70bec75243a782de0c6c16583a6875721bc0b7831b05960eaa1d6c86f06360b2c0b783ac86130c2475241a5834a3a8a1c9cea51d460e4c75341a7834e3a8a17cc2f91d490d6e1ad8ea6914f229c75b43a39d6e0e8c75148c391863ada45dc8bb1d6d22de45b8eb686bb0d7475341ad835a3a8a0d8c1b11d4506be0d78ea2836706cc75141ab83563a8a26ec4dd1d55134e2698eaa89ab135475548cf919e3ada429ceb71d62214c75a48299d6e20a475248a991523ada2f0ceb70bc23ab2459c8b31d6d0e8675b8ea307423a92394ceb70e523aaa38fceb70e3e3aba3e5ceb71d6a1f2c75948219d6e3abc4108eb28fbf3adc75687df1d65208e75b88231d651f4e75b87d31d691f9e75b87e71d59215e7538eb710ae3ad23eaceb70faa3ab2388ceb71d621c4475743999d6e0e6475343959d6e0e547524ef19de23ada780ceb71e023aaa7adceb71eb63ac22eeceb71d5a1774755437386e63a9a04ec09d1d3d174675b85d11d4513fe75a84ff1d59142e2858eb490ab3adc42a8eb490bb3ac442e8eb48a1b143475045019d5a140475041559d460554750415f9d42057c74f48619d62218475345cf9d46173c75545cb9d5a172c75141599d46056474f44fd89fa3ab2230ceb108c23aaa2e6ceb70b9a3aaa2e4ceb70b923ab22e3cead0b8e3aaa21fc3b508ea19e421f483d90de1d341658679107920e64378679059620e241dc67905961d3441d4443876a19e4221443d876a11d421e41a183423a8a0d1c1a31d4502160428e9e80ff01fc74f408181023a7a0cdc19b1d4502e6033816f017103060b7847500ce0302061c47502de030a05fc16f08ea019c05f40bb80ce11d40b780ba817b019c23a80bc9e2f019c23a8f16897712ec7554f0f88ea3c3a055cea301563a7a05aceab016a3a8a25bc4b71d5513462688eaa899f133c755407d80fa3a7a056ceab015a3a7a785ceb71e163ab21bbc3771d4d0df61be8ea682770b2c09d4139859605bc09c46e98dd23ac236ec6dd1d6111a675884691d3d11c675884711d3d11962328eb08ddf1bbc758409181223a7a370c6e11d611bb63768eb088d711ac758447380ce1adc23a8472810f021c74f408381063a7a046c08d1d3d02260448e9e88bb3ac422e8eaa88df3ac42378e9e88ab1154755445f9d56117c74f445b88b63aaa236c46d1d3d025e04b8e9e86f30de475346f38de63ac237bc6f71d611bee37d8eb08df31be4758409981323a7a789cf131d5d1c6638c8eb48f5b1eb475a47a98f523ad23cec79d1d691e8e3d18eb486df0dbc753428985123ad207cc0f91d4103fe07f8ea086c70d8c753428d9d4e0a34750436186c23a9a145c28b1d4d0a4e1498eb485333ad414c8ea686d70dac753435f86be3a9a1b6c36d1d4d0d561aa8ea6918f231c75b4ef39de63ada776ceb11dda3a7a0abcea71d46055c74f446788ce3a7a119cea71d6208cc74f44639d623a7c2318eaa805b00b474f429d86361dfc070829c80430ed401043a59d6e0e9475143979d6e0e5c753472b9d6e1cac75547259d6e1c947574f199e323aba1cecea5073a3a8a111ceb104463a7a057cea3015e3a7a10dc21b1d4d1c76758871d1d551c9e75787271d5502de75180b71d5502ce75580b31d3d) (ReplayFast.packedGroup 6 0x1d443e385a10bd616040688bb88b2b32e42bf85eb0ac616842d187c7184e1d5441b817119320c345dc44ef8a8e32e45a283ef09ea150465b84ef0e0a21e47d38cbd0afe16842f544ef997232dc32582a3196632c426f8a1d143616543e489d3130a25a43e388a510a632ec7d387890f0215ec33d867f0cfa13bc3068991077a3ad64bd894e8f8f32e46598cbd0f0a190439e87ae8b2b32e465987510eaa32ec64c88a5197a1e1438c864104ae1eba27accab168a151c65c82a30a8232cc65884df1d6a32dc32587030e023e9c4528cbd0b2a1e143e389cd13c625ac27a4fa7997232c465d87510c561ab430c8f149d6b19744b68735049e2a540be81731772309c2c085a30bd525b665c8cb3196222e44578cbb197a1d443c2873d0f5e183c78a459b984e167c0b981711d4e2a545dc8cb70b0222e445788bd0bce32ec65e8cb90b361fdc1518eb519621d442bd896d0a8232aa4b6c64f12da1f2440b89cf13a227727d1c3ef08460edc790c62d07113ad66138eb5196525b6127873103da030a2cdc8bd19720a8c61388af197a166c45c8cbb0fee1b84388884906f227944f0898513c625b44e68f211956193c3e48753102a0bfc64c4f218b3615046588cb309be03943c284f69d4f167c5a28c2702e22ee42c085e702e61bf47538859197a3c842468cab0a82151c6598eb519713c8642c8a95195a105c22080bf00ca10f4333808911da18b43568379134e203477882b3125a0bba753c59f168a309c0b88bb90b02179c0b98a950e023c84655848d195a105c05f843d011218b464486bd197a3a9c7c3c01d07a13c865a28c2702e62a542cf80410a82151c7538cb3197232f475ac0e50f0a0a6c7e44eb3892e32ac1ea8ee50a3a32ca758c427195a10f42be858503593aae213862c9d53085c2398b3d083e07f2753c6fd02e205dc5dc8cb50b02229425d87010bce073420b80bb087a020c31686ad0c2a04341fe4ea39e4614140834ea1849209144674e9f9d623a7c80a8eaa90df404c751431b9ff23ac2070c0e1063640223a6cffd1d690a161428ea685970b2c3a68ffa8d631ac475047b79f0e3ac235bcea70f6e3a8223aceb51f9a3a9a082c1051d410e2e43786b708ea0e2a22cceab1d3e116475447b390de0c6c7e740678d6e0c6c03387b29d5f3acc7908eae82df21bc0b782cb1f713ab643784751fc51bc67558ead1d3e3f0475a46798cf21adc7d1408b81163a7a36dceab1faa3a7a025ceb100963a7a289c6790db50ed67588513076a1bc25d9c2cb06362eca7c5c86f1f891ad635a8eaa9d4b3e2c7524f979f4e3ad27c4cfb51d653bfe77f8eb49d6f3acc7c48eb69f1b3ac47578f971d6d3df67558f7d1d61026e04d8eae8cdb3adc752866d1d5d3e067588f811d3d1dfe7c68eb48ee71dfc4378eb30a261dca7ccc5130cf211d44378f988f7311d433c874d10de1ee27d2c86f0a2611d47d24f7f8a2621bc23a8f7e9f433e8475947ef8fde3aca3a3ceb50e8e3a9a15ec2bd1d490ff67508ead07fa3aa279ccf391d69232e75b8ea51d5e232c7514f699d6a3da47544f5f9ebe3aa27a6cead1d6a3d347544f4b9e963aa279dcea71d6a3cec7584f719ee23ac27a2cf451d513d667ac8ea49e8f3a9c7a38ea49e833a9c7578f411d3d3cfe7538f3f1d5d00be7508eab005e3aa22f7c51302de21bc23a85ee83330664751419d833a3a8a0a9cea31d4e054c750415d9d423a9c0ae8e9e81ef03dc75041519d463a840a88e9e8bd721bc23a816f0bd51796289886f08ea17922f4c86f02de144c2f445ed82de144c43784750bd9219e437877f0636219a0b3c16f01c20c6c0b345e78a2605bc23a85e682db038418d806702d905960b780e100ce05920b5c16f01c20c6c033816a8bb73adc2ed8ea28baf3ab42eb8ea28bab3ab42ea8eb68ba73ab42e98eaa835306a475148af915e3ada452c8a51d6d219643786b706361dfc432486d8d6e0c6c3bf886c90d321bc35b831b10d1218e43786b70efe218a1b4c3691d4d056e750815b1d3d052e751814b1d410536751814d1d3d214675b88511d4d213675a884d1d6d213e75b884f1d61216e758885b1d6901360268e9e8093012474f42c5858a3a9a15bcea7056e3a9215ccea705723a9215fc2bf1d491b7e36f8eb08dd71bac758437186e23a9a1b3c3671d4d03f607e8ea08f571eac75a44fb9d5a13ec75a47a78f4e3ad23d0c7a11d69150e2a18eac8a83150475645098a123a8207dc0fb1d4114463bf851301c2144227cc4f91d590dd61ba8ea68feb144c3a6886f0fe91fb6437877f0e9a1fb23f9c86f0efe144c3f948ab91563ada45ac8b51d6d22f645e8eb68f4b1e9475a479f8f3e3ad23f5c5130e9a1dfc43787ea8f371e6c75a47998f323ad22a3c5471d5915162a28eac8e7f1cfc75947418e823aca3b7c76f1d651dae3b58eb28fd33adc3f48eac8fb73ab43ed8eb48faf3ad43eb8eb684f33a9413c8eb284e309c475947e19d661f8475b47d19d6a1f4475947e59d661f94756427b9d6609ec752427784ee3aca00fc01f1d511cd643786b708ea1cd211ac6b700ce0c6c11a41319d4a04c475141339d4a04cc75148a191423ada45cc8b91d6d228e4518eb690373a9440d8eb690333adc40c8eae906f21bc3a682cb106d2076759881d1d5d20ae757882b1d651da63b48eb286070c0c75248259d4a))) (q (q (ReplayFast.packedGroup 6 0x252c1de467b99621d5c65a857501a632640688bb91956152401b88cb0cf61f7c2e284ed12fe27444aa83f48cf732d42c2867b196e21fc4458cbd19761dbc18687fb106d19ee65a8575099212bc54a81b1195e16a42c685bd12fe27444aa83f509da1dac3b887cf0ede32ec43a8cbd0cf621ac0ab837100da322233dc67b0da6186a465ccb508fe12646578a950b4a05c23abccb101a632640688bb90066150c0cc8cb3184e0394081825502111c1e38387099966145c6584707996e32c429385290a5613ac06880d3196a32ac65c8bb91932068c3b78a951fc612fc24483d5195d073e38381cf0e111be62958cb08b2332d42428cb7088e32ac211807f006606b4093806511ce23ac4ea89c5133e252c37c859119561974026809d0eae1cc41174757997a32ac32e8423196a287421886a1082632ec1de83bb10ea1d5c3ef88c88df332ac2428cb70cba111c2118033143a20fc37c804d013a085c36f873108620ef42f885f30d911be603f85908b3701fc0b88cab196a32bc20b80870b233ac4277ccb10a4e3b921f0c13b119505c665a807f08fe125c6578cb7082e05c4043807d011206b42c28441013505c665a8497196e11fc65784170a5e0fbc03f803308e6190c36e86e107d6141427c8c89197a32bc20b842302e2309c0d683430b0a0de408e82c30ae505c60238025013e04fc03980fb91e62754041c8e700c101fe0548a9501f60104655807f196a05dc23f8c27195e05c4043407f81522a54041817100fd020e0548a9501f601046558033010632bc23b8cad0afa0f845b38cb309de16742f544ef806602a454a80fb008232ac0418caf08ee32b42be811307c22d9c6598cb1007a22bc45e88b9197a32e465d82a30c9e1fdc2bd87510f92273c4e889dd102e11143188fb487c332bc22683e8810702a454a808302e302a405f8a9481f702fc07d8cb502ee309c0438caf090a165465b40fb817e165403f408380fe167c0438089184e32240b88bb90b0217ac2cd88af068632f203fccb700fe15f408984ef19561204657859f010e02242f58c2719123a9c0b88337177232a408e813680ff32dc6568fe308f612342bf8caf1956167c2f384ee80673e9c65a8033010632ac01d80fb030a05dc54a8c27017601fa07dcf23010632ac07d8c2701ca0f7465940fb810632ac0198fa7196a0f6465784871f89020e0198fa7196a126423f8497152a32bc65b80391e2e020a019c59107c203e464f829f01f632cc7fc86f91f4e32d44e9811500663f1654a81951f89274e2c58917128a261c7fe43e19ff20f844a9c4031955235646a800c8aab0d941b5826887c73d6c26d43e1806e0fbc2c88ff90df23e9c65a89d307c632e42a7864f1ff616a41f0850307ee32f4657895312aa278c4e8895712fe170c2de88870aaa32ec22787fb10c5274e2c6858b13a50f8e7fc86f91f4e32d41f18ffd8b7a19f62ba8cb087c700c401b85911ff23e9c65a897f13a225541fb83f50c9a32dc7e78ffd197621d465e83e31966039c64f82a906de0a743d143e3805a00c42c886f907c20f8c6578cb11f8a034c276819519321dac3b88a950c3619f43694ffd9962034c276876f19313f3e3ef897d89da32c22c8cff90df23e9c65a800f184e06c42c880b11e46039407181471966327c1f083dd195e01bc644836d06be32f465487f919623f3c2ba84c90b7a32dc4be887f0d76278c4f088489ff7193c43d83f70b8625544e8897e9ff33e9c65a8fd58a4e32c237ccfa7196a05dc61386f90222147407d8cb28df33e9c65a8177184e05fc5dc81191faa161409b46f78df2185437b4fd59f4e32d40c28a95001e3f5465784b71f9d3f8e65b8cad197619fc0e64fd59f4e32d40bb8c2702fe2ee408c8185152a01fc223840309a63c8c22681650b520f927d3c00f1fc63e9c26684c71f9d3e9e7ea8fe3017e3e9a7eacfe31faa32cc015807f01ca309a7f1cfa7152a028c0164fd59f4e0434007896d0a823f3c7d3802b01f6309c0b98a95017e131a7e7ccab196232b41db83cc9f4f3f347d3802c9f9b068c7e2cbb91f8303446584fb58a820f427d3ca951f6a3e9c613806b195e3c8c1f080e519653ee62948cb09f6b25b42ef4fa7833a029454a49d399660f84657496d9e46043c5a247c78a5e2d123c4c4ad19691e0664482190c2a134616081fa86cf134465b86150c1e0d9c65783df07ae12ec2588cb3195632d465686af0c9a162c28c85770dfe1e021b3c6170c2a1aec65e836706da25b2268c4bd195e113632486470c86111c225844d0cfa2a5426784d1196a1e2465d88a30ff6219443185af0b4e309c65983e700de3c8c64480e906da327a226c643089a112c32386170c2a32f442386c519121f1c54a806b184e0d941b5896d83fe006413447c78c8e190c65e88411e021cac42386490ca2132426784d1195a32ac65a85770f8e32ec4598cb90a5a193c2dd897f13a2255421583f28f8f32ac656880d11921f1c4b4c3b719611f1e30a860f079e004400f801d03fe07bc15a88150fc11e262bc880d0c86113432486510c2a183c33e8a950992093c26786b30e5e32ac4548cb90a5a193c3c0c5bb12fe27444aa83f7006e2d1233ec06d00d632246138243046a0dc233dcf5b0db221d465e4595849e030a27ac02d07d513be1f785410a8e13d46588b45197213bc4b685951976) (ReplayFast.packedGroup 6 0x1dbc6588c9901a62d12079c0350dfa32bc65e86bb01e621cc65d857f10f232e425e85470fd619047d487ff07f320cc33340f38c1e18447d4403580fe00d465b80f319620fe465e887f196a12b425d84b3195a2a5465584bd076e3e8c31886ff09d6118c2c5c0a30bbd0fe62de80f3006a32dc03f85ab0ff6163c1fc8cb51122162c65c82a90f46218c43387ed08c61bbc1b7865f0cae322461384bd00d212c454a45bd81e600d465b807f19763f8c44587888b1f163c3c043f98afe0fe22c7c7fb0b5632c4079858707f232d42c5883706060c341308fb704c6004c20b861309da0f4a2c5c0f3006a32dc4488cb90ff616ac658876d0ed2154c43187a10f9e145465945538dd21b8c30d44bd995a32c465583b707110fe665880f300fe12b42598cad19560edc7d18389106618c21fac057177103ce5a280f319720fd403f85dd0aa201fc5a280f319720fd42ee8cb5006a32dc32584ab096e10346568a95047606141b48981136226bc215870c87eb01fc2988533196a12cc65540f3806a01fc079829f196a12b445a8fe2853f3f545a240f380fe1f7c0798cab12fa1032079c07f0bba32d45a28035196e00dc07984b1152a061414f83698b8a154c2e1429f8c9a0fe2079ccb70c9a01fc2ee8cb5195a3f8c2bb88a1197a163c342403580fe12f425784b509722a546568cab196a00d42bb80f3053e3c044548cbd0b1e2d140c2852f0b8225fc4e8895508560fd214fc0f300fe12bc65684b9196a15dc25e8a95096a32ac01a87870f8e1e0c2d58cb5152a01fc5a281850362243c64f83690f4232cc2c5829f0b7a0dc648b8945130d0da6435886306d20dc448ec80503f5243e1b7886b0f450a7e073829f02291e0e03f84b5097203cc3c384bd095e32d454a8b45030a32f442281b102ae32ac32d8cad19623e8c39782430f051e1e03f84b9097a118c37086dd0f0732d465e887519762a546448069184e32c45a2818501a606cc64c81190b0e04ec186474189e21522384c185168903ce03f84b9196a32e40798fc51eb51a162dd83f992fe27444aa83f682f71e1c64f40f380fe12d46558cb90c9e12e465a852d095e32b42bb84bd152a00d438485a50e82140c079858f0b7625fc4e8895512d20fe2079c63900fe3c0433284f1096a32ac32784b9196a14b42578cad0aee12f454a80350dfa111c50e8a1b197a1b1c45189a319762714342890f131a18343c18c9f123a0fdc22f8955004a27444bf85c5030a05ec079491d996a2a5407e8b45030a06c23a0c87b110e32f465d87fb10c6140a384c07f097232d425a8cab197214b42a746f991d2166e4eb891c8b23160c22043e18dba23221b3c74107c105c630b8f1480ff0d9c0b88cb50b2215f434e8171196a1be4657859b02e232d42c88367168a01fc54a8489196e3acc3848ea69d6715042748cb08b372d1403f8cab1d6632bc2cd848315293ace0b88cb506ce16444e9c57d0d3b105c21e459186ce109c6564171968a1a7454a89d3168a1644659851d0d3a2a541b3807f02e232bc2cd8485196e3a9e32e8fa693a732b44e98ff88d3b124c2438cad02e232ba2c8c69d195e2d1403f8479090e164465646f9968a01fc7534367968a01fc7fd8cad06ce3acc65a4367968a01fc753836719663f345a2807f00662a540528cb101a22ee40cc8c27012a03947da43679ff632b47e68caf168a01fc1b3859d152a120c2448cab196e1be42a04ffb9f9a3fe65a2807f195e11e465a847d1d4e2a527e6cb4500fe00cc34e8cb31f9a32b4214862d13a62a542498057196a2ee40cc83d3184e004c07281029f9b1a745a2807f1f9a2d146598cab0a4219ec2a64fcd8d3a32cc65885171dc91be67bf86f89d6316ac23949d3968a01fc019869d19661e040ca89d28e7f18b41e8469d9ff22a5434e8cad091e1cfa34ec73f0d3a16947fc8a950932126c65a8cb71efe22f465c853316891cfe1ea8caa8d3b16947fc8ffb1f9a32d42eb8a950a8232ac2478cad082e1e040cc849b196e2d140198543197232c42f080a51d62110434e86a107a232ec00888710ea2024c65e8f150dc21cfc43187a69f9b3fe454a84931f993fe67fc8ffb80fe2d127fcc3d519563a9c65a848b1f9b32b40b88b449f7332ac7dc8b449f8b21ec36e8cbc9f8305440498fb58032040a7d3c0331d6632d42be85410bc2172c2a38cb119723e9c7da83ed0c1e185c32386430f7a1ccc3508f149f6b105c1eb843b0d3a1a8434c87151976186c3a888710e7e1cf44318cbc9f4f1cd439b86430d420fb465d86dd10e232f2759c171195e121c2c8ca9506cf2d141b3859b00820fbc657809f1d4e32d42428cb7049e32c40688bb9032a02f42c84ead92f6266a753c1a30f01277620d843c8f032ee47e08b448df322f437c8cb88b3732bc655847f1f9a32d2277c6551d590d9e5a280b70162130c01983e90c8619243c0823506cd05c62d88171152a06140d98417093232ac277858508790f8639f857282e312c40b8849707c105c625884470b6232dc4ee81710b3632ac0208f1693bb00cc2d285ad1966274e61380e50192040a1f0c5b1082e01fc37e89d30aae15942d685ab035a32f443f844107c1274e37e85b1088e027c20b8a1d0b3611cc7598423087a10fc02385830cce018435688eb0c3a1d5a465ccab196a130c2608a95030a1c1c4a94757938a)) (q (ReplayFast.packedGroup 6 0x1f2c3da45c392f6241a2cbc8dd0019113e239808c871721343a28f5082133cac084423b849e1cd2084c1091dca0e2c22783d707aa3d443da87bb0f9e08ec31184ed1fee251c4a689d5134e267c4dc85970b8309ac13685bd8576098a2cbc83f088e1d8c3b386030bfa222c36386dd1b0508ee11d8d8082130e2c22781090b66360428b8b6287170f5c1ea844d1e560e2a2c6c9a7129913de36e82490e690e2e2cf844f02120f5c1ec83d50f6a197c2a38f8b0bda3dfc2ae855b0b021ed41c587f509d60ab45f08b5f019e34ca1c5c58d0a2e13a45ad863109ee154c1e9870308e600445b281570716164e1278243012516366b78b5f09ee3f0c08781531879113e08483d707aa12cc25584b508ba100c22783fb0806164c2c684e71e563d443da87d71142165c6b78d870cfe16ee10781cc8b2f139c1368d331b0e09f440a81b50399164e20183fb080a1f0c273858d1b02361428e88970fea0abc5ac458d89ce360a227c73d1ea2113c3da45798c561aaa227c7cb0f76137c37f8f970a2a360a084c3d707aa113c08484b3096a117420284031b16363444886ff112e363c6b082af0fea137e59e8ef88213113c1ea83d70212137c2d98d8b0b3e3dfc2f28d710aba35fc27584f78e7a3d4443486e30aa63be4212863089bf0f5c1ea84df0f9e1cf43da44df9dca0f5425ec4ed1afd113e1eb83d5089e114679587b4889f0f543ea87cb089e16ac42b88ab10a622b44548d8b1ac2363422883fb09ce35fa228c491093a35c455f841708e602240438ceb065630fa227c3d707aa11367958f5082130f5c1ea810910be1d1a084c10907aa113422785770e0611446c6824f04921ccc1218abf19d63aa403485ad187d113e1ea810907ae113c6c585b309ed113e227859f08e6156c20e84170bca35c442b88b5117a3d446c88d8d0c2619fc355410987b20f5423784bd0af2137c0ae81088af311342bb870308a23634126824f16c235840c18abe897b0f54237844d08ce0f5c1ec84bd1dca15dc38184511b1a02bc1248abf194601646b88055087a16145f145778faa215c38c44bd8aee12f403e8abf0e8e215c2d9870308a2362c6c68fa5049235c402c8ca28aef088422884f790ae1d1a26fc11116c112f60ab8093015e114442b839906f5114638187351b19113e3da87191b1e1cf43e18856889b197c32e87191b1a1c0c42b43f78c621de21facf510f5e0fce154865f0fe90dc6333866910d105fe3dd8550806700dc079807f196200cc0bf8cb506e2169c1f98cb90a4a22444438507196e32ec5a284cf0ff62a5443381851e210fce1b8817f196a00cc65885450a4e2d121b8c17f196a00cc658807f19661454201436582a206c211dc4ed0f9d05fe0198cb101e600d4657807f0b4212fc26584cd196e3f8c54a87fb02fe150420685df0a8e32cc5a28cb90b26137c0b982a30c96309c11d84f712d6278c4e684ed0f8908ee01b80f310ce1e2c1b78c9e82ff00cc03f84bf09963f8c2bf80f30b4200dc2f48707168900ce5a28033047632ac65885290a0905ee4028862822b0dc408a403781e600dc45288a1196a32e40bd8531168905ee0798037114232e44518cb70c962d14151817b12fe27444e787c9196201fc452803502fe134c276840c839f161c41d830c82ff03cc01b88a1168a229403f88cb07de15420bdc035195e03cc01b88a5196a163403f867d0b7500de5a2807f02fe177465a8035195e163465d85790b7625fc4e8895502f632e40e7864f006e0fda0e7c07f12a505fe0bd8cb900fe2d142998531195632d425f84cb1fc505ee079807f115222ac7f1817f197632c407988a9196e00d4657864d115632d42bc858d00fe148c3ef85bb12fe27444aa84ed07e503ce01a8caf00fe32f40798cb502f632ac5a280330a5e0fa430786430d76154425e81cf196d08ee01a83e6839f132454a81850cf505ee03f8035195e32f40bd86bb196e073c0798cb5099e2a545a2818503620d94423823b197214c4201436582a60a7e087840284772d147ea87d4839f01fc01a8caf197a05ec35d8cb7099e2a543628c89048619740798cb510ea21ec42288410e5e32ec65c86970d361c245a281b10066055c22683ed0f36186a0bdc0f3196a32f403f817b10fe32dc2608713195a2d147ea807f085610320bdc3ef01e601fc0bd817f91962d120bdc07f006a3d6c079817b195a32dc65a8caf197a165c2bb85c1130226c44d781cf08560a7c206417b81e632d40bf8bb902f6046411d417f81e632d40bf8b4482f703cc65a817b0477309c0bb8b4482f700d403f8f5b01e6136437b8cad119a32bc65e8597010a05ec4c289e5047605a42d4836512da190c1f6436580fe3f3c206423b806a32bc2cb836510921fe4654417b882a256422740f3806a32bc65e859700fe03cc2f185cd0b7a12fc26584cd195a3f8c65b8a9507ea105445a86bb047632e437b864b0e1626b44f1895713c211440358c27023205a41b5817b109516f603f80f31f721772079ccbd00fe03cc65b84c5099632b465585c30d0a21042de8543197232c425e87bd076e18c2342c07f0bbe1a14283810d16891a1601a85c58c8e0f921faca9507ea32b22e1c07f01e632dc2658fb881e732f401a8caf00fe1aec43c8cb901e612fc2de8fb90a8516f601a858f8c860f92079ccbd10e632ec43c8cb901e6) (q (ReplayFast.packedGroup 6 0x240448289d7134e257c4cc88490c3e10a433287010d9e1a2c251849f0d1e205404f85b104060e840d88ecf057602440fc48dd8ae63edc272484d824e111c0128147008e029403988f313aa239c3eb842900bd20ee012814701d5144e073828905260a3c79587d10e5a0fcc1ff840102120f5c1f7883b08de119c424870109d6043c42680af1e96144c5c9484d8e0210a44268441172615f4398824d036521365928b8114a619e402a8b4690930f5c1f987d69077111c0128147008e029403988fd11e624f44ea896711ce1f5c2148f6f0942128c2d886fd0e0211ac2328ebb10a60e847b3882910363edc15d86731dae087c37947d78c5a2cf477f47d18e5a042407385b5022202a4147814309d6031c09480d90316166e2cd89008f9329640438b3e8f0300940238f571f091cb614a80e684273bc478f42118422084c0f7470d8afa179a1fac5b5076610947bd894913ae257c24f84a10e02029c7c043f387ea197c1f9810909ce039c1eb83d507de1c3414a810f17222e5428d8b8e8e1b139c79582950f5e031c08788a50f8e2e543a98b9682f306c42da8111167e2db40bc8a5887eb039c08484130082077c0f283f307ae0fbc1fa8eff0ce6096c4a4894b13ae27144af8997167a3cac22383ef084a1c042898eb9093e203440a85b10b6a0e8446787a31ecd12de03d8f61128d0fd614a863509ce096c4a689a7120a109c08783f50d4e2dea1fac4e7018e043c06c8a5500aa2d221f9c6230212039c1eb83d5088e0fbc1f98f2b052a0a3c1fa85c10cb2104c0f284b70f86139c38187351cf117062d58f2b1dfe154c40288688213039c1f784031dca102408487a30b821f52366c0a512921e0425145c1888e0a3c2e0846f1d9e1c0c422825b128e27544cf84f7042e109c27686cc8d9f203c7f046cd8e0639f4717872d0135096e31183b304b5170614782950c460ed229fc2190e06211427bc6cd0bf61b3a12dc4ed077d042677284090816100c07383d707b20f541f781091e561ebc14782950c46111c12d84b7876a3e0212dc3b30c4613b41df894b138a265c4a489d712be16ac1448293051e0a542238427076a3b3c327825504b612dc43481b90cc62cf43808eb909461a3c40688150152080c1d0831283733b3c77f820103fe06e410e81ee896f109c276855d100a213434e81ff0e0613dc71444518e0616e425343c782ae06c21dac025028e1c1a084c0131e560424135826d07170aec133410987de3b941d9862309da0efc4a689a7120a039c7958295018e004c20580dd0212099c09782ba821306ec01040e787ae0f54228838b007e0044009810907ae0f641ea80e70e7a192c3e887cf1ea20ed42d584b709d20fec1e383c5003e186c20e880508e621a429f815d021514fe38185b30cbe0f54087853f0e1a2dfc27b87351696093c02c8a588a7f16ac32f83d707b217b47c5858102ae14fc049835d035114fe05780891e9d12de0098ff30f760f641ea810707ae0fbc063810f01b624044eb89710a7e16cc42483fa81cf039c27585c081cf0f541eb8f2b1ea20e2c00984b70f7604241ec83ef1dca1f542a380e7020d1706795838b002609a413281bb055a09f417f82fd07aa12dc1ec83ef020e031c08787c7078a2d24594805b16f512de7958ff2871704241eb83d507de1e241c584b70f921f5c22887bb0a8e3cac7a885c101cf20fc1d984ed0c460efc4a689a71372251c4ea899f018e111c42587c70ece180c2fe80e71cda222c36386dd1cdd1f5e3ea84508f930e2c1f784b70f12031c08787c90f8d12de1c58789018e0f5c1ea844707de1cf432587b50f761f3c08784e90fae12ac25b884901b22dec02b8a548faf13a41f785b30a7e25d44d389631eda19f21c5c78902120f5c1ea83fb1dca0e2c39e864b0c623d442d5855307a61c0c2d98f7f0e1a186c399869887170e2c3e4c26b04da3cac2de438b87fe3b941fd83d707aa20ec39c8f510f6a0e2c46e87d687170f541eb883b0e723d443da83ff08023b941fd83d9076a1fd41c588ab11522424227801b019603343e4490987aa3b943c484eb021e250c084483b9dca10041fd878902120f5c1ec83d5121220ec7968f2b00363d443da841f0b560ab41da84730c9d20ee7728789021e0fec06383d707aa111c41d874692872e3c0748b3a922f25144a1483b89d620ec06d49099e560f541eb8f510f6a3b941ff83fb0196033446e838b10a622ac45487c88f1303243c4484b876613b43118fab077d1f2627587c90e02212c5c947c98c5a1f24483c43907a5237627587f503c60ab446e85530dba18b43828d4c91bb13ac38187351a99232e4e2894a909739bc28e8e7290930ecc48289a7129a2d3c1df483b921224f44de88ff13aa267c42b885f1e721f0c3b147f98b0a0f4a3e4cfd107a51f1e1d984ed0c46036c1df87c58b1a24123c4c3d907aa041a1dac65f10a6154c1da87f50c611e1e25087811291113e2d6841f089d1e0e3c089948e171a14213870b12911e064eb895e8e1b3a0c0738ba28e17275c4af849e8e1300347ef89468e0f1a1434bc047014a252479380728d0b0ecc21383bc8cff093439a467d8c562d0233dc39906ed19361cc85b50222050459f4109821219343ea83d507ae192c1ec84eb0cfa19ec064467d820e19ee0878b5e8c9f3b3c00d464d87aa0f5c228464b8e7a) (ReplayFast.packedGroup 6 0x57476f497781ce02ec31c83ef1d4e3b9431684f31e221efc4bb8f731e4a2104423827f1e4e3ce421c84eb018e043c78f897113ae24041e9801313c6036a7a7c10f0b6a2e6a79cc46d08ce3edc06384eb021e3c7c4f18f2d92e2275c48080da92ef1efc27989c912f625dc78f4f278cd21d24161881910a321444054f1f89d6043c29d4f1187ae361a753c0e71d4e0a0c7a04ee184d61df2768c9d5137d3a9e0738ed109e60f547534ed181ce02ec31c83d707aa0fbc6c3873b04b6251c4a689d5134e26fc4828f41108e1e3c6c387bd0f763acc2f0854a9d67031c094810d1dc13aa64d488ef00c53a9e2748d8f821e2e3a6c3c7430cf936167c889a491bb1d0c46e4d81908e051c63a4d4f841e07ea3c0c14102221e026a6c5b5022214f2675c7df1e29279637e89e484f31f9413c877c997b08ac59e8ed0926727544994cb9934e23e403a4cb58c721c0c659c8410d8d32c6403886c995b0e4c1bc4cab8e0632a63e085b31d1d327e12380c299331c0c2d98f9e95c713a408980a715c6010452a4ae3814e044c2da841303ce19740608ae30b3e29625acc39903612b8e05385b508e6156c20e84170bce2c243808703104215e228ec0bf15c90f862d684730ade05a205dc3e107ae1d0c05d863112d902ee1f0874316b202ec23283d507ae3e0422383ef076613a42128621077e25244eb895f12da19642098041014a10fc2508ae30a3a294a61ec04700bd23a64af83f593ae23a21f0cb5901760f541eb8f8101ce0fbc39d861f0f7e13ac1f0802509e6043c063853b12de25c44ea89d7121626d407880ed1fd21d8c3ae827f050604fc136880f056a0e4c42c837687c30fbc1ea80e716b202ec27587bf0e7611941eb8f810f1227341f08401014a10a47158aff08823c5c79485831cf233443408e7e87c313ac2328447076610941fa8f7b10962524715826d13ae10ec2be895f0b063dbc1d083e1119d2f8e2c2844096b302ec1ea83d71f02111c1f78ee5076610943108b59077a25244a589d7138a257c47580a5008e017c75d84a3094204a437e87050b622f863ef8848977305b4065812304d12e7e0a98fc896bf04ac0c44b5b857607fa03cc0a700f12d66073873b01763b94310842507aa0f5c7c0844707de3ba405280471292252c4a689d7138a269c4af88eb1372128c030805f0e0a080c1028681024e13b40948765074209ac15d831096970acc1344b49814e2d160a0807281770f5c33380bb1361241e3158906965320b42bc49b18c563e22451c82d0d5902ee1ea83d71f02039c1ec844713623b943df80bb04ae0a344e68b4484af011c05284eb0f7e0fbc4518025018e13cc087853b12de25c44ea89d7121623cc4808fe901da01d406d813f042e09b415a839306e502ee07389b11dca1efc31684010cce119423583d507ae3e041ec861b0e921d2c59489cd04be095c05d8b4589e6043c5cf40bb89d602ec08180a5029615cc6a78aff04da3ca40ca819b10620c6205dc0a50176044c52e4b2991460a0c279810f16c12876211812700bd26c6073873b07aa0f5c7c083ef0766188c4d884ed077e252c4a689c5134e23ac4dc8427014a011c030805f0406049c094812f07260ad418b8311101a09ac3b24a1b851a228a4f2c3990bc2233a4f1c26b04da0ad413049e190b20de24e8c74b09c9273e2738623084e029402386851292252c4a689d7138a269c4af88eb1372128402f80610ec61d742d985b5024e080c13582e5101a0e8418c49cd8cbe0aa43f849b18c46199c1ea83d71f020f6422383ef084e0ed405280470d0a03244a3894b13aa271447988eb00be0184101812f020604fc03b8217135f0aec0fd499983c60a724abc12900bd228e064810689bf197c3f881e9082512de10b81b9840607ea084c2a90fd9039e1eb844707de039c08481b908be11741fd84df052a0a3c012814704323ba402384b6909320942e0c3a1119d06e6084873d01ce0f5c1ec83d5052a06e477286311dfe10744d789990e0217043e587af0b5611cc424864f08520f140878f1511462e02424c63104aa1de22e0c9af13321c041ea83d70212039c1478849037218c4772873d0e6616cc2e08e930b3e10a44ab49af87ae04240dc89ad8c621cf44b64981857607e20dcc9990c4210944c087010cca0f541eb810901ce0a3c42483b30e7a111c1f781b90f960ef44a3894b13aa27144cf899709ee3ae43478217043220341018ecf03f23b4c12986110ee906e64cc8621084a0ecc22383ef03723dbc3ab8960837326041ea83d70212039c147828905261cf420584090f9e1ebc2d585c110d218442b6880708e606e24ccc1090e7a0f5c33e498d90423c524c0c0e7051e0a5408483d707aa111c1f78f8112fe18841da497f8cce3be22c9c5930e6925f6135877a92af1c042d987330c3619d4434895690931cf441f8845109125b6339861a92d713dc4a3896993aa267a4b1c65d0e6225660f2841292af39047bf8e9292ab043c5d1495384861cd24a1c59f1efd24264d488fd92f62592426c73d0f96214c3d748498f961eba1f9c82d03990426073844707de04241f9845f08ba0fec1d9862309ce0a541478025028e086402384b7077d1f4611e82348e5b1f0c3ae4513828a028c03b43f38212039c1eb844707de0fcc39687d1051e144c093884d08de13ac063810f01b2))))) (q (q (q (ReplayFast.packedGroup 6 0x3fe61338265056609fc1a24ff7900e219a7f1c229043e07ba7efc74304e23f563f287789dcf10947734fd18aae11027e7c04f04013f366f58de5112237ba7e2c38306893f0e42f87b09f73197439b4b298cce2ca27dac65f0fe5220641f888110f93eae051805c9aab2e8c6aa80d31ce51d5e21286210eae265a7d3c80110713e7e318873d0f9e3c527cbc583107125fe320897e9f230dfc0d84f8b90261c1434849bf84ea26fa7c2c81d105615ca7b7c0c91b1d3db63398f6c91db269c4764f6d845e0802322c64503953d5e00c82009e9f199437f8cb28f2b1f0442087949e671bfc3634ead84ca09a413582b305e13a9e3188e358e863c52717c7cb1e29363e015828d02ba04026c3c0c9020115de14785769b0300ac7534cd78fbe28c63a1898d8c5626324dfc62b105a1dea471c8e3001926564eb8994933f0ea46f64989819200ac0814719907e2114147871892ef240c4e2892a92cb335c71b80591611253e71f8b1300b233724a6c6211dd210ac4a78ead0d15252e7498e99110e3a6a484c55b0bc919e64b489928cb3196431e861a896b06cc2da811301522962202c27f0f250f564848fe484af1c0c2d98e8281cf20fc46440bb87aa039c05d84ab096a11741fd84030c72095c20286650cf2032431184e70f7e1cec1d983ef08563ba44a3894d13aa269c4c489b90c1a1d8c3ae8a3104d620544e6890b857609823c4c9e3109510161fd86230806139c3df873b0766101420386790f1226e44d3894d1d911e260648b3d0ec61d74135880d0d560734309862f04121ac4132467989ce13cc6c743d7901a1d7212bc0bb07f60ecc073845d0c72100c22f83d7088e0fbc12b87431b0e199431084e9077e251c4ea899f1e6612de064828d07b30b04134425781760fec1d9840308be039c1eb83ef004a13cc3a18d870c42031c274810f077e251c4a689d5134e242c48280f101b609fc141826b0582098a05dc0e7088e0fbc05d84b70e021e2412b88471fca26a421480a512f62594251425787ae252c1ea83d901ce02ec25b86790f1226fc5718977088e0a3412b4ae38c623e224dfc0c90e02107423985570b5a16ac76f810b108e086414884290882342411a82431c81252e4bb80bb096e1c04073896312961efc27384df1cf1252e1f78447096e02ec3c48621084a0ecc4bb867901ce18e41ec83d509d22b8c1dc894713aa267c413884702a63b7a3c4c9770cf2032425b80e7017618e41eb83d907aa111c1f7846d1d4e211c7f289a3138a270c4a588f3137e1cec3df878f04fe1e224dfc8471fca26a44bd89650e020fbc3188f890c9e19d41e2842910da38bc71a8515093d25de05d84b70e02111c1f78ee50d9a25da33cc0bb096e1994073863907ae0f5422383ef0cf200944df84f31eae0ffc6c087bf018e043c78f896f13aa267c4858827196a3fa407880ed107e211c160839904fe3ce609f83769b0313cc38086311f121074239859f0b5a16ac6c082c1021e3d3c79c884107320de410d873117393d5e380842512c638cc20b843b139f155c23949bf8cf202ec25b8701088e0fbc77286cd884a1b347744679817612dc380866501ce18e422383ef12ee13cc33c873b0c3e1efc2758f1f12de25c44ea89d7133e26fc4da8827196a1b2c792875d107e211c10b827f102a0ad41ca83748cf311b44bb80e709e6273c05d83d707aa18c47c48679108e3ce4402886c8cf325dc05d84b701ce13cc4e7810f07fe1c041ea8ecf058208ac0fc867917393ce60878ba0939f02ec25b870107aa258c2748e6e92ef02ec25b87010cca039c31c844707de3b94212862111e6251c4a589d5138a267c4cb88270d961a3c7678847042e080c47cc2c103f123ce3108425077b0ecc1de44b78176039c1eb83d907aa111c1f78977096e03244798d870f7e23e442389cf080218b42758b3d0c361d2479c85ad0b56042c4e68e809e7302942758219108e21b468c8b011e23090405e49cf8f7e1cec4e74a1b84da0aea47cc3d507b212dc50d48f3896e03244bb80e701760f5c1ec83d5088e0fbc77283b311f2188c6c48847043213b41df894713aa267c479853f09ee01e42f08103027e16b403b8473092a127420b8e269b130324489c28d1d4523e6064862b1f12107423985ad020512de4bb80e7017618e42238025096e13cc788873b0f7e36244238283028e08643c789c71392269c4bd88f912263af403d4d8992ee12dc07384f31e221efc01283d907aa111c1f780c7021e3c7c4b789d5121603c413f8256896f25dc1eb83d9088e0fbc772840b1b0e188c1da8623004a111c6c482c1167a12dc0088f5703fd3cd64a888f100c112de00d8045084e02943428947129627544e288f311d601d425b80609b13188c1d98025003213b41df894713aa23cc1608b3d0402011c79a497781ce02ec1eb83d907aa11b44bb8ea7108e3624772862d1b0e1efc2758789139a3a0443688050e92186a6c4c0e701760f541ec89771d4e211c064846d0c720f5c1f78f110e76096c4a389d5137e36243df8f6c9b13032476784ed1e7236227b6c78f04fe041a7abc20d00413ce659e87490592186c0ff826704d218bc165820e9b1303243278f2708123b3c753884710da362413f8ea29b1300fc59e8f390c5e1ac46c44f398c363624358825d036e07fa793cecf167a087410481fc9d4f) (ReplayFast.packedGroup 6 0x3c0421a86aaa273240c06c51379d9e438a89ac63107a144ce0078011013944c600b911f856a0a3c88f512f81ae09ac3bc512d856a402e13a900aa257187c3454f798c4210ac7bc868ea2530364893c90311d5449630e83d0a247003c0088094a24313a429b511f9e5609a288ec2b51e56098a88dceab0846109c1e751198f7a1cec3c651179d820044831511584ea444e3a1877a92fb25f406b5111856a09d4131510f886a0e22886cf7309d627244708538a21743a430a9020a2131f044e48ed111c2279c29c889909d620343b950af819242ba883c6390b6e1f0408990711392238429c84eb105a1dca119c15704653dd67ba868ea187430c07a51058afe20e21d5c3ab03c60eb2173c6650c4210943808eb905ce1a3a735c8bb1cd5424e3399092a2073c8c880c64307d143e67c290f90ae543fe3dd8778a1fb055c04c50c78cca0814473899300ca3f64347809f0bba431a81dc7df207517a62d085e8a1f71c9435650f9886e15e27d5c047025a3eaa838c7c120e1408676782b5204143de37f86c89fc320347f08824a1eb191c77c50f39e46143c1f350f18c2a43a2877c427077543b632390e8a1d70e441548376a1d300b41f450e78fd207ba872cf8f138d42fe02380a3217d40d633982072069438e15a90769e7719cc1168f3aa1c30ad41ca83768f7310a4380880f0e6639943dc8e1ea1bf158422050dd85560ea286dc6411ee1436615a822d03f5435e31c802d04560f9c86ac4f113ad3f164228fc4a1a713ec27f857282bb00ac767822b02ba027240cc83f1082206440550d191a2239a867c21704320ad40fd42b990360ae20a7c61107a104960a78124a19b23dc7aa80ec90a3210436442b985722142865c3b30019410e3079042a193216437b50c78dfa136a862c6fd0d191cb630f880f0e59430e278854ca1834244030805d084604b42ef84d2a17f051403850bd8dfa4242202c4f10809424604f80a3212142ee10e809ca173178c26d50b7805a193a85ac0b70bc61cac26d50b3a0aa0f02858c62b0c86199c7c450af851a09a2856c8f1139542ae3df873b04ce09a4135827f0ec641d479241118c721efc81b84e70e76188c4238f73138e27042c6894907821d74211880d10223c0426986ab0bc6183c0888f2307d142a67b088e693d71bf438887bd1022210c1c189eb0f21429e3a48866a14b0aec1078b3d04ce07fc30b90a3802a0fa2850c141014601c284fc4230799427630f880f0dfe1a3284dcf010cd9426631587cb212f20843be50958f861d9a843c641210d424e11786faa123177c26d508f8faa17842a8442f967a0144210c42f084142360a18bb11786058c042508b813e01c2844c14700e1421e3338efea10b082418d5083a0ea1d72840c8f112a141fe31183c112a2163447889b90ec61d7417182e500c541f63c9878d04fe20fc42088470732054c83dc2c106ed41e616090778ce608b4100507592922702839c62307823e6c3b2507190821e32837c931137941b647889bca0d700ac327492f85de23bc497506985820802833c5dd20cb3c0426d43459da607fc1598344a0c718b421a83ce8223044414181431e4a3dac0775061877e417e7d8853aa0bb08bc37a505b93821e3282cc67311a5415e42c8f5b0ded415675a899a82d720543ae416382d615940b1505388460f02828c9311339413e2c689b91196265c40a8ee30ec94136015815101290f8e2f183e2a097191c28183e4a093199c320871110a63ea2823cf230a0a0f9a822c42507e23dea821c6110df54106333871110b23ea24f5c89b130a27aa81fcf01207b177426942338466026281dc5dd0aa120f641e855d106940e61208234a06f13c42798f2307cd40d610f81fc92af02a44ab50339d9e40c615d820f167a07fa817c1511f9140b628382951f912d1602380a3168940ae0518169028a2a02814c8530de5409e59e8ecf20414096774866520473ad446c5021845608027f3c1111fcd407e33286d0a03b214c3ea87aea037043406c50198246059a80bc93112a1405615d8200a0270b2413449d7908e275a4edc61904d12766406876493af0a0c3cb49d58d5e1aac101880d05e127163a1877b1ece0e9476349c390263ab44da83830519269602e89a500bd26d617782f3056609ac13349a78c161e5a4d2c20308461aba4bdc63107a524f61d082bb062924ee49e893a926324f44984925927a2492491c97b124518364d3860c8b2f269c2cb4991934e2692006c9c5001925ce4e28972920727144814985938a270a46ac9d711a925264eb89b4928b275c4a4492993ae24a2480c9d7120123464ea88d09233251448c4983930a260a4c7c9db13b118364c7860c91b32644306400d91b20032468c8d1001940267918fcc9ffb191c7e6c3eb01760fb23c0c0a30f01019e03386429f833f3446747958c721e523dbc7b7045d3d1e0158fc09dab081476a4eaf8c563aba765c8151e8d00160028eca937f1d0c4df4f4f8c723d3a38cc8410e3114fe225853e8d9f187c36746b781921ada487c5af121d3f6e23f8fda9ef70ecc7bd4f7184323dc21dfc3b3077d0eee1d983ba9e33090c78c43c187660f021dcc3b307713b661f88ed89f873cac7e1484d8c82213222cc04d08b10ff679183fc8de300943784caf806a32ba7c0c6431f013fee13a87430ef13f0e320828f1f85)) (q (ReplayFast.packedGroup 6 0x3c00e801f0846411c7938b3d1e8213ac76782a5025e464c13683a30f2e20443a787510bc2423c2a88eeb108e0a0c3f387e90f1e07bc4e3822711da025c04f80648f2f3b3c17882f305660e0c10085e1044e15443f390e687470e8c49345d184b20a940978f41232609b42e88151019241ac891809f23620324015810104fe0a5442380c900560374003810302020174278829511ce3bac39d87968ba33d04152812f04da031c06e88ff07473b44876802d07ce3bac39d90d484b30a94097862d1e82464c1018ecf167a3c9c0ff81fd044e096427583d10712007400f843917ae0e8c2e890468747080c406881105be1d44356871f03de0e8c3f48bf697af04f409d45d1854a464c2e8837f07061784163813b17ab06b404281b28ba30acc152812f04da0bb44938ed121da1cec2e84259854a3b3c1018b3d03fa089c0ff8f27025e18b48c982c717aa203440882df0d5a1acc38f84390276096400e801f03de0e8c5f74bd59d9e080c59e81ff1e4e18b48c98bd502a20324835801d003e2f5a8d8c8ff1da246be01590ed07ce411c775884709e23dca5ebc0c90056040412e86b10c7e186a5eac2a504da080c59e8ecf025e07f406380dd11fe170c76889bb17aa1d9439d90ec97ab17d42e8d0d721d9096610182a5167a3b3c0ff82c7059204bc316919304da0f3c21c8431027642dc7db82590ba22f5c5ea847f17b546b676781ff056604bc1768927125624cc48180dd018a031c01581512357040413f82952353211c1a2519d81ba031c8ce51a7845644ca8d2c2031979468e1598f6ca34300ac767822f0ce6025c0fe80c90166085400f801aa33f025c00e80c2a33b03740628d8ea327464c01582a5025609b477690ed21d20f9c8238eeb0e7613c427587bf0226037c47f89010b863b444b889bb20e214e43b18ef30b6a187c311913aa3371bf438290c8a32f183c1e85193854a43b401683e721d21854776826d0e7613c4775915d821a04ac06380d711fe3b444eb88d2a1ef199442290f6a2973b3c4c0510b8f76153a840cf6b01e919ae84083c08ad315a443344218cd60134210486b90d6158c43242a5854a442c77690ed21d200b41f38eeb0c1e13c48a5915d232e466c2f180b109aa108c8c9519b89e210948c9d1932333209488a519389da464a8a5d1971dda4574332802d07ce13c4874861521da3bac152910b085604a476782bb03fe080c8a4914b02c2450c064919322b1465e776915d21d218548768eeb22160a948cac62108563b3c15d81ff0402080c10b8678a327211c311873b0782251c7688f7313ae411a8c8cf93077d36166c28348a31f04fc0a1802b0129463676983451b0b361436446798cca1bfc422868f0cf21b228c5c5070a9d46262d08868a30f08bc33981fca30b17840d9518390861f043c850958c3e203c84a51818c5a421a8bfc423071145f615d8f6ca2f704a408984eb01b13db67678f6ca2f310a4032440582061014080517792e2240406c51759d9e08bc04e51738cb61cd28b8c1e3018545be37e86ff217145b63188388a2d7032483550e5a232439436751598e8645628b4c8250c6244523cbced10f2d459e3ef854ea2cb083c8b1cb3d0d6545862c085e6a2bf1f542a7515b82520aec06b826b04c5455e47189aa9c5f1cf47175155840607fa8a7c573057a19d4100510d8f9e1542852c62d221d1dd64c88910854b429415287751f333b3c7604775a14a00b4152815107ce143482384f121d2185c30a860f1dda442c87688471dd6453c332870108523e647679157013a20948aa82171ffe268c4c287910f7609d43ba4f998e02211c399886b19323e6472051098e6a441e0f187f2854b05848ae90a5005a0f9c27890e90c2e185430790ed1dd63bb48858701054a441c21491090fbe209478a51098cca187c39d89d7138e26447c78fff0d1e080c7695107821e0e8438086650506211c7679107104a456c14189c7139226447a18fff01de085c09f809ca20f10a438086650506211c30f91091db620344e38f8f0d150a96776870121da442c141802d07ce13c4874863f0c92185c30788470e66441c27e886b054a399c70b8483162944260878283108e3b6c886809f221145768748615229d456e3c887bb04ea1df2886c10f018e443476d84eb0f7e271c4e488ed1e8623842e180f11e3e036c06c8001091609ac093806104060c628a7cecf041e2d6a884c28313923d0c077813f18333b3c04a42a58e06442c1418847015e1cd46cf8e671c2e0a7423f839b054a0aa47498ded1ab22eb40d180cf1831441e381810f0b6644243ca50a5805a0f9c27890e90c2e183c776910b21da3bac8a7904722b6183c30b84f1229e411c089863f108e441c778913b0b6a443406482752149456e8ab80c922b309d41c551578c3e13ac06482bb215544363df910ca2ab09fc8a9c0c904ea09928a8cecf0139441e82384f1220e032439d882d04ea1df413282a90fe5453e4238143021a0a0c0778f431392275c3c8873b0f7609d43bc4faf862e0c44406882504d6187c39d87651f5e1a2a8a6c3f11be9452e310880d104a1a4c27690b2a2931c040548f78a037031c80d5147884e255a8a2c20300c5450e30b860f09d213b46755141856a42ba041c8d1010541962f180b120c944fe3f48550a27b23b402e5129a252017a89dc6150c1e) (q (ReplayFast.packedGroup 6 0x1d0c31581ff0406019447588ed120624b4070826b1d8e0bcc06b880d021e1f8c78a40e1854a3d040978ecf167a07fc1068f2704661d0c315826704c6032c33e80e1054e0aa43be8821105604ec27d49e9854a3d040978f27046604d41c0859b04d627a45fac3ab09f527a63a184778c5620843bd4081846618ac1528c211d9e2cf4793847700561d0c57180c920d6007400f808107020e0c0a88821013a27a444f408188ee0324835801f003a2cf41198ae30e8600ac7938ecf184218ac1528081101a227c138890702a202744f4c2271d8e194c78a4907825e04d405480c3074e299a27dc703209e2fd2040c477019241ac00f801d167a08cc571874300563c9c7678c2101020a94097862b136a24b449488ed13d213ec410889f04e2241c0a8809d012a089c04f8ec700ca194421186aa920f04bc09a83a717f1227e06487430efa099432986b089f72114381889f113616c42d9817e88ef3c9c59e8ecf18420204152812f046618ac5ff874315c613ec4068c0904e209dc1e8800f003a241c23b83830e9e07c404b809f183624144768c149837031c06b88dd9e2a043c3ef474f9e4e2cf476781fd0d5a089c38f81ee88ef3c9c1198743167a2b8c13882770c560f4448382b3001e1d3c76782a5025e23740f882e92266025c496809f032a066c4768beb17da11dc032490780260074070826891bb09dc1388b3d1e4e3b3c315807f03fa1ab41d482270e3e0f4400e81ee89f72cf411982a5025e02046108bff15c61d0c3a78f271d9e18ac27d838310423024138827711ba241c1e8800f003a03841348ead03e224b404b88ed013e30568bf806491bb2cf409781ff0d662ef41638439027513ee59e8233054a04bc5718743018e3c9c767862b05e6249c495892d1266240c47680d707a20e24087800f0026007400f8423087210c47ef806501c2027c1348095012e0acc16482c7027e056410b857311ba0d2442384fa97ff308415282330c5609ac604880d10420e0c5ff4c098466444a5ffcb3d04660a94571874304d63c9c7678c21010204bc3158c15041a241c1e88f2f04ce26d4132800f003a0acc0f88927013a0384499813f0512211c1a34907854a04bc119862b0026032c1e789070d461aa409d8c1b181212045ff4c1584d63c9c59e8ecf03fa089c6c2474f818e3c9c76782a5025e08cc31580a9070204340a18c150312085c3a7891f0e862034481897c984308cc3158ecf1e4e08ac60a8157234e0f4260ac3d1001e467a12cc0c904c90206152812f046618ac10191a5167a020416f838310421ab4359843917ae30245ff90ed08fe211c60a88af18410206826802b054a3b3c1018b3d03fa089c8d28ed31e4e08cc3158081101a1ab4359843917ae413c38f825902a2423404a425980560a9409780a907ce411c28685b50bce09645384081a09a00ac04082a51d9e080c59e81ff0566469409782ed124e24cc84f8151019246aa84fc2a51d9e080c59e81fd234a3b4c119874ea09b02041528ecf04062cf40fe82271e4e469409782330c56166c82682df0706208435686b30e3e10e45eb8c0917fe42342418a74a09b3b3c1018b3d03fa089c79382330c56413440686ad209e1c7c3a183d1003a4192846c74301564196763877aa09f1cd432890e8a09b0a948d28ecf04062cf40fe82271e4e08cc3158d8507a209c413b801d200607ba2cdc0c7025e02a41c0810d028606242cd80d681030a947678203167a07f411391a51da63c9c119826b05c60b643a78081209a361659e8ae30e8618ac6c290991042211c141877d0d5a1f84454829d1b45361659e812f0c561c0c3bc877b07a20e24329882b0d42007400f81ef17ae0abc5fa4081854a08cc8d28203167a3b4c76781fd05c60b643a78ae304d63c9c31580ab0102361405582330e860f44009801f04ca038415487789b0b08cc3a1826b1e4e03243278265003e400c3584bf7967a18ac84c8821108e0a0c35686fd23191e5e06381ff05663b4c42287030d9246346c289a301c644e23a7cf27025e04d4054825914ea299c1d5882084b3030c04081e9003a193c1d3908d019108ce152826d04b208cc22cc4ed07c7187c2158205209e0f02119c2a523261e5c058874f0466468c12c820504da0f8c175892b120604bc8d080c7045e3db43398e9f01ba026416482c708b213ac0ac83cd07a2177c2a484332086219c869474f854a096440a86650c3e1e5c1029193016245bc346899d1262264c4b4826d025e2fdc152899b11de464c3cb80b104b2055c891909f0e9d2b5e08791848f2f096430f82a5102a464c136812f085208143cb91a305e20e8c495892d018e240c4768f8f01ba3aec34a84eb013e1c1424485e115ad1e5e152919304b2205430f8797040a10a4097826d0cca1c043498993133a25a44988bf785e20bcc18f8fff21d91e5e102842902ae1d3c477899b0d2a08ac380919a8e9f3aec04f874e8ba323944de4259a32609642e882a520ca3bb409784ed102202c4136879707063b3c59e91ad1d82080c06382f312ef25dc06e479782ae1d3e11580988ba3419405882a5222e10d4831812f09aa448c2ef819f0332055c08783831645096677682591e8213b431182a504da109c09783c1128e254476888e501ba031c8d7425984b23bb21d1c02b02a245d212cc62d04b2174427583d10712) (ReplayFast.packedGroup 6 0x17fc3654a2984fe09a20a7cfed1fd1020e47c87010cca02042258025018e011c0528429127628e40a78a29040627d44f980829473081475d88e711de266c3478a378bee17e44684a298102031c012844b11f219943808047014a24ec214814f04063ca4103806103da239c3988a39146e23420a7c679219e00440a7493b80ea28a479e85ff127529a60408679219e005430a83e8945301d44da8f3d0c0224ee4d486ca91f3020422588f9127628a453444839042120a534c3b3004a031c02380a5084e04bc4f990d100bd28a649d88f90102112c04f83b3004a031c0238427025e017c4738f6111a201d45028a29042e2cf4160858513ba08024daca6900e924ee4da88f9076602042258025018e011c052842713e60034475914700c20e4c101893a94d3003447b49b5813e020405f8393041e24ee47c84270102011c22580252062006449d88e71366017c093911f056a44b418b87970c4613b439d89d892773d8403a8b3d219d23e6040844b004a031c02380a5127604bc47c89f513e6003447588f700be017403a911b04062cf47f848f9825e18b4040802514d223e44da4a6981023e1c79449b5814a011c22589b511ce3d8403a8217167a07f24dac0a5008e18b402f84232236007459e8f170d5d24ee316903111f300441e8489b84ea0c623d5c0c709d63cda3cbc26b056a0c4233cc217056a07e2152c26b1fe90206152812f0101077e063810f1de902b6167834c815708ac47c40819dda0204119818d0f2e077c01580ab015a0a94040820504663b3c76083810f56188444d8097231e085c10e8679127624cc3a180c90692211c14a826504d209c40f883a7006d0d261a5834904fe2d2a49dc0810f56188405682a5128e431c46ec4e90781226e3108665040a027c75d8f7911d61bfc46583c109d240ea3d5c797054a02b40ef8ecf1d820e0401580ab0102081411987ab012e085c10e889b12d243dc3a180c920d6007c10a803711ba0e9a44dc6310702081447388ff124e018c00387430192270c4da880d12fa044c81d47ab8c620e04102809f01663aec476892d0e86032483589c3136a007c4068421006e0e9c1578f148f2f05740efc0ad02c10636211842b22d902b61528081031a00ac0568ecf045e19cc1d1809703fa091c10a81df018502b60c6802b015a020415287011d9e1eac04b8095043a05441c0813501521e5c5348a7314ce29b423f88c314e11eae1528081085202b43808665031a081404f8ebb1ef2239c4b480c920d6007c21090ed01021c043328fff21e23b4a210c2470429063677680ad010210a415282050cca1c04767818d013e1084310868f132625a4768802d1136025a210c18d013e0a940408429015a3b3c3808205046618c41e8800f2246025c09f8217084243b22e6c5850275108633288471ffe0a0c4d089ab132a24ec348834b05a60d320c6c0810e02199421482a5040a08cc75d8f7911d623bc318890313363e2c348880d0e86120a056d0590456056c0ae80810852199438080ac82b7027c05490fc815b031c1528081040a08cc7bc8ebb0c620f4447588ef2266240c4cd81570d2204343a1880d12f9020677682a5025e2fd40158081084208cc31582a51d9e057459e8ec107021eac78088210e4615e4101820d084610d421b80ad20ce136c04a918f022616c42e6815b031a0d9c48f8921120623b478d897c815b02b4010916a8f570a940408bf51d9e3b0409a815d07023c9c59e8233108a0eb45fb8beb17da2fec77c8b670f562fc25fbc84707020eb44358bfa97eb02040b049e989aa1a8c26d48dd854e0aac132408181023bb23cbc2a5070204ac5fa40e189d233aa055c63721d102067a08081046618ac1528ecf1e4e038401580c911ba1e5c1c0838302a202ac410809d044e27a45fb8bff04ee008485b4bff8e86099c3be81f10fbe0fc464d4bf78e8609ac16e82670efa07c43ef83f1197d27a64108b3d0e8618ac10186ad0e3e419246ec02b054a04bc04a8151026a02a453483f1208d1e5e07080c9005602047a084271e4e3b3c119874309f60544055809d21da43a48238649042e211c31f83f109d23b1c1dd8ff91276254227dc0c3007a193a070c2a501023d04213812f1d9e08cc3a1862b13d203841c1882109f6120c47f89051f0624cc476802d012e025410b813f0f2e43b442382830699226e10b90ed21ae180c7ff4797825e109c167831d00c63af427883e689f708cc1528383104204bc7938b3d1d9e1d0c315809f0156120c48288ed00ca080c356871f0ef607f41138ec68907031c46e897c81c327a415280811e82109c0978ecf21da00b41f38eeb108e0a0c07084f1027e13ec04b8217069624d449b8f55130a232c4c888ed1d7a435c02f85f50c061a1424186d089f706540cd819d17d62fb423f8bf281c327a41528f41025e3c9c59e8ecf046618ac04e8095042e089c04f80ab01c20acc0f884fb17ee24cc3cb88210d5a1c7c763889a97ef031c3a188ff124e035c176810f101a1dec78a87e31d8d13ee15280811e822cf4767823304d613ec499879711374264423828306891e5e49982a51f8a0a0c87644fb84d6031c213812f167a1d0c47388ff128e279c03282e309f6034c1e085f10be61e5c5fb44fb8c5625f441088450e0643fc44d40e1818e0a940408427025e3c9c59e8ecf0466)))) (q (q (ReplayFast.packedGroup 6 0x13b43a18f151f121dec32988518c923b1a40cc083086e108c04084c9209618e4063802513060ecc3ca842f167a04bc02381fb03fe085c00a8019009e0f9c1f48ef709fa13e430b857317fe206447c88e700be01ac07a89111322165c303885091f33b444d388d0899302043ca812f008e260c01280c7021e13a40ef85c51fde23fc4828f8311da03b40358b3d058201741018f3f03fe0fa400c861717fd053e040812f008e0ecc01280c7021a04d40a080a3029e132481f83870312246c48f88d1120628045018fa3203513260518047004a031c2118ceb00be1afc47388d113de1324503414f81023c1c2e2814e90633fb40998f788f2b020c0408a3913061e542158cbf004a011c41885df0c4219941d980c7209625045f0820314d22d2c47c4be19326239c040804700c242f434749418bbe0e4c4b488d11e9e25025a5c0811306011c51c879508560ad465f83931fda3d7c09381331daa018a418c6210766031c27483c1128e28cc468479581061e544184a398102011c4c180831472412c5a583930bbe3d4c332862108560ad45f08c9b09aa027c5fb8c158856011c7af805f024e0c5c188880d04d6305413a4be1810228e47a982b5130610ac33280831696177c1c9804717c2049c7f682031fea018404f81b29feb188447588ef1196266c1e0869309da203413a83149fdb0c5c2c18f798886106420d81fe97c3260c7a9842b0c4219940418a391696177c04080471ef2080c03188eb11de232c4cd83c10d1e13b437e86ff17c13de60408a3920963d4c15a898308562d2c1c9804701063d7c02f809f212245bc7bc83e9002a07fc33b84431f0f16142c183169ef30ad421586650c2a18fc0ff81fb00a2086c221872f0b0a160c8a18fae9ebf188447588ef1196266c1e084ed1fc209d41894f539472020c418c2b5167a10bc10781ff03f63b3400a801907d20f9c307861709fa13e47a98573106210dc3594f53903e202c77ac36d04d13056276873b20e5214631c8081013e424483386fd10a12d2e04089830252028c5a58665085633ac35f8a6904063de25a5c0811472412c0238083004a083c53490a111ee3d547f48f3f1ded28e6040804713060094063810f09d2171415a87950c4210ac1e08a39128e25441c98f8311e2239407681df01b601ac093826b00c2080c18847958b8a043c0418081004a031c59e82b5041e07fc00a801907d2183c30b864721362ffc7a987949473011c09480a32251260e4c184231f0d260e5a58083182a28e477a8fed025e081404080470cca009465f806311ce0fd4477896913363fe41e8801f001e0204023904b07d218e47a78615130642d410a8ff09deb04bc1028081008e009406388ff120a3d844768f8f168a018c02e8423013e13542f18a371fb128e60408a3908463bd251cc081169604bc60a8205008e19940418025018e018c47388eb11de3e0c768890313363fb48258ff50bbe3fe41e8800f00263d7c77b861717fe03d4035855114721eec35d87909ff3187431888150d253fd60978205008e018c4738f610cca009406380a321421afc51c4fed825e031c08780d901ae2fc40098fc5858240327bbc60f0c2a0f3c00882009eeb18c41e88d85802644b260dc7cf0a9d260e47a89a10cca306c0404941944628d4047c08f06d2260c4a04b4b969636140408047056a30543328083004a031c8258f751d5a0fa47a2800f002a30841e785df0c223f127bacb4b209618e46c282b5182a020c0408423086610b465f8f7507ca3ddc1f44cbf808e009409480a3197e2d127c3cead1f0e0fa27e2c201042e23e25a5c10f1b0a2d2c1f4800f17e22e125a5c10f1b0a020402382b5182a19940418025018e183c30a86170c6e191c324863f206e30841e880130022007400f8bff040203c410b821b12223d0c0f78991169627247a786fd1e4a178c3f08848984300946108b449b0b02046c28ef49f0f003c1e64d85810236148258047004a031c2118f87025204340a080a300be239c4758f83120603b40758f4504fe185c8ad4f87810610b421984230102412c31c82b5182a3dd47af83e51eef3d140078015002e13f427c81250ae619d41e886130c623c6c15c4f758106177c211904b0c720ad460a86150c9218fc8cb800f0022007400f8ef70402086c0f785510fca1fa478dc84121c936160408047004a031c0878f1b08463614534806f00da080c03088e71f063cde07685c589e240dc2e24f1b81023bd61e6800f1ebe3ab630783889b0b043c0408025018e108c6758d85001e004c7af8fd30c2e18dc3238bff01e23d0c4e48f2522593616211810f0102011c15a8c150cca020c01280c707a2187430786111ebe0f9400a801709e207fc1018d8500c2027c035916f1eea03b26c2c8ed17d50496098812499d7011c01281290146428465fd0a900bd326e37e86ff2079306e03a8c1b0d95308647b8f551fd1306e04f916e982b020c8524bff84fe0f6249dcb3d056a083c0ff48f981021354269809f0dfa24ea041c08111f219943808083084a2ffc604c025018e011c0528a3897ff23e404184250c421c043328081089600940638047014a24ec5348bf784062fd60308f770d1d2fc62759134969726445a586010d952fae08780c7120a2444078827f04c209a413587ab0e852d9e06380d71fda03b25a5c9910b2e) (ReplayFast.packedGroup 6 0x280c323801700623fb433f824d03de1cdc31790868cff1f3c7af8f5310ba1e8c3cc867f090a2e7e2768e488cff051c5dc8c72872f0e5c2dc8faf1f0219fc4208703173a3a2c4358b9f06b236327d7cfaf1fdb19fc22587031ca93ebe15787ed140e190c00b80311e463ebc1268fd78e6e42c27d7cf5f1ea60a0c14e8d79090a36327a9c35d06b20d4c4ed86f4872f0abc3ef88ad116e22fc7a983971ef3190c7afc6731f510e5e2258e551cb212744238aef072e03041cc4f53805a3e047e6860f0c2a19247a98e491caa396472b8701108e1d6c35683971a9206d40f74f53890e12145828e6f1d123a2c125875b108e07bc6a98395036a20543564f3782a2262276ac22d1da93cce13f813f01c63f22565cacb090e06145c34acb8b722bbc52b8485030e2c1445f8aca9e131c1440787371cde2e747448e8b107a220c6ed830501a6354a783c58710653bf64078e89107a0e746ed88831d161e8c42f885b1b1a20cc19285871a3a09040d94ed585820dd2654c73b195138e606180a914ae2c0c0c38aca973f09fc0ab8b9f01c631ca6a7c62d0c35342e38087311ca932a6423878c9937006c20d8440985b09ac06d4c0789e2281a5fbc50f1ff91ed632087b497c3047c2d6816c87cf02ec1f34b5f8a1a281a5a5c21900ed29be27884f31ff929a663b8c5f0916315a51dc90311ed28e61c08b5e90c3217c430851094471c1439b8ca894170fec0414a078c863f324bdc4eb12f528163328f329407191c4fdc02d1f9927a671c8dbe934f083c0fe49598cba256439a44d78cce3ea21f3c6470a1e3c8c1f64189808e3c22056c9e9031202b479183e90c9218541f3850d21e6411c08880810106086409789a7046a1f4481c872709b6135c2be843517ae13a460349e9831202b479183e90c92185430783e70a1a43cc08880810106086409780a5134e08d43e89039048629b4356858717ad269e09788471a2a2f1c436811b0aba04ea0c4c0ad1e460fa430b90470b8a43cc31c80c90312269c8524189815a020404190f3208e3c8c1f4860f0c2a18fc3248188934f13a451a4189814a053c11a90390486288c336414f8576353a056c1110102020c10c8025028e053c05681892096211c141808101060864023807b11ea237c1fa89371dfa0d2c1a68f01059e43020c4c081004a0622056c14f0102020c0a38025022208644d3904b108e0a0c023812f014a01ec47a88df07ea24dc02e80ad0695269e0408083028e009408882190313062426ac91111be10be023807a829f02040418147004a044410c814f0102020c0a38025018e0624825828301ea13c450283e68313020401280c7021e3cda0a7c91111be280403d41118102020c10c89a7022218e4879904b028e27da088c9a70102112c0418a07029e43cc791904707ce0fa427485090a1a183c30a86170c9218fc08881890106211c040812f085e260c26a886b0f821dcc6068e811f0a1dbc7e54983825e028c09a8a6e8313020c42380c90102086404f812f13060514089838103120d24499891a9307032405a80b7130608d4763820d037e00440fe414f940e020422580830432031c01281471472412c141814f20ce3bf449a8f55200203d42ef8ef709b627a40188727046a3c4a0a7c09f140e28e482580810106051c01280c7134e0ecc2258219008e053c0978a0300e202dc77b88f70062432c11a8a0b032a27ea51cc0810106051c4d3821913ed281e4d38a0721e63c8c82380c907d217142748617146b456415d86232155288e3e0886b108e08645598b17220e08d2503c0810106051c01280c71402269c1d9844b043227dc8258a031dee281600a903094070a0c07a89111e86165c4e4860b13ad27de0408025018e043c2e284e901da244448689f71202077a500c045206127de2c688df0766011c2cb80710bf2015c1e049ef841e1aca4d3c081089642924c1c219016e08d40f786b104ca040413882ad032a1efc5e649418e8612da47ccb3d041e433a40cc83f0d8d1e56310842b0cd63aea364cc2d00d6342a354d17f00bd020e0418f2307d2185c25b44d59e0242e2264c5e303610386473895d00c2017c25284a30406049c2d985231f5d020e4c180830102011c3ca812f01c21884215820500c623ac47789031196266c0ef83c11fb213b481d40e18102260c3ca84c91032031c01283b3025e011c04186c9209618e416085df01c240fc26a84d31082027c05a80b70dfa1c8447c820300ba239c4b488d10c0e1b1a070c5df01022cf40978047084610dc4a088cb219617e45028a3507822f5c27689e90d521a9c3a180e1034228ec4478a2292832cf4040804711d6268c02f8063013e424410190670dfa07ec420821709ed20660978047004a031c09a8b45140a432c47b46c98102011c1d98025018e043c0ef88ff13ee2342264c081018e00944c183b30f2a2cf409780470106053c26485df209618e41608819207e13542698841013e02d405b86fd0e4223e4101820d00ba0a14473896911a2181c36482170402005400c83e90c2e09a247cc08107660b0459e8025018e3cfc0fd81ff07d23bdc11280190c2e40345ff826711f23b1c4d9862309da1cec7eb48198102031c012898307661e5402384c90582020c0a785df167a04bc2118819040627a435486a70412018c05a88e711d6234446585f90782)) (q (ReplayFast.packedGroup 6 0x1d0c12c41f586c6056c32f817507ba02ec26f87f1139a078c0f482ad055e0324080815104c2286c275838d1a8e34e41928ce7071e0f140fa438f9a8611f405e8ab4871b13ac699436382ea0f741afc153051a361a170c15316b10a862b085670a2109ee222855b087d08e629a8fb1077507d60fa801a846f112c4238af682d7187c0b54221840a1a320e7c61d0c5a139c3b1418789ce3ecc7bd418389ce3ecc76c41758176061c0ad8183008205d45038f810c863c8c0e788ab117a3d7a0e7c10f1e2e073c3828b9c839f199c78786f482eb197c0ad81830082061c0e7844b140605d43818fb51082078c39a8e8b0b42218c2ae85e482eb056c32f8041089600b47e686490c2a183c5018187116a230445588bd02ea377c7458ba11d1a1c0435f86ad1a3e02140898c7503463ccc6098d9305c20aa41084175917a230445a80410cbe1aec36288471d12376c5ce8d1d044202146398f3302ea36340d182a9139a0d7c60881ef05c209ec18a41cf970e0e3c45588bd1cb2395435e8d0d039e09047fe8847017a08aa0c1c18702b6197c1b1841303ca07a40148a071f9a3ff4307861509be1fcc45a88c1115622f41c68aef170e395c6e28e590542060c11c82370af639221c6c44b0aea15f42df8ddb1d162c145ce8183108e055c04a804d08790d8e1b1838d0892281c7918595072e056a2cac0a51f0111263188401030e056c32f844b140611247da88b5118222ac45e85950b7f122435d8b068b2b00b47e686170ef619245018ddb1d123a2c3628847222a347411082df03de06d466a45758d561c04582847d1c6511260f187e10e6a1c0c4208b051d1611f47d28e32871b0d8c0c385b102b6197c3dd83ef071a112c50187f10fd60ab445a88bd089213ac29a44498e7618e44b789751da21e3435d86c11aa63a245228a470eb218321c6c15b140e0e347914397821e295a1c6c10f09d62e3a1b1c15b15de2e1c1c68363030e056c32f838f116a395c72480a50eb6280c6a482ad0fe10e365c3818702b6197c1b1838f116a230445588bd0f96395c6e28e591caa211c3fb82a1030608e4380838d127e263c724857b102d0e3e3818e550e6a1ccc0f187f31e323ff21b1c1cf140d08de3fb8d0b108e205c11b838c84af06d410a4237922e277a0c3c2370176056c0c38b870a4e392211dc041082508de0c3815b090a08dc5ce85271cdd08de0ad8187090e08ec11b83630896095c50143639e2e3e0212bc15b030e11e432f85b31152095c2438237049e112c398884706c62df42938e2486c71a8c65e42579742149c738423b830e1214243815b0b6616d40148041140e3ff4582844b115222fc1e38847160d08de52b852715f1061e5cd815b0cbe1eec05d8e53030e3a0c244847b160638c40208413078608dc5038fcd1ffa095c22587010d761afc30a8e871a3622b44508241010a1ab471c8c71035a080c799812700ca42b43c84237839e2e6a0c3cb9b02b6061c0e7c10f1e45061e0c384010176394c0ad865f140e3f347fe860f0c2e1924884844b1736056c32f88bf115222cc74388470d8a346c1218e3902ae31c47998d8b139a41920c3c0bb1ca62e6c0ad865f082600a40208a071ffa2c0c2258959117e22a46ec8e870306211c1e3415b8cbe15142a38187173639b4772840b0176394c11d815b0896190c11b8d1b04861b5c27687df039e39b427689b0846f39b4037806d18e22c0c12780c1032a08da0adcf8114060d8c39a8841049e090c7438b0310d6056a1b1c4ed0fbd08ee7298a4314821eec741823b1f02280c31c86bb0e061ae43ef86230e76235c82d423b9ca63a0c2448b030896281c3218f0f1a361bd47b8919b0ccd08de0688c0e839f1c1439b8e82830f0e5c05d85450cbe0fbc772840b0cfe073c11b8acb173e12142ca8ddb030e2e7211bc7bb046e08ec1b18efd06c2078c3f2873b071e281c00b84ed109635fc14189e2871f112c39a8e54846f00b47c08fcd0c2a08dc817828311a508de6b08d7916c235fc2248487090a11e41508575157e36346b8824f0e621a8c39a86a1194616fc6c88237130e0b7c48b838e86c708ec3f68efd06c20d8c243844b140e005425e8d8d1e2e2afa25ec28320f10d8e7248b871b8a223c0698e570ede35221b0c0c91d4508ee3dd87df06c6281c00b8f2304760a0c25e423b8e761e220e7c67f08163b941cb80bb0a8e151432f87bb07de0aa411d87df0e761e4c5038f810c86005c0188f23053a216468b81cf0e36374437d86191e120d84133826b10953c2605e81b09ba30dac78781b0839f410442c8f0b1f521bdc30c866f06d60d7c0d681cf04cd345e56580c10e36090437b47938c461cec13f86390f26271c2c68684973f2e1c0c38dc486c7112c5cf423b855209fc3dd85b91dfa345c4208791138e16346e8848708960d8c745823b160d0d8e43583631dd2409a6e8ce551cb21cd4487824f0361345e503801500623c8c14e90788cff3b941cb80bb0a8e151432f87cf0faa3ff450186470cfe1e8c784844b1a2e3742784ce591106371233fcefd1e1219fc3998f190e693c262768e6e9dfb121444b8dc49ba316e47d486670e0a3bf47844d178a8a1f5432387cf1dca0e5c33f87a309da37444418e708cff3cac7a8885f0dbe13b46e88d17064a35fa1cbc0bb0a8a197c1578ee508160e5c1f387d51ffa) (q (ReplayFast.packedGroup 6 0x2de42448b80809316c41f78423009213a41dd8fb10a6d012601f804902b613ac5c78b950f7e143a0adc3c30afa00fc0ad83db02f2064e4108e3482f3110420c8ae282b700fc5c38a570912056a024c3c3007e01245c38a57171e1224275815b973a22e471a4049818e0f141e185b1007e0fbc1ee83db009213ac52a8b85172a14dc24489711726240445c8b970ea6036a024c57d0b3a012428884e109c63c5464d882080931cf478a88210882106430d403f80920e3c0ad8193021e02ec3dd83ef007e108c200817589d2417c1dd403f821e00fc045c4e90ae900fe01f810f12f615d2024c38f03ea064c0ad810f017605d432f84130352137c024808b0c621f2c1e981f702f206cc2d481190a22156409d919883ef1f2c06383a1116e0e6409782830e8625f447f8f8310760e5c891408b8092056c05d8193071e043c27585748093056c0ba80bb032607d41c7865f082606a426f83db021e0f741f783c50786111402484eb14aa121c5c24049821e1eec3e5853d03ee01240bc83c70b520e5c1418511122a138c4e58791107e211c04586f680931f2c3dd88ad074222dc1cc8231072e02540d580490ff204ea118c283122a272c3c889c5108e08c437b41f78f96031c08787bb004a112445688b7073207dc0a3828301da24544e58791138a211c11444498f960a840bc81b30b5204643fc851106ce05b42718555089114f63e5810f116622fc0bc81b3027e16a4093851109c61fbc135864f004a2d9a222c10f0f7614f41b18b9112de2e8c2758f83117e22a43e58179088a0e5a26fc3db021e197c2d98b8914b20d8c23e8ba316fe0f0c5c884eb09be1fcc0f185670e6a42c226fca5908fa2dfc3cd87a10c361a6439b824d04862d4c26f806d078d06a60ad81930cbe104c1c781f5018e043c0ba80bb0f760fbc2d8859d0a7a25bc4b88f83120215ac0d48f7f0bca15642bf85110f3615d4275863112fa04bc88a457594aa2e1423e8b7a8353031c08788bd118206a409f80ed004a0e5c3e584eb14aa2e4c2448b848ad71674063810f024e160406c80d70bca13ac13588b50c621f2c3f78510888b3e0c063802501e203b413f813f028e41ea1c7c1f50326056c0ba80bb07de01041ed838f1e2211122b3c5b30e6e1c145d14445804a031c08787bb088a16cc29e896f1f0603c4076827f027e051c2b38b5300de2e222b3c59d034e17941bd855d0ab21e844318860888b027c08787bb088a159c2d888ab117a14f437b897508963d8c2538b510d7a2e322b3c10f0ace051c5998f171ee1159e063810f0f760e640d681271e2e112427591771e3d112608787cb08923d9c37b882108961c045c54449821e169c45488590a22112c2708b8b170a1c04275867c888b009404f80c7021e1eec09f85a901da24447c188df12de3c7c3e585110ad605b405e824f008e01cc22590c8871f056c0c9804102ea197c1ed841303ea043c1ee80bb07de3b3c2ca896f12e23e0c4808449013a055c0ce819b072e1e8426f838f0f5609ac136844489bf2d4c5b6832d174d11261f7865f02b605d405d83dd032607d4020841307b63b3c2ca89711202031c0878085089216cc26f80d901ae13ac2bd8b3f165606842ba8b6d0552159a2bdc0410b3a069c0d185e50af62c8c2bf82dd165d137e0428041021e049c09784df0b3a069c2f2857b0afe13ac3f58b6b172e1e8443b8b9889bf2f5415784de8af7197c20986310b3a17944179114889325c4480896f0f7615ec093812f071a0e8445588b50892043c27587ab04d62dac59d8b99062a0cbc15a4595821e1eec78f838f0a7915ee063810f0f7625bc4b8890101b213ac224c4490f9515d60ad81750326043c2d98fb5167e2db43d2856796c60c9c11544df97aa137c2d98fb5167e2cac3d287a1025e2d8c5d383410725137e1c688bf16562c9c2428b2c888b02741cb879b0f4a16f21c7c5b3021e1eec3e5838f013a055c1cb8283122a272c222438f8f9616c404f87bb010a0e3422488e704561f2c06387bb05060e3c00080f1045e245442389cb0f211126768822b050611163c8883f108e424a1cbc13f02ae0a0c077438f8fc218c402f805d084610a410183d31042007c3a7438d824e04bc1d081ac83eb064c063815b021e197c0ba83dd01761eec1f785b51a9a25bc4ba897112f23e0c4768901124a3fa40fa809f0082104c09480c322f6062c1208631027e44cc04e83d3008a108c4ab41f582b60e340ba419382b605d40fa8193071b044c2da812901522964527859d22c10d8e52c84891711064e0fa80bf0192056c1f3809f03ea044c1f787bb0b6a14f44bc892512de3b446c781290326062c193832f0f2107de45688bf0dee3dc4423844b1a2907d60ba850f02b6197c0ba83dd01761eec1f781f506c6104c27481e9007e01041ed8fb50192006c0fb838f072e27741c6847909262bb21cbc2391c9611f457d438f8f7616c4213823883ef03243a184e90f76176c1c781ab01fa0964134877103ee3e221c7c585084e08e41c6cae1090e386a1b1c1f506c6197c0ba83dd01760e343b5827504ee0e5c1ed838e887f04bc052805e872f03240a881010c9e3b3c85d803f0d610e3e318896d0cfa04bc1028429008e211c2258ea91fc90e360fa815b02ea0e347da87430c621dec41288b5116e208c12c80fd035a3f2c09d438d8552) (ReplayFast.packedGroup 6 0xf8477280830bba172423988d30baa1a2c2ee44fb8baa177406083e11dca020c27d8611083a0e24345c441167913ee2ee85c901820f8477280830d1603041f08ee501061a6430784fa8d3317742e480c107c23b94041869909ea3f34239800f082e0f3234cc5e10bba172406083e102f23b94041844709e21a6461084668d333b94041868b88e640821e4cfb70c360f2400d467f8c263b941c445778e76140c2bb460d9e46141408143e18326188c06085dd0bc213b41f084250e0219941e38951119623944cb860d0d1e0e541018d89018e043480d80db024e1e5a1f0c193018217742f085d507c11836136812b01ba406c062891287c30f841ca8ef1056a083c59e83171d9a04da1f0cf4109da02fc4c143c78c4210941e041938fbe03042ee85d5078e18c477283890106105c2208192878f17742f087df14621f7c1918665025a08148a44397904205c20d4c49f12c2232c47940c181820e5c3189199078e17742f0808b0352029c0a2812b026a02fc52f43c781820e5c2ee83c71f3e20843808ee508520f821e3c0c1072e17242ee85e10b620f1a27dc41707110f1e42383810c621f7c77283d1071204ac0548135001e004c00e8423078e111c20b83d508e6208479384fb0efa241c1558a66878f0204823821919d50e5e06087df0bba17841cb8447078e112c040802d0aaa15044238fcd02e2209445c8821114a22ec1c087011bd90f1e06085dd0bc216c41e3808b09c6029c0a28283021a40047c1891b0b3704a40c543c78a0621321cbc5e1072e0fbc2ee859b1dda138c1e38425197d166e2ee83c7084a0e5c1f785e10b621c042cd83e181821f7c2e485dd0bc21cf42aa85030c8e412c3d7814508e60f84457841718bd166e21286210b360f044238fe5134626a44d08f5511fa26542508eb9014e20348a1817909ea050c086828309e203ba2cdc947128a25a44af84a1014e18321cbc5dd0bc216c41cb80a7078e10943c388f2878f030466b439781821f7c1cb8a3087731cf478a43978bba16c421288f3128a257c24f870101150c8e41281f681830e5c1e380c11dd90bde337884f10361d241dc423385ee1ab2060c0c10baa17842ee85c9072e0c8c1e385552066211c095826d1e4e08cc276859b1bae2fbc43685710271166e276826d11620e9c1558d5084673c9c095802d015204d42cd80c90a0a05e483584fb2022192400e801f14ca299c15581ee818316c42ea85e10bba17241cb80c1078e08ca2b5c217202908ce30f85551dd6211c41389a1132a15ac4068815046518362aa85bf908e3f921e3c0c106460e5c2ee85e10b62029c0a283c7043201e47b0891b0322043482380c91e4614141f08102878f16c42f085dd06460f1a2dec8df124115ee01284e38c8605e21e3c0a7028a190c0bc810d0322246c7c190011fd20a0c27883c681830c8c1cb85dd0bc2111c04080a70896051432181a907d2440c014810d14a22cdc12580c086470e5c2ee85e10646111c04080a70896051432181a920960fa48818029006204341418a51166a266406043fd88e6190c1fe43238bc20e042718ef1114a22e41cb85c90bba17542bd842901520e041bf85950b7a16fc1918087011201f45d78303061e07e2191c42915ce29ac575870106060c3c191804b152516fe0548145017e2a04815811914d516f60548081017e2b7a2cac0a9088215bc20b8137010202fc536457b825217822b3ceb90f061282271c4e30bc217742d88643011606a4053814502f200945a280bf1ec2246c2b3812914bd159e093810d0315138e2f083970b9217742ea85b109c6159a2b5c6650e0210a43454567870208ce054823308ce155439d884707aa159c4d189a9130a23f42ba84f50c1e18542b586fd094a108c4f745758c7213c44eb85048ad7183c33645678aaa211c7678b3d041e3b4c0ff84f7057a1bf427c86ad0c1e13d21eac70108520f5425245558a06280a271c5e1070217242ee85b1014e086403c8f6112ba138c380853d88521292271c0bf015a11cc20b856f083a40ac213862d13dd138620b847289431c041edc42509490e5e2ee85e10b620fbc1ed8397014e112c10c80791ec2257425084df884e3b92224c60f0c261eba1cbc541072e280a222c62d0d550ee615f880a872f0f6c2a085c90bba17842ea8397115e22c4436856d0ae23b940168fcd0c1e11141c083b8888b188c1d9873b0c720fbc3368427087a1c04516902487bb3b3c0ff43b99dca04ac09c84ed17dd0e5e1ed88470a8e15041f785dd0bc20e5c1c080bb1dca102c0168fcd0c1e18541ee83b9083313b46eb43b98c460ecc423873b0c72230c45d8445083228fc73e847b0d72408c1dc44459d3a3a6440a84890d5a2c5c12280c288331d543a88d5d1d360aac24483a704962c621eece691ca2373c3a88e6a872f211c39d86391dca0ecc31183971d6a40cc33284ed147e23621edc5411f0210642a083db0bc205142ee80a70a8e15040d480bb08160f745428a8f0f0a2a2a20cc5410bc2214c7c086431dca4024141841912a20e5a20cc91520010f760608241049e1bda1edc641078f3cac80e439787de096a118c6230d0905c6307817083ef09d40fac7430eed06a6321808b02c605e6282900881173bb42a08f80809300fc024808a82b73b8406f408b811615d427586311c6a22e4410842914a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2044407820f026e0c5a0bec0c10116171c3bb817d0fde21a43fd817102f11fbe3a785c70bbe030404587b502d2046442283850fde1d3c2e385df0182022c3da81690232211410c879b1a322f443fbc0d116ad05f6060808b108a177c1c2874f0432171c3e787e510d61ed40b481190fde0ebc2ee824b16ae2f440be8ab28fdf2dc46eb80d117f51dde3a785df028a022c10c85c70182058c3da886b10d21cf43fd87cf070a3c543bb862b0c4e1bfc3f78c4d1856090c39747ef85560ebc2ee810d049a2d523dac145108a0e1410c8c5118721e6e2ee823f03aa08d23c9c40d22d91e3637f820508561e3466481e303ba08523c6c3870dfe08142158dbf02de33223c4c2051fb11e1e25f84ad01011e165b88ad302fa2fea3b5c4cb097202023adc80710d11d66135826d22391d561e68389003a3d2a3a8c80d102216ea3a7c4030daf117c04040fb8c5615cc7c286690d55022e07d808a8d8308bc35fcecf012d1af61f780808d77031c46a463b82a200ac31d86ed0d6202bc04946b98afa110234ac15719591a16382804b0d091a2e063826d025e25dc17546858852187c40786948b9718ac78a45c98c623f7a2cdcf2b0f5e3d443ec874c897b09b417543c7888e02020d1c67321b103ee07d84e283230a542e4418b877a3ba431190b081f71a142d881a30d16177c213804701f61ce430c818b01821d0c3de862309da41fc1e088cb078e0644116814e8347062c2d884f1140e00540d1859b12363e0c25e900083471a1407d8739031603042ef842703461d0c3de862309da1d8c7cd83c083471a142ef8427014a062c278804701f6186430b80c70af6030435c81a30b961aea0d1c5df084e175c2a383e50d3a2dec52980d503462c9235dc5df0bae281c0148427014a29745c18f171e1e1a7437a46b98766033c069805f11ce23ac46888cb0bf20f02342c0fb1dca184c1c483d1001e00442be80fb0c2e062c06087430e92281c1f4859d0a86117423284410f7a41e4818884310ce204441b8e9c8b971ef43a143c78c4203ec39c818b01821ef4276880f0eba26cc4dc8f830b1a0f1c2ef840309a213c47f445bd824605b215ec2ad0552099207dc0fb0a86151c15e84d18c8611741f242bd808e03ec2a185470af616c427d82bd16920d1e2de859a857b03ec2a3854309f60294023857b0bae172c3398643140e0f940078015002e11942729079028e01cc47a83f5068e0af434281fe868f011c268843f040a446a07dc5b1008e1ae4475891f01f6166c2ef80a500c210a421383468b37050408680a30b351346023812f0d7503ee07d8203045a19cc26846b981f608b433986b90406134235cc67301f608b44db818b0182190c4b6861d0d7a18b433e873b0f7a13b435c814e8d7b190c02380c70af6030435f800d0c0e1af483c845d0806428a35fc643031603042d883b30c0a1af42ef845d1e8a1a2a35ec047014a10a43828bf4868f190c3338d4e81f7062c1418147008e031c2bd8673068e06447aa900501ea177c27880a5140e005415d81ff0402080c1078217085203ec03841918ce6051c023818b0af603042d888eb11ee247c0c885df0b9602940398071088e085c32186fb10ce201c0fd86858406083c21480608323051c0868385014606421a3c67303160a0c0a380c11086011c1c1812f0d0a23ac49a834b068e085c15981fb04061aee02e8fab014a177a342c18b0506051c063857b11963d5480285df0c8625b430e90c307de1a1477246b984da1d8a34bc62b0c350f6e38283da856f0114871418b83161cf43e782b70bbe050432080c10b62028c34b87af0f6a217c13f8385021a3d94800418b856e177c0a080c10b62062c41f885f070a028c063810d0252064448f8925120627b4759901b01ae1d6c44e418b856e177c32085b10d2e028c0a0810d0252062c48d8f832002113613f844c8d2f0adc2ef85b109e21a2e0518141021a04a446d8fe88bbb08fc1d744b38966132c7d445c99e561ed215bc2b70bba17222f0c8cb0d1517761f780c10e0a16c421480a5095225844658ee91dc9172606082b70e0a15ec2d8850309f610a402380a5094a25747b08073028e177215bc5c90bb9049615b81248bbb217c3208fc30a861d1a2e4c6670c82172422385032096102420585471e563bfc3da862f0e9a1c5410f86f48b9315ec0a3897f0d2e46042768623084e0f021f0c73d0c35064e02380728183064c1f080c110b208b47c643e18326022c2ee842903260f8435c84fb0b923d842bd85e1168a064c27146b98bba178477283ef014e23cc4a888f10aed1a661f7868b91e63b922e4c5dd0b9217822eac4ed078d172605385c88b1f190c30886f289f7111c2c743e1832617742f084f108520f8405384fb0b93239c2bbc129187913ee7c18fe909c50f86045819387c2064c06085c90bba1784772808309f615dc2ea847309ea183c345810d07a204ac136801d003e02a409a8b21149e45c413e468b8aee0f8477280c1010617742e485d508e636022eac5e10baa172406083e109f604ac77280830ade119c20b81390d163ab40bc468b821a1a2a2bbc5e10baa172406083e109f604ac77280830a0a04342bb856f08ce04e4345c16502822c6a2bbc5030c72141427885dd0b9203040c983e109f609b477280830aee1784239868b071218448ae468b8182) (ReplayFast.packedGroup 6 0xa6c6f683830ad50d6601d80fb028213d4307863f0c2e1554060802d011604dc38183d10a9a004c00887ed0b260aa41568ff31fd634d21a8c8410bd604a42ae85810afa218c60240fb826e050401d808113a6109c2cf808b01821c0c2aa846710820d442a184f906b2390471e88630f7a15742b887fb01f638fc40981f686b3050401d808106a20f7c2a1808b01821554420813713a6109c2cf816f042e1ccc767829b167a189430d82011012218c72283578f7a3e221a8c141007602040168555026e274c213859f088e05bc10b808b01821c0c2d884f50c1e185431f8351135223f4252809f01520a6c42084270e063904435834686a321043818f4f1d9e080414d86ab1c822004431403b81760504767854102de085c09b803b005a0fb404e80970c2a067464f81fc807700ec020809682df05bc1a88409011603042a385410e32050409b870305361554016840b07da183c30a86170c92234c4358d2d1d3208743de8ec70ef10d4605d816e85371ccc793873482df050404580c1026e1c0c2d88081088e1554016884109ee26a44b488fd13ce0a6c1a88427094a027c05483470bae21ac34e8d091c8208743998735167a18ac0b7435182820204233813722da18c42be83d10882007400f8f27167a172457186490c7e07ba1a3cecf02ae08ac049429b9d9e0a6c408880f20610a6e42087bd113105f641685ca828304dc045844b01821c0c2d8829b028219940528429040a12943c18f8a82830a6c09b808b0896030438185b1008e02940a08423094a23a421f414182fa0504790429b82fa050409b808b053618b459e80ad041e167c2398417083e1abc33f89a703fe186c12182b50613192411a429b82fa050404580c1026e1c0c399829b22da203c18483470b3e11cc2ad8833069f10a471f43478182022c09b844b0f710c2622585630ada11cc3dc429b826e15f414d856d08810a6e2be808b018204dc399814108961c0c14d84408587167c239429b8ac2105c041884510d2399a0bec13702fa09ec09b817d084a022c06087330cca112c38185b11c3e167c239855b0bd60294250856715ce257440781a712d236fc65a88890f9e38f20bec1370116112c06087030b6205f41018047014a109c25288e900c105f60a08137011602b42cf8473083e40c40a08137011602b42cf8473083a107c0fe84170ab615b4060817304861cd4052842717ae04bc0f68f1714d505ce35781cd106e18aa0b7c6511f11050609b808b0896030438185b107de3b94052870b094e17c42f9895d12d2050436341658e06399c4a98d148283151c2a0808b0e32030209bc403011605f41be84b9028204dc0b2874f0c1e05bc3098141011605f404184470bbe16c48a08347168905be01180250a0a0faa0b2cb3d041e1aba09bc74f0bbe028c04580c10dfe05f40b2837d0972174c2ef8adb15ce2bf41db916d101e04a45898a73106615c409b41418bbe1d3c05185df01820e1c045817d02ca05041be84b9159e2b1c56286ff1f462b220b2c4cd0976020a0a0c0c1011605f425c837d02de174c0a086170c32184c1b38f8882831d3c2ef817d02820d441ab85c704d242bc08f816482df022c0be837d09721d3c2ef80c10dfe05bc05182c3081a45b4094880f14e60c24589416f81161d3c06086ff02fa05041a8835b0972177c4098173107a05ba0b9c0a316250506045817d0972177c0608141069e1bfc14d880f107a31f4589817317550a6e0be829b044a0d3c11f83910116030437f817d06fa12e43a785df058610343aa434f82820a6c11f817d069e0d541ae808b06fa12e43a785d30bbe030459e836701460ec41c8820f0d5e183c31283590f6221043de8b1687630ec4155826286cf184c35586af0ffa20dc18343598182150c3f68f5082830a6c0be835506fe0d64315808b02fa0df425c874f0bbe16c459e80a30af21abc4168203025a3eac47689210282063a1acc08b02fa0df43c984b90e9e177c2c580c0828305042828fc8858b18dc0bc429b8536022c0be837d0f260dfc25c874f0ba6177c06082c505660ad41b383590c5615e4357880d025a080c4978faa86b31bfc4098fa706b234aa1b3c78d16790b1614d808b02fa0df43c984b90e9e177c060816f0ea2162c2bc416f811605f41be879309721d3c2ef80c10ea2022c0be837d0f2612e42e985c70bbe0304162820103f6014418383670f1a05bc31582ab1fa91d4659e858b8dfe0b0e21580a315cd0a6e045817d06fa12e43a785d30bbe030414d858b05861d4459e87ff10650b0e15a82c3106d1d460fd8307106e05bc3fd8776858b0b147e7458b8b1607343a88b3d041e028c0968a75023604e22c5c80f0dfe0d66589806918f90a6e3a785d30bbe0304405814105360d642b888370612028c0948a6285371d3c2ef880b02820a6c1acc0a3011605f425c80c1155a2ac44428873155e2acc2a183591f910a6e045817d06fa1d3c2e985df05360c1c09c80a3025a298a1bec4bf095a020a14dc74f0bbe030404585d302fa202c0a0858b15222a9c14d88370612016c531429b8ff62004559837d10820a6a2c5c58b0e9d1dde153837c8973132c25c808282fb1d3c2e985c70bbe022c0608219028a05f43f78869100e15c43fd81690eee1e6c61b880f0ff2202e0518a7a8ff3133425d80ac8eef05a40a28385189e)) (q (ReplayFast.packedGroup 6 0x112c57989630b8e093416f824915522a6c10c8429040a2b7c4128679056a0f1400a8019062e0c7e2c28c9a830302ec04e8701071e2bcc19d8afc812f02ec04e8181005a0dbc04b8ee5013a1c0418f84eb15f90c7e18f8181005a025c77280bb013a121c054835300aa3b3c04a81511fa613ac77283c3021e031c8bb435381520c7c2438181005a10a404b8ee50c3e02ec04e87010cca1a3c4cb897306a60f0c7e981510192448c85b43c387de14dc29a810f0f7e0f9a18fc0971dca02ec38083c3063d145e2928515007e398a1e1c181071f00b405d809d06df0b7c35f4181885202ec04e83ef0e02199422580a50f722bcc2518adf0b8e093416f895f04922aa44ca82190302097c86782b50cee2f8c18b4353812e13ac772433b890e149428a803f16210c7e2758e4c85bf090c2e340c187de0f9c501855509e21eac3a98f1e812f0304225802d084a02ec04e83ef0e02199413d8ee9128e3b3c4b48097042e08ac10e8fff0b8e15542738e28818302ec04e83ef0e0203042e382430d9a03ee76780fa85ab262c4d040c181761c04060425580761f7c72d8849030a2e2a110c80d0076396c11082550b72223c1c98dc884ab00ec3ef82548443203401d82df05aa204c6e48dad0fbe0d4c46241818c3e2054110409d813a112c0c0870101760c7c2148e1e863f02742258701030202ec0208f29017a3334120824b040a344410c90cf056a19dc7c3844082af051c5a540f79d9e07f446982171ffd02ae76780aa813b00b405d8ecf0302010418f80f7018608ac0ab809c84bf2034895882484ab0e544674181849e171a0aec20302b903de07b827b078a45ac38080f704f60cec0c083c3078a02ec0168ee5216e0dbc7e9838f04be095408783f70f7e2ea21b7c7011406145c32387a50f52186c33b84410afa160c462884512950cee1e183c504fe02ec0168ee5216e03241418fd3019603347958647071e043c77f87b10cee3da47d084eb17250c7e07b827b0846027c1f78701048e09040578ee50b6a12a44af83f506de0b5e094806482bb081415a81599d9e07e207bc70108520564123824f0482092c66480f71a0a36fc10281811d9e07e419282b482b3171c02087010852030c0ae8cc902b2021462f81f1045636a419d8321066639046df81810342300c28b886b0742229c16b8e3e82b310a42e38041018602ec016815902ae45420acc7010176387c68286c51c8200b4767809d02b2066c6df8325063e06046d4880710da145e3d68a0282bb080c1028ecf130210a4102815d005a1c0410b82270456145c1a8858b821e2e0228bc701085228bc51683ef0cca18e442382831ffe39040c089a3134221ac14e88cb131609bc1548ee90c6220943be415d81761c040a8815d07ce317c4238e4110d60e846df8321057636a207bc701048e090421480f719920dbe102914a81ef02bc380827b078a02ec772802d0b6a03dc2be90df0a5503de1208e5b1a421b147498ecf2176193c1b785af0b1603da0c0c7010a2e091c1278241049635942e480af085235d476781fd0cee11042c2857d17ca06046ca45c9889602ec6be451780821c042e380bb1afa112c06185168a571c3401d45178e0202bc2e384291aea09ec6c18ee516ca14ac28b838f1b35171e32e87308b27112c272458b9d9e091c057901903f10df60168bf702c2191c7678673045e3bb423786f50df6025c32e824f06f915ae21386210e0219942b3c2050d1d0fae48880ec85ff05dc3d18d670f321e7c40385471bba402407483eb189d05de403854710ce16ac2d785a11bca05dc6278dcd10ca0bfc6f586df19f201bc7c04177989e05dc5b742ff900e219c2d08de50b5e15942ab81ad0276222c17f8b6f1a7a034c6ea45478b4e219c3d045438a862b34567888b15a1150e2a18897111e2c4a2a1cb09111a2c322a0cb0f112e2c5227ac5e70075139610c807711f613da266cae515aa137424b8ae6897b125c2428ad501762b7a25dc64320110b8e31183bf0b1a26e44a2897112a223c439d8c070f7e0b8a25cc20d0d610b9605886c085c712e43ae8763013e0b8c172805c89731efc39d84e70a6a41fc0b585b108461c4c26c44a1816a1044021444f8ce608540fd43b789ce0eda204c02906a10fae2d78bb8876f1f0c6e9896d0cae1fd21d8c6410e2240a21c3c64110a61c6c379437d8e6e214a1b3cf2b04cd0d767a58efe86b713cc141918286b30ecc2cb43518a063ff20cfc0c5002e138c503857b028e13c428188d50506243407a4111888e04420b7c639108e086480f414d87d2111c1f5850308de1b6c42386650e023f944d0899508521a3a0a0ce171cfa3e8c7204137900620742e540fb805a025a060c4ed1c99022e32e8734807704dc01d80fb0116108c2148f20811703ec0a0803b0102167c0b782170116030409b87030aaa00b42338841033e45b4318857d08820f441a880130022007400f835909ea404430b864909ca0d6c049815703320534435914f013604bc60e435b828202bc0f787e50a990d6601d80fb033e45b42be813702820204233844107be2cf4571419f811603040a08555108218e40b78217033e13c488c8f1b13823b3c59e820103fa0b04494829b934e0acc10184bc833f05042aa80c10116210401d80810b3e05bc09b870309ea185431f835106b2113c0ab819f10d6) (q (ReplayFast.packedGroup 6 0xb8679180790b4a16b476f40a781c23c8c1c7807900920f5405382e108e616947e686150c7e1cc4124824f152e2a9410290ce85c301e420e841f20d1029e1c780e107aa1ccc03c8049014e054c1708473082e10a467e806918a50b861c780a7013e01e42cf82e087ab0294399837b829a01e4223804d0e0210a41ea89a112be3f94252883f0b6a0dea1eac429029a0fd42bb8079088e0f6c1ea883f06f7054c1cc828d06f50f6e4a4899507ea10a402687010cca14b429185b507320f0c30f873b02d61d8c15a825f078b09ac75243c380f20b7c02683f1009245b2070c14d0c720e3c03c8447009a1c0433282170d9626a44b488ef0852011c0528eef0aee0ad41c980e0871f01e438080e7046a40e4121838f029a211c16b80a516290e3e0a3836f014a2a22073c21900f2012438080e71a02055c423814d028e0dbc61941578432111c27b8d2d135216ac16b8f3d08e605340ab856f082e051c247816d18bd0dbe2d6816d0ade11ca0a6cf2317ed039e10c8079088e0134380814d0c6e18e40739009071e13dc4d48f3d06dd039e10c84f10a1e039c012810f018e051c866438f907e0134804810f018e0dbc47b8f55089a20ea1b7c079088e02940ab414d843201e422387010cca1b2c4d48f3d06de211c32380e702990dbe10c870100f2111c33286cb13523cf4399804d00920dbc278838f05ae340c28f85191a5e22f4693438f8c8e05360a6900886df08643808079088e199436589a91e7a268c7aa804d06de191c0738ffd2012008c08780c706f3051c07640e7888e039c287436f843201e421482d71a3e34242d284e085af16ac436856d08e501e602680490e02020c0408219089601e442382d706de0de46888d150e6622bc4548d0f0a5a344a1bcc44b046a40e412180a515e50dbe018864907d10b5e02480810896020c10c87011c0a33fc121823503b21cc2055c3f111e501e602680490b8a02042258083043243cc012810f018e051c076891111be0622026c04900f2412c03c80ab06a2005c88f804d00f20d44791814704320b5c23985ad0046112c2148047014a0b7c5078a0d06a7031c4da42d7809a01e41a88f23081200ec02487010ac215bc20b82d7028e05b45348429014a3c5c54042d7815601e4898835084ab085c10c82b5040101e6055804d00920b5c04182b504aa085c03c8393067611cc20e841f04010cee2d585ad06f10b7e20b8fd108e501e6024804d00f20b5c04180ab04aa10a410b82b5089632fc09481791eee105c4e7859484ab013402482550c721c04026844b0cca1b2c4d48f3d0311095601d802504a90b5e026844b02de26a479e814d0076012412ac5050a91053610c844b01cf00940c440798156039c0bc86172282032403c89470baa4562073c04d084a1884055844b0e0219940a6825501ce17544a288cb12be265c16b82de81cf01340a682550156112c01d833b12d23d3c7f283950fbe2094073433b809a112c055814d04aa257416b8665084a1884380899305bf1a3c10180a5056a305216bc3950726029c2dc83da84ab01342258701028e211c05284e4829b00ec024850304aa01e44a3814c84ab0d4400b80ab223d08ae3ef822180761542055c0ab00f2239c777804c82bb011c21f4079809a086422580490e0219944b48f611ffe14fc03c908e815701240558082829b175460d40ab809a1c043328429014a0814055868f133623bc75d40ab8852013402487010cca187c310916d1812105c220855707f901360248081005a119c12a86110c32013430f8621224a08848b68013003e02ac220912d084208542c285831f4204bc1a382451fba1f7a026c2550c2a00b421480490e02199402682050d1e05344cd88ef040a10a40c08ebb013e0d1a026c4290092013404084470e02199415d82d7045605743478993133625a44778827030220fc34a42d784aa18544fd84f102f2184402480810aaa111c42382831fca268c4c285750f221cec3dd8ffa84ab15542148ecf0092020422387010cca234c4238fe513422654110868f040608145ad4221809202042238555108e3f944d0899513462614214803b0cca17d430f8621224a15d4009854f22b21f7c1028f8a830302a416b409d8fbe38d204bc7df03ed013677585548093027405d804d089600b435f8049012e1994380894712d201342258555042e3ffc115409780921a62026c0491dca0ecc1f7875700923b942b580491dca025c0268eb8812f012477283b307de1d5a026c0491dca109431080bb013a1c04332868f009a0b7c07d80491dca0fbc38086cc809b012401d8097017602743808af31cb6088412a8845110e399c731886b0f9d012602680a501760274016836f009a02ec3808049090e145c7264049805a02ec04e87010302396c2148e1f00921ae420d809483031c040c0833b02262e8a19dc1810e020cec4aa8150867700b405d809d18310606026847d005a02ec04e8c19009300b402680bb013a1c0405481511fa6162c2d18f7f021e0122026c09d0e02060419d844b071e10a458480bb005a013404a85a315ce14ac0a8810f14b5013602684290d722b9a19dc181012e02ec04e83ef0e02199457989f3094e27d457889630e66171c16f88fd115e22f445c863104922aa457b8af515361b0c34388d90e723c520c0c0970176027438085b30302) (ReplayFast.packedGroup 6 0x80410a82ba80f3080c10289ae809b01140a381c70012281c278802504fe031c07a891111da19cc21480a5087e018415d81b88093031c4798f9301e900260268079001200c43248fcd0b4a023402481cb012211cc07382a105310126046807d0012074c0ec873100920b8421480790c9200c47e685a50e02070412a84f508e6105c6ba80a515ce067462f80e31701023602485b1085201e422387010cca053431c808d042e1b2c4d488fd094a0294048c079009200240e981d90e620952046c0490012192401881d303b21cc403c81cb052e039c12a4049811a1c04026800903a6076439880491ce614a45d1408d809a012429785230e0200240e981d90e622e4a03ec079001219240188fcd0b4a01340bd847301c20b7a024c42900f200240e981d90e62013402487011bf6105c35c8e0f1c0e149c5bb400982b606a4053800902f6049c09483a100f2013403e8087096901f60bd800b82520e32004c15b014e06a41738049005a05ec03c8467009a01f419685b507420d9404681af026611041ba809101b2002400580c5018e053412f82171d9e024a12fc63900f2111c38086650d960b548ac4091809210a403c84470e02199447f890512d23e3c12f8ecf0126085c36584f7043a3bac41f8f6711921f4c398408d809a029c0d4815b00fa0cb42da817b07420d94016842900f204fc046809102a229bc063837b063203621bdc8ff120a3e0c47680ed00020d1c031432d80fa10a40bd807908ce013419680a907420d94595804d00fa01e4233804908520cb405482e7026611041ba8e2686cb043c1b2437589d645b2196cae517c629c203ec42900f2111c380809f00fa022419684a512be0fd41a38064865b01e4044807d013e10a43808665068e019447588f112062674196868f0c3e09d21a3c20313010cb603c8447009a1c04332806511e2259c4ce82bb09461a3c291852f0c3e03643a180c504cd056e05381a905ce10a40bd8079088e01343808665040a04bc196809f1d76239c47588f11da2240c4b3899d094a128c34786911ff216d428c85230a5a14bc2f885f50c3e203406c815b018e41f43e5432d825e06a4026832d0b6a02a409a8a70865b04bc10280a703520b9c024802d085205ec03c8447009a1c043328319065a09ac13686310e860f44009826504fe0d1c1ba837b0c72211c7f289a3134226144ca868f0d2217d4406878f0f761df21bdc14d0f96043c063912e86eb199447f890512d23e3c34786910be22034363877d108e1f2a196c12f040a00b42148079088e1c04332837b06ea24144818f8f12561a3c2f883470d961b1c196833905d10dd603c844701ba4674063837486f7268c4d4890311de3c7218cc0a703520b9c0bd807908ce013402484eb17e218c43a1801f003a0e2422085851f421f843ee81ef074a06ca173c04d00f2111c214870107e20b9c822894512be127c2da817b1196265c75c881507421994310868f04062034251809f12a223941bd8319035e09ac3d5815085cf01341f88621009210a40bd8079088e1c0433284e901562514465895f132e127c75c868f0b6a2034101837b17fa0b9c1d0889a86f700b4214804d07e21c0403c8447015625144af84a3013e127c2da895111ca251c4b48127068e077c1bac5bf029906a62148079088e013438085b106ea0fc40d443758092029c214817b009a0dd42be85db0b020e24318812909d630021bac0a706ea05ec45c88bd085201e4233804d06f60e3c35c84eb0f7e38aa1c7c17b117a22e4753437b80f2119c0a68f2b06f618c478a437b809a043c21484eb08822dea1bac0a700f2095623386b904aa0134380842909d638a2170c7010afa176c2c084290252300a0bdc07908da0134380873302f63dfc2f2857f04aa203c1a74255809a012438084291bf60fc48b6417b809a16cc399807908da01243808e0f07e20dd412a82e106f605ec64c437b809a1ccc2d9870112aa0532170c63106f60f8212ac04d0b661c0439980491c1e0fc403c880f05c23a442c1825486f73264655886310061fac318861a86eb16cc1ef837a867709d423a42e18f86203c7478e910fd620cc41e8a030c8e1e843a288010ffe1e94749861b108a18a43fa839121d602441ba40a780f201340248701014e1ccc2d980e11c1e0b7c23985a506f50b7e02685b30e6601e4380841704ab10a471b40e18b3e242416140a7814e009403c84470e02199407082df0b620b0c20e841f05c2029421484a512ba257c7b089950786062430f856704a90b8603c82c3082e0cea16fc0e1014e0e3c03c82df07b60f9c23985ad07aa0b821f3c079009a107420f833b08520f9c398824903f90f9e05281ed0cb63c5c574852d15c90cee0248429014a2b54127833b01790f6e0538079009a012412187310caa194432d83db0b4a11cc20e82a10c3610a439e838909d645321edc04d009240441e7842507e237f46fb851b1bf10b7e16f807887ab1934026433b83da1cc2170c2c106750386053807900921c0421480e108e616942d682e11c1a315c0728b7685c301e421480e108e61c0402682c30b4a0b841bdce830a422e8a170c04d0e02148c28c8e6e81c3029c026870100f2105c2c540a7871e038405380a5029a01e4223804d0e020b842d98f4f135223f429e42e180f2012438082e108e6105c214837b1bf5)))) (q (q (ReplayFast.packedGroup 6 0x87c38a809082cb250c01d40f99e4e079c10c884504aa097c04f829705c206e40b28319070603e4150831e8633079c793816509b6082459e82df05b6100a0b2c44b02c90a8626d8403167a078c7da82db21e906e612f82e1052e09544228f2704320a842d687b5063206e418f80f9073a37b44488de686330a5c79382a10b5a1ed412f809f04aa3e4216fc62b114506e614b8f27054216b43da825f013e09540dc839d036106e615085630aae0a5c4228f27043206e441b88111a6208fc6f941b9854216b412a81b90b4a02ec16f87cf0b66116a16fc1e703c61fcc2a442a184be0b8414b809f04aa2114793821904122cf40f381e305be029417384ab06321ab4150882d070603e418f87690fe6186c1ef854881f3097c170829704aa2114793821901f208fc69388911a5903e61c1825f05c20a5c12a884501f222446f6431f9be208fc69742a183ce078c3f687bd05410c660f381e30c561a943f687bd1f750b9e05d84dc85c33c9c052872685bf3c9c10c884504aa0a5c59e820921ea0b6c0a68351028e005478981ff047e0aec163838302da314216dc1e703c61f0c3fa82a19d323a546978897047e37c214bc209167a3c9c435829704860a842d588690ae2201c3fd81ff0d5a053400a862b028e05b47fe83510f421f0c16d42a1852e090c435825f013e09541048b3d1e4e0a8443488070ff607fc35681cd014a005400c861d0c5a108c26d83ef077a16340a68403004a29bc5f542a1852e090c11f886b04be027c12a8b3d1e4e079c0f185af0542112c03584db0c8e100c77c87c30fea0b6e2758c6e8543169c2d78dcb0f460a8416acc4918ce225c63442a19e4e0a660a38fc8852f21ac1048b3d0531097e12a88451e4e08641048b3d04be21ac14b82999e2607ec40388690b4e3ff214bc219108a097c4358241047e090c2a187fb10d216bc2d38297070a0e0c0d7830303fe00547fe429794fe0a2e0a3814c84bf097c120823f04861504569425f9a4e2acc127824b1a5a225c67d4255908a3c9c10c8209167a00ec12a825f052e18ac1458ab3049e1abc6968703098d0a2e1048b3d0482090c58a86af0e060a2a14bc1e703c61fd43e18b17048234ba12ac03b04122cf42d0886904aa15743fd81fb0bca090c14581cc84bf21141048b3d1e4e028c05285d90e4e0a2c14b81cd04be05cc11f880103f50a5e01d82091e4e079c0f180a505160fcc3fa87c31c8a0164670428b895a12fc056425f908a0e0c079825f014601540cc8bfa84bf21141c18ded0e0603cc628806b1b9e12b402c8dc284ab201c8c441b9908a3c9c10c8209167a03e411f824b03f62aac6188d2700d6201c68785ab10d104f62d785ad0ded046e0f181db12fe3cac14a827d04c903e61048b3d1e4e0e0c09e8c4b01f2048409181fe81f30e0c7938b3d041204f4625811b0e2a03e209ec1e703ca078c0ed8147027a3f8c4228de7035321ac0a6413d828e33cc0fd806f0686371c6f385ab100e219c0a640f987063c9c07c811b043e09440ca812f17e5046e1c188451bce21ac2d7886902da201c4018ebf1b4903e61c183ab025a2fcc7938b3d028a04f462581690aae04e205fc4dd01761362046c025211101f60978bbc806f01f4046824b048e081401b80bf011a091c03e80090e360e042148205191a324c07c84e30236308c1938321190a321c1298c8305b62ed42c2811d823a04ea08dc19d19222d0c242852f191e02ec64540f9942e28640238025028e01c4073c6bb11e902fe0468247049601f4004871b03c6013403f867303fa0e1c2148205017e0054028804f195e0cac1928643140e1bcc7b885a7109e02ec073829d02da3092073c5090ae6176c07380fd035a161461440e7994e328424b8ca4811b01f4004871b03c60134073808d0702046c19583250ce610a41c381a915762a0414e80f901fa281a0d4c0090c863dc420b84410d7205ee2c281b280ff111c03f411b801219cc2148aa7025e298c08d85cc81cf01f41d28245001219cc18d81fd08520814096801500322a6418f8a60811b00245518acf08522b1c03f841701761ae45628497159901fe3218f7080fb0e0c03e807f049e09241268205152901fe382838300fa01fc5678245040a2a7203fc24b048e081403f407d90261c14004807d011a19bc073817b0e6e195432881e10c36202422740e7801220043fd80e10e6e078422740e18cde024632186f2811b0e0c382808d01ce038441e88390e7a161c2c180910e6e06a41d48bb305560fdc2128c031c5203445c041a9885236fa070c8130e0a03840bdc3831a5637ac1d483ad054e066c6ce833d18f9056e3398efe81cf023407080090c82029e33986f2811b1c1442180a7011a20e42c180910e6e10a4720408d8706204c3828df3011a3a6a053c8130e0a219c2ab85af0b5620e405380e181221cda053cc7d1cca01bc695409183da02f203ec009012219cc03e8843014e1fec41c855710cd029e1c1870515a6023458a407d80fa0532048c38310261c145898ad1011b1cdc0f583a880fb0024320838310261c1403e828907522b44567883d1dfe189c39b407d9e56051c0048641011a29f453d807d067e216c547408d977216b42d786fa80fb002432088130e0a2a245468eff0e6e20d4313404d801201340188644809b0a44145804d001207440e9867303fa) (ReplayFast.packedGroup 6 0xd407980550482136426d81f905fe110c20685b719222aac051804a83f309042b085af088607e42db840c848317a401d41778e0a16e41968d20806b03e40798177049600d402a86e30dde26ba01ac383040a00d20bbc0550dc61ba42d586ef0dba03cc07c81e303b609440bb846303f607f40238807009e091c120812d10260814181842b15c620f4136827d193909060a280a3205605a4120868314f1091e023825101f2108c1238303025a0bec0a280a302d229e43408a8c86070acc1bf80f910260814097892f00c5091e07c8241025a3e5c11e4241828a028c0b48a88847b204c1028cdc82ef015436e80f301f21c1411e831902ed08f62148cc915ce0294025417781f21c1407980550dde1b7437185ab082e110413d855d10ce07f400a8ecf014a02ec56d8b0915fa148c7a640f382ee03ca08dc7fb1f2d03ce12080f3047a0914124824700aa03e40f381e303b633d4679811b0e0a222c67b8cf90ff60c0c19084d90b0620e4185830f19ca2f0c06a8cf0864311842a988670f310c0e3b686350fea20cc206858309b905de0bb820685ff15b433888670c821bd216dc46308d210a438285911b7d05de12080f3047a0914124824700aa03e433981770ff620e43d985830dea02ec26e84290e0a36fa0bbc05501f219cc409824101e608f41228249048e079c0f18deb1f82150c382817708c21ba4231845705fe369c1988d670f461fb443380bb15c6157422184dc82ef19cc37a8dcd0c8201b40bb8f6c848303cc11e82450492091c02a80f90b42081c3398813035e33e456882410dea3734320806d10ce201c7b642419bd61c1423784ad00d2028c6e08c4f00ae06645fc41af8ff644120acc01107a501560ac80f302b20914124805501f21bfc10388131bd61fec41c855710d1056602a80f900121bfc0ac81af048216bc2d582db043202cc04c42db85b6092c1268fc718650b6e67a8c2b19de093c04c806b154509060ac824100a906be0ac805501f200241c280b7035e09063ad891d10d106be1c2837f10d6158c2d785a10b56169c0d78099043207e444a888f051629ec61b8c35185e3c1c3e785150d9107e604c8aab186201ac687415980aa090411f81f9070a0e0c0ac81f907060e1407c8055048208fc121886b0dfe04cc16d875b10d2201440187fb06060d94447833d106236a44b283210332317a1b2c3851b5e0c8418e8c7d1b3a06644878e91112a3a5a19ec80f0c620cf2181c4230856253c4078689111218c466d879f0c350b6e1218241001215842d085ab09b2136c22183fa83f303e402a8241047e090c37f8acf043a07e443485af0b5631340358dc883f31bfc65b8205100a201c3fd81ff1bd60064407915882b305642d785a1035d05663ad88690ff60c5a02ac84501f21bfc16d8055048208f41218e41162a016466f405580aa211407c86ff049209146f680f38706081a02ac05501f21bfc004884506ca0e1c10c8ecf03f203cc550868900b608140ac40f3908a03e400486ff00b2015c66f8bbf049a1dac0798cd90706223c1818ce2870f325c02c8ab286cb02cc12782191a59056658c8ab314ee0864181815880ab0b6c42280f900121bfc6848e4104320934124824f0ed63b3c6e18ccb15d638ec0fc8383111e01547238303180903ce079805915a50b6e07c800905b6086405982171d9e3b1216dc84501f2002437f81e303a60b6c69684c5098212bc6938365070e412c823829d050633b21c3c5231a310b6e42280f900121bfc120823f04862c546f6838505b61e1c2568e67070e01ac63f4387833230745d680d11cf90b6e422823f01f21bfc1218ded0706108c1c3823f0dfe090c6f68e93111e090416d4387908a03e437f8243047e37b4749888f1d3621f4211844709ee26844ca86cf0ede35641bdce7d01a62eb216dc6ff1d36002426d83ef08060fec16d86211fc2415476143659a06090c70b433d8c8e186a196c03b0bde155c2f643279b6a02ec6de43259bc2126c2448db70176371a18fcf7f00750c667d2803a85c322041708de910fe378a170c87b10f23782150c6431f5106462838190852f100c825425f886a18b435742558b5e219a0dcc45d0de9046e08d8cf3112233d208dc8951126348207ccb3d01f2087c08d814e825b02dc1ce82508237097c1048b3d01f2087c0fd81b9100e07f402780191e261c54793812d052e09542d586e90962219c77f897f0d4a046c408814702da2a3212ac21f03f6201c0fe80190dea190443385af0b4e040c0f181d304a90a5e0968209167a03e410f81fb0372201c0fe80511e4e3c4c38a8297087a18b4356883721610a5e2ab84390f66219c37a8eff088e18741a8814d02e70fc41da412d84122cf407c821f03f606e440381fd009e0e0c12f8f13210a1c5479381e3039a1abc0b9860f0c2618ac31685570b0e15fc37a8867017604b488d84cd06a2092c1db412d89ba092c05b812d028a05a45d8425f84122cf407c821f03f606e440387151e4e027c05180a504a20e7412f86af02e6183c2ec82e70de9097e1048b3d01f2087c79380a30e2a027c128839d014a078c0ed8437025e2f5c12f86ad0c56204413e826d17b9097e07c8f27014a10dc0518209043e1c5404f8251073a2cf40fd81b9100e2f5c352908710ce173c2d781aa84ab3bdc14e8283028e30fa0dccb3d01f2)) (q (ReplayFast.packedGroup 6 0xa6c78940f9828e15c43fd816d18b1013605b85b300ee105c07085ab01761b8c37486ef006603e4026886702371574220404d89c6051c2048351002e013462b8499017a2a22026c04d0b7a05b42af843b1e5609a4144835c81f302dc2d9807701c216ac07c886702360d42096c5bd0401046e3778f2b0aa61a9c78940f98dc61bbc40388030aa61a9c0fd40e1816e038410b86730121038605b807701c202ec24b8897093a21fc2d985b915ba36ec0cd8c5b028e138a070c5b3016e03e40708d2d108621d443d86411a5634a4379858307f21f3a07cc0b70b6601dc01986e70dda03e4421811b0b5a138c20485030b7a2f847958eff0b3606f4133411b81f221ec43a8883108602dc03b86e70b6600cc8168147189a31f463d87db07520bec1828307188a0cd4620879d04ce00640ff40f9816e01dc2d985b902ca105c23580bb09c6385c0a3849918fe2c542de816d033636c42af8ded10fa0c746cf81c105520a7408d40b780ee059420b8033108a1c0c10c84730b5616b40798d2d18fe16cc11a8147038a05e203bc033016e02cc03b8703089608644358e5b1a2216cc11a81c306a101de05980b701f21c14333812d0c823dc437a816302ce01dc6d581c70f4605ec6bd833318cd071e72e88851cbe06be3528efe82f736ac3d18d7b063a371c15785dd0336029457840778e0a127424b828b00ee23dc465897f04b646020b3c0b701f21c14333812d0c8202cc37a816310ba059c77c87051dfe3cac14a86a504b205ec72f888d10220bd46e3417b8b7216cc445849d112e06bc8164167828e16f4633888b1dfe1a94636416390ba1c140198485091212040a6814702c616f40b34163829a051c42e8163150e05b42af856f0235058e0a6885d1e1e02641a8811f0f8625fa08fc1470c82199c0198e1118f201040b681630336047c6f183831dfe189476b412d81f202cc05b8033025a05ec242848909c63c8c88187c1013204f458541af95ea066c6e6417b89c63c8c2d987c1013239720bbc5a7097504b60a38283025a05dc2d785a705aa30ec153829d038e281a0bbc14710ce15c43fd816d18da222c633412d828e1c143338033090a122424086430dea04b4433857102da059e5438c55027b010405e412d828e16bc2d38a871e1e281a091cf2b052a0324134411b888210f48c040f9816e03e472d85b30166138c0a3811b18d103e605b80f90b66048c0a68f230f8202647474123816602dc03f80f90b66348437286430066051c63b85af02da15c42af856f0246048408f8867025a10ec77f8f2b079209a414482930c6618a401481ee825b3be43e18f2b04d21e8c74740f98166138c07c811b8b5e05b42b8856f10ce412c772855f087903e605b84e3028e00cc63b847f090e315c544840b017903ce42287031d2502de18c80b39ef22114381844b1ccd02663218a0707d213c401f40558b3a0c7a01bc12302ce0a52019c0f901321c140198055006e088c3398ecf03fa40d412482450706204c37b82db1bd502be1f78eec806f026405280f900aa087c3398037040e26ba04cc05508ba015438e803303ce07940f181db1fc61bda036c7f30f8237c201ac8cb1dd20fea019c055006a046c10b80330aae15742af87b310ce0264036871d0bb23dc405981f880db00cc04c858100da03cc02a80f9085202bc0258bbb198a03445a340af81f201540798035023601b401987b30e0a10a4057824f013216040528a6b15c203445294099806615742ab88670f6601b408d8217006a03cc02a80f901321c1421480af0da6093c05b804b03fa029400a813d15c902de6618a99090e331a057cf710096332204cc71d01323dc4059403380da046c10b803501e6015407c867303fa3b3c05780b7070a04b404c824b00f200ca096c0a30b7210a428e40b78236085c07980550ce607ec01a806d015e02dc07c81fd1d9e029401b82ba816f02dc04c40af8236085c07980550ce607ec40381fd1d9e00d401d85a10bca219c38e90da81331c7426c406d80aa01b41c2811b042e03cc07c867303f607f476782bb00f20eac019407d87f60202036c11b042e03cc02a807d00da19bc40381fa80fb046c10b803501e6015407c824f016e02bc7b8867303fa01443d9844080db04b403e811b042e03cc02a80f900da094438e86d306320c6c0fe801902f6326a036c11b006a03cc02a80f9049a0e744098205047a333c54f870500da0b9203ec11b042e00d407980f9025a05dc128839d102608146678a9f00da02640cb807c82ef005408d821701e6015436981fc825b046c10b80f300aa03e42c1883310720e74096825104f61b643698ae2827b16cc1a8411b81f201540798035027a05dc0d78247025a204c102811b1929091e07c805501e600d409e8177035e1c1418c8247040a012c1ce80a50ce60c6c0fe80150032326c3d985830dea093c5588aa3111e2aaa123cc8f192632441278487152106be0d78705048d06be38e80b709b204b40d78813040a3252123c67303fa3b3c05284291a0a093c553412d8e3a04b20bbc055043d04f602a81e703ca078c0ed8fe3027900ce0a2803302c6309a09ec38501e6015407c817719120814120871d04a202cc0a286731d9a30ac09e8168848316e41968cf282ef00d402a824d02ee1ecc33986f483f302640b3814c82ef03e412681770496) (q (ReplayFast.packedGroup 6 0x264734847d027a2c5a090c7c10b66190c05d817b1d2a104c01f80991e8a3c8a068c0330072012421480910116199c32180bb0df603442d98121025a055c43385a70b5e12ec0a384f318e1055e40388030c361a7c0fd412d8b4217942ae88668243034401980390122022c32180490852199c05d86fb029a21740a381210bca157c0b6897f014a109c03b84eb150504860a385b3006600e404586670df60484633847d150e109c03b412190ba199c070c16d0b7a048410040d18122137c0244091809202442138388812301242148eaa809b0fa41f29103004613c40a38156809300e4019804d0166190c048873703b207ac32e865520060fa41f29103079e008c278814701a200ec2818283053a01246b6847f1ae503461f8810f16e502460198039009a02cc32180d107d20f94881802309e2051c0ab809101c220fc0964157818e210c14180f5122a272c3c887bd216103460198039009a02cc333870f0c860fbc07080d11f12186c3de874902ae1fac3f681791dca0aa427682831add055e4218e451c421b7c4338d070b5e01bc63040d187de038431587bd00721a6c309884300660134059870f01a202643f68017057903463338e451c861b7c06840e1806600e402680b30e1e190c048883f01c2184c317862b0c5a055c27885030b661f0c0c3415787da055c7a840e1806600e402680b3210d02460198039009a02cc84380330072013405986430cce0384048814d028e3194387869f0d3618bc723881102ce168c2d48e3b07da11242d9803100521f6c0f74167828e3194766816c81c30534333870f0c8600cc36f885d210e184c34d862f0c5603843d683ed02af00a43a640e1828e2ee463180d19022053a059c009011602b2026c039006601340048735108a08640ec86250c7e08d468485ab10d60dc430d874510d1013602680390c861b7405988430f7a391432d87eb0fda05e415482831aed02ce01c86d50dba190c223803301661cdc32a8efe81670534843861d0c5a04b41da404d8072013436a8643007200cc7eb86551f11024639e897f0c36195439b404d807200cc0048735108a086431581d90c7e08d468485ab10d60dc41f04039809a024401c85b90b6602cc0708fdb01a2059c24584991c3e2b9c0b98009108a055c72090390b5621ac1b881c51df105ce23584e3028e317c0cd816d13d236fc2b887cf1106219c720416781c20134068916d0166109c6fd411b85520a72068c04d0166046c048803901c237ec24c8ae7006638a427680d10799046e048803901c202cc249848b15b6046c07080b3012200e40268fdb1c0a16cc2dc846b09c6051c534819b02da36e42a885490ae2220c2a38e168237038405980910072122c24988450b26385c0a381a881c302cc04880390b6616e402680e10176387c225807f090e138c6828ae7028e317c0cd811b13d1038605d8091007211e424980b315e600cc09e40b3812200e402684911116125c24280b31bfe02ec71140b3809a024401c8491112e125c24283270e0a01340488039092221fc4488897092e1214059881f0e062ca4333849d0b720c1c1cd86af0c4a12f40cd80e10fda059c7008c530a8e1e8c14c4167809a024401c84911122125c242849d0e0a12f4070860f0e06199c05d86f502373c3c04c40e19bfa02ec71040b3864e00cc1d482af05562e0c71580d31a89029e09985888123013401d80910bca15fc05387050e06199c2bc84450d560fc427380a5084e18946fa823b15c1029e053803b012217942bf804d006602cc2dd80e1085238a2070c4e912f6034600e80bc8167029401d80910bca160457e8a7301a2296a053c03b012217942bf804d014e00ec0708b3d01650386409834e816715e4222881109ce39ea053c03b012217942bf804d0e0a1c0c3338579088a204421384e71c5902462d0859f016500e6019804d0122029405380bd0072010405b8e1d1cb6123470140b788964402053cb0915e211ec572409181221c0c382804d006602940538ae5017a075c0f480411bf201dc1f884e308120a0c14e8d7280ef18b403b40a7814a02443828033009a1234213862d00ee02ec56c4091809a00cc71b8429084e02943168b0900ef02f401e8041079d0136048804d00ee059420b80a70b5602ec7078033016e029458480bd0072281c5d180e110ce046c0b340e188121e842998e8e814f024402680b700ee059422384231d26210c32080a7014a12944ae8f610f6e0532048c04d016e01dc07081730121070e05280bd161d05ce37788430e0a059405d8e15093605943778843161e02ec70a8a491496085c01980bd007a05cc39f417b83da07a43e087f31d2905ce023844707e215ec1a984e28123038405b87050cce01dc04881678b56219c2ae88030d3a18b42a941639086349c2d5886710061fec2a98d250c561894446888519e6348c15787ec81f30bec11940e1816e19043828667009a01dc0b280330176038407c812d8c82199c77f91810c5e0fc420485030b3503e670a8fbd035e384a070c705029a111c4bf80bb08d61bbc07091810c4605ca070c705029a00944bf81470cce0d4400a80e10936064c47a892902c503860a3812d18a9013605b8077088e16cc2bd80e10dde16ac37180bb09c6051c02687051116127424b819311ea24a407c886712fe0d440b1c0150402) (ReplayFast.packedGroup 6 0x210c6f380bd020e04042a28547010236dc3fd80870936150a05ec03b1086379c6f08de3110a1e2c3de8fc11bb220742808866812303242838106810b01340198085009216e41c2803b1bc21c0c04880bd055a0b846f18de7110a04147e087fb10ce064205ec03b05621f6c4218de70167096408290a6812307740f581e900661ac2042c2ab075a0a9c02ac0c904b2098430c861301f101362dc8385009200ec01987051bc20ebc155803b1aa90126042809f00720134004842900aa1c14024844701020fbc2d984a912ba25844af8ed111962654321835b1dd21a144d64085807201340048049088e08bc07d4055806600e40248447009a0154048832d010a288c0a6409180720124223804d00120e8a042c0390092111c040865d03d6013438285b300660e1419683af1bc1015600480850101013601c8049088e02040268055010b00fc2788f8080ab013433380390b66015404286d90166024409680bd0056301c74285a710ce200c0688696817b13cc74285a70ad21442048c0b3009a00e4024844701020fbc2d98091005a0534537818312fd02460269180810b0134048804d0cce012422380bd0c821bec01c808100aa19741f785b31f0213c407080f312fe0214585847d030e4602042c041010a104c63c862d0682186c3d48d9681e7013401c8f8109e21dfc0248447010216cc2f2857f01e618ac1dc40f387de060c8c040e181c225fa05ec049088e16cc01c88431d2a0cb47c0859d0bca0c7c2ac85811c8a144460f813d082a045c2cc8453029224644ad4055809a199c0248447054201343338049016602f418c85a100aa17942bf844509ce39e423d8e2a817b02cc0268039017a169c7c040bd8b6602f4068c4eb1ce902f6026862b12fe219c3fd88031e2902ce02680918f861f044bf40558bca0c7c05e404d8072012422385b30066211438180b3009a01543238a030efe0344434855d0bca046c3e1809081a300e402487030066111c059804d00aa1dfc42285b301e63a642f2831f0f8602f62bf8eae80ab21143e0886b1d31013601c8049005a00cc22380b3010216cc01f84f114de280c4358fb501e60aa4196902e80930124004804c8093012408f8109007200b4237809901790136024811f021216cc019870310d6013405e8e951d3202ec0b287351c3207640f583f10ea90136024886b0e06042406885b3007200cc02a8735009a03cc733882b08da179202ac703007218fc32d865f13f603cc73381410b4a0c7a026c04910d6034431585b3007200cc3b987350c2e186407989fb00aa1aaa024c11f0212034401c802d0066053439e8a030efe013453785e5063e15fc02481210b9600fc3d08eed0e061cd40a04121805a0024382873708de0264731411f81a200e43dd87c10e7a1dfc02685e50afe172c004837c809b00e4068873d0c8e013423780090cf90246004811f01e5013601c877f0c8e042406885b30066020473083ef009a024408fc3711df104260688039005a16cc0198845108611bc77680990efe0fbc084887910e2047c026809112fd047e39e85e50afe399402487370b95042672e831f12fe10a471040d1807200b43e180d1108a11bc04c811e81a31f0c01c802d01a205345378109017600fc08fc4eb1c9d042601c877f1406191c3e185b300663bb4084811b0f4245cc079411b8e0600240198e951d1e1e9c1b887350caa186a084c703001200e404087c3006605942f2855d10d2050439a865b01c313ac74040d18f8616cc01c80330fd602f423780bb0e0621ac70c8e991d2a0fc439a816503b207ac3aa40bd8b6639740968e6881231c1439b8e0f0176396a026c73d0b6602ec32e8e5b0cb21c14381866680931cf431387cd1e2900e601c8033009213bc02680910e6e1cd4843409180720244024804d0c8e00cc27781d9017a1b5477f40bd807202440248417017a01340a681470066211410c836f046a30e205eceb10db902460268647007200cc02484ef0166056a026c0390066012427780d10c8625b402686df0dba200c43385a707960fb432e80150e6e026a026c0d10ce6190c01c8033009213bc1ab80490072210c06880e10212024414186430ce61bec1148033009a368474a8e69053a121c0f480bd162d013606886430ce6038437d82290072012442181090122046c1418147042e00cc277896d0e72108c32d80990e6e0054351804d03fe0fbc77282b3069a24d446589850f1e17c41de411b8506210c2d987c11b32046c74a41098c86138c804850d22060c7c32e812081c300e4019804909de034432186731086059423586e101c2138c2d9817b038503864218147050603846218f890f7a320432d810881a3210c02480390066002439a821901660b5c35081d90cb6059411a8d2f1a4e221c6984091828e210c01d831f02ae13cc2ce8c748093012404884df006600e402484290122022c32e80d1029a047c537802902cd047e0688033007202440458049085225fc3e1814d028e16cc05d83ef007e05cc63c8e5d1d0a11f42858b0b0b7a047a0b9c157028e00e432e8033011631ac23e8a8b0082059e209918082af168c2f2855f02d904f67348c8108fa067458b40d1806600e4048808b01a21b7c10b80bb0092210c3e0813d028e00941ad828309e6271c4e4803f11be3d0c7348ebd08fa01c209ec0bb1e46))))) (q (q (q (ReplayFast.packedGroup 6 0x20ca0d4c00509c5037e09480de80a7048c064800504d6098413f80bd138225240bd84e2800b3e3c4c8861f006e1994367909d01a6014c0024191806e16340b38187807605fa0c1c61f09da04820bdc4eb0e5900162c685ff0c0218e40918005018e165a0b9c80f0c3e1d943af84eb0f761ef401d918a81870814061416d88c602020b3c3ef1dd210320b2c45d2205058e321845d005d0506310814082bf190c0dc415ba0ea1d8a0abc62d086a13ac206838882932cf487a406b80d626920a0c42b11b904f60b0814c826f011c10c809122ae43da073c57101cd04b6320896c824310ac1e0411f967a0f7208dc205102632ec0f98da6822f00cc86e40e7829a158c01b811702da047c31b812d01ce20fc422866f0236085c22e86fa8237045c2b1816d023e04b40738845028e00dc22e866f107e17ec31b856d0aba046c7d4842b08861bf40908c53129a12cc43a8c5c82430fbc4fb829681cf18042ff8637028e02443a2856d0aba00dc09b866f10b6186c09e82170242051c02380e6827b3df42c78c6508561c4a09bc6010bfe17c40a380470122086409b80e7888e039a09bc219028e011c0488037052e27dc1f780c709d2238c4a883be825b047c30085ff022e051c2b1816d008e024401b812d07f604f410c8141088e04da0a0c04701cd047e08b81470ac605b402380910e8a00dc323811f07f604b409e82190282111c03d8fad135643dc33a8d4e828300dc14b85c5015a031c08790f70eea03b209ec3fb10b611745098a15026f0a5c2e280c7021e165c1f5412d806e0fec323814701221d14019883f108a19bc22e82971f520fa42e280c7021e1c5c00b802901da186c486863112021eac13682c91dad047e3238117028e158c0b687450ada157401b811f107e2114337845d0df6046c14b8fa9042e10ac22189f70e2e132c30d8c5d10ea21ec4418c6318c2311c3b682af0fe9047e08b81470ac605b401b811f0ada157442d845d0243046c215844318c9047e33a83b30c8e051c0238091006e086408f8447052e27dc782894712a225a487b8ef909d6031c50888e2823f08641d98147008e024403d88f51f5a26ac36886070d75039e073807a822f00dc22f8081006e045c1fd411b8c82047a08bc08107de045c77488cb132e046c090885b21250486310842b0cca1bfc3c4868f057e19d476791548237188430a86370c821e248ca411781020fbc08b825b128a25c408d411f8e26216c26b411b8aaa280c3e184f11e3d045e33490f481f713a407d410984ca0bf413440fb8f9e07d207cc295009103ce01d854881c3043c06384e9232203b2069c84521ee281410c83c681a3187c85986ce81871d7c83782ea817b1ef427188430f220d6c27884ba81671fec12a40a98e8609c41438258813313c48044091804a0532024cf2b04b100e600c8348806f012401c80370aa9022e5d380d31ced02167498e410916385a026c01f04e606fa01bc037009200e40548039005a012401d80330506013404280090e0a3e042378eed09fa02647dc80b2810b013414180911086012401d80330e0621ac6cc8d9f0e6a022c32d8d6b1b42122c4438d770d42368a026c283009a210c019829d03b207040e480bd010a1c0c39a886b167a053c1c1899e810b00e44fd84f1108601240428eec817b012401c89fb09fa00cc004873708de1bd437b866f10cd0136024803b007200cc0f5804d00121c1439b802d1f02138c2378eed09fa0a0c04c8ee5084a02cc153827b13d102ce4218d9f1b2a366c43388870ff63672026c1eb007200b402682a9016611bc04c40b3908600dc024803900661c0c39a886b1b3e0a0c054c5051e6d01360f58843009200ec019804d01221c0c39a886b10fa37b2048c843009200e47c084e31dda13c4141808587de3b9485887bd0f22271c2c6825a809b07ac01b804900720e6c15582a7009a3e0427191a309fa0a0c04288670ff6201c0fa87bd1abd02167c084f108de190c26b89eb21610136421804900661c0c39a886b1b3e3a64141878b0a0a3a2a01bc049007600e401985b9009a02f40f58737006e0aac1d682af054e155404287bd0c5620b413c4085908602440598e94806f00e401b8033009a02f40f58737010a16e41c28049007602a205ec085009a16e41c28049007600e401983af006e02047dc80a9805a15547c08099108613f46f18de710ce1ef409b40378b72012401d8385010a013401c84710dba1b846f3824110860cfc19c83431ac6369401b8c4a810b01342dc8385009200ec01c8033108a1cd40f583af1bce21ac2aa404d809200ec2dc804d006602141d780d103d202a4061810d06c502a6024803b0b72013401c80bd015103460868ba2817b050c04f810d0f9102a602685b9009200ec054810d14b102460868ba4810b01340a185b9070a012401d80390066312c0428087064a2b32042cde10102371c2448acd0082030a026c049007616e41c28033010a0ebc0488d63052a210c6f380c91bc200e4015804d017a378c44287bd1f82207443385a70b5e040a05ec049007616e41c28033075e0a544218de701921c0c01c802b017a040c0af8867100e468c6d240bd809200ec2dc83851086379c38180390a8a151c07e8081100e312c3778163066e3692048c385009200ec2dc8033010a0ebc6f080390056013413f80c90122) (ReplayFast.packedGroup 6 0x199c389805504d601b4406830b0602097c31184ed20e61d8c21189b30d5e3b443098a29017901b602a826b006e00143898667008600d40a687bd0e760324036862309da1d8c4d989b91da2163405e83c104fe108c0e686ab0c26042202ac037000a010c0a6803501920154036862309da01bc21183c1128e3b4405e827f121501be01b800500aa1c4c02185ba80db1c4c33384350889015601b80050e26199c0218035029a1ef439d880d00da0c1c02a825f04fe188c2769083017901b60218005103e00dc389814d108600d40368127025201bc43380b30b4206b2037c7bd011601bc69f80cf16e101be01d806f019e356444b8d5680df00ec5d68897174d01b60218005006e1c4c333814d108600d4036806f01862fec187841904bd030e0218005103e030c0a6406f8086001440f8035029a210c01b806f018705dc433406f8f7a01bc045c4eb0fd63a02037c7130076022c44b837a80db00dc0028713006a05343de884300da01bc6ad8d590fd6225c01d8d5680df010c002881f006e1c4c0a6803510ce168403781571a9501be2768d4a80db00d40a687bd1a761fac2714043806a05343de8383102209b4097806d00de010c69e406f9086032401983a9050e0abc1308d5b020a3fda021c3831086010c69f406d825e00d44088383029a1ef4421811700da37bc6f880438ff6010a036c2ad04fa07843f640438706210c41b85570b0e219c5fd4035800a0524002803510d642c201ac0c90e8600d4133827704d2210c01980a922b20ea40978383000a2cf401b8bfb0cfa04d403386b10086009c389806d016a00ec20884a109b60044376820080cf1c843298ded1be21f04448803b1bcd010e59e803700661ac401380b5080e010c056801108be019c1004035908600cc05480c922b20ea40978383000a2cf43158743006e0b1c164803517f619f409a813b0aae15642ad8437105643e46e186b302e2375c389872103e23e8c3f98cfb1b76151410c84cf1e8d00d616482c7006602a40649159075204bc1c18743000a00dc43588670aae11842d385af02762ec45f6867d0dd62f0c0378988800b00143a180d3133a24c401a80c922b20814061403581a6265c46589931f0600d40028037018e046c0c6867302cd06360b68147004a0a0c07a84f109a1059e3208ae3028200ec886411b81a6265c46589931da200d40028743006e0fbc0b38ee906b603ee318812c81a700d4002867301a6190c57140d3806a00143a180370856034c0649159025e0814061892b125a232c47681410372018a069c42b0c4200d401b80c701a60e0c097820510261a4c30380fb02da468c1f782ef202e3ba207dc047004a018c86588ea81a710ac31080350ce600143a18275057645f48ac8263028e006413f80d50402085c06986070c02182c347869310e62034442888d069624d4465898507821e3c07d40d3804a011c06383b311a2251c0a0819e8187032409789c2806b00dc06183ef01a600d44cb40d3818600dc08d842b07f5030e00280c3031a046a061c0c3006e264c4cb896901a617fc3008639024605840b9c0c7008e0094006411b82e61bfc332868f0d22204c08d417f884610ac3c94173818600143a180370066081413a915904c600640648347038208d40b0411b800a4564009862102fe4492061c03705660aec1c1812f040a204c1778927125a25a47c787890be218841fd80d2800b187c06182b3000a0aec136820505d641443c4400581860acc002873b0e7219040b9829500920aec40780330706081441e8117023632ec0de821482e7030c15980050e76182c3048037018e05cc15d826d040a0bac3458927125613ac46888cb0373059c023816c82e700dc0488160826f10ac0ba40c3800a1cec09180c70c16182439c85fd101e187c01b803301863db40238091028e235400688d1121a23d44cb8947030605fc0968629026e043c076845d0b8904de7b68091008e19cc091803b026e081406a8079002a006400882171dae428425041378c061a3477186fd0846134c26e8447013e01ca061c037026e04f2002c80f0c3e00dc019800507de030c0b9817b07f50646332909c82ff00dc1fd417b89da3e7412d4173901e187c3e187bd02ce1034208840f1e56232c276842b132e0344839826b04da099c13180190e9a03543498663041607fa06ac2030ce607fa002c00501870acc06182b305761f0c4078383025e081417781911259030e15d880f0c3e09b40614005800a26e40bd80d5019205cc135826701cf185c0bc40d5800a26e40bd89c71222203c30f80370066031c02980e702fe211437f81b903861eec3ec87a30eba1d7c39780d5183a3c1c74d41c3800a26e40bd89c700a6140c2a641b99e5600ec1348263002609ac3af87650f7613b42a783cd09fe10cc2168fb682ff00dc3788f2b007605b40dc827f04c609ac0bf875e8373051c0d4c03b0e8203d2029c03710861ef414187910f1e13c431c84d0800b00dc2c680050306014c06381a9037205b414187bd108600dc01281470c8611747a281bfa1021e420dcc005006e117414b41a980a6031c002803702f6043c4d989bb1f063b442e1835b0f563cac135826304fe20ec22e90ec80a716340c18005101e187c01b80c902461ef4029875f13663b4405e827f04d2184c3a481a909d61fac1c48e7f0866)) (q (ReplayFast.packedGroup 6 0x38c0bd842b04d6203411c817504c216c408989cd0b8100be31c8ca9138e16344c8818302de111c01740e387de212c1fd40d58f7e1cec30b86370c8609a4133884704fe09ac061c15b0f1d022e15d80350012016c00280bd008603240238429014a456439d87bf0c3e190c045897512e223b44a489570ec63bcc1d083c481170324021803500b645643df80090ce6029421480470576001417b80bd0132037c1d0808b11d6018402f820301aa049c766801500a20c5c414900916be14242b9408b80b600141d08099006a032402191590c3e1efc39d80090ce6029421482bb011609fc17b80bd130a26dc79287910ec63bcc791900916be17ec41f826b0a120c4c7528315040623c40998131133a15cc34784650dfa3ea2045c0c9011609ac485408b806a022c30f87bf0e76016c002800905ee02f402180c90ec626e44dd88ed11c20aec791864320122d7c603850901be030c232842901c60402082cf111e5207ea071c0050742052c2b988290bb604cc18b81b30406027c02380608187022c01a80090086032415d826104de09cc13486191372163482288ed220610041ff80a51fc6011c214807900c1016e01a80c9051a0ad489689e322821cec27587bf0c3e1d8c30b89b31376026476885c311c2016c0618f2306be037e08985b50a71030e27583fb00ee0e4c0a98377107e3dcc31c816480ef044c06f405b819244b427587bf0e7600d430f828d13c61d8c4dc858d030500d606481050186016c27480770c2e184c39c87430132188c01a828d13c6212c3b183ef07e226cc0b28ed10c7241c484d4035818618643098743041e0014778862304261acc31c8ca9084600d203bc10500b613a406180c92282001459e80e30846059c03b8711041e084c16f861d0e760f042c689b90ec609ac1c5416781c6108c59e9141000a3bc4082805b09d2010c27880990976183c4238219041e1ab437e8f0107e2112c4b583ba81c72cf48a080051de2041402d84e90192038c03b80990c1e27ba071d141000a3bc438885ba80ef18e451a405b8c5a016c84d805b008601dc8a0862d167a186c1078ef104261ab43928309029d01de082805b017a3bc431680c30086185c30c874301c610c410782130d5a112c38f80771c9e11cc2d2900880ef010c05280bd01921fc445f88a903d20a1c1378f1704c22b245808abd06520ad202dc1050186010c0648005051a0ad4896914104c213ac3f58619022e046c03b830d06163344715805b1815046e2d984eb000a029473a8aff065a0c640ce81a706ed01de275862d088a1acc1248077014a2bfa08bc4350c5a04261fd8388820b010c27181790c1e185430b9141000a0aec107866d03f61c9418440e781ce4502071cef10c5a4592021d0330086034e004917c817b13a405e40cf9dca03ca029c00909c5010e0648d8f0086111c040805307f502f6275916880a70324021844700a640cc0678005017a02041f784e90c420efc4a289710a761eec3df8322819f020427889fb07f6101c30a82bb1d9e42dc0ff81b70041030e3dd87bf0e8605f205ec113019d014e021844700a5010e02184e3008605b47b780050056301c0678113017a030a067c3a10162054426440c381921d0c13a826701163dbc0028463170e03f459c80c316d20be41d08129164d030e195832f16a22e3437586e515c613a45c240bd87de13ac3df853b00ab25d42c6805481171d0c8a9405388060202021c63901924564819873b0c3e199422f808107de100c1fd84eb0766096c51990228073082425c4037840a45e201acf95078100ce3a49012801b18fc8044005806e001401a80c70116111c22e845f108a08640238025028e00e4029807b076623dc0a4800d10d6010c0978383006a00cc5128a0907520eb41538197143e27e40718a12816709b427680dc8117022c01a803702c1022e0028039216200e40028149011600d40a38025008604bc00280370506403c14f80ac8117014c002803709d2022c20180ac8117001401c90b080a7001401c8037086a1e4c02983fb06e9014e01a80370072001421a8793021e051c0128043025e403c1418148807300d40a38025008e010c0978383018e001401b881104da01bc316815701ba23fc4818ed1126624ac02982f305da3cac84382030566211410c8b3d007207fa037c3b30c4613b406e88ff11ca23444de860b0ec9010e01a8005006e00cc0218b3d206240cc107814f002a00640128147038208d48ac871304be188c0378a070c8613c41f483ef01c2100a037c005167a00dc8198043029e0704019823508b901b622f90ec80ab096c1fd405385061cec42180371db6100c0294043806a031c00282bb206240cc00a8019004a051c8ac82690c2e3cac42187bd05063f3427881be806b001401b8033019200d40a688430f7a010c02a886b00da1c840458b3d057640c41078ecd00de09a4130805103aa184c3a4874b0fda36846d9831d066637c46408305075e05548b284370ae501b602a8043000a01b4045c29100df00cc59e9033046a053a036c06d008603240028b3d0576083c13486130d5901b60a68055008600d43de88430192001401b880d00da083c59e825e80db18e439d862309da1d744d989b91da216343c78b3d0576083c1e0827f084609a430986ae80ab010c01a814d0f7a1cec0648005006e) (q (ReplayFast.packedGroup 6 0x26ec25b8ed10b86185c03b809920f900de0018d8880671ab4357880d084641ca00dc003005e032416084b7201a1d0c22c8003005e12dc3a187390c26186416086b70192403400d83fb008e04bc01980e7079e00440dd81ff0402086c10a4033800600bc01b80330582048c4b4801b01723d3c1fd84b70e86184c35b84eb07a206ec020827c8067006c01789471366037c39c87431e5600cc13688150c3e1d7c3dd87bf007610342a840df800612da05cc447141500de001802f058219cc11684b70d6e07ec3a181b5042a078c13e403383061d0a00dc009000600bc00d814d09c625043e08813107a13ac3f58e7e8037000c4a080091e4605342718c0700062164146802f102a187c39d84eb0f7e1d744dd88e101be0e6476a4003805e001400d8047025e00cc13680b901fe0294339803711d623c44db899d0006081440a861f08523b8c3b284eb09c5000e01780050036011c09780b901fe0294339803711d626dc4738ed1000600cc136871123021cec79184e30c8602ec27587bf180e135c3b1883f0be23dca01bc0370e2218b44d2400381fe00bc019826d025e011c00d814d1e46138c881873b09d61efc223800301c7187c21480e2800700cc39d801b005e04bc07f80a50ce602e41368047000a0324388862d134a239c4758ed11ec2240c4db80dd0ec6000c2f88193027e101207fc0b90036058a07ec06300ba108c04f84dc81c7081440a80e281cf108c21a8205102a187c071c06320da1d9205cc02f006604bc023801b0c4613b405080ad829a3c8c271816508ba0fbc17140a1808e0294213866b00bd00ce017812f008e006c0508033014a109c02f88eb1196138c1f8818a80670284017812f003642c4023820500662d72050c743003600d6318803480a700142d885e3070205140518fab0df2063a028c5e3017d010601d913e807b001411540358c8625b2019c3ef02c9006e0a6803304fe211c10c802f00360e040a280a3069624dc49c88df1246144c51c84470896044c013c403208d006e017812f108e001400d8027006a00f40d98a77014a178a01ec035004e006c0198291108e0014017803d027615bc0a581b10bc60b0c0528236807b086400285db0b0e16147b3803d19f62acc6988d09014a0b741c3872b1e02095c674403d848608d201ac027003600bc0978035007a04ec2ab855d10d900f62b2857110d900d600281b30bc6112c05282d714d9009e00d802f025e00cc1488847043200141d28235006a00ec01e88ad004e298c5e58bcd163e0284052836905460452013c0050432211c0198291074a08d401a803d115a00ec0cb802701fe152a01ec02f025e03245e881970c1900d60198291000a0e9411a802f025e211c10c803517a20694029403580660a4400283a5046a006c017812f043222c44568f23006a065c58f8bcb0a622f3201ac005116206ac013c02f0192040c2d380b8803700bc09780330522211c10c8005019240e400d819b0342069c3068b1f17a22f2c29888ad1799006e0198291207200bc097884704320324071860d006a00242258b3d00363ca40fe81fb00a2013c013855702762f4416b8bc6804f112c4238219196211cc68a401b801203240138041007a040c056850d0036014423940e3908e05540ca8bd1178621b465887fb17820b4c5e74035800a178c01982912072211c10c802f01923c8c01a81950206143402980b990da15742b8813a80a7349c0718b56806b178c04f802f025e2f445e580351792402428c85150a36183c30a8bc5179a0fec26184cf11421e54355403581fa06b2019c847000a00bc0648035025e00cc08581d303ae07140298f110172178c0bc80e70272305a029c0c9005e211c01a8033021607540e98119074e014a08cc035019200bc42380330216071408c81790132039c0528237160e1434239856f0ab604ea073c0050bc600d4064802f108e00cc08581d503a207640e98f230202065c0738f01042a08146698cd90a4e2d32073c0e71ece233410a87f1104104660178847006604bc0028be714ee0a0405080a50bc6305c08c81399662149c60641198bc6305c1b481151661042e0978005046a1f4481c81db03c608fc121805301ce2efc53b8bfb040a0b640528b3d0e4609f45ef40e781ce176c2c38f6681cf04ec5eb82c713b5014e0978381014604d45334033819200cc43685af0b4e3c8c0854035908e086401780c9006a014c0aa804301ce1fdc68c40439962010a073c035005e014c0a58847043200145e88199032e06546938ab316ae039c2c38f671a62232468c80a51e02205429387de81cf04ec01740e38a4e3462029c847043204ac02985650ae204644368bd080a704ac0b485570b5e04e45e8404384d21d2443640359e46361a017c14d006a00bc029804281ab085c03a4043805e00d402180d5128e25a4073815302de100c0714153805e138a099c06100be080c093831081cf00bc07340d5805e039c01780d509c504c6051857681ab00d406a8183006a19940218219108e0aec06a873b005e0b1420680e30da2268c4c2840d108e0b1401d80c902f2141430b826904fe442c3c740e3888e411a06ac02f019209d489680050fbe022e41281f4805f0aec017405b8c420efa017c08b00b6001405e803500860324805873b0f7e187c06a8099005e3d6c0b283ef07f6) (ReplayFast.packedGroup 6 0xbe858802f138e00143dd87df0f96211c001828309e61e42025c8210c5638ba017c005104218ac04e802f21610106321846f20b900f6016846f0d8100be00280030e8600f414184f30cfa00bc819810f018e01041cb4049818e170c06d4041908e0014410862b0f761e444e485c3025e25f2017c2190006051c01288df0b1a0014023808d00f6029408883fb07de13a4017403d8e860102017cf01104218ac59e86ab08460eea015c6391e9e3d24838402788be01f2010c8250bc621241d086fd10322322006c26d0f7e1cec425400787de0fc436b4003801a1d0c25b80050042000c3ee898c800700340038003019241ac00e803d00423c9c3a188510cf900860038003019241ac00f800d0e8612dc7678021004e00ac0178009040a02b4117867302a207f42108092807b00bc01e8205001a1d0c0648265051a001c3188021004e000c0178ecf20d6007400f803d001202b41d1863b12d900f60038003019241ac00f801d001a1d0c132828d000a18c44108f27113e19f2003c00d0e860084017812f004e000c01580c909d2109c1f883bb128e254449988f1000e09ac80680f904ca09fc146803d00c601940c08045013e054404a8093017608bc0f888470036330201ec2030096081416c8ecf167a46a2003c02709d200841f884270776254447288f1001a00bc09780030056037403b800702a22624031805f040a027c7678b3d0c5602541ef8f88801b0084017812f004e000c01580c904da13ac0068ed9084e251c4a88ed111e223940598077000e054403181011312012c13f829509e218e4792400d804e13ac017826d0006032402482030096081465e906b0c5a2cf47938005003a007c01e87bf0e76003442386391ee6271c4e0899112921d8c77985f30d5a1bf407b4049804e13ac017826d004204bc001802b0192012406e8077000e054408082950e76038c013802f04da13ac001804900ee054401580c9025e040413f8295131213c406182870042467406e800720d6007c13e801d0f7e001459e8f2701621ac438f80a881871cec3df892712563b444db8f5d1e4902c676782b32346080442386391952085c04c89c70be626444768fff00c6125402e40a98c5a04bc4ea843917b2047469b4049805e04bc01384eb11ca26f4481892b018623fc768826d000603248358f411e4e007400f803d0f7e1cec3b185f1001a32a47928f7323460ca4174400d800600ac06484f1001a1ac4083403d805e0a54024803d04f90086017812f004e037c010800701ce02a4275802f04da000c06e88e5120626f449580c31e822cf400280b0818700bc1368027102a187c178876705661efc09140b1920624ac47289bd005e09b40138f010c5a10d44ea86ab0566048c3df873b1de502a607387430c6212dc00280ff0c3602a4410913a81531d0c073863101fe186c00180df004212dc00280a9019241ac00f801d008a009c015802f015a054476080b10bc602ec049821d044e08540f781ff018618f207fc0df00421d0c25b800501ce18c40548003019241ac00f801d008a009c015802f0c2a2cf405681511d8202c405d8093043a089c0f787290fba1982073c0df00420114003802f025e009c00184e901ce1d0c07f81030c2a2cf45a78120820700bc09780df0042001c022802709d203fc00180e711a6001422f808107de3ba41dd8f011042108c2bc40ff804e000c4a888e501b2044c22f8ec081cf02cc3e2804281bf00bc0138003040608147678cbd167a0014780872304be09b4275804312a2239403b81511d8202c42f181ab05ce16145eb40438766188c76486d68043000c0648d8f005e04bc00180c90086021c010801f20d500860018027005e008413580f900860324806800500563b3c32780ad02a23b042f180bb0162030e7678e9f108e024c00d81f119b233042918cd2815b04bc0898381026a2c7459182450429021e5ae845f0d79010e010826b005e09b43a1800508ed010600287cb131900f614a8049005e04bc013800300560324155810102a2044c1c0813516450086001845f007a000c0408407005e04bc06490b71f32008409a81bb036e2eda01ec00300f900e689e8904804f138c01d80030a0a360400280270176459c001802708be002401785051b02010c1c0814d108e05e430b80c904da3c9c1b0828700a20e9c133801b1a7d009e01e802f000614146c08043070200140bc86490c7e1854307814d00560324040802707de102c00480410072041a020c03b0fbe20840208ec71d4243ea01cc27f108e000c12d894712663b3c01c8344807b141402180031b020534772803d0101010e0018f36807b00bc01e826d008500f605d803c808700bc0018135070204ac01d802b0192211c327801f015a0a1c08381010a02021c021878505562f7a056c381025609f45ed8bd3164206141d3824b14c9026639d80c280a3094c16581b5023d01063159096803716ac65840038006006c4a040378c721b2c36886fd1082014200dc03709d6053401b87bf0e763c8c00d80410c5a00bc13680030132241447288ed137a1d8440680ad1f5604c4101842322c502b60018f2306bd026603b835e8083010439d814c80830534020814d00060a34064809907e23a8a04cc02f04da212c3df8d888083188c276802f04da000c02380ad0c7200dc3df87631366)))) (q (q (ReplayFast.packedGroup 6 0x2cf44698047004a01ac01d8403016617e4303860101c602fc1e0842300de18ac858811101a3034437e8cb31e0102ce47289bd120a23fc2cb80df0bee1824059406b91fe3e0c00180c7001a04bc59e88d3008e0094160810f00d604041fd9063001e004c0088a6f20ee03c4041827f08b609a403686170e9614447e6406b91ca26f447f8ed10006003430580e309e601ac38981511e0101ae0068b3d11a60b04001806b02bd038e30585f902920a3c3238f2b0ec61eec081406b8c161804303810f120a23b447f8ed11f0625a40638047004a13cc0a58b6701e205441cc813f04fe0ddc1b9883f042e3dcc368862b00d5034607186ae80df04bc03780d1101a3c040e680e3840603f205fc60b0bf202ce21a879302d21d92014c0c7025e02ca006c0bf080600a4017811701c60fbc00640bf817e038e10780051e023bc40e68423022e19b4309802f0c4600a439d813d09da0f044a8858d11e226e409885e30742233c3dd876320620aec135801904cd02fe0018029050604f40128117000a3c0401784ed04da031c80385e3017e09b42768623008e04bc03780b3101a24140e6858d20a502fe08b813d000a3c040178203008e04bc059912701f900a60ba8ffd001e00a4018c3fb20c500a659e813d000a019403b81751ffa00540188177057600bc59e813d000a019403b81751ffa00c427680170c8e0534780826d00523c4c11a9039047e076c0f1827d1e5e401c2f18f67035e02fa014c02f167a04f4002806500ee05d47fe826d09da053406380290432051c04886471e02080c1068209008e05c409780dd00de014c482880d118a058c3dd80e282ef07fc3e8820082eb04f459e800500ca01dc10c814d028e0244323802f09e2140c79587d7169e031c08780e101ce0fbc48880eb0222237c3d5807b04da28020b8c9b90b1a26cc7b0813d167a011c03d8efb022105b63dd854c82bf08b40af4169886a20344088f010889019e033863c82cf10a4604416597d6000a0b1c0650b3505862ba850282b7043456b415584da1e5a0a9c00922dd054631c9070829f011c850414b804a3f9a0a2c63913ad0256215809480fb002403e40778c8601da09ec161000504e61418bfe826b00945a240418ce6010200dc01b00c902e622580b8825710a40bf412389d20dd205bc447016d047e33383b0823b112c27d4119967a053a08ac4e917e1044e7958474821701943a3410980ca3d42083c0651d6d040e03287b081ff01943d740cd819a274207bc003018e04bc1358f410122011c036814901a3204403740c987f6443a036c6470fad0196323806d0e7a19f407f812f029a03dc032800510be20fc33286ff102608140648091008e03443c486910c3a188404a40d18012031c0028993132e034448181df0171040627480df11fe036a068c6ff0cca25a406886010d8d03fe036873d00ca0014160833a81f320b421586211fc1037e1d988d080db037c50184f100ca15543e1814d000a02c406384eb021e1eac06288e507de25e403685b30a7103de0328005051e3cac07b40df80ca00141478f2b01be03de1a8801707b1037e0a68065000a02c4023809101be1f0c3d5890511ca26f4071c14d018e3cac3238b3d0fae186c1ac860b039d037e0a68065000a3cac14782c1016209a400b835109d61eac2e8909481a325a446885ff14090326032800510be1bfc332800900da009c1f7894c818b3cb429d40c18856034205dc0b10f8d02b6087912080cb214c42b80ad0faa05342aa814700ca140c01d854f07de100c7728009089600bc3118706815b0534323885310aa215c41f810f015a280c7fe8219028e02ec79580c104fe192c5dc84eb1675030608781470432031c41d890d1eaa240449a834b069a036c06b82d1017902ee00b8147018e09ac798883b1eaa24d41a682b306cd02b642988570f4e031405680bb0182002409e40c189d20fbc0a6810f018e00bc12d87c712a2251413688e512e23bc40608b968177009c004862d0c8e2d02056c0c50f4e191c04080ad017618b45a040c58f5a1e9c278814d021e031c4298857043202440a380e71222243446f8901018a032406f8447085d037e0a6810f018e191c1f4800f17e2036c00b8ff2819308641fd844b0311031642b814d018e043c073890d120224442c68147012202ec06283ef01c2096c310802e81770534063864710a6215442b84470176038c274810f01be13c43d080eb01b6032427480ad000e00bc1368e091de21d4c70540eb829a043c063864711fe24147c1858d01ce02b4003825b005d039e048837881bf053408784e9018e280c7fe8091028e037c06d88ff1f0603ac13f8f2b17722cea06fc1470432031c13580de8193215c4298219018a111c06480e38076140c8af40c9829a051c063809109d2043c06d826b01923ff406fcf3109aa03aa064c14d021e051c063809109e2135407640c5829a031c32383e507d2412c3d387ad002e13a40878ff301b502c614787588153031488f4097800a20940548096815b00b477680090db502a60028003015213cc19180ad0161030e0048eec816300bc0138009007e3bb2056c005005e02a419187bb000613cc3108007017a043c83040a9800a20943e581f6813b0fbc1df4095884610a4084407d876602bc773407788ba1ad2017c02f000a28c2032c02306a1) (ReplayFast.packedGroup 6 0xb040ac8200805b00440a48029042e23e401c89030006031c59e800d002200bc052844b02ba23b402088e7025e011c31582c10e8600b406f8607196a120a020c003058213cc7ab8164805300342258011008e029431580290dfa1c0c03788e71ec201d401cc025000500a600881490c72003422584f70d9621043028607005205cc0014029802220844758029008e003405280110c562cf4097815d00ba108c10186b2805300444108047001a0294017862b041e0ad41ca9165143a0c5a011c3ef04623b92008c00300721cec00680c700221efc27984eb021e008c014903304da031402480af13920512014c0a5008e00940354023800600e400884f30f7e003459e88d30582029402380250036083c49d81190346006410b844b1972059200dc047014a043c27580c704da04bc3d580c52252239424589790a710046001800d167a006c46982c1014a011c011862d005204bc016815d00ba108c10181ff00223b941e7402d804a239c7b08ee507a2003c00880b701aa0802014c01b167a234c16080230c5a24ec0088ee507a1008e01c873b001a188c276842701420f040938129025e16341c9820f13720c5c0aa89d88037000c006801b0c4613b421383c1128e25447b088e5005240c408c9033008a085c00ec0a50119006e00180050036008c012801c803f0584033401d9dca02047938ecf0c5a2cf41e8801d003e088407987e70fd20f7c0f7861b044e072c12e820080370014025804700361c44020401b80960114818812f04da011c01c8003050600ec063873b001a211c0488ee50102111c03f813f0036027c04484f101ca27ec01680d70c92024c47f8085042e25a402884f68113027c09f8081088e211c1418145138e00b44c88093042e089c27b808500a3126c24e8d688037000c0a18039108e0114818826d008e001401d800d167a0204028808903fa0804106801b1e1a09f46ab84971a8102260408283044e02240428ab9092e2b02042c143027e21bc14e4051808e020401c8847008a40c413680030506003459e80850402022455b80511585021609782c7003630742e68084812300e44238045206209b459e86fd012223fc481896912563b94088807f09ee3b4c19b832b1f7d024637e8039108e0114818826d0c5a000c063873b01ae01fc0728145138e26447728111071213dc10b809a80ff00e400182830e7601fc75e8f6b028901fe27880ce809718b40028003018e00e439d800d1dca012c052814700d613c408e807311ea0fd403786fd0e22211c2c9406f967a19b409789a480d7051c141800501ea244448a88df139601cc03881450e2201fa025cee50072000c14180c70e763bb402580f309e242040b0404b80723b947768847206604bc136802d1dba000c14180c70e7604fc02584f101ca035c47f8ed100cf05b43c7404b9e4e3b3c3168039000a1cec0a289c711da0f441c48221003a007c21187e70fd2017c0f7809f044e024a01cc099009601ac048800d0072019c0c488f711963b640364039801a02c4001806d018e043c01c406b801a01ac002806e8133140c3238f2b021603fc00287d480df111c2258f3a80d7111c225904880cf001410b8219023d012e0a68555021e031c323800d20661f5c136803987e21f1a019c12f00721eaa018c8e5137a1d8a006c00d009624ec00880310096003449d801922b2447c01987bf000613cc275820f034618e439d8b3d11a63cfc0238025146a185c309874b21363f343f5884102a214444e385a7018e29341ac4033801a012c49d801100320464160803b00ce00cc78083951de2426c7b386131de9019e20690628067003459e88d30096083c0d190cf1276006488f91590e7618e43de884100223cfc16080030c4613b40358393094200cc3c78099138209ac4a483d7062500ce025800d127600648ac84ed223e1cec08c8225041e0b040338003167a09fc09c89e304c2184c019826f04e61c840f7406b804a04a480d8a3b029d019e59e8209043607ea025c00d0582000c59e812f018e019c03580dd01ae02cc087810d0e86012c13b806f013a07ec1008209002a0064008826909420a1204ec03b0e860b04112821b1d8e02d404e826906aa0dac0d8409d802e004c250406f881e1f8c110404b8582012c3a1862b025e2cf4133877b04c60064065882b104241dc100813b10820db45ef406b801a04bc1608b3d04d609b480681130c561d0c00c80cb04c641dc100835506da1dec4158821027621045f482cd17f5019e00180c7001a04bc59e88d3008e009416088ff120a25a47c1858d11da019c135826d201a044c3a180130032098c83b820103fe09fc10b820320020174031809f084601ac03780df006101be2fc8607006e02e404e811080d7108c31588ff0006031c0068b3d11a6011c01283d300de037a033c8ff0006031c0068b3d11a6011c012806b016618ac03380df019102ce276815680cf01ac48288ed001a04bc59e88d3008e0b043158743009601bc2118437086a018c09884e904061c8c79f81ff03f62f5c00c8011044a08b410d89ff13fa09a42508f8910820b3c1aa836d00ce3b1a025c04b01ee044a037c62b001a2cf446980472162052403783fb09d2100a037c6010c0e241447688ff12d2048c088803b01a101ae47289bd120a23b42c688ff12d2000c063800d025e)) (q (ReplayFast.packedGroup 6 0xa439d863908aa006c010845b007600c401a802b09f2033201ac4331052029a018c7490cea0ae2015c5731f6e013c092400f884602541e6860f001e3f32014c003008e18e439d80250f7a3d3c42089a3135226844c28f3d132a44643c786cf032203a402c80728043000c0068665056a111c0638183007213b42158951018232fc47283950042110c25885830b0a28f4765815b185900861ca803b1456023c510401b80221cec0008047025e09b401d800d008a199440a8205003226e40c3875e803323b47c790c501f9005e31081208027438c00c915880230004006812b08060044321845d07d2005c8968003008e04bc102806311ce23c44ce822d005a204c82b401180060004201800d0256011c0128083088e32fc00982b50726006c4d489a111de26547ba80f904ea00448a283128037199431c8f4f0fbe0082009c0030cca000409580c7025e081403188e711e225a451b899d1e9e1a4c34787df101a2792000c00300021efc39d84eb002613cc087801b001a0174069401b804e000c00380431f623c7a000c01b005e1d0c00980970002002405780291d9e3db48c386310c8607ca000c003003600bc0098097040a04bc14184f3021e00047f784e9004d00060098001010e009a00dc01b002600ac0188009226d00c600d89be8057000c006801b002613cc01580270006043c003813680571eec3e083228037004c00d800d00124162014c003025e012c3e281de8037004c00680270006004c27480070c420efc4a888e5025e077a009c00309e6043c06380250056004c1418147107624447c1858d11be25bc00d87bf09d614ec29c849908fe064a00dc743005e002405580348027000c015802509e6043c063801307de00fc014873b0f7e13ac29d896f12ea25c47c18ed10b1a25247f480f101da096c13f813f00360ad41c9837306ee20fc7b985f10c721d7401b86df0dca2034407811b088900a600184f30056004c01f80290e86019c13a83f68053000c015800d002613cc01f800300560094063804700ce10a4102863102ba239c478899d1c6a20340144013800600ac279810f00261cec3df84eb001a006c15a800300120adc30f80c708520294018912904d6049c765805520da1d7200dc01b0005004e001802b004a13cc08780c7001a002400980f11222163405586310c861d0c4b64055814a04c41c98132806f216433d401380060034033874304fe00ac2148025008e4444001810f00de00dc00981148057000c01284f300560fbc02a805b028e00bc1fd862101c10156001802b07de13cc3df80551e3d016e001802b07de0094279810f018e003403480f1122216341fd84e900b501a6006874304fe00ac1f783fb0006043c06384e90c420efc1608951054a098a015c003004a13cc08780c7008e00ac00282831076244448688ed1202252400680751fde036c0348127025204bc135873b0f7e0e8415d8ef3062901d609180bd084601ae0978f0280d3000c01280c71fde036c0938129025e09ac412893c8057000c0338047004a13cc08780c700d600ac034873b0f7e187c275805d00620ad4135807504fe03c47f7890d024e2524765875c80eb09ac4f182630026184c1e840698006043c03481150246004c211912d00df000c063812f040a018c47589031f8a035a034c037225a005c321845d07d100de001863109e6043c063812f040a03647f7890504fe23b43a182c100c609a42118013079d00ae001806b00ce0094279810f0c72020c05c80370e761efc30f84eb005601741ca803104d601bc008806880df000c08780c7103620a477989b31f0603c422a845b04fe3edc4f140318006031c01880da80d3000c27584f3021e031c06c8fef11fe09fc7c18ed101da3dcc09f883f21c1017600180c7025e05ac2e880d8806f01ac01b82b500ba361408a405d8006019c05c802509e6043c063874304ea098c13f80f11fde1e0448881270726264418a8f4f104900de00180670c6202e4035866509e6043c063812f040a00dc06b83d104d61d0c00982c104cd00de0018047004a23fc48280371f0623b4076806900b901ae85280678006011c012810f018e13a40338283107624442c683590bf204840064067800613a4023802509e6043c063800d0c4204844a389511f063b4406f88e51fd203c4076860103be036c160827f027e04bc135826307261d0c1bb883f1ee5017e2158f351dd1014610181a2809713a487740498e4a231a01cc61f076613b401c4037808e23fc482896911da018c02e8423013e028c01b404189e209fc08440398856236475a83c0805b009402380c7005328dc34986050c0e2342008c127025e0ad418a400d801a0044858400d80962cf4469800d014a112c023801100922cf401489a911fa23bc0208051005a269402f86fd0846109c35980391042129c2d98ee522d9014601489a911de010447e8011001a0294225804700922cf44ab9147084600e435984511041012e008802e8093004431540458c3e004201cc041002218ac1f7803922fe04c2020c047001a0294101820f025e017201cc3ef008e003405280110c561aa4016c011005e049c09782b5072620b418b402980222cf401488f9001a011c052862b025e00b4475815d00ba108c21382031fe20f4a016c029042e0044017862b001a2cf40168423084e) (q (ReplayFast.packedGroup 5 0x1400c80238ce601da00fc001003600648c0401b8002006c00c837d0019006e010800f000600040088147004a00343108019000a19cc03b83f101c2006c278884c8037000c000810f04da031c00886230f8e1eac1f780eb001a147c40a801a8033000404c8003004609b4097800d102a187c3328009040a004400f87ab07f6009c482804700a6006200ec01d0005008e0008099000204bc008802f00123cac0008003021e00143e58647027a041c07f8025028e09fc2788b67201e09ac27483f68043000404c401f89ce0f8a008c001001a007c008401b800613ac00d87aa80230004008800d025e3f0c3e7802300422412011c003021e031c06b826b00290086000873d0b1a050407d401180020034008801f8162187c40a828f0002000c79586470132040c27587ab0f76006e2e8876680230004006828f002a0004001873d0cca081409786470132040c083810f0dfe204c008401580020b0408940118006031c135877101ae02544828f8f0d21003e0328001801e0004006801108063b9403e895111e21094004917d1d76027c01e401381861b5a008c011001e030c00640118dae003e0238003001e0fbc012800100220294772840b084e003402f8009002a09ec10282bb0ce604144f840118022003e00d8003001a003c0a38283004a000406380a5001210a4339801311ce018400f891111be01c410b8078803f000c0a38025018e06a2009c003004a3e0c7b080f5002601ca00dc003001a003c0a38005004a000401d80c70042008c39d801b031a11743218f5b1222136c7b888df2115006e001800d001e051c01282190cca007c47b89a3217e006a00fc003001e211c31c82830002261400f4023800a008a010c003001a003c14180c71f064004010818c80471f7c09588e700d60c8a010c0030cca08640a3802512d23d8400dc16f1ffe01c4223809f02a5005600180c707661c24479401389e20472007c00f0002011c0528013003600342148029002a23ac4658022802b000c21480a5008e0094116802911ce23c47b0899d0042438c0d182b5002a080c05b802d197e01cc4078393027e2782010c00311e226744738815040a00b2009c00f014a011c000801b00260fbc01084290052178447540138036190c00780210852006c0528047000200ec339802911ce2b8c0018429008e0094063827b01be181c0098a271456125c0b3402980c23aec0284021a162006e00780090019003e00780118002100a007c00f0c8611741f4801520f2003e00180010806006c0418455088e18e4008873b001a00840148cbf026a23dc7aa8fe909e2003a014c0110002100c0418447001a) (ReplayFast.packedGroup 4 0x8801722fa005c0008555000e000c0058009002e00040088005001e3cac3168ef10c8e280c20083ff09e200fc08182890526084400680110099002e00183fb000d000e00c80010006005c002810f000e0fbc12d8f2b128e25444a28f8311ca25c40ef8647140613c478f80ad0f7616c4081827f01de04fc0054007802e0004003801300d900363a6839f0091001e00b80010aaa006400b8003000e139c0878b74800b001400080170aaa000400b800d0026280c2788015004e002401f8fc2802b000c00b80110002003400983ef021e02a405d801104ea005200bc0010132000c0078001018e043c7958647003e006c486890112223e3c46f8005003213ac00b87ab01b245ec135801d07f6008c0018011000a0e840938047028e009410c807100f6027c02b84470222054c3328f58803b000c000800f008e051c01280a5003a01cc10b8219088e410c096401b8006000400d40179222163400b800c803f000400180110c8e006408780c7051e0ad408580b109e2007c48689010f55007e0018011001e00940a580ed07263ce200cc011000209d400a80050f96022a008c001003200441be801e80230044010401b9076010407340118002006c00c86410ce62b8c001826d0022007c0238205014a00ca008c00f0022)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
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
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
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
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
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
  have Z5380 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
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
  have Z5517 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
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
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u6 (R u1 Z40 1) 6) 10)
  have u70 := (R u6 Z247 6)
  have u74 := (R u10 Z459 10)
  have u20 := Z989
  have u84 := Z990
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u85 := (R Z5878 u21 21)
  have u89 := (R Z5879 u25 25)
  have u99 := (R Z5883 u35 35)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s529205 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R u109 Z3141 109),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 (R Z1075 u81 81) 85),Z4149,(R u85 (R Z1075 u81 81) 85),(R u85 (R Z1075 u81 81) 85)⟩,⟨(R u99 Z1848 99),(R Z5158 u106 106),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u49 Z2498 49),Z5760,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z332,Z3273,Z332,Z332⟩,⟨Z1348,Z4775,Z1348,Z1348⟩,⟨Z2036,Z5311,Z2036,Z2036⟩,⟨Z2749,(R Z5851 u106 106),Z2749,Z2749⟩⟩,⟨⟨(R Z559 u76 76),Z3413,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1533,(R Z4888 u106 106),Z1533,Z1533⟩,⟨Z2222,Z5469,Z2222,Z2222⟩,Z2843⟩,⟨⟨Z793,Z3761,Z793,Z793⟩,⟨Z1609,(R Z5025 u76 76),Z1609,Z1609⟩,⟨(R u109 Z2359 109),(R Z5633 u106 106),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3002⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),Z3195,(R (R Z87 u70 70) u74 74),(R (R Z87 u70 70) u74 74)⟩,⟨Z1163,Z4517,Z1163,Z1163⟩,⟨(R Z1920 u97 97),Z5192,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u49 Z2528 49),Z5793,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u6 Z354 6),Z3291,(R u6 Z354 6),(R u6 Z354 6)⟩,⟨(R u20 Z1411 20),Z4798,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2052,Z5342,Z2052,Z2052⟩,⟨Z2774,Z5876,Z2774,Z2774⟩⟩,⟨⟨(R u109 Z659 109),Z3472,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1556,(R Z4907 u76 76),Z1556,Z1556⟩,⟨Z2251,Z5499,Z2251,Z2251⟩,Z2878⟩,⟨⟨Z817,Z3820,Z817,Z817⟩,⟨Z1648,(R Z5046 u76 76),Z1648,Z1648⟩,⟨(R u109 Z2411 109),Z5651,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3031⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3216,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1214 84),Z4673,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R Z1974 u70 70),Z5243,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R u113 Z2612 113),Z5813,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z404,Z3309,Z404,Z404⟩,⟨(R u89 (R u85 Z1484 85) 89),Z4833,(R u89 (R u85 Z1484 85) 89),(R u89 (R u85 Z1484 85) 89)⟩,⟨Z2068,Z5381,Z2068,Z2068⟩,Z2801⟩,⟨⟨Z729,Z3618,Z729,Z729⟩,⟨Z1572,(R Z4936 u76 76),Z1572,Z1572⟩,⟨Z2273,Z5550,Z2273,Z2273⟩,(R u113 Z2927 113)⟩,⟨⟨(R u84 Z967 84),Z3852,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1737 u2 2),Z5090,(R Z1737 u2 2),(R Z1737 u2 2)⟩,⟨Z2459,Z5723,Z2459,Z2459⟩,Z3058⟩⟩,⟨⟨⟨(R u6 (R Z270 u2 2) 6),Z3257,(R u6 (R Z270 u2 2) 6),(R u6 (R Z270 u2 2) 6)⟩,⟨(R u89 (R Z1282 u81 81) 89),Z4752,(R u89 (R Z1282 u81 81) 89),(R u89 (R Z1282 u81 81) 89)⟩,⟨Z2011,Z5282,Z2011,Z2011⟩,⟨Z2675,Z5831,Z2675,Z2675⟩⟩,⟨⟨Z512,Z3326,Z512,Z512⟩,⟨Z1516,(R Z4869 u106 106),Z1516,Z1516⟩,⟨(R u109 Z2121 109),Z5416,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2823⟩,⟨⟨Z770,Z3691,Z770,Z770⟩,⟨Z1591,(R Z4985 u76 76),Z1591,Z1591⟩,⟨(R u109 Z2319 109),Z5602,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z2969⟩,⟨⟨(R u84 Z1015 84),Z3880,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u99 Z1809 99),(R Z5120 u106 106),(R u99 Z1809 99),(R u99 Z1809 99)⟩,⟨Z2480,Z5743,Z2480,Z2480⟩,Z3091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u109 Z3150 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 Z1106 85),Z4185,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u99 Z1852 99),Z5170,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u49 Z2502 49),(R Z5771 u106 106),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z336,Z3277,Z336,Z336⟩,⟨(R u89 Z1371 89),Z4780,(R u89 Z1371 89),(R u89 Z1371 89)⟩,⟨Z2040,Z5316,Z2040,Z2040⟩,⟨Z2754,Z5858,Z2754,Z2754⟩⟩,⟨⟨(R Z563 u76 76),Z3420,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1542,Z4894,Z1542,Z1542⟩,⟨(R u99 Z2230 99),Z5480,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z2864⟩,⟨⟨Z798,Z3765,Z798,Z798⟩,⟨Z1629,(R Z5031 u76 76),Z1629,Z1629⟩,⟨(R Z2381 u106 106),(R Z5637 u106 106),(R Z2381 u106 106),(R Z2381 u106 106)⟩,Z3007⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3200,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u85 Z1168 85),Z4589,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u6 Z1940 6),Z5199,(R u6 Z1940 6),(R u6 Z1940 6)⟩,⟨(R u113 Z2551 113),(R Z5798 u106 106),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u6 Z368 6),Z3295,(R u6 Z368 6),(R u6 Z368 6)⟩,⟨(R u84 Z1429 84),Z4805,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2056,Z5352,Z2056,Z2056⟩,⟨Z2780,Z5882,Z2780,Z2780⟩⟩,⟨⟨(R u10 (R u6 Z682 6) 10),Z3599,(R u10 (R u6 Z682 6) 10),(R u10 (R u6 Z682 6) 10)⟩,⟨Z1560,(R (R Z4914 u76 76) u106 106),Z1560,Z1560⟩,⟨Z2257,Z5503,Z2257,Z2257⟩,Z2883⟩,⟨⟨(R Z824 u76 76),Z3824,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1654,(R Z5051 u76 76),Z1654,Z1654⟩,⟨(R u109 Z2421 109),Z5676,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3041⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3235,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u84 Z1221 84),Z4705,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1985,Z5260,Z1985,Z1985⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z5817 u106 106),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3313,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u89 (R u85 Z1491 85) 89),(R Z4852 u106 106),(R u89 (R u85 Z1491 85) 89),(R u89 (R u85 Z1491 85) 89)⟩,⟨Z2072,Z5386,Z2072,Z2072⟩,Z2809⟩,⟨⟨Z746,Z3633,Z746,Z746⟩,⟨Z1577,(R (R Z4945 u76 76) u106 106),Z1577,Z1577⟩,⟨(R (R Z2290 u76 76) u106 106),Z5560,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u113 (R u89 Z2937 89) 113)⟩,⟨⟨(R u84 Z971 84),Z3856,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1757,Z5096,Z1757,Z1757⟩,⟨Z2467,Z5728,Z2467,Z2467⟩,Z3078⟩⟩,⟨⟨⟨Z308,Z3261,Z308,Z308⟩,⟨(R u89 (R Z1287 u81 81) 89),Z4758,(R u89 (R Z1287 u81 81) 89),(R u89 (R Z1287 u81 81) 89)⟩,⟨Z2019,Z5288,Z2019,Z2019⟩,⟨(R u113 Z2712 113),Z5836,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z531,Z3373,Z531,Z531⟩,⟨Z1521,Z4873,Z1521,Z1521⟩,⟨(R u10 Z2151 10),Z5430,(R u10 Z2151 10),(R u10 Z2151 10)⟩,Z2830⟩,⟨⟨Z774,Z3713,Z774,Z774⟩,⟨Z1595,(R Z5004 u76 76),Z1595,Z1595⟩,⟨(R u109 Z2323 109),Z5612,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z2973⟩,⟨⟨(R u84 Z1019 84),Z3888,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u99 (R Z1814 u97 97) 99),Z5137,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨Z2484,Z5747,Z2484,Z2484⟩,Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3171,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1117,(R Z4225 u106 106),Z1117,Z1117⟩,⟨Z1862,Z5179,Z1862,Z1862⟩,⟨(R u113 Z2507 113),Z5780,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z346,Z3281,Z346,Z346⟩,⟨(R u89 Z1381 89),Z4784,(R u89 Z1381 89),(R u89 Z1381 89)⟩,⟨Z2044,Z5322,Z2044,Z2044⟩,⟨Z2758,Z5864,Z2758,Z2758⟩⟩,⟨⟨Z572,Z3427,Z572,Z572⟩,⟨Z1547,Z4898,Z1547,Z1547⟩,⟨Z2238,Z5484,Z2238,Z2238⟩,Z2868⟩,⟨⟨Z802,Z3773,Z802,Z802⟩,⟨Z1633,(R (R Z5037 u76 76) u106 106),Z1633,Z1633⟩,⟨(R u45 Z2386 45),Z5641,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3022⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3204,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1174,Z4609,Z1174,Z1174⟩,⟨Z1956,Z5217,Z1956,Z1956⟩,⟨(R u113 Z2556 113),Z5802,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z388,Z3300,Z388,Z388⟩,⟨(R Z1443 u76 76),Z4811,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2060,(R Z5366 u106 106),Z2060,Z2060⟩,⟨Z2784,Z5887,Z2784,Z2784⟩⟩,⟨⟨Z700,Z3604,Z700,Z700⟩,⟨Z1564,(R Z4920 u76 76),Z1564,Z1564⟩,⟨Z2261,Z5508,Z2261,Z2261⟩,Z2889⟩,⟨⟨(R Z828 u76 76),Z3830,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1658,Z5062,Z1658,Z1658⟩,⟨Z2435,Z5704,Z2435,Z2435⟩,Z3047⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3241,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨Z1232,(R Z4734 u76 76),Z1232,Z1232⟩,⟨Z2001,Z5267,Z2001,Z2001⟩,⟨(R u84 Z2661 84),(R Z5822 u106 106),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u10 Z472 10),Z3317,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1503,Z4857,Z1503,Z1503⟩,⟨Z2076,(R Z5400 u106 106),Z2076,Z2076⟩,Z2813⟩,⟨⟨Z755,Z3641,Z755,Z755⟩,⟨Z1582,(R Z4958 u76 76),Z1582,Z1582⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5571 u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z2958⟩,⟨⟨(R u84 Z1007 84),Z3861,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1762 u97 97) u106 106),Z5101,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨Z2471,(R Z5732 u106 106),Z2471,Z2471⟩,Z3082⟩⟩,⟨⟨⟨Z321,Z3265,Z321,Z321⟩,⟨(R u89 Z1318 89),Z4763,(R u89 Z1318 89),(R u89 Z1318 89)⟩,⟨Z2023,Z5298,Z2023,Z2023⟩,⟨(R u113 Z2719 113),(R Z5842 u106 106),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z536,Z3380,Z536,Z536⟩,⟨Z1525,Z4878,Z1525,Z1525⟩,⟨Z2189,(R Z5457 u106 106),Z2189,Z2189⟩,Z2834⟩,⟨⟨Z778,Z3726,Z778,Z778⟩,⟨Z1599,(R Z5011 u76 76),Z1599,Z1599⟩,⟨(R u109 Z2327 109),Z5619,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z2987⟩,⟨⟨(R u85 Z1051 85),Z4013,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1829,Z5142,Z1829,Z1829⟩,⟨(R u49 Z2490 49),Z5751,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3186,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1149,Z4255,Z1149,Z1149⟩,⟨(R u109 Z1905 109),Z5187,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2515 113),Z5787,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z350,Z3285,Z350,Z350⟩,⟨Z1385,Z4790,Z1385,Z1385⟩,⟨Z2048,Z5329,Z2048,Z2048⟩,⟨Z2763,Z5870,Z2763,Z2763⟩⟩,⟨⟨(R u109 Z648 109),Z3467,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1552,Z4903,Z1552,Z1552⟩,⟨Z2247,(R Z5493 u106 106),Z2247,Z2247⟩,Z2874⟩,⟨⟨Z807,Z3814,Z807,Z807⟩,⟨Z1642,(R (R Z5041 u76 76) u106 106),Z1642,Z1642⟩,⟨(R u45 Z2397 45),Z5646,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3026⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3208,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u20 Z1199 20),Z4635,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z1967,Z5221,Z1967,Z1967⟩,⟨(R u49 Z2586 49),Z5808,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z400 u70 70),Z3304,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1477,Z4828,Z1477,Z1477⟩,⟨Z2064,Z5370,Z2064,Z2064⟩,Z2790⟩,⟨⟨(R Z720 u74 74),Z3611,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1568,(R Z4929 u76 76),Z1568,Z1568⟩,⟨Z2265,(R Z5535 u106 106),Z2265,Z2265⟩,Z2893⟩,⟨⟨(R u84 Z922 84),Z3847,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1733,Z5077,Z1733,Z1733⟩,⟨Z2455,Z5713,Z2455,Z2455⟩,Z3051⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3246,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u89 Z1267 89),(R Z4746 u76 76),(R u89 Z1267 89),(R u89 Z1267 89)⟩,⟨Z2007,Z5275,Z2007,Z2007⟩,⟨(R u84 Z2670 84),Z5827,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z3321,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨Z1511,Z4863,Z1511,Z1511⟩,⟨Z2080,Z5411,Z2080,Z2080⟩,Z2818⟩,⟨⟨Z759,Z3686,Z759,Z759⟩,⟨Z1586,(R Z4980 u76 76),Z1586,Z1586⟩,⟨(R u109 Z2314 109),Z5583,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z2964⟩,⟨⟨(R u84 Z1011 84),Z3874,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u99 Z1798 99),(R Z5108 u106 106),(R u99 Z1798 99),(R u99 Z1798 99)⟩,⟨Z2476,Z5738,Z2476,Z2476⟩,Z3086⟩⟩,⟨⟨⟨Z325,Z3269,Z325,Z325⟩,⟨Z1327,Z4768,Z1327,Z1327⟩,⟨Z2032,Z5304,Z2032,Z2032⟩,⟨Z2734,(R Z5847 u106 106),Z2734,Z2734⟩⟩,⟨⟨Z555,Z3386,Z555,Z555⟩,⟨Z1529,(R Z4883 u106 106),Z1529,Z1529⟩,⟨(R u99 Z2217 99),Z5462,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z2838⟩,⟨⟨Z785,Z3732,Z785,Z785⟩,⟨Z1603,(R Z5021 u76 76),Z1603,Z1603⟩,⟨(R u45 Z2332 45),Z5626,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z2996 u106 106)⟩,⟨⟨(R u85 (R Z1070 u81 81) 85),(R Z4117 u76 76),(R u85 (R Z1070 u81 81) 85),(R u85 (R Z1070 u81 81) 85)⟩,⟨Z1844,Z5146,Z1844,Z1844⟩,⟨(R u49 Z2494 49),Z5756,(R u49 Z2494 49),(R u49 Z2494 49)⟩,(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u109 Z3143 109),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1076,Z4153,Z1076,Z1076⟩,⟨(R u99 Z1849 99),Z5161,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u49 Z2499 49),Z5763,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z333,Z3274,Z333,Z333⟩,⟨Z1360,(R Z4777 u106 106),Z1360,Z1360⟩,⟨Z2037,Z5313,Z2037,Z2037⟩,⟨Z2750,Z5853,Z2750,Z2750⟩⟩,⟨⟨(R Z560 u76 76),Z3415,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1536,Z4889,Z1536,Z1536⟩,⟨(R u99 Z2223 99),Z5472,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z2848⟩,⟨⟨Z794,Z3762,Z794,Z794⟩,⟨Z1610,(R Z5026 u76 76),Z1610,Z1610⟩,⟨(R u109 Z2363 109),(R Z5634 u106 106),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3003⟩⟩,⟨⟨⟨Z88,Z3196,Z88,Z88⟩,⟨Z1165,Z4521,Z1165,Z1165⟩,⟨Z1924,Z5193,Z1924,Z1924⟩,⟨(R u49 Z2530 49),Z5794,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u6 Z355 6),Z3292,(R u6 Z355 6),(R u6 Z355 6)⟩,⟨(R u20 Z1414 20),Z4802,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2053,Z5346,Z2053,Z2053⟩,⟨Z2776,Z5877,Z2776,Z2776⟩⟩,⟨⟨(R u109 Z660 109),Z3473,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1557,(R Z4910 u76 76),Z1557,Z1557⟩,⟨Z2253,Z5500,Z2253,Z2253⟩,Z2880⟩,⟨⟨Z818,Z3821,Z818,Z818⟩,⟨Z1651,(R Z5047 u76 76),Z1651,Z1651⟩,⟨(R u109 Z2412 109),Z5652,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3032⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3218,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z1215 84),Z4675,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z1975 u70 70),Z5246,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z5814,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨(R Z405 u70 70),Z3310,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u89 Z1486 89),Z4834,(R u89 Z1486 89),(R u89 Z1486 89)⟩,⟨Z2069,Z5382,Z2069,Z2069⟩,Z2805⟩,⟨⟨Z730,Z3619,Z730,Z730⟩,⟨Z1573,(R Z4937 u76 76),Z1573,Z1573⟩,⟨Z2274,(R Z5552 u106 106),Z2274,Z2274⟩,(R u113 (R u89 Z2928 89) 113)⟩,⟨⟨(R u84 Z968 84),Z3853,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1750,Z5091,Z1750,Z1750⟩,⟨Z2460,Z5724,Z2460,Z2460⟩,Z3064⟩⟩,⟨⟨⟨(R u6 (R Z272 u2 2) 6),Z3258,(R u6 (R Z272 u2 2) 6),(R u6 (R Z272 u2 2) 6)⟩,⟨(R u89 (R Z1283 u81 81) 89),Z4753,(R u89 (R Z1283 u81 81) 89),(R u89 (R Z1283 u81 81) 89)⟩,⟨Z2013,Z5283,Z2013,Z2013⟩,⟨Z2681,Z5832,Z2681,Z2681⟩⟩,⟨⟨Z518,Z3327,Z518,Z518⟩,⟨Z1518,Z4870,Z1518,Z1518⟩,⟨(R u109 Z2122 109),Z5417,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2827⟩,⟨⟨Z771,Z3692,Z771,Z771⟩,⟨Z1592,(R Z4986 u76 76),Z1592,Z1592⟩,⟨(R u109 Z2320 109),Z5603,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z2970⟩,⟨⟨(R u84 Z1016 84),Z3881,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u99 Z1811 99),Z5121,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨Z2481,Z5744,Z2481,Z2481⟩,Z3092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3153,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 Z1107 85),Z4193,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u99 Z1853 99),(R Z5175 u106 106),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u49 Z2503 49),(R Z5772 u106 106),(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z340,Z3278,Z340,Z340⟩,⟨(R u89 Z1378 89),Z4781,(R u89 Z1378 89),(R u89 Z1378 89)⟩,⟨Z2041,Z5317,Z2041,Z2041⟩,⟨Z2755,Z5859,Z2755,Z2755⟩⟩,⟨⟨Z564,Z3422,Z564,Z564⟩,⟨Z1544,Z4895,Z1544,Z1544⟩,⟨(R u99 Z2232 99),(R Z5481 u106 106),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z2865⟩,⟨⟨Z799,Z3767,Z799,Z799⟩,⟨Z1630,(R Z5032 u76 76),Z1630,Z1630⟩,⟨(R u45 Z2383 45),Z5638,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3009⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3201,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1169 85),Z4601,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨(R u6 Z1943 6),Z5211,(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨(R u113 Z2553 113),(R Z5799 u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z384,Z3296,Z384,Z384⟩,⟨(R u84 Z1431 84),Z4808,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2057,Z5363,Z2057,Z2057⟩,⟨Z2781,Z5884,Z2781,Z2781⟩⟩,⟨⟨(R u10 Z683 10),Z3601,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1561,(R Z4916 u76 76),Z1561,Z1561⟩,⟨Z2258,Z5504,Z2258,Z2258⟩,Z2886⟩,⟨⟨(R Z825 u76 76),Z3825,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1655,(R Z5052 u76 76),Z1655,Z1655⟩,⟨(R u109 Z2422 109),Z5682,(R u109 Z2422 109),(R u109 Z2422 109)⟩,Z3042⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3236,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u84 Z1225 84),Z4707,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1987,Z5263,Z1987,Z1987⟩,⟨(R u20 Z2646 20),(R Z5818 u106 106),(R u20 Z2646 20),(R u20 Z2646 20)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z3314,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨Z1500,Z4853,Z1500,Z1500⟩,⟨Z2073,Z5389,Z2073,Z2073⟩,Z2810⟩,⟨⟨Z751,Z3635,Z751,Z751⟩,⟨Z1578,(R Z4947 u76 76),Z1578,Z1578⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5567 u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,(R u113 (R u89 Z2939 89) 113)⟩,⟨⟨(R Z988 u81 81),Z3857,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R Z1759 u97 97) u106 106),Z5097,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨Z2468,Z5729,Z2468,Z2468⟩,Z3079⟩⟩,⟨⟨⟨Z309,Z3262,Z309,Z309⟩,⟨Z1288,Z4759,Z1288,Z1288⟩,⟨(R u99 Z2020 99),Z5289,(R u99 Z2020 99),(R u99 Z2020 99)⟩,⟨(R u113 Z2713 113),Z5837,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z533,Z3375,Z533,Z533⟩,⟨Z1522,Z4875,Z1522,Z1522⟩,⟨(R u10 Z2152 10),Z5437,(R u10 Z2152 10),(R u10 Z2152 10)⟩,Z2831⟩,⟨⟨Z775,Z3716,Z775,Z775⟩,⟨Z1596,(R (R Z5005 u76 76) u106 106),Z1596,Z1596⟩,⟨(R u109 Z2324 109),Z5616,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z2976⟩,⟨⟨(R u84 Z1020 84),Z3889,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5138,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2485,Z5748,Z2485,Z2485⟩,Z3099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3173,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1120,Z4249,Z1120,Z1120⟩,⟨Z1870,Z5182,Z1870,Z1870⟩,⟨(R u113 Z2508 113),Z5781,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z347,Z3282,Z347,Z347⟩,⟨(R u89 Z1382 89),Z4787,(R u89 Z1382 89),(R u89 Z1382 89)⟩,⟨Z2045,Z5323,Z2045,Z2045⟩,⟨Z2759,Z5865,Z2759,Z2759⟩⟩,⟨⟨(R u10 Z578 10),Z3428,(R u10 Z578 10),(R u10 Z578 10)⟩,⟨Z1548,Z4899,Z1548,Z1548⟩,⟨Z2242,Z5485,Z2242,Z2242⟩,Z2869⟩,⟨⟨Z803,Z3810,Z803,Z803⟩,⟨Z1635,(R (R Z5038 u76 76) u106 106),Z1635,Z1635⟩,⟨(R u45 Z2393 45),Z5642,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3023⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3205,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1175,(R Z4621 u106 106),Z1175,Z1175⟩,⟨Z1961,Z5218,Z1961,Z1961⟩,⟨(R u113 Z2558 113),Z5803,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z389,Z3301,Z389,Z389⟩,⟨Z1447,Z4812,Z1447,Z1447⟩,⟨Z2061,Z5367,Z2061,Z2061⟩,⟨Z2785,Z5888,Z2785,Z2785⟩⟩,⟨⟨Z713,Z3606,Z713,Z713⟩,⟨Z1565,(R Z4922 u76 76),Z1565,Z1565⟩,⟨Z2262,(R Z5514 u106 106),Z2262,Z2262⟩,Z2890⟩,⟨⟨(R Z829 u76 76),Z3842,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5072,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2452,Z5706,Z2452,Z2452⟩,Z3048⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3242,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u89 Z1262 89),(R Z4742 u76 76),(R u89 Z1262 89),(R u89 Z1262 89)⟩,⟨(R Z2003 u35 35),Z5268,(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨(R u84 Z2663 84),Z5823,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u10 Z475 10),Z3318,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1504,Z4858,Z1504,Z1504⟩,⟨Z2077,(R Z5402 u106 106),Z2077,Z2077⟩,Z2815⟩,⟨⟨Z756,Z3652,Z756,Z756⟩,⟨Z1583,(R Z4961 u76 76),Z1583,Z1583⟩,⟨(R u45 Z2297 45),Z5573,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2959⟩,⟨⟨(R u84 Z1008 84),Z3863,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1763 u97 97) u106 106),Z5104,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨Z2472,(R Z5735 u106 106),Z2472,Z2472⟩,Z3083⟩⟩,⟨⟨⟨Z322,Z3266,Z322,Z322⟩,⟨(R u89 Z1319 89),Z4764,(R u89 Z1319 89),(R u89 Z1319 89)⟩,⟨Z2027,Z5299,Z2027,Z2027⟩,⟨(R u113 (R u85 Z2720 85) 113),(R Z5843 u106 106),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩⟩,⟨⟨Z537,Z3382,Z537,Z537⟩,⟨Z1526,Z4879,Z1526,Z1526⟩,⟨Z2199,Z5459,Z2199,Z2199⟩,Z2835⟩,⟨⟨Z782,Z3727,Z782,Z782⟩,⟨Z1600,(R Z5012 u76 76),Z1600,Z1600⟩,⟨(R u109 Z2328 109),Z5620,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z2993 u106 106)⟩,⟨⟨(R u85 Z1058 85),Z4017,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R Z1839 u35 35),Z5143,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u49 Z2491 49),Z5752,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3103⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3188,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u85 Z1157 85),Z4269,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u109 Z1906 109),Z5188,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z5789 u106 106),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z351,Z3286,Z351,Z351⟩,⟨Z1386,Z4791,Z1386,Z1386⟩,⟨Z2049,Z5330,Z2049,Z2049⟩,⟨Z2771,Z5871,Z2771,Z2771⟩⟩,⟨⟨(R u109 Z653 109),Z3469,(R u109 Z653 109),(R u109 Z653 109)⟩,⟨Z1553,(R Z4904 u76 76),Z1553,Z1553⟩,⟨Z2248,Z5494,Z2248,Z2248⟩,Z2875⟩,⟨⟨Z811,Z3816,Z811,Z811⟩,⟨Z1644,(R Z5042 u76 76),Z1644,Z1644⟩,⟨(R u45 Z2398 45),Z5647,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3028⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3209,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u20 Z1201 20),Z4641,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z1971,Z5239,Z1971,Z1971⟩,⟨(R u113 Z2602 113),Z5810,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z401 u70 70),Z3306,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u89 (R u85 Z1478 85) 89),Z4829,(R u89 (R u85 Z1478 85) 89),(R u89 (R u85 Z1478 85) 89)⟩,⟨Z2065,Z5371,Z2065,Z2065⟩,Z2795⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z3612,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨Z1569,(R (R Z4930 u76 76) u106 106),Z1569,Z1569⟩,⟨Z2266,Z5539,Z2266,Z2266⟩,(R u49 Z2895 49)⟩,⟨⟨(R u84 Z923 84),Z3848,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1734 u2 2),Z5079,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2456,Z5716,Z2456,Z2456⟩,Z3052⟩⟩,⟨⟨⟨(R u6 Z267 6),Z3248,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨(R u89 Z1273 89),(R Z4747 u76 76),(R u89 Z1273 89),(R u89 Z1273 89)⟩,⟨(R u99 Z2008 99),Z5276,(R u99 Z2008 99),(R u99 Z2008 99)⟩,⟨(R u84 Z2672 84),Z5828,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u10 (R Z483 u2 2) 10),Z3322,(R u10 (R Z483 u2 2) 10),(R u10 (R Z483 u2 2) 10)⟩,⟨Z1512,Z4864,Z1512,Z1512⟩,⟨Z2081,Z5412,Z2081,Z2081⟩,Z2819⟩,⟨⟨Z761,Z3688,Z761,Z761⟩,⟨Z1587,(R Z4982 u76 76),Z1587,Z1587⟩,⟨(R u109 Z2315 109),Z5585,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z2965⟩,⟨⟨(R u84 Z1012 84),Z3875,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u99 Z1799 99),Z5110,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2477,Z5739,Z2477,Z2477⟩,Z3088⟩⟩,⟨⟨⟨Z326,Z3270,Z326,Z326⟩,⟨Z1332,Z4769,Z1332,Z1332⟩,⟨Z2033,Z5307,Z2033,Z2033⟩,⟨Z2736,(R Z5848 u106 106),Z2736,Z2736⟩⟩,⟨⟨Z556,Z3388,Z556,Z556⟩,⟨Z1530,(R Z4884 u106 106),Z1530,Z1530⟩,⟨Z2218,Z5463,Z2218,Z2218⟩,Z2839⟩,⟨⟨Z786,Z3756,Z786,Z786⟩,⟨Z1604,(R (R Z5022 u76 76) u106 106),Z1604,Z1604⟩,⟨(R u45 Z2335 45),Z5627,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z2997 u106 106)⟩,⟨⟨(R u85 (R Z1071 u81 81) 85),Z4129,(R u85 (R Z1071 u81 81) 85),(R u85 (R Z1071 u81 81) 85)⟩,⟨(R u99 Z1845 99),Z5147,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u49 Z2495 49),Z5757,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u109 Z3134 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u109 Z3145 109),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u6 Z1096 6),Z4157,(R u6 Z1096 6),(R u6 Z1096 6)⟩,⟨(R u99 Z1850 99),Z5164,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u49 Z2500 49),Z5764,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z334,Z3275,Z334,Z334⟩,⟨(R u89 Z1368 89),Z4778,(R u89 Z1368 89),(R u89 Z1368 89)⟩,⟨Z2038,Z5314,Z2038,Z2038⟩,⟨Z2751,Z5854,Z2751,Z2751⟩⟩,⟨⟨(R Z561 u76 76),Z3417,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1539,Z4890,Z1539,Z1539⟩,⟨(R u99 Z2224 99),Z5477,(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z2854⟩,⟨⟨Z795,Z3763,Z795,Z795⟩,⟨Z1616,(R (R Z5029 u76 76) u106 106),Z1616,Z1616⟩,⟨(R u109 Z2364 109),(R Z5635 u106 106),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3005⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3197,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1166 85),Z4549,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1936,Z5195,Z1936,Z1936⟩,⟨(R u113 Z2549 113),(R Z5796 u106 106),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u6 Z357 6),Z3293,(R u6 Z357 6),(R u6 Z357 6)⟩,⟨(R u84 Z1422 84),Z4803,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2054,Z5347,Z2054,Z2054⟩,⟨Z2777,Z5880,Z2777,Z2777⟩⟩,⟨⟨Z665,Z3475,Z665,Z665⟩,⟨Z1558,(R Z4912 u76 76),Z1558,Z1558⟩,⟨Z2254,Z5501,Z2254,Z2254⟩,Z2881⟩,⟨⟨Z819,Z3822,Z819,Z819⟩,⟨Z1652,(R Z5048 u76 76),Z1652,Z1652⟩,⟨(R u109 Z2419 109),Z5658,(R u109 Z2419 109),(R u109 Z2419 109)⟩,Z3035⟩⟩,⟨⟨⟨Z194,Z3220,Z194,Z194⟩,⟨(R u84 Z1219 84),Z4677,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z1976 u70 70),Z5254,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R u113 Z2614 113),Z5815,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z406,Z3311,Z406,Z406⟩,⟨(R u85 Z1487 85),Z4849,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2070,(R Z5383 u106 106),Z2070,Z2070⟩,Z2807⟩,⟨⟨Z732,Z3620,Z732,Z732⟩,⟨Z1575,(R Z4941 u76 76),Z1575,Z1575⟩,⟨Z2276,Z5556,Z2276,Z2276⟩,(R u113 Z2930 113)⟩,⟨⟨(R u84 Z969 84),Z3854,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1751,Z5092,Z1751,Z1751⟩,⟨Z2461,Z5726,Z2461,Z2461⟩,Z3076⟩⟩,⟨⟨⟨(R u6 (R Z273 u2 2) 6),Z3259,(R u6 (R Z273 u2 2) 6),(R u6 (R Z273 u2 2) 6)⟩,⟨(R u89 (R Z1285 u81 81) 89),Z4754,(R u89 (R Z1285 u81 81) 89),(R u89 (R Z1285 u81 81) 89)⟩,⟨(R u99 Z2015 99),Z5284,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨(R u49 Z2682 49),Z5833,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z519,Z3328,Z519,Z519⟩,⟨Z1519,Z4871,Z1519,Z1519⟩,⟨(R (R Z2133 u97 97) u106 106),Z5420,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z2828⟩,⟨⟨Z772,Z3694,Z772,Z772⟩,⟨Z1593,(R Z4987 u76 76),Z1593,Z1593⟩,⟨(R u109 Z2321 109),Z5604,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z2971⟩,⟨⟨(R u84 Z1017 84),Z3885,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z5123,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨Z2482,Z5745,Z2482,Z2482⟩,Z3094⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3158,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u85 Z1109 85),Z4217,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1855,(R Z5177 u106 106),Z1855,Z1855⟩,⟨(R u49 Z2505 49),Z5775,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z341,Z3279,Z341,Z341⟩,⟨(R u89 Z1379 89),Z4782,(R u89 Z1379 89),(R u89 Z1379 89)⟩,⟨Z2042,Z5318,Z2042,Z2042⟩,⟨Z2756,Z5862,Z2756,Z2756⟩⟩,⟨⟨(R u10 Z566 10),Z3424,(R u10 Z566 10),(R u10 Z566 10)⟩,⟨Z1545,Z4896,Z1545,Z1545⟩,⟨(R u99 Z2233 99),Z5482,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z2866⟩,⟨⟨Z800,Z3769,Z800,Z800⟩,⟨Z1631,(R Z5035 u76 76),Z1631,Z1631⟩,⟨(R u45 Z2384 45),Z5639,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3020⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3202,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u85 Z1170 85),Z4605,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1951,(R Z5215 u106 106),Z1951,Z1951⟩,⟨(R u113 Z2554 113),(R Z5800 u106 106),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z386,Z3297,Z386,Z386⟩,⟨(R u84 Z1435 84),Z4809,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2058,Z5364,Z2058,Z2058⟩,⟨Z2782,Z5885,Z2782,Z2782⟩⟩,⟨⟨(R u6 Z685 6),Z3602,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1562,(R Z4917 u76 76),Z1562,Z1562⟩,⟨Z2259,Z5505,Z2259,Z2259⟩,Z2887⟩,⟨⟨(R Z826 u76 76),Z3826,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1656,(R Z5053 u76 76),Z1656,Z1656⟩,⟨(R u109 Z2423 109),Z5683,(R u109 Z2423 109),(R u109 Z2423 109)⟩,Z3044⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3238,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1226 84),Z4725,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1997,Z5264,Z1997,Z1997⟩,⟨(R u20 Z2647 20),(R Z5819 u106 106),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3315,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨Z1501,Z4854,Z1501,Z1501⟩,⟨Z2074,Z5393,Z2074,Z2074⟩,Z2811⟩,⟨⟨Z752,Z3637,Z752,Z752⟩,⟨Z1579,(R Z4951 u76 76),Z1579,Z1579⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5568 u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z2946⟩,⟨⟨(R u20 Z1000 20),Z3858,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R (R Z1760 u97 97) u106 106),Z5099,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨Z2469,Z5730,Z2469,Z2469⟩,Z3080⟩⟩,⟨⟨⟨Z310,Z3263,Z310,Z310⟩,⟨(R u10 Z1307 10),Z4760,(R u10 Z1307 10),(R u10 Z1307 10)⟩,⟨(R u99 Z2021 99),Z5290,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨(R u113 (R u85 Z2714 85) 113),(R Z5838 u106 106),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩⟩,⟨⟨Z534,Z3376,Z534,Z534⟩,⟨Z1523,(R Z4876 u106 106),Z1523,Z1523⟩,⟨(R u10 Z2156 10),Z5442,(R u10 Z2156 10),(R u10 Z2156 10)⟩,Z2832⟩,⟨⟨Z776,Z3722,Z776,Z776⟩,⟨Z1597,(R Z5007 u76 76),Z1597,Z1597⟩,⟨(R u109 Z2325 109),Z5617,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z2983⟩,⟨⟨(R u84 Z1021 84),Z3892,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u99 (R Z1817 u97 97) 99),Z5140,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨Z2486,Z5749,Z2486,Z2486⟩,Z3100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3176,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1128 u70 70),Z4251,(R Z1128 u70 70),(R Z1128 u70 70)⟩,⟨(R u45 Z1873 45),Z5185,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2511 113),Z5782,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z348,Z3283,Z348,Z348⟩,⟨(R u89 Z1383 89),Z4788,(R u89 Z1383 89),(R u89 Z1383 89)⟩,⟨Z2046,Z5325,Z2046,Z2046⟩,⟨Z2760,Z5867,Z2760,Z2760⟩⟩,⟨⟨Z590,Z3430,Z590,Z590⟩,⟨Z1549,Z4900,Z1549,Z1549⟩,⟨Z2243,Z5487,Z2243,Z2243⟩,Z2870⟩,⟨⟨Z805,Z3811,Z805,Z805⟩,⟨Z1636,(R (R Z5039 u76 76) u106 106),Z1636,Z1636⟩,⟨(R u45 Z2394 45),Z5643,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3024⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3206,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1180,Z4629,Z1180,Z1180⟩,⟨Z1962,Z5219,Z1962,Z1962⟩,⟨Z2574,Z5806,Z2574,Z2574⟩⟩,⟨⟨Z397,Z3302,Z397,Z397⟩,⟨(R u85 Z1475 85),(R Z4819 u106 106),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2062,Z5368,Z2062,Z2062⟩,⟨Z2786,Z5889,Z2786,Z2786⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z3609,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1566,(R Z4924 u76 76),Z1566,Z1566⟩,⟨Z2263,Z5517,Z2263,Z2263⟩,Z2891⟩,⟨⟨(R u84 Z920 84),Z3843,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1712,Z5073,Z1712,Z1712⟩,⟨Z2453,Z5708,Z2453,Z2453⟩,Z3049⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3243,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u89 Z1264 89),(R (R Z4744 u76 76) u106 106),(R u89 Z1264 89),(R u89 Z1264 89)⟩,⟨(R u99 Z2004 99),Z5272,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R u84 Z2667 84),Z5824,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u10 Z478 10),Z3319,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1509,Z4859,Z1509,Z1509⟩,⟨Z2078,Z5404,Z2078,Z2078⟩,Z2816⟩,⟨⟨Z757,Z3654,Z757,Z757⟩,⟨Z1584,(R Z4962 u76 76),Z1584,Z1584⟩,⟨(R u45 Z2299 45),Z5577,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2962⟩,⟨⟨(R u84 Z1009 84),Z3866,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u99 Z1796 99),Z5105,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2473,(R Z5736 u106 106),Z2473,Z2473⟩,Z3084⟩⟩,⟨⟨⟨Z323,Z3267,Z323,Z323⟩,⟨(R u89 Z1321 89),Z4766,(R u89 Z1321 89),(R u89 Z1321 89)⟩,⟨Z2030,Z5302,Z2030,Z2030⟩,⟨(R u113 (R u85 Z2725 85) 113),(R Z5844 u106 106),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨Z538,Z3384,Z538,Z538⟩,⟨Z1527,Z4881,Z1527,Z1527⟩,⟨(R Z2210 u35 35),Z5460,(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z2836⟩,⟨⟨Z783,Z3729,Z783,Z783⟩,⟨Z1601,(R (R Z5014 u76 76) u106 106),Z1601,Z1601⟩,⟨(R u45 Z2330 45),Z5621,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z2994⟩,⟨⟨(R u85 Z1063 85),Z4019,(R u85 Z1063 85),(R u85 Z1063 85)⟩,⟨(R Z1840 u35 35),Z5144,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u49 Z2492 49),(R Z5754 u106 106),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3189,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1158 85),Z4271,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨(R u109 Z1911 109),Z5189,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2522,Z5791,Z2522,Z2522⟩⟩,⟨⟨Z352,Z3287,Z352,Z352⟩,⟨Z1392,Z4795,Z1392,Z1392⟩,⟨Z2050,Z5338,Z2050,Z2050⟩,⟨Z2772,Z5872,Z2772,Z2772⟩⟩,⟨⟨(R u109 Z654 109),Z3470,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1554,(R Z4905 u76 76),Z1554,Z1554⟩,⟨Z2249,Z5495,Z2249,Z2249⟩,Z2876⟩,⟨⟨Z812,Z3817,Z812,Z812⟩,⟨Z1646,(R Z5043 u76 76),Z1646,Z1646⟩,⟨(R u109 Z2409 109),Z5648,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3029⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3210,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1209 84),(R Z4665 u106 106),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z1972 u70 70),(R Z5240 u106 106),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R u113 Z2603 113),Z5811,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z402 u70 70),Z3307,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u85 Z1481 85),(R Z4831 u106 106),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2066,Z5372,Z2066,Z2066⟩,Z2796⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z3613,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z1570,(R Z4931 u76 76),Z1570,Z1570⟩,⟨Z2267,Z5540,Z2267,Z2267⟩,(R u113 Z2921 113)⟩,⟨⟨(R u84 Z924 84),Z3849,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1735 u2 2),Z5086,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨Z2457,Z5717,Z2457,Z2457⟩,Z3053⟩⟩,⟨⟨⟨(R u6 (R Z268 u2 2) 6),Z3254,(R u6 (R Z268 u2 2) 6),(R u6 (R Z268 u2 2) 6)⟩,⟨(R u89 Z1274 89),(R Z4748 u76 76),(R u89 Z1274 89),(R u89 Z1274 89)⟩,⟨(R u99 Z2009 99),Z5280,(R u99 Z2009 99),(R u99 Z2009 99)⟩,⟨(R u84 Z2673 84),Z5829,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z3323,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨Z1513,Z4867,Z1513,Z1513⟩,⟨Z2082,Z5413,Z2082,Z2082⟩,Z2821⟩,⟨⟨Z767,Z3689,Z767,Z767⟩,⟨Z1588,(R Z4983 u76 76),Z1588,Z1588⟩,⟨(R u109 Z2316 109),Z5586,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z2967⟩,⟨⟨(R u84 Z1013 84),Z3876,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u99 Z1800 99),Z5113,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2478,Z5741,Z2478,Z2478⟩,Z3089⟩⟩,⟨⟨⟨Z330,Z3271,Z330,Z330⟩,⟨(R Z1340 u74 74),Z4771,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2034,Z5308,Z2034,Z2034⟩,⟨Z2745,(R Z5849 u106 106),Z2745,Z2745⟩⟩,⟨⟨Z557,Z3390,Z557,Z557⟩,⟨Z1531,(R Z4885 u106 106),Z1531,Z1531⟩,⟨(R u99 Z2220 99),Z5464,(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z2840⟩,⟨⟨Z788,Z3758,Z788,Z788⟩,⟨Z1605,(R Z5023 u76 76),Z1605,Z1605⟩,⟨(R u109 Z2357 109),Z5628,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z2998 u106 106)⟩,⟨⟨(R u85 (R Z1072 u81 81) 85),Z4133,(R u85 (R Z1072 u81 81) 85),(R u85 (R Z1072 u81 81) 85)⟩,⟨(R u99 Z1846 99),(R Z5150 u106 106),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u49 Z2496 49),Z5758,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u109 Z3137 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u109 Z3147 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u85 Z1104 85),Z4173,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u99 Z1851 99),(R Z5165 u106 106),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u49 Z2501 49),(R Z5770 u106 106),(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z335,Z3276,Z335,Z335⟩,⟨(R u89 Z1370 89),Z4779,(R u89 Z1370 89),(R u89 Z1370 89)⟩,⟨Z2039,Z5315,Z2039,Z2039⟩,⟨Z2752,Z5856,Z2752,Z2752⟩⟩,⟨⟨(R Z562 u76 76),Z3418,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1541,Z4893,Z1541,Z1541⟩,⟨Z2225,Z5478,Z2225,Z2225⟩,Z2861⟩,⟨⟨Z796,Z3764,Z796,Z796⟩,⟨Z1622,(R Z5030 u76 76),Z1622,Z1622⟩,⟨(R u109 Z2365 109),(R Z5636 u106 106),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3006⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3199,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1167 85),Z4553,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u6 Z1937 6),Z5197,(R u6 Z1937 6),(R u6 Z1937 6)⟩,⟨(R u113 Z2550 113),(R Z5797 u106 106),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z362,Z3294,Z362,Z362⟩,⟨(R u84 Z1425 84),Z4804,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2055,Z5348,Z2055,Z2055⟩,⟨Z2779,Z5881,Z2779,Z2779⟩⟩,⟨⟨Z671,Z3598,Z671,Z671⟩,⟨Z1559,(R Z4913 u76 76),Z1559,Z1559⟩,⟨Z2255,Z5502,Z2255,Z2255⟩,Z2882⟩,⟨⟨Z823,Z3823,Z823,Z823⟩,⟨Z1653,(R Z5050 u76 76),Z1653,Z1653⟩,⟨(R u109 Z2420 109),Z5661,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3037⟩⟩,⟨⟨⟨(R u6 (R u1 Z195 1) 6),Z3229,(R u6 (R u1 Z195 1) 6),(R u6 (R u1 Z195 1) 6)⟩,⟨(R u84 Z1220 84),Z4679,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1977,Z5259,Z1977,Z1977⟩,⟨(R u113 (R u99 Z2615 99) 113),Z5816,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3312,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u89 (R u85 Z1490 85) 89),Z4850,(R u89 (R u85 Z1490 85) 89),(R u89 (R u85 Z1490 85) 89)⟩,⟨Z2071,Z5385,Z2071,Z2071⟩,Z2808⟩,⟨⟨Z741,Z3632,Z741,Z741⟩,⟨Z1576,(R Z4943 u76 76),Z1576,Z1576⟩,⟨Z2285,(R Z5559 u106 106),Z2285,Z2285⟩,(R u113 (R u89 Z2934 89) 113)⟩,⟨⟨(R u84 Z970 84),Z3855,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1754,Z5094,Z1754,Z1754⟩,⟨Z2466,Z5727,Z2466,Z2466⟩,Z3077⟩⟩,⟨⟨⟨Z300,Z3260,Z300,Z300⟩,⟨(R u89 (R Z1286 u81 81) 89),Z4757,(R u89 (R Z1286 u81 81) 89),(R u89 (R Z1286 u81 81) 89)⟩,⟨(R u99 Z2016 99),Z5287,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R u113 Z2708 113),Z5834,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z522,Z3372,Z522,Z522⟩,⟨Z1520,Z4872,Z1520,Z1520⟩,⟨Z2150,(R Z5424 u106 106),Z2150,Z2150⟩,Z2829⟩,⟨⟨Z773,Z3696,Z773,Z773⟩,⟨Z1594,(R Z4990 u76 76),Z1594,Z1594⟩,⟨(R u109 Z2322 109),Z5606,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z2972⟩,⟨⟨(R u84 Z1018 84),Z3887,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u99 (R Z1813 u97 97) 99),Z5126,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨Z2483,Z5746,Z2483,Z2483⟩,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3169,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1111 85),Z4219,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1861,Z5178,Z1861,Z1861⟩,⟨(R u113 Z2506 113),Z5779,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z343,Z3280,Z343,Z343⟩,⟨(R u89 Z1380 89),Z4783,(R u89 Z1380 89),(R u89 Z1380 89)⟩,⟨Z2043,Z5319,Z2043,Z2043⟩,⟨Z2757,Z5863,Z2757,Z2757⟩⟩,⟨⟨(R u10 Z569 10),Z3425,(R u10 Z569 10),(R u10 Z569 10)⟩,⟨Z1546,Z4897,Z1546,Z1546⟩,⟨(R u99 Z2235 99),Z5483,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z2867⟩,⟨⟨Z801,Z3771,Z801,Z801⟩,⟨Z1632,(R (R Z5036 u76 76) u106 106),Z1632,Z1632⟩,⟨(R u45 Z2385 45),Z5640,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3021⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3203,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u85 Z1171 85),Z4607,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1953,Z5216,Z1953,Z1953⟩,⟨(R u113 Z2555 113),(R Z5801 u106 106),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z387,Z3298,Z387,Z387⟩,⟨(R u84 Z1438 84),Z4810,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2059,Z5365,Z2059,Z2059⟩,⟨Z2783,Z5886,Z2783,Z2783⟩⟩,⟨⟨(R u10 (R u6 Z688 6) 10),Z3603,(R u10 (R u6 Z688 6) 10),(R u10 (R u6 Z688 6) 10)⟩,⟨Z1563,(R Z4919 u76 76),Z1563,Z1563⟩,⟨Z2260,Z5507,Z2260,Z2260⟩,Z2888⟩,⟨⟨Z827,Z3829,Z827,Z827⟩,⟨Z1657,Z5058,Z1657,Z1657⟩,⟨(R u109 Z2424 109),Z5703,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3046⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3239,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u84 Z1227 84),(R Z4733 u76 76),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z1998 u35 35),Z5266,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R u20 Z2648 20),(R Z5820 u106 106),(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨(R u10 Z471 10),Z3316,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1502,Z4855,Z1502,Z1502⟩,⟨Z2075,Z5395,Z2075,Z2075⟩,Z2812⟩,⟨⟨Z753,Z3639,Z753,Z753⟩,⟨Z1581,(R Z4953 u76 76),Z1581,Z1581⟩,⟨(R Z2293 u76 76),(R Z5569 u106 106),(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z2952⟩,⟨⟨(R u20 Z1002 20),Z3860,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1761 u97 97),Z5100,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2470,Z5731,Z2470,Z2470⟩,Z3081⟩⟩,⟨⟨⟨Z320,Z3264,Z320,Z320⟩,⟨(R u89 Z1315 89),(R Z4761 u106 106),(R u89 Z1315 89),(R u89 Z1315 89)⟩,⟨(R u99 Z2022 99),(R Z5295 u106 106),(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨(R u113 Z2718 113),(R Z5839 u106 106),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z535,Z3378,Z535,Z535⟩,⟨Z1524,Z4877,Z1524,Z1524⟩,⟨Z2157,Z5456,Z2157,Z2157⟩,Z2833⟩,⟨⟨Z777,Z3725,Z777,Z777⟩,⟨Z1598,(R Z5010 u76 76),Z1598,Z1598⟩,⟨(R u109 Z2326 109),(R Z5618 u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z2985⟩,⟨⟨(R u84 Z1022 84),Z3977,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1818,(R Z5141 u106 106),Z1818,Z1818⟩,⟨Z2487,Z5750,Z2487,Z2487⟩,Z3101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3179,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,Z4253,Z1129,Z1129⟩,⟨(R u109 Z1899 109),Z5186,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u113 Z2512 113),Z5785,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z349,Z3284,Z349,Z349⟩,⟨Z1384,Z4789,Z1384,Z1384⟩,⟨Z2047,Z5326,Z2047,Z2047⟩,⟨Z2762,Z5869,Z2762,Z2762⟩⟩,⟨⟨(R u45 Z622 45),Z3439,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1550,Z4902,Z1550,Z1550⟩,⟨Z2246,(R Z5488 u106 106),Z2246,Z2246⟩,Z2872⟩,⟨⟨Z806,Z3813,Z806,Z806⟩,⟨Z1641,(R (R Z5040 u76 76) u106 106),Z1641,Z1641⟩,⟨(R u45 Z2396 45),Z5644,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3025⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3207,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1193 20),Z4633,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z1964,Z5220,Z1964,Z1964⟩,⟨Z2575,Z5807,Z2575,Z2575⟩⟩,⟨⟨Z399,Z3303,Z399,Z399⟩,⟨Z1476,Z4822,Z1476,Z1476⟩,⟨Z2063,Z5369,Z2063,Z2063⟩,⟨Z2787,Z5890,Z2787,Z2787⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z3610,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1567,(R Z4926 u76 76),Z1567,Z1567⟩,⟨Z2264,(R Z5525 u106 106),Z2264,Z2264⟩,Z2892⟩,⟨⟨(R u84 Z921 84),Z3845,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1723,Z5074,Z1723,Z1723⟩,⟨Z2454,Z5712,Z2454,Z2454⟩,Z3050⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3244,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u89 Z1265 89),(R Z4745 u76 76),(R u89 Z1265 89),(R u89 Z1265 89)⟩,⟨Z2006,Z5273,Z2006,Z2006⟩,⟨(R u84 Z2669 84),Z5826,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z3320,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨Z1510,Z4860,Z1510,Z1510⟩,⟨Z2079,Z5408,Z2079,Z2079⟩,Z2817⟩,⟨⟨Z758,Z3680,Z758,Z758⟩,⟨Z1585,(R Z4965 u76 76),Z1585,Z1585⟩,⟨(R u109 Z2313 109),Z5580,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z2963⟩,⟨⟨(R u84 Z1010 84),Z3868,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u99 Z1797 99),Z5107,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2474,(R Z5737 u106 106),Z2474,Z2474⟩,Z3085⟩⟩,⟨⟨⟨Z324,Z3268,Z324,Z324⟩,⟨(R u89 Z1323 89),Z4767,(R u89 Z1323 89),(R u89 Z1323 89)⟩,⟨Z2031,Z5303,Z2031,Z2031⟩,⟨(R u113 (R u85 Z2726 85) 113),(R Z5846 u106 106),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨Z550,Z3385,Z550,Z550⟩,⟨Z1528,Z4882,Z1528,Z1528⟩,⟨Z2212,Z5461,Z2212,Z2212⟩,Z2837⟩,⟨⟨Z784,Z3730,Z784,Z784⟩,⟨Z1602,(R Z5017 u76 76),Z1602,Z1602⟩,⟨(R u45 Z2331 45),Z5624,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z2995 u106 106)⟩,⟨⟨(R u85 Z1069 85),(R Z4089 u76 76),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R Z1843 u35 35),Z5145,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u49 Z2493 49),Z5755,(R u49 Z2493 49),(R u49 Z2493 49)⟩,(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3193,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1159 85),Z4465,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u109 Z1912 109),Z5191,(R u109 Z1912 109),(R u109 Z1912 109)⟩,⟨(R u49 Z2527 49),Z5792,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z353,Z3288,Z353,Z353⟩,⟨(R u20 Z1402 20),Z4797,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2051,Z5341,Z2051,Z2051⟩,⟨Z2773,Z5874,Z2773,Z2773⟩⟩,⟨⟨(R u109 Z657 109),Z3471,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1555,(R Z4906 u76 76),Z1555,Z1555⟩,⟨Z2250,Z5498,Z2250,Z2250⟩,Z2877⟩,⟨⟨Z813,Z3818,Z813,Z813⟩,⟨Z1647,(R Z5044 u76 76),Z1647,Z1647⟩,⟨(R u109 Z2410 109),Z5649,(R u109 Z2410 109),(R u109 Z2410 109)⟩,Z3030⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3211,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1213 84),(R Z4669 u106 106),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z1973 u70 70),Z5241,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z5812,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩⟩,⟨⟨(R Z403 u70 70),Z3308,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u85 Z1482 85),Z4832,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2067,Z5380,Z2067,Z2067⟩,Z2797⟩,⟨⟨Z724,Z3615,Z724,Z724⟩,⟨Z1571,(R Z4932 u76 76),Z1571,Z1571⟩,⟨Z2268,Z5541,Z2268,Z2268⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z934 u81 81),Z3850,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1736 u2 2),Z5087,(R Z1736 u2 2),(R Z1736 u2 2)⟩,⟨Z2458,Z5721,Z2458,Z2458⟩,Z3055⟩⟩,⟨⟨⟨(R u6 (R Z269 u2 2) 6),Z3255,(R u6 (R Z269 u2 2) 6),(R u6 (R Z269 u2 2) 6)⟩,⟨(R u89 Z1277 89),Z4751,(R u89 Z1277 89),(R u89 Z1277 89)⟩,⟨(R u99 Z2010 99),Z5281,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨(R u84 Z2674 84),Z5830,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u10 (R Z485 u2 2) 10),Z3324,(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨Z1515,Z4868,Z1515,Z1515⟩,⟨(R u45 Z2084 45),Z5414,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2822⟩,⟨⟨Z768,Z3690,Z768,Z768⟩,⟨Z1590,(R (R Z4984 u76 76) u106 106),Z1590,Z1590⟩,⟨(R u109 Z2317 109),Z5595,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z2968⟩,⟨⟨(R u84 Z1014 84),Z3879,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u99 Z1808 99),Z5114,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2479,Z5742,Z2479,Z2479⟩,Z3090⟩⟩,⟨⟨⟨Z331,Z3272,Z331,Z331⟩,⟨Z1341,Z4773,Z1341,Z1341⟩,⟨Z2035,Z5309,Z2035,Z2035⟩,⟨Z2748,(R Z5850 u106 106),Z2748,Z2748⟩⟩,⟨⟨Z558,Z3412,Z558,Z558⟩,⟨Z1532,(R Z4886 u106 106),Z1532,Z1532⟩,⟨Z2221,Z5465,Z2221,Z2221⟩,Z2842⟩,⟨⟨Z790,Z3760,Z790,Z790⟩,⟨Z1606,(R Z5024 u76 76),Z1606,Z1606⟩,⟨(R u109 Z2358 109),(R Z5632 u106 106),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z2999⟩,⟨⟨(R u85 (R Z1074 u81 81) 85),Z4141,(R u85 (R Z1074 u81 81) 85),(R u85 (R Z1074 u81 81) 85)⟩,⟨(R u99 Z1847 99),Z5155,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u49 Z2497 49),Z5759,(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R u109 Z3139 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529205 ok529205)
