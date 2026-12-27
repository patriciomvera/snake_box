import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s529290 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293461) (lf 57349) (lf 57349)) (node (lf 1450121) (lf 8855364983772758523934) (lf 1450121) (lf 1450121)) (lf 126458200178888) (lf 132507057873101)) (node (node (lf 25840603766799) (lf 3260783) (lf 25840603766799) (lf 25840603766799)) (node (lf 1089973376486105234) (lf 9372026952319524274228) (lf 1089973376486105234) (lf 1089973376486105234)) (lf 62128917192721) (lf 8892402629997261095088)) (node (node (lf 12147925125) (lf 8855256889685120040976) (lf 12147925125) (lf 12147925125)) (node (lf 138001528627387) (lf 9298167925027583557696) (lf 138001528627387) (lf 138001528627387)) (lf 16711868617) (lf 2039929)) (node (node (lf 7010483411371519295630) (lf 7084261378811794538524) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 140200686117051) (lf 1704016) (lf 140200686117051) (lf 140200686117051)) (lf 843843) (lf 9445881518900173848766))) (node (node (node (lf 1204357) (lf 3195187) (lf 1204357) (lf 1204357)) (node (lf 1548461) (lf 8855301941074556616748) (lf 1548461) (lf 1548461)) (lf 128656686547147) (lf 62129856929839)) (node (node (lf 113811198713999) (lf 3342711) (lf 113811198713999) (lf 113811198713999)) (node (lf 103916265447573) (lf 7896125297933001785398) (lf 103916265447573) (lf 103916265447573)) (lf 132505178595473) (lf 16846315699)) (node (node (lf 819742003734659206) (lf 8265069165716397735952) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 33539064438813) (lf 9298167929425630068808) (lf 33539064438813) (lf 33539064438813)) (lf 2056403) (lf 17114816755)) (node (node (lf 35736342732817) (lf 8855446047466539712540) (lf 35736342732817) (lf 35736342732817)) (lf 140200551768223) (lf 7852564549) (lf 70926889394241))) (node (node (node (lf 10134610055) (lf 3178821) (lf 10134610055) (lf 10134610055)) (node (lf 16040583343) (lf 9150503890549486485550) (lf 16040583343) (lf 16040583343)) (lf 1695823) (lf 140203773452495)) (node (node (lf 114909770817679) (lf 1080976068271767619) (lf 114909770817679) (lf 114909770817679)) (node (lf 105015777091735) (lf 9298167919530025418806) (lf 105015777091735) (lf 105015777091735)) (lf 14430134419) (lf 16980549813)) (node (node (lf 837756402579759250) (lf 918821190502694936) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 139101174472891) (lf 9372026965513663807564) (lf 139101174472891) (lf 139101174472891)) (lf 15101321423) (lf 141304224653501)) (node (node (lf 123705863954577) (lf 6862999530218191224862) (lf 123705863954577) (lf 123705863954577)) (lf 106115691323553) (lf 16577847527) (lf 141304224686305))) (node (node (node (lf 11611119761) (lf 3514795) (lf 11611119761) (lf 11611119761)) (node (lf 63225878470707) (lf 9297978767246163886132) (lf 63225878470707) (lf 63225878470707)) (lf 53331750412365) (lf 141303419363565)) (node (node (lf 14161191059) (lf 7526983229984559317008) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 9298239979323086733370) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 65427317907479) (lf 113039213253971785714155574)) (node (node (lf 1302559) (lf 1144019866924613656) (lf 1302559) (lf 1302559)) (node (lf 69823350956087) (lf 9298240000213807661152) (lf 69823350956087) (lf 69823350956087)) (lf 15101321377) (lf 141304358985919)) (node (node (lf 15369412773) (lf 8265006123018195828766) (lf 15369412773) (lf 15369412773)) (lf 11953940561512800755778) (lf 16846266603) (lf 3285391)))) (node (node (node (node (lf 548869) (lf 3227927) (lf 548869) (lf 548869)) (node (lf 8560118009300832780424) (lf 8855401012569777553438) (lf 8560118009300832780424) (lf 8560118009300832780424)) (lf 126458200178822) (lf 139104396091597)) (node (node (lf 43433863667727) (lf 3178869) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538661834773) (lf 9371783759039157452854) (lf 33538661834773) (lf 33538661834773)) (lf 101553901350691461298487312) (lf 1990771)) (node (node (lf 30238650343447) (lf 8855274904083629555728) (lf 30238650343447) (lf 30238650343447)) (node (lf 16845873339) (lf 9372026958916594040896) (lf 16845873339) (lf 16845873339)) (lf 16711950537) (lf 17249018103)) (node (node (lf 8191210140627843072142) (lf 9371729701549977747484) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691307167) (lf 2015350) (lf 106115691307167) (lf 106115691307167)) (lf 942115) (lf 70927023841377))) (node (node (node (lf 4630683653) (lf 3326259) (lf 4630683653) (lf 4630683653)) (node (lf 15906218149) (lf 9371765740242601426990) (lf 15906218149) (lf 15906218149)) (lf 14027432139) (lf 110620845065368920025317422)) (node (node (lf 927828394321764486) (lf 3416479) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 9002839869819446395028) (lf 9298077847537477845046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 132505178579089) (lf 68727597867061)) (node (node (lf 963870386419851398) (lf 9298167898639304491024) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 68723839311917) (lf 9372062992111659581512) (lf 68723839311917) (lf 68723839311917)) (lf 2056347) (lf 9372081034555501134010)) (node (node (lf 53330676293657) (lf 9372026939125384740892) (lf 53330676293657) (lf 53330676293657)) (lf 1581121) (lf 16443613413) (lf 70926084087873))) (node (node (node (lf 1368199) (lf 3293509) (lf 1368199) (lf 1368199)) (node (lf 11879702701) (lf 9371873826633658515502) (lf 11879702701) (lf 11879702701)) (lf 14966989007) (lf 9372026984762366017742)) (node (node (lf 11879587985) (lf 1144052852273938467) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841239) (lf 9372026953419035902006) (lf 105015642841239) (lf 105015642841239)) (lf 16443400389) (lf 69827109511283)) (node (node (lf 10805813403) (lf 1080950779503951896) (lf 10805813403) (lf 10805813403)) (node (lf 139101174472877) (lf 9298122896727891165262) (lf 139101174472877) (lf 139101174472877)) (lf 14967038111) (lf 9445872513900345131196)) (node (node (lf 123708011454621) (lf 7084369466302363254814) (lf 123708011454621) (lf 123708011454621)) (lf 141300197728433) (lf 1892519) (lf 9482770506747171700960))) (node (node (node (lf 13758603397) (lf 3260771) (lf 13758603397) (lf 13758603397)) (node (lf 92487031319405306755432466) (lf 8265042163909842763828) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 44535523123217) (lf 141303419363537)) (node (node (lf 12013756563) (lf 7084333429808762830864) (lf 12013756563) (lf 12013756563)) (node (lf 12953526455) (lf 9371846814931498893376) (lf 12953526455) (lf 12953526455)) (lf 2023639) (lf 140204444672215)) (node (node (lf 34636696838159) (lf 1008919572671741976) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216705567) (lf 9298276037806919712880) (lf 69823216705567) (lf 69823216705567)) (lf 15101304993) (lf 141304358887647)) (node (node (lf 15503581351) (lf 9371810767442782191646) (lf 15503581351) (lf 15503581351)) (lf 11953940561512599404548) (lf 1958123) (lf 3350935)))) (node (node (node (node (lf 548871) (lf 3408153) (lf 548871) (lf 548871)) (node (lf 128655344124076) (lf 9371954882630858309662) (lf 128655344124076) (lf 128655344124076)) (lf 1712329) (lf 130307497500845)) (node (node (lf 81605370723245044590043146) (lf 3309941) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 101716973740181) (lf 8855301946572114755638) (lf 101716973740181) (lf 101716973740181)) (lf 123709085573325) (lf 7986896947)) (node (node (lf 84022336846697872777953286) (lf 9298023783451228373008) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16845889723) (lf 8265060189303468556360) (lf 16845889723) (lf 16845889723)) (lf 1810635) (lf 16712114361)) (node (node (lf 18144022437905) (lf 7600878299267658596380) (lf 18144022437905) (lf 18144022437905)) (lf 105015911309471) (lf 1990885) (lf 70927023743073))) (node (node (node (lf 1351813) (lf 3244349) (lf 1351813) (lf 1351813)) (node (lf 12819243183) (lf 8855301942174068244526) (lf 12819243183) (lf 12819243183)) (lf 130306155323589) (lf 132507192090831)) (node (node (lf 1187857) (lf 3244417) (lf 1187857) (lf 1187857)) (node (lf 65425170178103) (lf 9371873831031705026614) (lf 65425170178103) (lf 65425170178103)) (lf 8855446076609906966728) (lf 13724936101522781798452)) (node (node (lf 10330428900450345582600) (lf 9372026932528314974224) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 95507501207548606221221916) (lf 8855401037858544992332) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 16980386013) (lf 70926889492541)) (node (node (lf 87046201075363972919820312) (lf 6862972508620426952734) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 70922862583841) (lf 16443547813) (lf 116061638510497148122693696))) (node (node (node (lf 13490004101) (lf 3244369) (lf 13490004101) (lf 13490004101)) (node (lf 12953460909) (lf 9298239972726016966702) (lf 12953460909) (lf 12953460909)) (lf 16040714443) (lf 9372026984762097385646)) (node (node (lf 7674638256168252850312) (lf 1080943082922508304) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 135801968418967) (lf 8855301948771138011194) (lf 135801968418967) (lf 135801968418967)) (lf 2007237) (lf 69827109511223)) (node (node (lf 10805813397) (lf 1080959575597105176) (lf 10805813397) (lf 10805813397)) (node (lf 9298023808194401697964) (lf 9150666037728258162766) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 9371954918370892693662) (lf 9445872510601273245884)) (node (node (lf 1008911880453079196) (lf 8264961087021922041886) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 7121298999747529801888) (lf 15638241481) (lf 9482770504547611443392))) (node (node (node (lf 112160656195716) (lf 3195245) (lf 112160656195716) (lf 112160656195716)) (node (lf 102816485367955) (lf 8265069185507607035956) (lf 102816485367955) (lf 102816485367955)) (lf 53331750395977) (lf 132507057856721)) (node (node (lf 29139004497941) (lf 9371729694952907980816) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711688377) (lf 8265069192104676802624) (lf 16711688377) (lf 16711688377)) (lf 16577716439) (lf 140204310323383)) (node (node (lf 88521357582479) (lf 1144031961552699416) (lf 88521357582479) (lf 88521357582479)) (node (lf 96114251527134608856891438) (lf 1163278) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 141302345375905) (lf 140204578824383)) (node (node (lf 1368229) (lf 9371846796239801221150) (lf 1368229) (lf 1368229)) (lf 15369543813) (lf 68727060930605) (lf 3260687)))) (node (node (node (node (lf 286739) (lf 3178785) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 9298275992726942973982) (lf 1417261) (lf 1417261)) (lf 15638012101) (lf 9298240007368015970476)) (node (node (lf 96216999387271) (lf 3228023) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702859460787) (lf 7600959378354602573878) (lf 134702859460787) (lf 134702859460787)) (lf 132505178595529) (lf 16443662515)) (node (node (lf 84023517546408279848181766) (lf 8855337954478412857360) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1548349) (lf 9371864833728054919240) (lf 1548349) (lf 1548349)) (lf 1827019) (lf 17114833147)) (node (node (lf 53328528793617) (lf 8855301932278463594524) (lf 53328528793617) (lf 53328528793617)) (lf 140200551866527) (lf 133056612319460) (lf 70926889590881))) (node (node (node (lf 1105927) (lf 3244351) (lf 1105927) (lf 1105927)) (node (lf 12819226791) (lf 8855337970971087274030) (lf 12819226791) (lf 12819226791)) (lf 14832738501) (lf 132507191861423)) (node (node (lf 10805715087) (lf 963870381587218467) (lf 10805715087) (lf 10805715087)) (node (lf 65425170161687) (lf 9298122883533751631926) (lf 65425170161687) (lf 65425170161687)) (lf 8855446076609772716176) (lf 16980582645)) (node (node (lf 12550643867) (lf 783713199668314136) (lf 12550643867) (lf 12550643867)) (node (lf 95509714816837451367415836) (lf 9150593979034708475980) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1810589) (lf 139105067180221)) (node (node (lf 88521357631633) (lf 8855220868584682405918) (lf 88521357631633) (lf 88521357631633)) (lf 106115691421857) (lf 7986864231) (lf 141304359002305))) (node (node (node (lf 5033287691) (lf 3359067) (lf 5033287691) (lf 5033287691)) (node (lf 16174817457) (lf 7379517383576880857140) (lf 16174817457) (lf 16174817457)) (lf 16040714383) (lf 62129856946257)) (node (node (lf 3422740499) (lf 7600761199080276983824) (lf 3422740499) (lf 3422740499)) (node (lf 135801968320663) (lf 8855364999165921312826) (lf 135801968320663) (lf 135801968320663)) (lf 16443482261) (lf 69826975031351)) (node (node (lf 12684861589) (lf 963870381587218456) (lf 12684861589) (lf 12684861589)) (node (lf 9298023808193998979228) (lf 9150666042126304673878) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 70925010214945) (lf 70927023726655)) (node (node (lf 417827) (lf 9371765731446508404766) (lf 417827) (lf 417827)) (lf 9445602264933327044768) (lf 9150666052579048063176) (lf 3219847))) (node (node (node (lf 1171471) (lf 3342701) (lf 1171471) (lf 1171471)) (node (lf 133602945163411) (lf 9150593965840568942644) (lf 133602945163411) (lf 133602945163411)) (lf 53331750395921) (lf 141303419314385)) (node (node (lf 10182836929063844724740) (lf 9297969740255699828752) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11585104751532957909018) (lf 9371873836529263165504) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1761481) (lf 9372063017957968232630)) (node (node (lf 122608365609119) (lf 1135039055815114776) (lf 122608365609119) (lf 122608365609119)) (node (lf 96114251522628260181950494) (lf 1458226) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 942181) (lf 9445881521099734106334)) (node (node (lf 1908903) (lf 9150503881753393463326) (lf 1908903) (lf 1908903)) (lf 13893181575) (lf 110016382146554406048989228) (lf 3178773))))) (node (node (node (node (node (lf 90117) (lf 3326229) (lf 90117) (lf 90117)) (node (lf 1908913) (lf 9298086841542593069086) (lf 1908913) (lf 1908913)) (lf 117661570236550) (lf 139104396091621)) (node (node (lf 43432789811215) (lf 3285391) (lf 43432789811215) (lf 43432789811215)) (node (lf 1089973376620322962) (lf 9298276004821570879540) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 101553901350691461298487368) (lf 9445818464107209818288)) (node (node (lf 810733704834072708) (lf 9150404794865009737744) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12685107379) (lf 9371954901322555981888) (lf 12685107379) (lf 12685107379)) (lf 1843401) (lf 70926621139061)) (node (node (lf 8191075032088930599054) (lf 8264852999531353325596) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691372719) (lf 1933420) (lf 106115691372719) (lf 106115691372719)) (lf 843811) (lf 9408965512754617893054))) (node (node (node (lf 1204359) (lf 3227955) (lf 1204359) (lf 1204359)) (node (lf 15906349229) (lf 7527082325669036064814) (lf 15906349229) (lf 15906349229)) (lf 1679437) (lf 69826438324303)) (node (node (lf 113811198697607) (lf 3449251) (lf 113811198697607) (lf 113811198697607)) (node (lf 103915996881045) (lf 8265060179407863906358) (lf 103915996881045) (lf 103915996881045)) (lf 123709085556937) (lf 16309182643)) (node (node (lf 963857191810515078) (lf 8855364976076177129488) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 68723570860077) (lf 9371954905720602493000) (lf 68723570860077) (lf 68723570860077)) (lf 1728667) (lf 17114816747)) (node (node (lf 53330676293661) (lf 9298167905236374257692) (lf 53330676293661) (lf 53330676293661)) (lf 9371810785588751548590) (lf 15906709733) (lf 70926621089889))) (node (node (node (lf 1171591) (lf 3195205) (lf 1171591) (lf 1171591)) (node (lf 16040452239) (lf 9371864819434403758126) (lf 16040452239) (lf 16040452239)) (lf 61028331806735) (lf 140203773452463)) (node (node (lf 114910844559503) (lf 1080977167783411747) (lf 114910844559503) (lf 114910844559503)) (node (lf 135802505339063) (lf 9371954895824997842998) (lf 135802505339063) (lf 135802505339063)) (lf 1728709) (lf 16443547829)) (node (node (lf 1286173) (lf 927828389891653656) (lf 1286173) (lf 1286173)) (node (lf 103916399665309) (lf 9298276018015710412876) (lf 103916399665309) (lf 103916399665309)) (lf 17114603743) (lf 139104664527069)) (node (node (lf 123708011454623) (lf 7527082316872943042590) (lf 123708011454623) (lf 123708011454623)) (lf 141300197744801) (lf 1958119) (lf 141304224555201))) (node (node (node (lf 13758603409) (lf 3162467) (lf 13758603409) (lf 13758603409)) (node (lf 92484965266054652776169490) (lf 9371765743541136310324) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 62127843434573) (lf 132507192107217)) (node (node (lf 10403111059) (lf 8264852992934283558928) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 7527172407557188288576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1540295950055694358) (lf 113039213249465437307715638)) (node (node (lf 18144022421519) (lf 1080973869248479256) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738356146207) (lf 9372026976508780085344) (lf 35738356146207) (lf 35738356146207)) (lf 141302345490593) (lf 141304358953199)) (node (node (lf 1026919682631049348) (lf 8855301933377975222302) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 11953832472922519257092) (lf 1941739) (lf 3293443)))) (node (node (node (node (lf 90119) (lf 3277079) (lf 90119) (lf 90119)) (node (lf 12550791341) (lf 9298122870339612098590) (lf 12550791341) (lf 12550791341)) (lf 1646665) (lf 132507057627309)) (node (node (lf 81604190059559036492267526) (lf 3195253) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64325524299827) (lf 7600923349557583544374) (lf 64325524299827) (lf 64325524299827)) (lf 101553901350691461298454544) (lf 7986913395)) (node (node (lf 47830836387863) (lf 8265006115321614434320) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819325107) (lf 9298276011418640646208) (lf 12819325107) (lf 12819325107)) (lf 136354475983048) (lf 16712130793)) (node (node (lf 8191210140077751713934) (lf 7896017197248293535772) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200686117039) (lf 2097280) (lf 140200686117039) (lf 140200686117039)) (lf 106994141370981130044981282) (lf 70927023808625))) (node (node (node (lf 1122437) (lf 3506491) (lf 1122437) (lf 1122437)) (node (lf 15906349229) (lf 7084387489496965791790) (lf 15906349229) (lf 15906349229)) (lf 130305886871749) (lf 110621361578709332567638062)) (node (node (lf 927837190414786694) (lf 3383707) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 9002857884217955877012) (lf 9371864823832450269238) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 132506252353737) (lf 13724936103172250681444)) (node (node (lf 7896026205551422750854) (lf 9371954874934276915216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 68723839311901) (lf 8855365009061525962828) (lf 68723839311901) (lf 68723839311901)) (lf 9224371956932425629850) (lf 2072701)) (node (node (lf 53330676293649) (lf 9298275991627431346204) (lf 53330676293649) (lf 53330676293649)) (lf 35738356260913) (lf 15906676933) (lf 116061638510497148659695712))) (node (node (node (lf 1677860873) (lf 3342661) (lf 1677860873) (lf 1677860873)) (node (lf 12953460911) (lf 8855446057362144362542) (lf 12953460911) (lf 12953460911)) (lf 16040730831) (lf 9372026984762366017710)) (node (node (lf 14027071633) (lf 711647907975200784) (lf 14027071633) (lf 14027071633)) (node (lf 135802505322675) (lf 9372062982216054931510) (lf 135802505322675) (lf 135802505322675)) (lf 1810629) (lf 66528440377431)) (node (node (lf 103914654638235) (lf 1134993975837704216) (lf 103914654638235) (lf 103914654638235)) (node (lf 139101174472861) (lf 8855446074954330406990) (lf 139101174472861) (lf 139101174472861)) (lf 17114587343) (lf 9445872513900345000124)) (node (node (lf 123708011454609) (lf 7527091324072197799966) (lf 123708011454609) (lf 123708011454609)) (lf 141300197728417) (lf 16175145191) (lf 9482770506747171700928))) (node (node (node (lf 13758734469) (lf 3309923) (lf 13758734469) (lf 13758734469)) (node (lf 92487031319406406267060242) (lf 9298059832039456702516) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (lf 62128917192783) (lf 141303419363505)) (node (node (lf 14161436819) (lf 7600842263873569800208) (lf 14161436819) (lf 14161436819)) (node (lf 16711622839) (lf 7600977398250670227520) (lf 16711622839) (lf 16711622839)) (lf 1761431) (lf 140204444672183)) (node (node (lf 88521357615255) (lf 1080977167783411736) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216672799) (lf 9372063014101892137072) (lf 69823216672799) (lf 69823216672799)) (lf 17248821457) (lf 141304358887615)) (node (node (lf 12282290311) (lf 8265042151815214858270) (lf 12282290311) (lf 12282290311)) (lf 11953940561512800755716) (lf 2056427) (lf 3162383)))) (node (node (node (node (lf 155659) (lf 3424537) (lf 155659) (lf 155659)) (node (lf 15704899756) (lf 9150666011339979096094) (lf 15704899756) (lf 15704899756)) (lf 1908937) (lf 9298240007368016167116)) (node (node (lf 81605370723245044590043142) (lf 3342709) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 134702591025331) (lf 9150449851752004452406) (lf 134702591025331) (lf 134702591025331)) (lf 132505178595533) (lf 16577896691)) (node (node (lf 84023517438318590189256710) (lf 9371810759746200797200) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824091) (lf 8855355999663247949896) (lf 12550824091) (lf 12550824091)) (lf 2056413) (lf 17249018089)) (node (node (lf 35736342749209) (lf 7896026204447548293148) (lf 35736342749209) (lf 35736342749209)) (lf 140200551866551) (lf 1925351) (lf 70927023743041))) (node (node (node (lf 1613957) (lf 3326269) (lf 1613957) (lf 1613957)) (node (lf 11879702671) (lf 9298023799943902789678) (lf 11879702671) (lf 11879702671)) (lf 14027432133) (lf 132507192058063)) (node (node (lf 44532435656719) (lf 3277185) (lf 44532435656719) (lf 44532435656719)) (node (lf 34638307680279) (lf 8265105215404137693238) (lf 34638307680279) (lf 34638307680279)) (lf 8265082710607389065360) (lf 13724936103172250566708)) (node (node (lf 3959660571) (lf 9298275985030361579536) (lf 3959660571) (lf 3959660571)) (node (lf 95509714830349899919687724) (lf 9298122895628379537484) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 15101304989) (lf 68727329366077)) (node (node (lf 87046201075363972919820304) (lf 7084333437505344225310) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 70922862567457) (lf 15369543845) (lf 116061638510494949099438144))) (node (node (node (lf 13490069641) (lf 3260753) (lf 13490069641) (lf 13490069641)) (node (lf 11879686289) (lf 9372026949020989390894) (lf 11879686289) (lf 11879686289)) (lf 13893197967) (lf 9372022478413690945710)) (node (node (lf 1204243) (lf 5829873768000938803216) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 8265042167208377647162) (lf 105015642742935) (lf 105015642742935)) (lf 1613973) (lf 66528440148023)) (node (node (lf 103914654638229) (lf 1144009971319816216) (lf 103914654638229) (lf 103914654638229)) (node (lf 9298023808194401697948) (lf 9298239990318203011150) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1843297) (lf 2089087)) (node (node (lf 8265006124671624773776) (lf 8855256897381701435422) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9445602264933595545776) (lf 16712081641) (lf 9482761497348356702400))) (node (node (node (lf 112161729937540) (lf 3244397) (lf 112161729937540) (lf 112161729937540)) (node (lf 133603213615283) (lf 8855364995867386429492) (lf 133603213615283) (lf 133603213615283)) (lf 62127843418185) (lf 141303419347153)) (node (node (lf 83417800140907063963435012) (lf 7527082309176361648144) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1116998273120780468) (lf 8855365002464456196160) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 14967038103) (lf 140204310192311)) (node (node (lf 105014166282391) (lf 1080987063388209176) (lf 105014166282391) (lf 105014166282391)) (node (lf 96114251527134608856891422) (lf 1212436) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 9445746397716005126304) (lf 140204310388959)) (node (node (lf 1450151) (lf 7600977379558972555294) (lf 1450151) (lf 1450151)) (lf 1026932878649892996) (lf 62129722466349) (lf 3293455)))) (node (node (node (node (lf 548883) (lf 3211553) (lf 548883) (lf 548883)) (node (lf 12685025453) (lf 9372062969021915398174) (lf 12685025453) (lf 12685025453)) (lf 13893214411) (lf 9298226494919463764140)) (node (node (lf 113809185431687) (lf 3252619) (lf 113809185431687) (lf 113809185431687)) (node (lf 99517816152213) (lf 9298059833138968330294) (lf 99517816152213) (lf 99517816152213)) (lf 114912858284177) (lf 16846348531)) (node (node (lf 84023517546408279781031942) (lf 9371846788543219826704) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738222026797) (lf 8265069196502723313736) (lf 35738222026797) (lf 35738222026797)) (lf 2056415) (lf 16980599027)) (node (node (lf 18143888220177) (lf 9371810766343270563868) (lf 18143888220177) (lf 18143888220177)) (lf 105015642808479) (lf 1876069) (lf 70926889590849))) (node (node (node (lf 1543626759) (lf 3277119) (lf 1543626759) (lf 1543626759)) (node (lf 11745419407) (lf 9371846805035894243374) (lf 11745419407) (lf 11745419407)) (lf 15906480325) (lf 140203773485263)) (node (node (lf 11879456911) (lf 1144016568389681187) (lf 11879456911) (lf 11879456911)) (node (lf 105015777091763) (lf 9371909859828724056118) (lf 105015777091763) (lf 105015777091763)) (lf 1761491) (lf 139104933028021)) (node (node (lf 10671579283) (lf 819741997224149016) (lf 10671579283) (lf 10671579283)) (node (lf 95509714830349899516968988) (lf 9371954907919625748556) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 16980353229) (lf 141304224719085)) (node (node (lf 106113677910173) (lf 9150368773764572102686) (lf 106113677910173) (lf 106113677910173)) (lf 141300197744829) (lf 16040927463) (lf 141304358969585))) (node (node (node (lf 10537279621) (lf 3490139) (lf 10537279621) (lf 10537279621)) (node (lf 16174686353) (lf 7527091336166825705524) (lf 16174686353) (lf 16174686353)) (lf 8781650092566125297806) (lf 70926084202577)) (node (node (lf 10134659219) (lf 8855139796094808195088) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 8855446063959214129210) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1098999269451923604) (lf 113039213253971786519593046)) (node (node (lf 14832345237) (lf 1116992771199516696) (lf 14832345237) (lf 14832345237)) (node (lf 1564735) (lf 9298239994716249522262) (lf 1564735) (lf 1564735)) (lf 12986944728738600452128) (lf 69826975227967)) (node (node (lf 12148121765) (lf 7379562407478526738462) (lf 12148121765) (lf 12148121765)) (lf 9445602263833815416992) (lf 1925227) (lf 3227907))) (node (node (node (lf 17043571204107) (lf 3162479) (lf 17043571204107) (lf 17043571204107)) (node (lf 837769598330101906) (lf 9298167918430513791028) (lf 837769598330101906) (lf 837769598330101906)) (lf 62128917192777) (lf 141303419117745)) (node (node (lf 10182836931262867980292) (lf 7527091316375616405520) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105016045559987) (lf 9298122889031309770816) (lf 105016045559987) (lf 105016045559987)) (lf 2040023) (lf 9150697582724241866934)) (node (node (lf 87421577519247) (lf 1144046255204073496) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115691405495) (lf 1540156) (lf 106115691405495) (lf 106115691405495)) (lf 827427) (lf 9445881521099734106302)) (node (node (lf 1450149) (lf 9298077834343338311710) (lf 1450149) (lf 1450149)) (lf 14430052487) (lf 110016824881924623630434348) (lf 3195157))))) (node (node (node (node (node (lf 155653) (lf 3162391) (lf 155653) (lf 155653)) (node (lf 1515657) (lf 9371873817837565493278) (lf 1515657) (lf 1515657)) (lf 126457663258758) (lf 132507057823949)) (node (node (lf 25840603750411) (lf 3309935) (lf 25840603750411) (lf 25840603750411)) (node (lf 1482805) (lf 8264979114614571089974) (lf 1482805) (lf 1482805)) (lf 101553310987325458780586000) (lf 9445818464106941382832)) (node (node (lf 1237015) (lf 9297978747454954586128) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 9150666030031676768320) (lf 103916399648923) (lf 103916399648923)) (lf 2040033) (lf 141303956300021)) (node (node (lf 8191210140627843104918) (lf 7527055294175667142684) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691372703) (lf 1949806) (lf 106115691372703) (lf 106115691372703)) (lf 942187) (lf 2105473))) (node (node (node (lf 9798992004) (lf 3277107) (lf 9798992004) (lf 9798992004)) (node (lf 1941677) (lf 9371756733043346669614) (lf 1941677) (lf 1941677)) (lf 59928820162629) (lf 110621361578709332567834702)) (node (node (lf 113811198828687) (lf 3187075) (lf 113811198828687) (lf 113811198828687)) (node (lf 134702859460757) (lf 8855355989767643299894) (lf 134702859460757) (lf 134702859460757)) (lf 132505178579145) (lf 9224480056519836713138)) (node (node (lf 963870386419851410) (lf 8855446040869469945872) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 35738221977629) (lf 9298239987019668127816) (lf 35738221977629) (lf 35738221977629)) (lf 2056395) (lf 17114816699)) (node (node (lf 35736342700049) (lf 9150666010240467468316) (lf 35736342700049) (lf 35736342700049)) (lf 9371810785588751483038) (lf 16443580645) (lf 70926621089857))) (node (node (node (lf 11208417415) (lf 3227973) (lf 11208417415) (lf 11208417415)) (node (lf 131404458746023) (lf 8265069182209072152622) (lf 131404458746023) (lf 131404458746023)) (lf 14027448523) (lf 131407143362735)) (node (node (lf 10805715081) (lf 1080977167783411779) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669463) (lf 9150666024534118629430) (lf 135802102669463) (lf 135802102669463)) (lf 2007251) (lf 9298276040563618513076)) (node (node (lf 33537319477269) (lf 963857187447488536) (lf 33537319477269) (lf 33537319477269)) (node (lf 139100906021021) (lf 9372062994310682837068) (lf 139100906021021) (lf 139100906021021)) (lf 14967038159) (lf 139104664527037)) (node (node (lf 106113677893777) (lf 8264952079822667284510) (lf 106113677893777) (lf 106113677893777)) (lf 106115557171361) (lf 16040911015) (lf 141303956250849))) (node (node (node (lf 13758734481) (lf 3195235) (lf 13758734481) (lf 13758734481)) (node (lf 92487031319406406334308386) (lf 9298023803242437673012) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 44535523155985) (lf 132507192107185)) (node (node (lf 12013723795) (lf 8855148803294062952464) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 8265042170506912530496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1761491) (lf 140204444672243)) (node (node (lf 34636831121431) (lf 1080976068271767576) (lf 34636831121431) (lf 34636831121431)) (node (lf 34638576148511) (lf 9298276029010826690656) (lf 34638576148511) (lf 34638576148511)) (lf 15101305041) (lf 141304358953183)) (node (node (lf 12282355879) (lf 9150449838557864919070) (lf 12282355879) (lf 12282355879)) (lf 97926681079912863791333380) (lf 16846282987) (lf 3318163)))) (node (node (node (node (lf 155655) (lf 3293463) (lf 155655) (lf 155655)) (node (lf 15772115119) (lf 8855446048566051340318) (lf 15772115119) (lf 15772115119)) (lf 14027399365) (lf 139104127590605)) (node (node (lf 81605370651179753903570950) (lf 3228021) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 64324987412501) (lf 7896071254737473241142) (lf 64324987412501) (lf 64324987412501)) (lf 101553901350691461164236816) (lf 7852679219)) (node (node (lf 47832447000599) (lf 8855301925681393827856) (lf 47832447000599) (lf 47832447000599)) (node (lf 138001528610995) (lf 9372062987713613070400) (lf 138001528610995) (lf 138001528610995)) (lf 104576584825608356753915930) (lf 16712130745)) (node (node (lf 1318945) (lf 9150395794262824747036) (lf 1318945) (lf 1318945)) (lf 140200686117023) (lf 1892581) (lf 70927023808609))) (node (node (node (lf 10000343173) (lf 3178813) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 7600923345159537033262) (lf 1433647) (lf 1433647)) (lf 13758980293) (lf 110621361578709332299202606)) (node (node (lf 927837191354318991) (lf 3178881) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 9002857885867424645268) (lf 8265069186607118663734) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 123709085524113) (lf 112434676557187077582389300)) (node (node (lf 18143619768341) (lf 9150666003643397701648) (lf 18143619768341) (lf 18143619768341)) (node (lf 68723570810925) (lf 9150512914241415659596) (lf 68723570810925) (lf 68723570810925)) (lf 1843421) (lf 70926889558125)) (node (node (lf 87045020344130017658339344) (lf 8264916051025648255006) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356260897) (lf 15906676901) (lf 116061638510497148659695680))) (node (node (node (lf 9731907719) (lf 3178833) (lf 9731907719) (lf 9731907719)) (node (lf 11879702673) (lf 9371954891426951331886) (lf 11879702673) (lf 11879702673)) (lf 14027448463) (lf 8855513644349823500462)) (node (node (lf 14027202705) (lf 864770297587499024) (lf 14027202705) (lf 14027202705)) (node (lf 100617327796375) (lf 9372080996614564446262) (lf 100617327796375) (lf 100617327796375)) (lf 2007261) (lf 69827109511271)) (node (node (lf 10537361557) (lf 1144001175226662936) (lf 10537361557) (lf 10537361557)) (node (lf 139100905971869) (lf 9150593980134220103758) (lf 139100905971869) (lf 139100905971869)) (lf 14966972575) (lf 9445872513899808129212)) (node (node (lf 864779649745649808) (lf 7600878300367170224158) (lf 864779649745649808) (lf 864779649745649808)) (lf 141300197695649) (lf 16712016103) (lf 9482770506747171569856))) (node (node (node (lf 13758734493) (lf 3342691) (lf 13758734493) (lf 13758734493)) (node (lf 102816619602099) (lf 8265060178308352278580) (lf 102816619602099) (lf 102816619602099)) (lf 53331750412305) (lf 132507191877809)) (node (node (lf 7748434236364146507923) (lf 8264925050528321617936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526453) (lf 8265060184905422045248) (lf 12953526453) (lf 12953526453)) (lf 16577650899) (lf 140204310421687)) (node (node (lf 88521357615247) (lf 1135020364117164056) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216607263) (lf 9372081028500401651824) (lf 69823216607263) (lf 69823216607263)) (lf 15101206689) (lf 140204578889967)) (node (node (lf 15503646887) (lf 8855337962174994251806) (lf 15503646887) (lf 15503646887)) (lf 13490495621) (lf 1925323) (lf 3211535)))) (node (node (node (node (lf 286731) (lf 3375389) (lf 286731) (lf 286731)) (node (lf 15704998060) (lf 9298239963929923944478) (lf 15704998060) (lf 15704998060)) (lf 1646729) (lf 9298240007368016167084)) (node (node (lf 81605370723245044522893318) (lf 3162487) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 103915996995749) (lf 9298023804341949300790) (lf 103915996995749) (lf 103915996995749)) (lf 114912858316945) (lf 16846332147)) (node (node (lf 84023517546408279848181778) (lf 7527172381168909221904) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 16845856947) (lf 9150503904843137646664) (lf 16845856947) (lf 16845856947)) (lf 1810587) (lf 17249018041)) (node (node (lf 53328528793625) (lf 9150404801462079504412) (lf 53328528793625) (lf 53328528793625)) (lf 105015911243935) (lf 1990887) (lf 70927023611969))) (node (node (node (lf 11074183301) (lf 3162431) (lf 11074183301) (lf 11074183301)) (node (lf 16040468655) (lf 9371810776238875213870) (lf 16040468655) (lf 16040468655)) (lf 14832771277) (lf 140203907735759)) (node (node (lf 10035389090458612408328) (lf 1144009971319816227) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 65425170161715) (lf 8855401025763917086774) (lf 65425170161715) (lf 65425170161715)) (lf 8855378520966094717072) (lf 16980549875)) (node (node (lf 10671595675) (lf 711654505045000216) (lf 10671595675) (lf 10671595675)) (node (lf 95509714830349899919687708) (lf 9371909871923351961676) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 1810637) (lf 141304224768189)) (node (node (lf 87046201075363972919787536) (lf 7527055295275178770462) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 106115691421881) (lf 9003074085041038983332) (lf 141304359002353))) (node (node (node (lf 900799099506311300) (lf 3293521) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16174686381) (lf 9372062977818008420398) (lf 16174686381) (lf 16174686381)) (lf 16040845519) (lf 1974385)) (node (node (lf 1543675923) (lf 7084252365015470014480) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322663) (lf 8855355991966666555450) (lf 135802505322663) (lf 135802505322663)) (lf 2007189) (lf 69826975260759)) (node (node (lf 12684894365) (lf 1008905279020367896) (lf 12684894365) (lf 12684894365)) (node (lf 9298023808194401632412) (lf 9372026966613175435342) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 70925010329681) (lf 70927023792239)) (node (node (lf 1008911880453079184) (lf 9150404802561591132190) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 9445602264933595545760) (lf 16175145161) (lf 3162371))) (node (node (node (lf 112161730035856) (lf 3260781) (lf 112161730035856) (lf 112161730035856)) (node (lf 102816619585683) (lf 9298086853637220974644) (lf 102816619585683) (lf 102816619585683)) (lf 44535388905489) (lf 141303419347121)) (node (node (lf 10182728842672787832836) (lf 8264952072126085890064) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1531963) (lf 9150512907644345892928) (lf 1531963) (lf 1531963)) (lf 16577650839) (lf 9372063017957968363734)) (node (node (lf 122606352326807) (lf 1117015860944044056) (lf 122606352326807) (lf 122606352326807)) (node (lf 96114251527134608856825886) (lf 1228822) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 843877) (lf 140204310388927)) (node (node (lf 1515687) (lf 8265060166213724373022) (lf 1515687) (lf 1515687)) (lf 14430101705) (lf 110016824881924623630630988) (lf 3326223)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244321) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450157) (lf 8264952087519248678956) (lf 1450157) (lf 1450157)) (lf 15772262603) (lf 9298240007367613317292)) (node (node (lf 96217938927759) (lf 3277175) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702322573477) (lf 9371846809433940754486) (lf 134702322573477) (lf 134702322573477)) (lf 132506252353743) (lf 16577880275)) (node (node (lf 100615985488019) (lf 8265060158517142978576) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738222026781) (lf 8855446071655795523656) (lf 35738222026781) (lf 35738222026781)) (lf 1826971) (lf 16980599019)) (node (node (lf 35736342732825) (lf 8855355975473992138780) (lf 35736342732825) (lf 35736342732825)) (lf 140200551833775) (lf 7852630117) (lf 70926889525345))) (node (node (node (lf 10134560903) (lf 3326271) (lf 10134560903) (lf 10134560903)) (node (lf 16040452263) (lf 8265060175009817395246) (lf 16040452263) (lf 16040452263)) (lf 15906611405) (lf 140203773485231)) (node (node (lf 14026940559) (lf 918844280247222307) (lf 14026940559) (lf 14026940559)) (node (lf 101717107957911) (lf 8855446061760190873654) (lf 101717107957911) (lf 101717107957911)) (lf 1990867) (lf 16712114357)) (node (node (lf 12550660251) (lf 864777994168942616) (lf 12550660251) (lf 12550660251)) (node (lf 106115557187757) (lf 9150666036628746534988) (lf 106115557187757) (lf 106115557187757)) (lf 14832738461) (lf 141304224719037)) (node (node (lf 123705863954589) (lf 9297942726354516951070) (lf 123705863954589) (lf 123705863954589)) (lf 106115691389089) (lf 16577798375) (lf 141304358904033))) (node (node (node (lf 11611021445) (lf 3318163) (lf 11611021445) (lf 11611021445)) (node (lf 1466419) (lf 7896026217641687826484) (lf 1466419) (lf 1466419)) (lf 1712209) (lf 70926084186193)) (node (node (lf 10403094675) (lf 6715326490739862650896) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 9150593969139103825978) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1761367) (lf 113039213253971786519593014)) (node (node (lf 14832607389) (lf 1080969471201902616) (lf 14832607389) (lf 14832607389)) (node (lf 35738356244535) (lf 9372026971011221946454) (lf 35738356244535) (lf 35738356244535)) (lf 15101321425) (lf 141304358985975)) (node (node (lf 15369347237) (lf 7600923336363444011038) (lf 15369347237) (lf 15369347237)) (lf 565315) (lf 7449976939) (lf 3252619))) (node (node (node (lf 25839664226315) (lf 3211631) (lf 25839664226315) (lf 25839664226315)) (node (lf 1089973376620331187) (lf 9371954894725486215220) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 53331750363153) (lf 9445818464107210014928)) (node (node (lf 10537312403) (lf 7600878292670588829712) (lf 10537312403) (lf 10537312403)) (node (lf 12819341499) (lf 9371909865326282195008) (lf 12819341499) (lf 12819341499)) (lf 15101255881) (lf 9372063017957162926262)) (node (node (lf 105014032031887) (lf 1135043453861691416) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115691405487) (lf 1556542) (lf 106115691405487) (lf 106115691405487)) (lf 876647) (lf 9445881521099733975230)) (node (node (lf 1515685) (lf 9371864810638310735902) (lf 1515685) (lf 1515685)) (lf 14430101639) (lf 110016824868412175078228012) (lf 3227925))))) (node (node (node (node (node (lf 286725) (lf 3211543) (lf 286725) (lf 286725)) (node (lf 1908921) (lf 8265105202209998159902) (lf 1908921) (lf 1908921)) (lf 126458200129670) (lf 132507057823917)) (node (node (lf 43432789794827) (lf 3342703) (lf 43432789794827) (lf 43432789794827)) (node (lf 64325255864371) (lf 8855274924974350483510) (lf 64325255864371) (lf 64325255864371)) (lf 101553901283135817486237712) (lf 9445818463007429755056)) (node (node (lf 47830433718291) (lf 9371765723749927010320) (lf 47830433718291) (lf 47830433718291)) (node (lf 12685107355) (lf 9298239982621621616704) (lf 12685107355) (lf 12685107355)) (lf 2040009) (lf 16712130805)) (node (node (lf 8191210140627843104910) (lf 8855220867485170778140) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200686117047) (lf 1998964) (lf 140200686117047) (lf 140200686117047)) (lf 876579) (lf 70927023841393))) (node (node (node (lf 1089541) (lf 3309875) (lf 1089541) (lf 1089541)) (node (lf 15906250925) (lf 7896026214343152943150) (lf 15906250925) (lf 15906250925)) (lf 59929625468997) (lf 110621361578709332567834670)) (node (node (lf 783713206245908614) (lf 3219847) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9002857885867424759956) (lf 9150503894947532996662) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 114912724066449) (lf 2007157)) (node (node (lf 963870385950048390) (lf 9150593946049359642640) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738221912093) (lf 9372026963314640552008) (lf 35738221912093) (lf 35738221912093)) (lf 1663131) (lf 16846315707)) (node (node (lf 53328528744465) (lf 9298239962830412316700) (lf 53328528744465) (lf 53328528744465)) (lf 9371810785588483047582) (lf 15638241477) (lf 70926620958785))) (node (node (node (lf 1237127) (lf 3260741) (lf 1237127) (lf 1237127)) (node (lf 8781505959783715618958) (lf 8855364992568851546158) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 131405666967755) (lf 140203773255855)) (node (node (lf 14026940553) (lf 1135039055815114787) (lf 14026940553) (lf 14026940553)) (node (lf 105015642841255) (lf 9298239977124063477814) (lf 105015642841255) (lf 105015642841255)) (lf 1728661) (lf 2023543)) (node (node (lf 85837127663781805736280084) (lf 1008893184392282136) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139101174472885) (lf 9372081008709192351820) (lf 139101174472885) (lf 139101174472885)) (lf 17114587351) (lf 9445872513900345131228)) (node (node (lf 123705863938193) (lf 9297969747952281223198) (lf 123705863938193) (lf 123705863938193)) (lf 106115557105825) (lf 2023655) (lf 141303419248833))) (node (node (node (lf 11611119749) (lf 3228003) (lf 11611119749) (lf 11611119749)) (node (lf 92487031301390908245950482) (lf 9371810779537410097204) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 53331750412361) (lf 141303419363561)) (node (node (lf 14161207443) (lf 9297870661063897497616) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 8855337980866691924032) (lf 12416639157) (lf 12416639157)) (lf 1827031) (lf 140204444672231)) (node (node (lf 34636831121423) (lf 1135019264605519896) (lf 34636831121423) (lf 34636831121423)) (node (lf 69823216705591) (lf 9372063005305799114848) (lf 69823216705591) (lf 69823216705591)) (lf 17248821469) (lf 141304358953151)) (node (node (lf 11745419399) (lf 9298023791147809767454) (lf 11745419399) (lf 11745419399)) (lf 11953940559313576148996) (lf 16040943819) (lf 3326211)))) (node (node (node (node (lf 286727) (lf 3326231) (lf 286727) (lf 286727)) (node (lf 12483674284) (lf 9298167906335885885470) (lf 12483674284) (lf 12483674284)) (lf 1646789) (lf 139104127590573)) (node (node (lf 81605370723237347941498886) (lf 3277173) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 64325524299797) (lf 8265006136212335362102) (lf 64325524299797) (lf 64325524299797)) (lf 114912858317001) (lf 8255365235)) (node (node (lf 47832447049751) (lf 9150449830861283524624) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325083) (lf 9372081002112122585152) (lf 12819325083) (lf 12819325083)) (lf 1827037) (lf 17249018101)) (node (node (lf 53328528793629) (lf 9371756723147742019612) (lf 53328528793629) (lf 53328528793629)) (lf 105015911309487) (lf 1925349) (lf 70927023808577))) (node (node (node (lf 1220741) (lf 3195197) (lf 1220741) (lf 1220741)) (node (lf 61027123585039) (lf 8265006131814288850990) (lf 61027123585039) (lf 61027123585039)) (lf 15906480331) (lf 110621361574202983892762670)) (node (node (lf 927837191354310790) (lf 3211649) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1499191) (lf 8855364996966898057270) (lf 1499191) (lf 1499191)) (lf 132505178546321) (lf 13724918087124272316468)) (node (node (lf 10330428900450345598984) (lf 9298239956233342550032) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723570745373) (lf 9298086866831360507980) (lf 68723570745373) (lf 68723570745373)) (lf 15101305037) (lf 70926889558077)) (node (node (lf 87046200935750735069642768) (lf 9297933719155262193694) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 70922862583869) (lf 16443547845) (lf 116061638510497148659564608))) (node (node (node (lf 13490004103) (lf 3211601) (lf 13490004103) (lf 13490004103)) (node (lf 16174686383) (lf 9150666020136072118318) (lf 16174686383) (lf 16174686383)) (lf 131405666967695) (lf 9372026984762365821102)) (node (node (lf 114910844690577) (lf 918813493921251344) (lf 114910844690577) (lf 114910844690577)) (node (lf 135801968418983) (lf 8265006138411358617658) (lf 135801968418983) (lf 135801968418983)) (lf 1810581) (lf 69827109511255)) (node (node (lf 12684861595) (lf 918829986595848216) (lf 12684861595) (lf 12684861595)) (node (lf 7084401006900703232156) (lf 9298167932724164952142) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 17114587295) (lf 9335178535360133824700)) (node (node (lf 1008894837821505680) (lf 7896026205547059920926) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 141300197630113) (lf 16175145189) (lf 9482770506746634698944))) (node (node (node (lf 94568470151300) (lf 3178861) (lf 94568470151300) (lf 94568470151300)) (node (lf 100617462112403) (lf 9298077846437966217268) (lf 100617462112403) (lf 100617462112403)) (lf 62127843434513) (lf 141303419347177)) (node (node (lf 1220629) (lf 8855220860888101011472) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 8855355995265201438784) (lf 16711622837) (lf 16711622837)) (lf 14430134423) (lf 135805995245751)) (node (node (lf 105014166282395) (lf 1144027563506122776) (lf 105014166282395) (lf 105014166282395)) (node (lf 96111964126363120197550110) (lf 9372081032898448162936) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 17248821409) (lf 140204578889919)) (node (node (lf 1035927981531652230) (lf 9298059819944828796958) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 15369609413) (lf 1941613) (lf 3244303)))) (node (node (node (node (lf 548875) (lf 3391773) (lf 548875) (lf 548875)) (node (lf 15704998062) (lf 9372026940224896368670) (lf 15704998062) (lf 15704998062)) (lf 14027399365) (lf 8855504637150434525356)) (node (node (lf 87420906365063) (lf 3211639) (lf 87420906365063) (lf 87420906365063)) (node (lf 103915996995733) (lf 9371810780636921724982) (lf 103915996995733) (lf 103915996995733)) (lf 123709085573321) (lf 16443662547)) (node (node (lf 84023517546404981246148614) (lf 7600959357463881646096) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9224227824150620029082) (lf 9298077857433082495048) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1827027) (lf 9445854497302812360888)) (node (node (lf 35736342749201) (lf 7600923335263932383260) (lf 35736342749201) (lf 35736342749201)) (lf 140200551866543) (lf 1990891) (lf 70926889590897))) (node (node (node (lf 13221666949) (lf 3211583) (lf 13221666949) (lf 13221666949)) (node (lf 131404458762415) (lf 7527172397661583638574) (lf 131404458762415) (lf 131404458762415)) (lf 15906513101) (lf 140203907735727)) (node (node (lf 9731956873) (lf 1144009971319988270) (lf 9731956873) (lf 9731956873)) (node (lf 65424633258007) (lf 9150548930943806783542) (lf 65424633258007) (lf 65424633258007)) (lf 8855446076609906933904) (lf 139104664576181)) (node (node (lf 10537361555) (lf 864776894657298456) (lf 10537361555) (lf 10537361555)) (node (lf 95509714830349899919622172) (lf 8855446073854818779212) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 2072797) (lf 139105067245805)) (node (node (lf 87046201075363972785569808) (lf 8264925058224903012382) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (lf 106115691421873) (lf 1892455) (lf 141304359002337))) (node (node (node (lf 1812062219) (lf 3359063) (lf 1812062219) (lf 1812062219)) (node (lf 12953460881) (lf 9372080992216517935150) (lf 12953460881) (lf 12953460881)) (lf 14966972559) (lf 70926084202605)) (node (node (lf 3422724115) (lf 7526974222785304559632) (lf 3422724115) (lf 3422724115)) (node (lf 135802505322647) (lf 8265069188806141919290) (lf 135802505322647) (lf 135802505322647)) (lf 16443482309) (lf 65428660084791)) (node (node (lf 14832378013) (lf 918834384642424856) (lf 14832378013) (lf 14832378013)) (node (lf 9298010295745849426076) (lf 9298276019115222040654) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 70925010313297) (lf 70927023792191)) (node (node (lf 1008911880453062800) (lf 9297978755151535980574) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 9445602264933595480224) (lf 16712016073) (lf 3187075))) (node (node (node (lf 112161730035844) (lf 3309933) (lf 112161730035844) (lf 112161730035844)) (node (lf 133603213631667) (lf 8855446060660679245876) (lf 133603213631667) (lf 133603213631667)) (lf 62128917192781) (lf 132507057660081)) (node (node (lf 10182836931263069331474) (lf 8855247882485865283600) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 34638710399027) (lf 9298086860234290741312) (lf 34638710399027) (lf 34638710399027)) (lf 1843415) (lf 9372063017957968363702)) (node (node (lf 105014166282383) (lf 1117024657037197336) (lf 105014166282383) (lf 105014166282383)) (node (lf 96114251527134608588390430) (lf 1310752) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 876645) (lf 140204310257855)) (node (node (lf 1368201) (lf 8855355976573503766558) (lf 1368201) (lf 1368201)) (lf 15503843529) (lf 110016824881924623630630956) (lf 3440913)))) (node (node (node (node (lf 1106053) (lf 3162419) (lf 1106053) (lf 1106053)) (node (lf 1417381) (lf 7600878308063751618604) (lf 1417381) (lf 1417381)) (lf 15772278987) (lf 1957999)) (node (node (lf 113810124972175) (lf 3309943) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702322573461) (lf 7600977392753112088630) (lf 134702322573461) (lf 134702322573461)) (lf 123709085573265) (lf 16577880243)) (node (node (lf 100615985488007) (lf 8855355968876922372112) (lf 100615985488007) (lf 100615985488007)) (node (lf 68723839311931) (lf 9150593976835685220424) (lf 68723839311931) (lf 68723839311931)) (lf 1728715) (lf 16980598971)) (node (node (lf 53328528777241) (lf 8855364982673246896156) (lf 53328528777241) (lf 53328528777241)) (lf 140200551833759) (lf 7315693637) (lf 70926889525313))) (node (node (node (lf 1122439) (lf 3350935) (lf 1122439) (lf 1122439)) (node (lf 12819226767) (lf 8855355985369596788782) (lf 12819226767) (lf 12819226767)) (lf 8707854109071898132676) (lf 131407411798191)) (node (node (lf 97317584773263) (lf 1008918473160097827) (lf 97317584773263) (lf 97317584773263)) (node (lf 135802102669491) (lf 9150593966940080570422) (lf 135802102669491) (lf 135802102669491)) (lf 1728659) (lf 16980549861)) (node (node (lf 12550627475) (lf 900806791724777496) (lf 12550627475) (lf 12550627475)) (node (lf 106115557187741) (lf 9298239989218691383372) (lf 106115557187741) (lf 106115557187741)) (lf 16980353181) (lf 141304224653533)) (node (node (lf 106113677910161) (lf 9371729702649489375262) (lf 106113677910161) (lf 106113677910161)) (lf 141300197744825) (lf 1908967) (lf 141304358904001))) (node (node (node (lf 13758505093) (lf 3375457) (lf 13758505093) (lf 13758505093)) (node (lf 32439284441139) (lf 8264961099116549947444) (lf 32439284441139) (lf 32439284441139)) (lf 44535523156041) (lf 132507192107241)) (node (node (lf 12013707411) (lf 7084261372214724771856) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 9371954898024021098554) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 65426781003799) (lf 113039213253971786519461942)) (node (node (lf 8117414157133615939732) (lf 1135012667535654936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738356244527) (lf 9150666047623862812768) (lf 35738356244527) (lf 35738356244527)) (lf 17248821471) (lf 141304358985967)) (node (node (lf 12148056197) (lf 7896071241543333707806) (lf 12148056197) (lf 12148056197)) (lf 1613893) (lf 16040960235) (lf 3260675))) (node (node (node (lf 25839664226311) (lf 3244399) (lf 25839664226311) (lf 25839664226311)) (node (lf 1089971177462849682) (lf 9298239976024551850036) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 62127843385361) (lf 9445818464107210014896)) (node (node (lf 12147990677) (lf 7896026197850478526480) (lf 12147990677) (lf 12147990677)) (node (lf 105016045559963) (lf 8855446067257749012544) (lf 105016045559963) (lf 105016045559963)) (lf 16711950551) (lf 9372058511608756486326)) (node (node (lf 105014031999119) (lf 1144050653250650136) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691405471) (lf 1605700) (lf 106115691405471) (lf 106115691405471)) (lf 942183) (lf 9445881521099197104318)) (node (node (lf 1515697) (lf 8265069173412979130398) (lf 1515697) (lf 1515697)) (lf 15503843463) (lf 110016824881924623227781164) (lf 3277077))))))
set_option maxRecDepth 524288 in
private def p529290 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dc264ac6ab1927211c441888e9923037c5bc46838dfe21ba33ec683040619f2647c2670dff1f5c40f469f8d3e1bfa646c8290d5a322e3f4889282df05bc5bb4c898b8619842ef864a990f2254642c8a51081208e44d8822990705a41bc87f11903220c41d4c7f8fc221d263ec30b050131ee600889698eb1ccc2ce868d18e931e60a98b7698d7000c000844318d5178e17a85e3044a085214bc0df0d3e0a5c13f4c778e6631d614586b098e7008c6228455081131c6120821298df05a45be4c6d82c604425e0c043178131ae0b4822f012931a617a8c67842a31961108b7a98c7010c5b84c61914a201262fc04308b2102262ec0b916e1316e2d083e098b32e141208b7c972f19642ee86248e8302c40138219172d088e2f187410446185262bc60b0c02084a121c243043217a41094c55845a17a43264bc58e5a1ccc5c58b7b02a62f12629c5e90c91314632e848292d3118c4b44c4f8e461c9410b44d389a62dfa5efcbdf10c530962e384e918491f3e3e78b8a989b1f445c54c4b817205440384c49836a2014452881890a7220c4294c4784862dc2622c0e101ba14aa621c809113620e2331c6631705310617a8243181930fe45287ea987b1c842cc476b8ed62df261dc5ab170530e620784eb080d30de5bd829716f110862168420986b128406847f38fe621744424c338d3e2de2618c669170130be2fc85f504321cac1ac4bfb81be2fea37fc2cb0dfd307e344868d183d30b63f78c2b91362022407c7e9101d307e60f8b8698531bfc5c44c2791121ac2612c40f080d308e2d385b3041130864528888978f08845e3440d88862e04219840d07e5307e2d78598983b1a2c3584c1b96f2037c14b8c1985f60a025fac5c117e9303e6078b84982f12845c04c158d16194c32687530ed619545c587030e5e1b6c3d68575064a1ab2609c30b181930462cb8216981f0bd4606c5e9042d302e345859d18131f64432858a980f032c2198070980b01241044c03900e3006453882097ff13742078400901b037c14b82fb04f51f963f2880c81ff03fc5b94bfd8bc62f225fdc69f05052fe62f1830b04292fde3f287f297eb1dd43294bf385ee09925f8c023055e0ae45f7c27f0d3e2e225f2c2b902352f8e45387ec808f011c5ba457b97ca2dd22bcc57b0af20d641aa828505ea0bec5f1473986021ce41aa4bed817205dc0ea4beb8bc6089410940f781aa04b407b4be987862dda384c70917112f9e2ef86610c292f960208b7097c709a45bc47e78fd21f9a5f0c25517b12f7e452884c95eb2f7c57a8b4d0f4a2bc257ac7a30f522bd25efcb5116961e9c5794bdd84f62de25edc0d501f50e9e1d38b7c808b01145ba4bd98bc6084a2b7c56f16ed245e48b847f09022c6a48bc92108f6245a5ebc7150ade0f343e84bd58f9e14243e5430396f20c0c5bd4bd38b822efa5e8c01f087601ca5e7c293053a08225e6c3af0e5e0cca5e5c40b088213740218402979308fc18582168233010c22681191712171c2748408978f0bf41074bc58ae20f2c0eb4bc396f22f0606f80248ce719cc5c14bbf8d3e16625dec759075e0dda5ddc42300e52ee634985a90b312ed61ee802707cd25c62cd859f12b316640d4c5e3170504660d48118928b00a41f341a9889a010c5ba82b705722de45be830b047e06a410b41198086113408c81a98b261044202411996ea2ed45be8971170a1d6c4a281190b72010c2268bb712b208b4208840303520ddc41c87dd11321b8c3458b8709ee2ed45be8119008611345db8971170a2ee40608b77025a13545b941a9808611345ba8945176a25641168411080a1654201823b16fa25c45c2875b02322edc3638bbb16ee04b40d483b1075a2dcc5c58b7b09ce15ac5dc809d142227443c182e50e4a037c14b82809777010c2268b75176a2564116841116fa04645db8971170a03042b68bb98eb616e425b84b30caa2ee410a82f506f220e441d87dd0fc2226444086e30b0a189a5dcc4230caa16e410c860b17061774313887b10fe1f5c3ee886f113217e42bc86e29723088c5bd400b8016004c08d4971889a2ec42e182430bd22e6c257864c928b2dd45da8b7d023225145c282430bd225665dc8216928b2dd4021844d176e045440687e5113e20243ee887f10722df4363861f0b721d6c37186df0b0a1a2434586910e022e1c5bc894509ce1044202859317220ddc31383a90caa1e945c5856b0fa21f4c38c8782928b10244a2897112b216342e4854f05c61e0c14987190d892ede26e8bb6977311340218b9b015e030409e81850a922ede2088402976b08fc05e8b9a8dc30a240794119889a010c0b08165015203045bb4115822a003408c46df8dbe15fc3704bb397061d045bd4037806e2dca5d8c04308b2170c2024baf8b6e16e45c28459008610125d6c5790b0a17f2095c2c901ca04aa5d5c68b01a6039406d8b7916e6076414682b504cd2ea62cb8214974f177432c8b8c974b08b41094ba385160a3c5d0cb7916e6037c01780248de30a14145828f16f22dcc34f80df0b321bc413f4b9f860e08525cec40b081a0f9c5bf4b9b808611340554b9987ba0f825cbc15100dd2e561d6816706e92e4e17a82f716f20b440728282972308b410b80ab015e030409e8184971f02c405e80cb16e22ddc117809382ce0246048800b01252e362cf84250be9) (ReplayFast.packedGroup 6 0xe045be45238b9e1afc30185b48a2f0cac358412788d61184589407d89f2163400f840900fa145c019850716fe166c1ee802708160f9c42287dd10e621043eb887b103e174401881270b6a1afc24c85030442148a37dc6f51711148e5c18b850432166c5bd85230c1e2e2a291cb7b0b22163c2c6802f16e600c401587d30a4609445c486fb055e0ba410481e505b20b3c10b8b7516f20bd406a81d90512098a307c5dd0cae1cc42fb449989323262291cb850b721b1c5c185dd08821f4c3e487530a9618bc11682170e4a0e043c143258df62e2203ec5170066141c5bf859b07ba009c20583e7108e1f8444785910b1a007c3e8850300fa191c31c86f517120c945c185a90456183c5c38b7b0f921a2c5d18b8b0e061aba192c7d100fa18e432380330ba2140c28b806700d60174017850716fe166c1ee802708160f9c42287dd106216445b98031004217bc2da86bf0d8608843e48b7b064a2e2a03ec0330ba21f4428b806700d600bc5bf8b730062049c5c185b500fa1b0c2258b81084a26144a780f11445049e112851680ff145429184da80fb145c63280330ba200c42f785b500561f4426284cd0d861afc28184410a2e019c035805d043200bc2838b7f0b360f74013840b07ce21143ee88731062210c3ec884f10821f5c40f87d50b222dcc010801f064a2e2c2258b81084a114422a845916e21d7c32a86350cd6121c2fc87cd00fa02cc03f858719aa00745bb8b7501ae0f340938cd916f11d7e2c7858d005e2dcc32587630ebe2e242958c0d05ea0c4c5bc81d901ae1a441bfc28904d10c963988503064a23e45378a7b150611e43d18b81093229fa192c785063208641448b7904fe0a0417a89a3028a03c41928b7712be073c128837f05d20f4a4d1c9a313561e9c19b47d18b1a338228bc58d003e1f4428b848f19d133761408b788a2f1f44034805f0a6a00cc017850716fe166c1ee802708160f9c42387e1111e1ffc42087d7106a17442c7858d003e33a41fa8503083610fc2d486050c1a2e1c26d85170a42084c2cd85910b1a00bc5b980310056009c010801f19ba1bd43e48b8917161a2c38186af050a0a345d18b7916f609fc1ac81e504960ba41044cdd8c8e337422d80a50246073c5ba8b7701aa04b407a80f9028a0a141ab4ceb8d22162a324cb850c922e2a674c4f908111f463e8858d09f2338600f8408872b0e545be4cdf824e2dd266ec2f5045a16442c68753072e2df43c1877f0df61f4c15783a906e11f462c7821505ea00ac01985d107ea33741168b7f0b360f74013840b07ce211c3f0888f10861f6442788410fae20d42c8858d005e00c4010801f0a0e140c67087d10ea6152c392839716fa1e0c37d82af06f20dc40b083a902462dd40b4816516e22ddc05081d48fa300ac0188033005e102c2e88b7f0b360f7401383e710821f5c42187d9109e211c3f0888f19ba0fd42c782150a0e140c6708b85088208b443d85910b1a1bd45c485b90fa2195412784990c5a1a04342875b0c061f341bec37d16f91f4601983f50a0e16442c686f51712140c2c7821516fe166c1ee802708160f9c42387e1111e007c66f87c90fa21cac35f8341170e2dec3458ce797461ac266fc03308162dfc2cd83dd004e0f9c42187d9109e211c3f0888f07ea141c2c8858d0dea2e242208b8b19be33962088b8099c311042c8858d16fe191c11a823d048218e437a8209171233845c58cdf19c7112c5c04ce18f921f4429b86bf0e3e0d0417682e909b63314291831699bf166c66f8b830b5218645c3872b0d161c0c3554cdf8cba10945a084830f1a2cf266ec58f0425336e15e8cd9859a08221abc35716f51dbe5c4876f16f9335e5bb815516f5335606a803b0039334e25f8c4509b53346013802900ee05645b94ccf8a96151c20045ab806616ac1f9461d8c3a1444208845a8c3b136c208851f08b5186630e858f0c313336010806e999709b416d4cc9855e0acc6488bee80830104012427b859209ea37ec5930b92091c12482148df3164c2cb86f48cd31be42ca86fc8c9319a43244cc7889a10122e3c5c71711327e0b0815103a2073c1e180b9193e2df25f7c2b305722fbc5bc4cc5897e1a8c13f41258a9e151c0924cc38836152c29545638d321b12216c03300e2074c21685630a55330609c82168c67175424c86810c6218cc2cc4cbf824a2dd25afcb5f167a1e9c59b4b5f8f4a1ea459c49a993522dac3ca8b5e93531e9c3c78b62934b26a43c789a4997b05840568b71197a23bc0448922997b020c0408a46824b0494011812899770bd410a4cb9866632de40f88a5105931b601d8c6c996b08fc5b84b1d8f121e1c58e4cb396de2d9c3ce8b6a87b709441ed4cb186fe2df25e5cbcb16e132be12b83da995b03a4075852a99571a642cc4ca98fd220a21ddc3bb16f91dae3b58b84994f1bfc420488d90e61f7444686b0994b21cc651c89b111932862168b7e8feb1fa43fa46678cce2e12613cc930d5d1fc640f87d7184d0c263f087f0860f0c24183852a993f05a45b84c4198822dc264ec64917093086610881e99371f7444686aa98fb207c3eb88890d5d037e06f829f18f9326612a8680854b1c1434982a50e7a1b120a9c3cb02a607425e0cbc116f1010e5b880430049325e2e18b84901b0abc15c82b716fa20345bc4c8f909a0a1464740a98152)) (q (ReplayFast.packedGroup 6 0x2df24a3ccb516f908961128b828bd317a45c24119820a2dc408c8b80928330ec5bf4037806e2dfa2d7cb870b5e2dfa269c4d316e51bd65c48b9316e913a62c9841f0a561c8c27486f4927f2fac5c144bd9956166425e84da91eb00cc5bf859f003e2e8c479c7331839235e17481d49007321440240b98bd202e23f4c01f0b7e101a208c41109711f8645f80f48fbb0354096844b117e03e22e1c0d502ca04b40884539803e16fc20244eb803e170c204444b81aa04b463643c38caa15ac36484b108822e3a1dec5b90eb6189a15fc2c705760822053c0a716e101ae00f858d00fa01ac203423f857e0b3c104422b85ce0ab205cc235042502160ec80d70d1a0a34133406b847e00bc01980850b52314403e84bb09ee13ec03584db0a22144c28a843d0a6e14e440485910b3616a42d1822b170e089436685450d8e2df40178b7300ea18641de8b8508b61e0c3ad80b9013e2ddc0b2812d12990ef60828b7d1762198431a8b7103162e2c0b487030eae286a115cb87005e00c401584e9171213ac5ba83bd05ce0ab4154822b05f60b1c03a835504ae08221dec44b0d162e042a2802f16e600cc5bf802701aa0ef43ee88470fc21ffc44780f90d5e04b43818b7717160f0c3e98bed0cc2116a3eec3dd07d211c41f343bd970215140178b7314d229b42398475077a1b362748b88889700bc5b98021003e0a345d18b7918322dea1deca7711ea29e44aa8703025a2e2c5bb86610172116a11fc02f006602142d48b8718a201f42c8858f16e60084250844b0fba12ec27b806b09b62e042888515087a14e42758b7509d22e2411f86cd14b629642388a5e847f0ef4112823f04250ef62758b75170215140178b7316e2116c1de8b77030604b40b1893f128e11c44a043bd805e00c43f483bd07720ab23f4c1d700ba31c237bc7e91005112e03e858d003e112c20344a1850a0a3413f444b96fa02142d48033005e12ec26d843d0a6e112c1128618889701ac5c08085006616a401784bb09b610f428884fb09ee2e1c628807d0b2216345b9860714f6112c330863517161bdc5c487030eae2d145b384711651112e2a2845b09d613a405c809f16ea2e245bb82b902ca0556096893a80d700cc04285a9005e12ec26d8537087a13dc628807d00d6181c2508a7a80d701ac30c408598a20214225815485a32dd41688b7880d7017403584b8919f0e7c3be8529030d0dfe17a837e82ab1f740aa880989d62dd23e4c7c917151f7603e858d003e101a3ebc1d919d51b2632a8657097215ac5c5452383b21ccc3ec42218dfe1fe20aacb83170a17740428c51088201f42c7858d003e101c2248445089a137425d84f716e21b24211822116ee032c0aa84b90b9e148c29c8067029214ac361c7250429148e27b807504aa19fc3df81d6844300bc5b980d5004e04b40b18113100a20243eb87dd0ff21fbc07a8143028a2dec1108075174a0a06058809082ab2e0c5c285dd0d92108c6288085089a2dc401d8033005e163400f807d080e13ec27b84bb09ba11142248b7301aa11042c8858f0062009c06584b90caa173c29185b50d860a040a1853900ce05240aa852b16f613a43948b890b721b345d2862910f621fc3eb87dd0ff2202407d811b051205a4186cb79061a2df245fcc610ff11b3601086cc8503173c0178b73170a1644010807504aa19fc3e683cb07860f345bd8b7d020a073c0c584e9027a2e24140875b05722de416f88bd8512298a364cc51010a11345b8803b006600bc2c6801f00fa101c27b84bb09ba2dcc06a8b830b3616445bf83dd004e00841f488410fae20140898b77019613a45c486c90a6a01a426d81cf0d86058408d86cd855e0adc13fc27f16f11b2636484b8822700ec06a812d02c6044a364c02700662dfc1ee83e9108e1f843ff88450fba21cc0178b7301aa195425085f90bea086403a814301ea03ec096832d19ad02165c18c51088201f42cd858f0b1a00cc5bf83dd004e007c5c0842507d2210442287d70fba21ec4398cd90d92101c27484f709f62e243668085170a2e9c48a872b0eaa2e2c3e487cd0b9e0964340408597021b24013802f16e600cc5bf83dd170610942cd83e910821f5c3ea880518a233642c6801f00fa101c27b84fb09ba13a45c484eb16ea163c43d86cd17622dc4042847d0fd6110401882410c96084c2e7805d00ce16d446b88cf0d8603c44794241845a09046378090810b00ec06a88bf16722cec66a86d1023605a40428b7d048228f2366c03316fe10942208753122a2e1431a8647117a2cdc23f86cd123922f623e847b0d9a247a364c03318a233640138b7f07ba166c5c18b81084a0fa442087d710f601f42c7858d005e007c20384f716221b243a9803316fe109422084e9171222f45c289158b722e5a45ec6350c8e2c4c24089150d9b017410946c996fe109427d8b1509ba22f41ee859b07d221043eb8863100a1f545b98b1909d213ac5c48b750d9a1b2436880d50b1617745c28bb116e200ec66a811b02d202145be8241146d336629a841b087d3266127821298a301f42c6801f08092fbe15f8b789507109462846058c0a1a1a53dc5390a6a01d21acc35916f5288e09e821493470abc5f74985876205940d8494f85a60b0410448318bba195c2fa47d98d1a035c14686b1184209a23e8c8a50fa91d7e37b8b888703) (ReplayFast.packedGroup 6 0x6341ad831907a10f563c2818d06b60c641ea43d78f0a0d6c18c818d07ad0d2e1a58b7a839307245bb43b996f62ddc1dc8b7c8397072c5bb433f867e2dea3dfc7bf17150e261c48b7c8f731ee45c543cd97160f345bb47c78f8e2e2a3e1c7c317150e2e1c58b7c83a307445bb41d583aa2dda0e9c1d316ed075e0eb8b76839f073c5bb44b989722e02258c4b1170112ce2598b808fa71f4c5c5476397162e143b18b888e7f2e0c39f8b8a8ccf199c5c547bb8f762e2a2b7c56f17150f2e5c58b7707962dea33ccb8b0cf22e02337cb8b0cde2e0a382cb8b17121c145c3473b97162e0c39d8b868e1f2e2c3878b868e271c4c5c5476796fa2e2c3b38b888e131c245c5466197162e143308b8297932e2c5f48b7c87772e2c1dd8b7a97672ecc5c54673971619cc5c04bb1971630c45c2456b971615ac5c040af815e2dc2278c4f117111d965c5876517111da65c5876917091dce5c28773171113ce2798b7482eb2ddc0ba8b748eef2df43bb8b888ac315845bb455f8abe2e2a2aec55d17011d463c286a7063217bc3a8474d8f0a17bc18c874c8e9f17bc18c86a70e9d07160e28b76838f071c5bb409d813a2dc204bc09716e1026604c8b70837f06fc5bb40d1831a117403c80d0893f127c5c040c5818a2dda24dc49b170112be2578b8081972ddc0658b80817b2dc405e8b80818f031c5c04b9f97aa2e2a0afc31901de06340af46a58d8e097435386a4862f0d6c18c825d062d19063208b848c6b18d45c2445188a22e12323c647170902960528b708c7318e45c246458c8a2e1222ac4551709116e03c861f08ba116a04fc09f16e1026e04d8b70814302845b840a381462dc25c9cce3170911665c2845916e111162228b80889b2e042268b70889311245c0445788ae2dc2055c0ab16e10a0e1418b7884fb09f45bc43a5874a2df2325c64b1709193e3278b848ca7194c5c246518ca22e12056c0ad16e12e465ec8b82971f2e3c5c046b98d722e1a264cb8709922dfa35ac6b5170d1afe35f8b86899b13345c344d7970e135c5bf44d996e613645c3410182022dca1f8c3f116fd130e2618b7e8997132c5bf44c7898e2dca267c4cf16e5136e07786a707be136a1f6c3ed16fd13565b984d5170d13162628b868d831b045c344d1970e13445bf46698cd22e22379c6f317111bbe3778b888dd71bac5c446ed8dda2e22162cb89058a2dd216fc6c7020a09741ad82de873f0e7c5be4b3b97de2e2208fc11f16e90b76363835b04ba0b72170c6c7020a097417042e5820a0d6c363825d05c909b61368b7886f70dec5be439387262df213bc27716f10aee5be82bb16f10b0e5c482c316f90b065be82c116e90b265be8b7505922de21c8c39116f90b1e5be82c716f10b3e5c482cf16f10b565c482d516f90e6e1cd8b7c871f0e3c5be439d873a2df21c1c38316f91f2e3e58b8a96732e145d88b70816f02dc5b8417796fa2ddc0bb8b7088a7114c5b8444f970a2dc42278b8085c70d6c363810505c50b6e082835b04ba0b6a154c0ef0d4e097415442a784ba0c6435380ef054d0f3e5c583cf16ed19ee5c5867b170119d65c5867517052ca65f08b8287832ddc1e08b7c878f2dec1e38b76817f2ddc05f8b70876f2dec1db8b7c846f2df411b8b84846308c45be466d970a19b45c04677970619dc5c040c981922dda067cb77019e2e02061cb8101862dc205dc0bb16e10f265c583c916f503360668b80846708cc5b8410382062dca3e6c7cd17151b163628b8696332e2c5c28be717050d561aa8b7a86a70d4c5bd435186a22dea30ac6151705186e30d8b828af32dec2bc8b7c8c17182c5c1421b84362dea113c227170508a61148b828d6f1adc5c3429596f20a545bd429b96f20a6c5b9429f96f22dcc14f8b8685332dec5c3829916f12c465c38bcf16f10a465b9829116f109ce1398b788557097407783190d4e0aaa35ec6bd170d0d361a68b7a855b0c6407786a705590d0e1a18b7a85432dcc1508b7a85472dec1518b7284df09bc5bc427184e22de20bccb7d02f22dda0b7c16f16f90f165bb83c516f505465bb815116e529ee62e8b76837306e45bb4a7996f631e45b9457197162ddc2b88b808adb2ddc2b68b8081832ddc5b880c1170104860908b748247048c5ba412982522dd22dac6a70bde0f7c2da44b7896e2e021f9c3f316fd16f62de8b888b832e142e08b888b8b17145c24693970e1a4c5c442d185a22e22536cc3317111dd65c48b7d0eea2e12534cb8517122f4c5bc44f596ea13d45c442d796ea2df416b8b888e0f2e1c3838b88860b2dec1828b78857b2dd415e8b7885972e245be82cb16f10bee5bd8b7905f62df2531cc3716e5297e6488b7284eb09d45bc412b96fa2dd40958b788c9b19345c24a5996ee2f5c5c546138c262e0a30cc6191705185e30b8b82896b12d45c046018c022e0a249c493170112462488b80892b12545c0448f891e2e02254c4a9170110e621c8b7e88572dfc2158b8288632dfc5c08431170510f621e8b828c2318445c143ef87de2dfa306c60d1705129e2538b80885f10bc5c1442988522e0221fc5ef07be117421f4437970610dc5c0443b96fe10ec5c1443396fe10cc5c044a5894a2e02251c4a317011e063c2861f0d8e0d6c3c04a3d973e2dea51bcb9117050c2e5bc830b16f925565be8b7917922dc217ecb7b05fa))) (q (q (ReplayFast.packedGroup 6 0x11762e7845c96ff1a542954b7d8e321d2a5bdc0db005e01025bcc639042519465d884b68c9f19442c9864e96ef318c2034b7584b6303246bc86b07ca212642e8848919f1a4c37d478585ae32fa363c22d17211a9e27b840687bf011c4048cde81df095412887d280ff1a9c07783df00fd13a62748b88897b2de407783df097913ae46b8b76817302e45c2441188222e0211fcb89047e2de21e1c4eb17090c665c583c317010afe5be82bf16f108ae18c86a701de08aa0c6cb7919b62dd203cc785031a1b1c03c88ce8d931b245c0424184822e1213dcb7d16ea09ec5bc4b7399922dca1adcb771716327c5b94105820a0d6c665494f998a2de2092c12516e91bf63c28319031a32ba37cc6f91711187e30f835b00f21bf21edc785031a0c641ed45ab96fe16ac5c1460599a22dea2f7cb7d129e2dd222ec78508ba181224cc5ef0c3e1262216cb8b16ee10b45bf4b718d4e0f7c669404196ea01045b84b879702331c5b84563970e158c5bc461d8d4e03bc1ef80790c3e1872319c5ef0c6530ce2f7845d07be3362324c649170130c65bc8cab170d2efe5bc8bbf171130be5b98c73170930966228b7282a72ddc5c58b7302a62dea406cb7b101a2dca14bcb7316f22e2414b8b7a98472e145c18c891715307e62b8b8284472e2c5bd82231705037e5bc8b7316fa037c5c3474196ee1d045b94bc196e22f045b94c1b970a317c5b84c19995a2de234fcb8916fa1a7c5bc45e38bc62e0a183c30716f50a965bd8b8717122dcc1528b8a978b2ddc5b98bc5170130566208b8498272dd461c8b7e981b063403c8c34884310845bf4bfb96e62de45fd8b8897872f0c5b9440d881a2dfa603cc5317092ffe5c08b77180e2dfa5fecb7716e6312c5b84bf9971230945bf4bf598462dfa121cb7104862e125f8cb85182a2df25f7cb7d17122fd45c24bed98aa2e125f5cbff16fd2fa65be8b7918262e125f3cc0d17092f1e5bd8bc716f92f8660f8b7e97b330bc5bd4bd796f62dcc60d8b7c97ab2df45c18b7117fa2de25e9cb7916fa2fe45c141bd837a2dda0e0c1c116ed05ce5bb8b7d02e62dd20bfcb7516fa05fc5b8411d823a2dd20b8cb7716ea05c45b845738f0a11740c685728efb1e14363835b0ef906160c6810506b606120c5c10506b601e40c54183831a041403c818283130634082835b00f206222b4c56916ed159e2b38b8a8acb15945c041cd839a2dda3dec7bd17151ede3db8b8a8ef71e1430f835b0d8e1dea3c1c61f06b61b1c3c1477f8f0a187c1ad877e8ef31e1430f86c70ef10e661cc8b7c82f72dd40bd8b7082fb2df40be8b7082d72ddc0b58b7482db2ddc0b68b708ec32e2c3b08b7c8ebb2e243ae8b8a8edb2e143b68b888ee32e143b88b7c8e732e0c5be873916f50c5618a8b7886270c4c5bc431186222df2187c30f16f90bfe5be82ff16f50c065be830116f518de31b8b848c87190c5c243a187422df21cbc39716f91ba63748b8889df13bc5ba44ed89da2e221d1c3a316f91c5e3c286c70d4e1c5a3e2c7c517151b9e3738b888dcb1b945c446958d2a2e1a34bc697170d1aee35d8b868e2b1c545c5470d8e1a2e22149cb8705262de2388c711170d0a765bc829d170d00d601a8b728d0b1e1430f845d0d09091e30f807906b6091a0a4c14916ed05360a68b7282b7056c5b9414b96f6052c5bb415782ae2dda0aec15d16f5053e0a78b7a8f831f045c547b58f6a2e2a39acb7b0e6a2e2a3a5c7850d4e0c643a54737970e1cdc5c1474397061d0c5c34345868a2dea39ecb7b17161cf45c3474596f62e0c3a28b8697a32e0c5e88b7e81d703ac5bc40fd81fa2dca074c0e916f1037606e8b7281c303845b94bab97562dd2073c0e716e9038e0718b7481b72dd406d8b7281cb2dd40728b78869f0d3c5bd4187831a01e41ad818683030634082807906b60602166cb75059a2de211ec23d170908ee11d8b7085a72df41698b7485b32e2416c8b74848b2df41228b848e171c2c5c4403d807a2dd2016c02d16e5125e24b8b80895b12b45c0441988322dfa255c4ab17012ee65c18b8717722e2234ec69d17111a6e34d8b888d431a845bc46a38d462de234ccb870d322de213cc27916f1197e5c2865f170518263048b828cff1e1430f85ef0cfd19f63c285ef08ba187c33e46878f0a11742f78686893b12745c04671970619c45c046038c062e0a2d2c5a5170d16c62d88b868b532e1c2d48b828c0f181c5c145a38b462e0a2d6c5ad170516ce2d98b7e8b4f169c5bf46f18de22e220accb7302b22dea21ac435170100be0178b72806700cc5bf45bb8b762e12335cb850cd62e2a332cb850cca2e0a11ac23517092f3e6238b848ed71dac5c54447970a111c5c046318c622e12331cb850cc62e025cecb9d1701103e2078b7e975f2ebc5b8423984722df212ecbf116f103b6082825d01de03b220bcb81082e2dfa5cdcb7117362e025dbcbb717011a062f7861f08ba1a023a3c7850bde1a9c3a347498f0a0c6435385ef0e9118fe31f8b848c7b18f45c2463b8c762e122f3c5e7170917862f08b828bcb17945c245df970a177c5c14385870a2df21a4c34916f50cf619e8b7a87b31e140c6835b07b10d1e1a38b7a871b0e345be43d38f0a0d6c18c83d2837706ec5bb41c383862dda1c3c38716f90efe5be83bf17150ed65bd83b516f90d061a08b7a87a3) (ReplayFast.packedGroup 6 0xabc09882d101aa03ec0a187a5025a2104452883507ea0fdc53686fb0a961d4c165802119ba1c9428182610ec618741e08161091f29ec0e743c185ea0dcc195830284c3152c3bf87970f3218d453b4101891e04041fb83f50816155420783c119ca104c283826096e31a3414686ae84c32aec01483dd0b420f9c4238883111e1ffc42088a5103e035419286690d1229b40ec82b3051a09a43d280fb0d620bd4130812d02861cac39683b9146e0d5255dc70918be0c941598a6c94bb0c0c13e4555891e0fdc1fa840b0aaa039452e866918521c043448693051a2acc2074ab985ea0bdc51b821495670f7401485a1184e0f9a52ec55501ca076407380d3091e0fdc1fa840b0a9632fc1e0868d051a3394207841307ba00a42d083e71082211c4528883103e223c13486af0d620bd4380872b064a165c2c884db0a6a2acc3b1861d014a30421e0c3f507ee0f024eac89b108921d621c807690af10ec400c22500ed148e2ce85228f4b0f7401485a101f20f9c378cab70ffd15561fc83f519bd123e08083f907ea1bc414b8555091d126e242849b1085123e1fa83f7091e1e922ebc8710937229c427448f8bae1a4c2c8859707ea0fdc24d848f0de20fe42078413099e1dd43b3880115661d1c0ac8a370c2e04cc03a48018a9620022ebc3f50bad126e34d876f1851123e378848f0936264a3e8c01d0fa22102378c6f10f6b297c1fc85568de304041fb83f503b2215c3da80d905663394207841313aa1dd41308a91064a165c2c886890d261bc4134872f104a220c43a8ba714ba0e5c11282129523076438087070d1a0a2c39785a1191a09a2130c77505ea097c1308a5d064a25c438087070e5e1ab4447888310ea2e9c2f14a5d8ede1dd42a585970b221a4c608894708b6144420d874b156527560ec866918521c0438385970d120a2c39785a10d5a222444788a51106207c43a826905ea178c10b8ba718b12656356895b8f5a222c45388ae92b3096434249038b522562454c15103ad215e08083f518be0acc06d83de9053024405880b3044a2e2a40bc21f0411204611482088f6b0fd41fc8c528aab0acc6294499827a0c5a1f6cc590c950a1e0598484828f0fb4012410182021c241fa83f70202138c1438ce507f20c9433485970b221a24536854b0ec6051c2aa840f0826133c40088110f6a2054340849919312056112861a902316840ec87631022184c3958bb30de21fc41334811884a1964552480188361f7e6128557805e00922aac40b0262103a271c6930e0a0c921f0c85d10010d4e3ef801c850f1d7434d8c288203102c2078abb0d2629b409881d90d3a1a6c34484130a0633941fc83f5028e04041438267050a0a2c28384cf0cd22afc354802f02b22b04081874701ba28dc6618076850f102c3498a6d026216442cb844108162084453884f1506209444188470b420f741f08507099e108c3348ab9146e056430b80750c6a04ce12d8684826316841ee8029010a329c1f3410187ea0fe455d8a6d028e076420786930b421a6c34485910b2e104c67281010816141c0988267117220a43cc8b84826319a42678559028e07642d083dd050a0a2c53c81310f4e1e643d1813304d62094441884707c20f9c2118425146e1812099c2f502662acc1ab8ac71866182a0a3c0d301b2337a099c54b05ea04cc1dc83490efe191c1084133952229741a741318ab20a2c53c8287050a19a42aa855703b2256c4ca8b7116fa09ac17a8133028e205440b88ab1152215c40884e30262042c02589d5120606fc1a9834f0e8e28da5bec5a107ba20944148883107e211c44983e10d56108c3958ab296e3034c0838cde95770fdc1fa87a495731cbc5be8ac0956f220c4234ab599ae01d2559cab30c6a19f452e861a9567184c212865d0e5a2cfa52ec63504aa1a12513ca370c35273e12d824f014d264e017815900e123fe51b861891731a340ec85a107ba1abc444888f114a220c40f884704ce00141f347bf844a185a3dcc5a90c2504060808ce48a6306a45dc410187ee0fd408083c18e0e1a4c1924101878204041fa83f70bae14c43d2c5070649175e28386688a631a7434d85970a961b943bf8ab708a218d455a87a50f461e5c5468ab3157214c43a5852b069228f2080c3f707f20fd438483250cd22adc2cb85910d361a4c34e87670ec6339420781010bae140c55945d7956a19642a585d708ee12045468aa111fe1ee403286148203152c3df87bd0f6a2a345598ab90d52297445c841b0a6a2dc426d8101004922e655c8aa108f2109447f861b00c228dc19589928baf11dc2408aa111fe106c22d80a1013e289c1b189ce87830fdc1fa8c570eea19a434f8c2915761a2434985d70e0222e42078c5f0a12168455985590f2a1e443c48a8d156a0f041dc86870516317635688890bc6229440f826498af0fd462b8c5f0cb6317455a82550cfa093c3638a2698bf1c243b3866898bb196c3428ab498af175c2ea8669156a196c3b34c558bbe17843bf4c5381b6337a628ca7903ad312e45288630b15311e64b8404988b325c2004c418e8e177a451c58d0b1e3272320c6410c761662436c86d0b15204e451881298771c8c108481b914e206a61cc09b004930de34b8b7e986b00cc0204c0d803e01ba5c5c15100dd2e262a5845a970b322c3584b8381b6048a5c0c73b0c29)) (q (ReplayFast.packedGroup 6 0x105420582af06c50cfe157813101b6048c19f839f0736308a1dbc3b7056e16841ee868b0816314c01480d7051a0f9c55988470e06220c65f876b0cc21ffc0b98641028a03ea1dbc3b70e0b1dac62c8c228c830eec5d98b9e876f10542058363826216843818c27146e056419f8be3087a0d8c61783b70e710d8e0ac8a371836333461780d107721ce2167c0a107ea0fdc60d83f90882102c15a81310bbe1a2c1678c6e867f04c401785a10e06309c0ac8103050a22e216cc2eb0e2d0b3e01781d901b205a42aa826b044a084c410822d114e1fb441440a181423392080c73d07961f4a05cc139062d02862078cc30b3e109416c86590bba0fd41fb80b90202028416581ab07ba1a4c1fc844108160b3c3828ba100520f944208845114a226c43d887303462e9c2fc822d0e5608641078ba504da163c36242cf85b20fd41fb80b9020202841658b3b059e1a4c20a84130e0e1bec2a586410efe163c292872508b62e1216cc3f70172028408083f516760b3c34985e9082a104c38388170c8e1bea161c9cf0d0906ae34987530eb233120c7c8a510f5028605c810107ee0fe41fa82d901420b0c16a8693082a104c38386fb073e0e741c980a70176082410f820e81430b646618453081e028429a843e81430fd41fc810101720b6422c845308ae330c20987070d260fdc37d840f19b21d746458753084a19642058ce90142063c05d821d0356083a050c59f07ba1774220822d014a02840d189f7123e21fc43d819911362294422886f07ca17e40148740831f063c1078ad505ee31920c7ca3f19d606ac53d809f13ee0d8c0c7816515de267416283d1067d06ae053891f00ea126466b833f03562bba675cc6509320c5c053813f00ba30e2674c503166d338e632821299171a04127825b1916029c0bd8ce1899a336e262852a99b3109432c867d0efe144c39187250e3210fc59f873118cd334e127868485b30b6466983f507ee02e434981010e0e1bec2a5839d0726116c20f821699ab1a4c38287670df5334e16c80b90d260fdc1fa87750e0e1bea668c5df1771332e44d88451731215642e8854999317a42cc4cc78d261c143b186fa998b1c1437d4cc381721a4c1fb890285b302e4349810107ee0fd4220840b081e1054209870707ba1bec3a9854b05b208bc22d841b0a6210942cf85dd0cb2068c43f888510f6226c42e88a5108a215443783e5090e17e401380b1196b086403942d98d261c1c37d854b0ec618d431d864705b230cc29842d985b214c40b484250cba27dc657c18b027a085a16cc2c505b2205a5f9c68d03b20a2c5f94cad805e01c2655c03b02d2044264fcba301f132664a380a6992317a43254c8d9792075a645c1f303fe0b6a3f8c28b0fe1206e40d87fa985b30b40484c89849a0342242c07700de108c0588484990b2ecc58c4c798162335c6664c738cca185a638c03300491fc62ce868d03b20bdc39987f104c931be06d855691532f244544c5d987e2102320c54b14da2efc3208c578e461dfa05cc5070171309e34681d905161cbc62e4be3805e309a548c7090bc62a424a2c225174918ae396883081d716841ee80ea89d308bc32d8759034718ac2be862c81d725145d040b9881e104c20a8ce502020fdc1fc83f5081602e40d18a6d0df62cec16780eb0bd2191c40b40eb8a962cec16782cb14da16841ee8bc300520f9c422889b10e60094137827501d203ac2748217042a2e145c5c21d048d13a62d085db035213a42128659174e17e43958733043205741ab4b85977e085c10a81dd046608220d1c0b9081e104c6728101055e0fdc1fc83f5081604c40d18be308a6115c0128b850dda2e2c39187250b3208540ee85b504492e2e08083f507ee103c209840b055e04c40d183f919ca02e45f1845308ae2e2a5c2c6fb0d362e125f1c2af02622f8c06d802497c7009406e80e117c6315c0f282db03fe091c22a84510c8e1bec34d84cf0a55315e10b8213043e089463285b5062e1a6c2cc4be3883e1be45c485e896fb2f8c41041a38202104c20a83f505aa0b0c0d187750df2316440bc213043a205a55cc0b10399234e62c8be683470fd408082d701b21a3420582af081e04c40ec80b90b420f74209841519ca110455c803b034605640a8828b0166058c1338821104a229c441884f0fda211c5be808d01221d9c001822d0df20f9410984250449068e16182d50346116c20d807100ee094c40b41a385ae15042a6854b0df2068c4698c6d03a1234e068816304b6095c626865b0ab228320d1cc57039e058c47188d30346237c636c38306f6085a62bc0b10166073a55cc101055e103c1fa83f7081602e41fc845308ae2ae2408c22710212ae60988ab8984f056451b807695732ae45c5c025170b133c6124b7d8cb615642454ab98d361dbc37d40b9817200ba2aac1a9157102e6010840f02020abc205813114da02e4142828f03bf0c0c66e40b9804e102c20783dd0b420f9c42088a510f60fd41fb8101055e04c453686fb0ea6104c20a8ce50882077c2c2857f006208fc10e80b9172e0f063178261845a24fa0efc0270816103c1ee85a107ce211c44187ff02020abc09882d101aa03ec0a187a5025a223c59d8413082a1ac4395826104da077c156823f04360f1c1aa4261804e102c20783dd0b420f9c4238883111e1ac455987ff0202) (ReplayFast.packedGroup 6 0x35c1ee80a10d22076406e85b90882102c3ad82b511f615541358821104a229c441887d108e0f9c2bb83c0850f06a414348fb87ba16e42ee859f122a1f5c47ac87f10cf226c43348a9904620e240fc54d08b6149c0c343eb87d6103a402c6550fa51fae651887e8e4f1a442dc875b056a1b4636e8c7b01090fae20583eb07f20abc0988c6e8d2f28dc10943eb814203741fc83f50882102c2d083dd0d2207642dc8c5301ae0a34014813107ce2acc15a8841108e1b4413c88a5110621ec40f87ff172e09a407d82f50352051463343c997921f321b1ca5f14f20f220aacc6506b103762078155084a102c2cf83dd07ea0fe41fb80a1082a104c06e84d500520f9442188a7109e210445287eb100a115460d844106c60abc1f586990d2e112c66487410e4e09d40748be703160794323863904820b8c0588a5909d6154c541472780fa009234bc699057a0b342f48cc9102e16c411a818c87d710942cf83dd00520f9442088a5103e1a442f4839286c7103c0aa84250816167c1ee83f507ee028406e84d500520f9442088a5103e115460d83630bd20dfc34c8741057205a41f58633831603a409e828286ff1a4415b839286c7102c1fa83f90142055420780dd09aa0d8c212859f07ba00a41f28841114a207c0ec869101ae17a41c982b518b2234c1bf8bc68727035c0ec826704d60a24634427982e632fa0a6c145035903860a8814d030503760aa840f08260fdc05083f90816037407084250b3e0f7401483e5108e220c44782af026217a413c802511ea0cfe6328303042909e613a8279042a166410f85b483bb08d440b40938166024a070c45107ea0fdc1fc80e10bca0772070c02f07f22f0c1fc83f701420554207841301ba31bc01782df004a3164469821301c20e4c188821d043e192c35285b50c6503762f480dc83bb133c0178c2f00490376207815507ea02841fc840b067e1a5c06e8741056e04c206ec3f508160fe40508155081e0cfc01780dd03ba2f0a38dc0b302c602320eec155081e0fd405082b7084a30cc55089cb0216255a06ec02f07f22f0c1fa840b07f202840aa840f067e109420982b701ba16d40f081dd186600bc52d828b02b201da06ec4cf08160fd41fc80a107ee306c0aa840f067e0adc34b842508a210fc2cc80dd016202cc2838503154e1c0c45440dd91f6155c22884551836037461781830ee21c6c39381c1037e2aac1d18aa915461e2431c87ce8d2f102c1fa83f901420fdc60d845502aa103c19f842502d20ae44ce807f0d2d267620583f507f202841fb8c1b08aa0554207833f057205a4212802f004a037434bc18b07d730cc4e5433f8b3e1094629802907d6210442388a51106207c447833f0e8204c45b887030da61b443b58c3316690cfe5d58cde85cb07e410382dc850f0894245416b973e048a0aac415050e177c1fb85a918622674050845108aa0fd460d83f902d6055417285990bbe089424582df0b521a5434b852b191608942ef8be9004a02cc0b1812d1196034402f8c7285cb177c2d48c31170a0b7e16f81f505c9055614385df07ee16a461880a102d60adc4ce845108aa0fd460d833f170a177c2d481550b322dfc5f48c8b827e234a5f4c149061e05020aac16302a92e162d485df0b322dfc09e88d296ff1a5c5c2433f8bbe16a461882b702d2240c112821504261a5434b848b060e191c31c849913b218543ab873a82d7104c20a82870bbe0fdc2d48c31133a035c050869108a211541fa8c1b07f211042058be902d60b041698811067e122c09180e301ce2dfc2cc448b8b521d0c21e861a867f0b041698811055e07642ef839f073605cc19f8c230166195433285590bde122c0188c8f03c505ae2ef816b024616a407180e70b321a542958743087a20520b5c2af0bbe16a4618869102d6166256ac7450d8905ae34a8697191605ac56a4c8b82c2076422080b3030e04f42aa826b1042229c3f68091045a085a5f4c2870bbe0fdc22884550b520f7c5cfc0e301ce16645c2c69515ab13342954a3f986e16624e7c7450c2927061fc8c6e933b0a1c26a48b9850a0d3a3dac2f511a50b3e0a6815b0a550a1e20782cf050e1d0662c8be88e732f242b787d28c8300bc52f81590793298c08143b7861a1a8414142878c820abc16785a107ba028434585df07ea0fdc60d840b050e00ec0b487b5005203541f38841114a201441a811b044a085410982f5060608b41bc828f076d0c160ff82e2850f104c20a8641059e16841ee845507ea0fdc60d80a107f2102c07282bd059a2e8401483e71082210c42388a5114e220c41a884f111e048c408868b08820c1438087030cc20a1c14786b10e562c642c885ad04120ab466e813d030e15bc1e787d2850f19845d98b190c3216b4211820907921f4c2a982870add0c160b088110d161abc3558285051e1cac39c8b190b2216b466e8209060a0f240c38cd706b11ce615787570e2e1ce411686470c720ddc3cf8b6a8e73177c40b4641859e16841ee80a10d16177c1fa83f718360fe420587b500520f9c42088a5100a20d41b1803b02d20ae406a811b044a085410982f5060608b41bc8ba3076f1b3c559436381ca337a19fc39f0736192a167c2cf08a20fd41fb80a107f20edc60d840b067e0d8c3b58661184619040f2839b071e0a2c2f182e105ce29640b189c086c7)))) (q (q (q (ReplayFast.packedGroup 6 0x329e3a28a2698bf035c144869103b2317c1334c99875e0dc2647c14300e9322e27a8324990317043ba83ec98e71dd43af4c6f8baa1a1a636cc59178d1ed617b87b498bf09a415a87b486770ecc19d4c3d8e6217fa61bc71f0e9930be17382da984f17046684bfd875207525f4c7570db92f960b88b828e6f1cdc3a1852a97bf039430ec57b059218725eac5e9179e085a5cfc5e9179e338a0f7c5c503dd2e1627a866896ff05a45f243c98bba195c1e44b358b521efa559c22500e51b8606b86e08f7f06a43df4aa194f601c2541c0e50241296e1658c5e825715ec0954a3f84da085a3f3c7e7003921c6453887093830f4c58448f581ca23d24cec87f10cf219c2c548f58af6048a46bc02f17f9225611282e090f700bc167807090c7076417b82b304c51b860a286e0908b15ec0bd80e302451f5e3aa85dd0b3e195c3eb88f50c4920d65b18b6b0f322db2110c0d7044117460c7886e8b7b17442de85988e7f06a440a461d82fe04821fcc7530f990fd611686288253319418182150b2e337206ec0e5059202861858282806b339406e80350cb2177409480a10b720fe4220840b081e10942cf83f510822114452889b10f621cc5cb86290bf21d6c116821907ef0c2c10743f58b3e10941ee83e500522e8201ac1290e7e039401a80dd07ee0fe41fa840f106a2e84091854d0c39211e16483de906b03942d48c31083e116c2a681228e7f00d409480a101ba0fdc1fc840b081e0f7442385a101d61d6c15c8169045e2e8401483e70c5b210445288350bc60de225ec2251975051e0a881ce81d70c2c03ec1a9044a085201ac12907f2218c0728035028d014644d88990db900d605080dd07ea0fe4094886308ae0fdc220840b11ae03ac42088a510f6225409585b90466039401280510d161d6c2098035097a1e0c03e82610c5a195432d85670e7e1f2438086dd055e337a25ec1a90d420c542cc821519ba0a0c2d6822b146d01f6072802500a208cc2098035035201f425e403598a600d40c64233835208cc1138212825705fc095486390c6103a4abc7610e51218e09480a110c60ae45ea48fb914a225246bc12907ee211a432c12d01e9218e09480dd01420fdc1fc840b108e2e8406a85b90d1603ac42088a5112a20d45ea81a9044a1d6c13082150dc60bd41818379051e042c3d248478d32240a099cc81110104a605081290816037406c82b702660d5c207482199ae1b1e632806e86af19642ee869103b216e41ee84250b3e13343eb802910c621a4452888310de20945d385f904ce09ac3958219065a0a1417a815906ad122e51b821085c3251c5c8413f914a20d2099c40f0266028406e812910420fe409f815d94f605dc64c413f8266115c22980a101ba04a441082b701b21a441fb844108160b842d486c7005204b41108a37027e00840ae8847091628fa423c5e119c105760be814f05fe050209fc0a10d2204a406c82b708160fe406e88210266114c22b86c7005204b41108a3708820b843a285a907ba0764423870f07760574211843d027e1b141428267194e0f8a09fcc37004a04fc0a7835482bb28dc3a285a900ee186c0ae814f0bc2336a423c5a90826115c22980dd01420fdc1fc88650a06211a432ca3702fa027c037815d186e240a110c1d905120514133822101e51b1e22082e109a912162dc865b07931d5431242e187ba1a440ec85b90262168411282e10b16176c4a3821285c300bc0ec886510d2229c441884f104a099c135828505160bd40ac834f090a15641dd413381ba0284094822510420fdc20a841311ae23ec1708133005e0f242d4845b0d8e149420f841b0c2e186c2cc873b0e8a1adc3aa86850ef20a241278a2482670b84112813285c316a415b854d08b6149420f841b044a185c30d873b174a1d54342877903e607fc12782e1145123ee46b82b7081604c42d0802f02a223ec4ab841b08b615040e88bc9077225663818c2692af0adc0988151005e200247dc54d08b6106c40048d7856e058c05981a9044a08541098395071e08c406888dc90430adc06c869103b216e4220875b04c206a41128555042a09ac41088a710fa225c41b81a30dba0de41b886550cb61c040b48165075215bc22b8c4d07d71c943c141298252103a1e0c3b903a905ae064807282530fd41fc83f701420fac4e083c10252114c22b80dd081600a40b584cd87ba16e42ee84250b3e235c3eb416b82fe05ac2f084cd098a048c071852a82d716a40bf816a908f196c2ac875505862d8c3bc85e118790b4e5e48c4c8253211c0108413082a0f041f580dd01420fdc1fa844108162a0c094827905820b4c4ab88fb133a1d54058856f179207524abc811026704cc22d83c98a82152c0d485a90b321ad430a89570e1e0f224abc9590d0a03240ea41338b52107c20d80730c2e186c06486850e7504a620580a101ba0fac1e08415108e0084541841307f20fd422080b3133a16a452d845b0a960894094854102661c3c39d89570f92180433a80d100e5255e387895694b7107c20d8a5a950711042a6817308b602cc20f841b133a16a452dc22500e6185c12d80d0908f0fe41fa8847024504ce32d85590eaa2d8c099892a933b0f742dc85dd0cb210942cf848717be1f5a4abc73b18da1f32423c3c101ba0fe41fa854d08b6107c66f83910736085a1e0c9c10052) (ReplayFast.packedGroup 6 0x352e1578bdc9a932adc1f44d47875235160b081d09a8732743268753045a0de26a0c673044534fe0b283b106ed34f639d856297530eb40c3816713ce2ea44d74d1d8b82347269ac3d5038634d269dc5370e9534e65e786529a6f14dc3a74d3587a6096412b84b69a671c242b5850a9a631c242b7850a9a5f15fc3584d2182d2022a68ec5df177d345e38086ae978b21041f34ba984a20f425bfc22f03452d9642d8896943316841f48c930d6126ae4ad887292fb20cc449495b93aa0fa2499c56b0ce612da446cba5042a0bd41b84431928210c41f94751979e1932328c76b1762193a066c0cd09a9133e0a881028963108c25944a98e661aaa1dbc0470aad03360668d26857721a4459419f819606262b684b28303062428e8180819b134c2d0868b0576067c2dc80cd019615b42598437178a177432840cd8c820edc0cf868b09a6168439980cd0e061d5432b83b312b61aaa066c4d30b42133c5e082bb033e0edc2dc868b1742012401f8d1f02c61ccc2ee856b0ca20334254831506260c2c3a78181045e091c4de44a9819a15ac0178a5f095212c433c866d020633740308ba88cdb0a4414d8208895303340178a5f00c612a40328103042a0a4414d85930b1e08242ecc7130bb119461ee84b70966195421185f510de21cc62589d5000e0fa21dbc19f05761a2c26985a1086e343438187550c821cbc1d986ab10b622bc3d687af0caa154c258419f8576131c267802f14be067c0a880cb0ada19443208103096e051c0eb84b3052219b41e9842902f20e140b783b70a55067e5e0888d1a3e325c0b1840109ce13ec27b86410e661d44381874912fa2d9450c819f01c226aa3a8c2bb111a325c20084fb09ee190449980b109ce10140248d1f178200bc52f875102060a4468b49338e66341c381874912fa24cc0d38b6496af17a4633492790ce21ca446c2bb0d16134c2d0802f14be177c21b86631a1a12d42588703018e154c320872f07661aac42d88af0f5e1d4c3ab864f193a228c12285bb0c2e0184408829102050aee34584d30b4200bc52f82bb02a219040818285124e2d5c399888d174d2d5e15d802f02a2249c5e084430c82089403780c9018a297c081829b05222e8403b8049041216fc2d1840109f61764304866f0e061cbc5ab492794be00bc15d815102060a6c14882850c821a2c5e084cf09a6168468f8c9700761014200803f0092137427384fb09ee249c06482091a32109439986b11112223c6308ab707d200145bf87409a33168c32f85d8924f297c017815102060a6c148807100de051c0eb82510412249c21f852703161d02493c60b0c22176215dcbc109a600bc52f8d1f0576009401f892702b23194181806f1912083a493c5b90d16168468e87331a410aee5e08d1f192e100420284e709f613dc01f80490c820aec06881ff1a310aee32080b31a2a0aec3818559124d34560b182b9075a062468a88dd05d2237a15dc6411a320a441df82bb05e534b6165830b17f52eb655b888f13aa21cc3998bad0d6134ae5368a5f05222cec13f4d298a52062a328c5710ca1349e2e386cd080134963a589e69a47177c2e086610ec63272690c5dd00760f742218ba710de30fc62580150e35347e0238809080534760b18261005e110c4148309044a06a410a8bd310760bd43ad82b9075a0dca68dc58f0ca534660598d178e8234560b183ad0572062417189c911ba095c1e84d13906234462118cb49a1f1eb443088b09a1b19cc685c56b096134262f482148ea32ec42b58d0700c612c23a4c7510a261d22683cbb10ad612da210cca10842163c1f94d05849a091a681c235042516ae21d85aa9a031a3414587b504d133fe1818a3719fb06a410a4cfb94c6077a67cc68d0516226267bc947042d33d606c82b704cd31de3468c7699e71ccc358486b911221ac30c4cf18bba18ba677c65d171933b63b187090df512f606b828d097a09a2453c5e304d1229606a814310ca335a44dc22500dd226639786ac888f111c43d488b8b821a6c3b686fa9107162c4124881862a0a0a42ec75b10b921ae39586b090bb0ae4371483f856a2fca41ec83f107920ce41f8832803b217400e458b9106162a1a9c88306a521a644188808fb7226c3ed47fd91361ff2430c89b1131216e453888a9087229c421482f914e20ba3fdc8a70ff51f5645287d48a1b2184286458b90d2162a3f1c86b0b15143642d850c803b1f8c00e47db8fb600723eac7d5003933ae39886590cfa1d345a94ce9808e22aa66dc5c71157101c01a840890b322ac42c850c97e32fc45f743198cae0c6230fc61f192d2aee1578aba848309045e740798a9e01e2364c6590d911f660ec87d8994f16a465343c98b720f22431c0d910c513a622184e88c57167431541ab8eb606aa63cc0b318f121d6019887490af00cc42b427b81ca09ea5ffc03317fd04161738104824f119c0934c5b87ba316a206c03308192fb61178bec976b2ed401943e787ba0f9a1f1c3dd07c50f961ee83e49653093c594426983b209a21f4c3dd07d1098e0ec826284cf0764133426583b20992135c1d904d531ce5368c72990317a46404cc78b82331a5e0c02f17810976159825c9827011c6094c1b992e306a639c5c1059631ca66cc23d046a0822668c4250b3e00a41f241b78ab20ecc0db4cc58b823322661cc6500ed)) (q (ReplayFast.packedGroup 6 0xf144aa422181e61fe447d885d12a9045e09680d519ea0adc41382210fca000408b4d0f8bba1d646ca48978e1e142a3c0c7010a150b9e07281de822b1e0428d877a817f225c08a8db9167236246818c6308062ebc2c684dd1a1e0b9c05f8dfd0ae2030425984231bf502fe1738d0f1bae02fc08c4a278b2616345134d0f98c6100c26e8d030b1a36245d78b39112e04546dc82e71a1e37f405e8df51bee108c2b584b29bfb13742128dfb9bee37d614c873d1bf1343e59c82e70bba318c20184dd1a0616546c48baf1b721d6c44b86571a1e0ec414c8dfb017a2e6c6fa822d077a04cc44382f5107a09f415783769bf736e459c8d890eb60b9c63184030cae366433e8d1f09ce04b43c0897a9bf31c3c2b14df79b3200a42d0868b07d2210447d885d1a3d0b9e1738d1e9a7f30ac41c8d3e9887310c1b7495b92b621fa099c13306e937d60b081650af602a26f9c56d03ad37c65d2888d026704cc3134c8b855e0acc6454897912e36226d2c28504c5225e6dc82b50d222ebc6cc80d703b204541ee8b3918c6100c3ad84dd0dc6227444b8c011bc636942aa4def8aea17e26f6c56f03ad37ae4a08d1c9baf15ec6eb4de98bca1cd43944de7901e21b261ac0e5186937961818bd49bc71a4415a826a9bc322a41354ddf8566170c6eecc030109376e1688a6d150303945404d558caa195c6aa4d0f8eb6195c1d887030e5a343c36d41df8d32077a6eccc0b09a1359e0198d6695030c0c1414115822a318c5408dd782e236d26eac2af056a3752540c11905ce318c20184dd1a06164c2c68d89175e2ce46dc8659134a0f1426849a5884611a601983f2878b17742ce868b10ba22744348c7f077a17e410c8ba4817f2ce432c8d891b72318c2018d030b7e17243ad867d09ce1e0405f8b55164e11a449842e79a06164c6c48b391b7228dc10a82f51b4e0c0a05fc65b1b720ae43ad8d99017e1a145648b55164e0b8c23383c505ce0bac5b18b09150225ec0e380f1134904566cc8db9167236245d78c630806137408a8d1e83bf0a640ef4dd581ca0a6413f411582ca04b415c81150fca227c42e868b09a10c062ca85930601374e1aa834f0e561cf4142859d0d161ac465285f49ba310dc339861890cb1a44625453581aa2192215c94107e614d4215852a85930bec1644dcf85f60bfc0764dbf85960bec6df4dcd85f60a0a6e5c2cb1b7d37264a38bc69b8f0bec14c8dc58d3233726e1c01f01511e9614687a49b8313d465f4dbf94da0a0a6dec2fb14da09f26ddca3705c11b6e381868b0db536e6681859319ed36de2cf84d0859303941644db594f602a26d9c6550c2936c601d8d6087ab0f540ff83d69a271cc4689860e9b5f0ba41e84dad8bba167c2128659174e0cbc2fc4dab8bd614aa6d4c9470159369e3ad82b5175e1a4406c826b18c63004201889709ba1b8a6d2c59f0bba162a6d1c59f07cd35ae06c803b1ad534e62f48d389b43177c3308c9c96f703645bd4d9f808e311a63dcc7b0dc536761d6837497cb15ec5f24d9b8cea18526b6c691007635b26ccc0cd09a9365e3f9809499ef0bf467b4d958cae189a6c9c72b10621cf23f3c1d901b200ec3f34d918b8e2ee26c7c5931a05362e55b83e3144f108c5134d898b8e340e631840497e3000c1f446238e260822151c2a304110d6e2f4821b1a0503361ad85e90c4603343468c971672100420284dd0072011c69382b71b120a2c3998d8b19ea316446986ff1802084c17a882d111222b444b821917e1362606c85e91b1231b26c6cc6904d5362e4318c031aed36266bb880718ca300410a82f504d52fbe2f48c5917dd35de06c8d769b0f08b45e34d8587460e94157816102350d6e69384d307ba03341db80d90c4617742ce868d03b216e415b858b104a227467a826b05160bd46328159041e08546be859300761004202802306b5360e2c782149b03223c63f85f69ae710dc686465198b219426b6c1d901b235ca311c623019a1a3464b8b390802101426e8047044a036401c81a91722085462c82f51ad935ae0b48d6a9af302c406581630121188e0d48225042a0bd42d585a107ba24fc11680cd0d1a07641db80d91af20a2c13488251802225c41b8d270b720adc2c589591afa188c3ad816906f1188e1be8395071e0e5c6bf816313b2188c4e64d7f82a215bc0e84d7d8b72318c4a384031af7137442e4d79819a0edc06c81a9044a085417a893f045a1a3417e82b31a4e09ac2dc875b1802225c41b885d06f213740b48c6308050ede06d83b69aef05a4159811a9aeb034c06d82b304d532ee10c8cba99331d6464c4d7399ea00744134d719a9220926b7cc5307362e0a6b6c169056635ae08d8c0304d50c0639a8300917309ac13382f511712fc65f883389ad305bc0a04d6788660fca1adc68d09ba00bc15b80d909ee040c1428267104e1bfc3f2888902361abc0b1870306b5255e065806e86030c044ab4d659856046a68dc58d1a35358e32a84b69abf0eec6af4d618162032c0b1808a9abf1c243e64993817a264a677c72d19dd357666588729ab7137465f4037806e10c26acc00107c9355e42083e897d31c0c5f44d558ae212da67dca5f19f5354e2d48c970bbe30c26a8c5c712050b26164828296cb16e434587030e5e1d543568b650db5353e32a86610e061cbc3ab83af1a1e1b7a6a6c83706f1) (ReplayFast.packedGroup 6 0x231446187da8a4719642ee805b0886248c04786810fda2fdc2d38871110a26946f78628869f0c9c03d8d990a460d3c00b801500f6016c22185831a4d0d3e6cc807b00660c9c43a805b08861604200814100de10e4210834f0166052445f8311114922fe019814100de052402d844300f616042008d99064e21d421c8421042a17ac452c4bb09ce14aa2c0c5930b0208c4109434f80b6110c01d834f011d0506193803300f6196402d84431b320504032806104a60fcc2d785a70b660a3c399868116a6267c53987491a6e0514156876114b10506193807b1b320504291c22d041e0bd4185852309a1050605883270066108403d805b088600ec6cc834f011e024400a801702c2058c064887500c6160420284010046050243ac3f30b36163c2d782150e660bd43ec830a828321d42c184ed09e2050418783110a5505060a08dab0429160e32c85dd0b7218a46ec887c8b0319642c985c70b7e084c10a868106160e3c15b8aae864f319402d844300760c9c0018d87069e1c6c1dc808f0162335c04a816103a6303427b8402869f01ec32c85dd00b6110c5fb88850c5216e4693432780b600cc03d86590bba366417e8bc718ca08c410a85930b1e17ac4d283f30872100426e832700de335c45288bf02250c9e031805b080a00fc06883b9069e0d5436087471ba6349a18fc6590bba016c221803b1b32035418f80b10166208218fc08f063e2fdc2c08326863f023c18f8bf70b060c9e442862880f7089402d8443064e098447e894300f606a449f821506160e541c78bd31399250e6cc805b0b56187401483dd0076035400e882703520854185837f1a4d23f64758d2703520854185838f056e23f2193c22500b6366422182fb035224fc10a830b06fa0e541c789431532264469382b715160c9c50f4a9980c6071c69382b7153e2a642388aac932326445e9c2b71a4d250e0968163128518760ec8bd2863f0c7c04742fb946e0bea18fc7db0fdd0bee17e8cfc82fb0a3c07d40bf850a0a3417d834e80b72ce46cc80bf02fa05146eb8119063e02fc6cc817d028a29ec02d8dd6863f02fc6cc817d028a18720becb391a3e05f408c431b843232620d6c5d1106105f60be81ad00b7045c02d8d7d0cb238042ee80bf1b12340c631875b0572164c05580a9045a058418f83bd0432221c6f8883d06360de26bec4250b5e26920d6c17d017e29ec6be83ad035905f66e180bd1b52363c2118dc3017a12cc05f8d99128e02ac056801f02fa0f140384dc39b1e016c2128d7c9b1f363c08c4db98b5e359a6c7c05b0bba366432c8d7d0b3e363c2fc88730ffa318c6dc8947015536e6014853514f5363e10c89471b1e084a6cacc63015535f608b84d09af70ddc1ba82af05ea0a0a67ac28905ee0cc264cc9ab0bf119be3fc80f48b9b035c14482f704d10c7e2ee875b077a0ae443e888710e220f42fd8377063e0de20bdc69119e9016e02d80bf1b3217342bd80bd086e375c05484b302f60f1411280748b9b016c08c429d8966182c25b41b785120acc43188a9193106265e7893e80b7016c59c405d828a04b40db405b822e16a405f8d99112a0a742bd8dd700b602a40bd8d7b0d3203940208031005608cc14382251206057c0c4873b0cde0a4c2e6405b853a375c44a81170b5202ec6bd80e50082017c02e805b03121cec6c7861a831302fc1d68d99028a06226bdc895017e0a746eb83ad1b32035c0d482251b2a362214ec8951b3216ac01481170b5202fc6bd829d075a0ebc53d873b1b721fe40c788fb035224fc1128db31af936e605f83af075a0ea408b8db9028637b26dccd991bf20a145ed429d912a35ec13081170b5202fc6cc829d0286051453d81a9127e089410a806f05ea00c40158dc302c236e439d8df9052619ba14ecc630b5622546bd81a9044a085417a893f022e16a40d68261015205846dc873b1bf20a4c14e82710cde00ac0124db99c021d6470183750b0a20e44308db89c071d6432d81329c0316dc68141ad9b3200a40588a7b025a05940d6881d0ffa14d26bec22d1b1235f42c283bc9bf31cec2d48df883130f540c446e1825a1b820c4c65b031226622e6c0e50d32158c13f85cd031919be11981a90426185411d866f041135ee05f82f71af537d6072827e9b4f035c6cac21505ea1d6c6f182b5180220dc4464d7b9b4e36220c4c6850b96340a08bc1171bae04646cc8189005236542ce8117017e0a3c21283e91bae212c5d680d50dee37d407d4189822e35ec0608433031135ee0198b39017e045c6ca87330b3a18746eb85dd0cb238046bd85f69c03365432c85dd017e045c399859d0c3a375c53d8cb5084617d46bdcd7b10dd37fe06a87fd01f5245e2b789169bfb03e46fdc6f7112536a60bb8da89b2b2ce46cc85ab0b4200a46ca8117017e0a3c53d8dd7044a03546fd80fb028601d421183e91af621026fac143022e29ec6cc8029017e0a3c10c832f00ea108c6fa8a189bf71fe46bdc8fb1b12318c2018baf0d1635ea6fbc2ed055937d63458d889b7335f46c44d95822e18760bb8c631b69088607d80d504410f16299815e844303ec06980d70c39045e68f8d99025a035405f8145051e2ce46c48d0318c6100c5d7868b0b26137408b83c5005208821e2cd99017e362463184031a06164c2c68b3902320a3c34584dd022e2ebc2d589a50cb2))) (q (q (ReplayFast.packedGroup 6 0x1ec1f984cb09a211042cd858d0b1e16442d985a709a6130c39c867709ba13dc27d854505a6015403880730d9212e409b821904aa03b415f875f0d161114295830d04fa1ca4142872b099119de019815d082e19da39cc03302ba105c1f9858d0046101c370815d082e01ec2a580330986134c1f985a70882134426584dd09ee0b4c0388073097204dc12a867f01da1d842228c1885a7034c01180b1019602f4096803b0226058c405880706121fec048808d1b0e000c64f415d8bba1b8401180330cb2229c5fc840f02f2134c2dc83f309961344220859b0b1a1a2c45584e709ee13ec461812d02ba116c29282d30ea61de45cb8bc90e7221fc43e872b1a6e328c43886b10bee335c10c80be85a70b4c3aa874710690576011815c914f00cc45388bf0b4e0fca46cc0351af9230e4b2897308e2258a45fc5d5114f1a041dfc25504b601ca1d3c2c1077e0e9a441c289114d21d664b88aa8dc3103c3704865819607523f1ccd717fd1b8640480330cef0fcc2c68023080d17462e881a2887310e4650852a8cdf171c30fcc63115518765af8aee8b031a4c6a8448b8bbe3272201c5c709ea011c20441b7836e347a1acc303091506de0cf805b02f205a40db83591a4e1d6c15c84371a1a0ebc08a8af9140a2ac41748d3486b3016c0bc8169033e08bc693875b05720d640488093044a02c40d4821505ea0de441d886909d2245c0d143599b3205e402d822f02d2349c3ad82b9007603543f78309185620ec08d837909ba0bd449f861f08010a766008d4c836f016c0bc8d9901aa067c14e81b719fe10dc1598580853b016c0bc81690076366406a819f045e349c15c811b08961374201829d012208940588cd718190a763ad830910760de42aa8cfe836f08bc405880710d20c2460084e901262ecc1e5822519fe335c1ac8555056636920cfcd1f033e366402d844302f208bc06a803b02d2349c15c81b712662ef441c8c2b0896046c2b68bb7096e0a740248677048e2e420dbc179033e349c3ad805b02d2110c21b80cb1a1a06041d683d5022a27a20cfccff1a3e05e40cf82f700b6110c1178d99036e35ca2fdc5551ad5067e68f8d9900b6110c0bc82b3086e1604225819e8b03201c60080850352329a2bfc0d70aaa0ad43488c7b1bc5148e34c80dc86a717742dc80dd064f0764432417980f6347a043ca37156901ee0bc80870b3e17741ee807b1a4e16e4291801506a6032c2b68d55096610d42148581031e312c348830b064d0d4e02d8523002a349c2dc835302f2021c2cf85dd1b3200a41ee857f18c2312c08986d7089515fe6cc812d01aa15fa291cd2706a605e404385dd1b3200a41ee807b00b6135c1858523019615b46aa84b3086a10a42c0818f064f17ec2c985eb080a100401184e709ca0c9a2fdc56d019616e410a821700da08b431387551919160625984230b3e36640148d568a47366406a805b028a04b42c08c610226112c26e8bb7055e100401185228b0319bc6cc457f9b32051433744b580520fa21a9c07b02f2021c2cf835300b6319417e82150b2600542ee83dd0076366406a8d27080212d42dc84dd056e1a4460488070226046c1dc8cd70ada35121a9c17900f60d4c0ec84b585fa319410a85970b263664014805b1a4e101400f802319ba050414287dd19ae255a1a9c05b1b0e05e4043859f0bba366401483dd00f600ec06a87db06a600743f7880b1ac20bf469385b90fc61a243458691053209f4157844b0772335c6f940879b3205e4014807b01aa098421b82fb0b0212d411281a9127e08541ca8397071e0bd41858289010e15fc3fc86e1033d15fe0c786ff04d216142bf868d0c5216a42e8c6550f7d021e02d80871a1a349c15b875513b11606112861c896b10dc02d82611b3200a41ee803b01aa1f543ed88190fde358425a84b30ce6154c2b68145025a058c1d981b08a47165414144d7851235b2216c21910e905e603d85ab086617742168db90e6616740bc80331b320a3c69388750d160864264cd810d6112ee1858dca885b01ec18dc2fd1ace31946c1414b829635a20bcc6550cae342a0a0c2af056e028203dcd9900f6177432c81410052167c212831b02f10c9e29581491ad105e66cc807b02820c9c116805b0bba05e42cf83dd0886083c2c0830b08020a24366834f83b216e4348888302f50c9e03d8141063f366402d84250b3e00a432c85dd0886349c2dc895b0c5105e6632807b1b320504014805b1b0e167c1ee86590bba110c2c08405003e008c18f80151a4e16e4314887f10fa219c60586911b8d050603d832702820d3c291822d085a087c02d84431b320c2c1878311051205e43998d37055629d20bcc0330842016c2218d990b5e135c1f98ceb00da13242e8852b179205e2216c0330842016c2218d99042e164c2c785eb080210141f98023087201b425d8ceb0ba22f246b4852b02f305e421645d1828a02cc46c452380f619642ee805b0886148c00a801709a2349c2dc8c0b10fa18a2291c07b069e086419386590bba148c004800709a2349c399859d0b721a2c49385f68b070a141478dc48a47016c01d807b02820d3c10c8327043a148c05986590886366406a8583080213742688d270ba20a3c2ce847508f22d942b78b1a8ba317742688d270e6616e42fd85d10c51160e32c85dd0b6e16fc314868110fe) (ReplayFast.packedGroup 6 0xdbc1ba82af05660ad43a9870917090d8605983608d5317a419f40f382ce02cc0da8819103a30fc3fe808d0bae004c0018145051e03ca1b0c167192e23e4096803b036a377c40c8c610896044c15c84dd0bd21c243b18991177d0c1607185030ad615bc220805b1b3202cc2218167192e23f42028d9f007e04b4465893d02ab095c06840e38a0615ac2b780e30882016c6cc80b30886059c64b88fd1a4e10146cf803f009204b415c88cb12760c1406840e38ade0eb4281856b02aa1cac5d9859d0d52038c1b0842500520fa442089d5187e21cc5d38b390baf02cc0b3896301210d86281803307e6163c0a7cc6500ee0d1463340e38d5215bc1d68155176615ac2b3814f0066038a0a7c43f0a3e136a071c4230d5215bc1d68155176616743db87350e56140c2af856b0ace154c65087cb00b602cc2eb89630126130c3f7852b1856038c225812d06c225ba071c14f00b63194071806f12ae00f401245d78cb217742fa85d709111f2e2ce855f0ad626d44e187cb09f9270e22d8c97182526d62af856b0ade159c0b2812d01aa26d422d803b192e258c6ef809318321fbc0128c2b07fa044415c8aba936b16742b58b9f0f9719642ee85f513ae21bc2dc875b031e1892354c56f075a05545d985030ad6159c06686a9083610fc26946a9875a05640178cc28b6b2e9c2eb89c6894313dc37d41a18d1a0a340d042958846109433b8033187201ca0d0c0d704d105560d084fd192e23e42b781670ad602cc1d683a90aa6258c0498c3f10320a5414281550286056409681ae852b15ac2b781a109fa0eb44b180930fde30ac4118c9711f20ea42da82950cc212843e5876302f633fa2dac56b0ade13f41d6896301261fbc61588fd192e304c2da87630572112c26945b58fde30ac2b7816709a604b42258361129912862b7870902f60ae42258640852b15ac2b781a109fa0eb44b18093187e21343f78ca31046059c05988fd192e0ea428185670aa6109424486550bd21aa43e58c9d0e0213fc389870908a21284674843f0b6a05ec14a89c28d53109404987ef1856059c3b186a9087e11446cc8d9f0572112a354c9f30c8e26d2250c59d192e332434486ae834315bc1d685030abe15ac2b385530f8a318c4eb85b90d161d6c502859d0cb22e5c43f888510fa275441188610ffa328c42a887110ba2ddc2c685930b2a287c52c8a6103421b7415782b91756128435741a18b3a1aa40d084250969068661a89a501ee06842444a618bba19645d389a50be929663458c69056a0a341324a1f805e2e840128c691ae928164eb868b022e114c51b8a0510fe208c67f81a9042a0ad41c984c7060d21762dc84dd10ba2022502c9d70eb606a451b8ba5042a068c183865509ca18542c68b7693af1b3433747c58ad615bc11780930fea221c61f884d0166154c3e286590bba271c0d18489077a1d4c4d287090d9a26423e2c55f0ad606dc3e2841b08b5271e32c842509111f162b5856f045e024c3fa88870fde30ac1d6855f036e28dc22d8619083e19543e287bd17c6186c0d1858d0b220d843ad86fb089613d24c8c58d0b221bea4b4ca5f0cda33724b1c22d0bd2338a4abc0d1049a096c3274943903206ca499c68d051620fc13282af0cd1249e1d6814519e9245e3348a9715261b3c546490588161684320802907cd23f664b84fd030223e64048ce889fb2ce427e8c1a9187230c4b9846112d5230e23b8968917f0f7466848358a1e146421f44a98b3a12a2400c5f71a2217d23b8c22d01291cfe29f87468e7313d466d47298cee31c2370c143028a2a821d2c68d07491ad61d68a7a8cef103c12045af85ea0bdc5ab43258b820c92264c1db1bed130609d854d031512fe34882b50b9a3632201c035080512ce39d873e877f0214346828d06ca09a21d2cbf31b190d461178090848b28344fb847113d9090601983f30b1a304c2d5824100660fcc2d7858d01da008c1228bf884e31d4c614426f8ffa1fba122c68b0eb616e42ee8405080e110426e885d113a21a41848b9706321892120c03309a6132c1f985af0b1e163407680d30046304c43a840516722fe427384dd0882114401d81690572046c4058807061230040428245183202c418a8241042d0916019807300e203a426984cb07e6169c2d985af0b2216ac076802318ca1ccc5d1815f048a34dc3a4871f0a3615bc5ea8be70316015466c83cd03a90916074824517aa05a41a8826f11f229ac4e38a6f08ea06f4138818a86a305a44828aa913ae2a6c23a81bd0c6609c62a684b2848b09c413a8a60829b0eb40a6423786a231b2076c0ed006616bc20783f281db008c03d887509ba325c07686e10066103c5fc84d307e6132c2028b390b1e13ec5c983a5046e091402a80c50226201c60083b586fe1d0211bc237077e192a1d2c76b0ee218d432e872d0e061d1c5b4424580f6008c64b840f080a11445c98875006613ec27b83f30b4e16442c784cb09ce134c5fc84c101da1b8425f8dcf048a192c3438de9077614ac09d83a4848b091431c8bf5076a313432e870313522c1225fc0ed00f6034c1a8c1370e810c3663681378b3a31dc6108d0081db1b8401980eb01da200207ec74b0d69018603081d081db12fc09b80ed01f901ee03d82d3881e16aa15fcbb304fb0eec1a8415d882e05e203dc15d0bba1b840118033082e)) (q (ReplayFast.packedGroup 6 0x36e0ac83bb18ca0bf46e48c6706aa02cc0d4872b0b69010606d804081a703342d080a50ad615bc0148221084a19642ee814d1082212c4ea86f710e6034c2fc83bb0432101c1f1c0d507c5101e2d083dd11f2011c39c85950b6e1a2c06e81d918950f8e096853501f2050c05f40d3851e051407d853501a6035c423436181ae220a110c0cd014a157c2b585670a06136c0bc851f08b62252066c0a50abe15ac2b7870f0a06134427b84d502f200a4066884d10a21bfc4ea87fd029a16a439d822108b610bc1f142218052053439d8c6306c2088420343e3883e2052110c5a90052165451386c5028a0a1411043618052053439d85a907d22ddc2ca86c5050a08840a18145077628dc14c80d70af105362cf842507d103362a9856f0ad6029428184d109ee13540bc844100521c3c2af814d06c2167c21286590bba271c61983e916ee02c4066884b13aa16342ca86f710e61b142fc82850432323c11043618aa615bc2b580a50a0613442af8179029a22520d8c6150c3619542118488829b1104059845b138e10bc20f85a90e762052066c659084a154c39587c10f8616d44b281a515dd029606684d10ad60294220814d0886038a0a6c0cd0ad615bc1b084fd103a02cc0b382b9036204b4225880718c2300440c814d0bd20dfc19f40e38a06016a052c0cd014a038c1b0c6cd198d038e2b780e3081615ac0528b3902ce02cc40e82b9036204b4225880b18c20c2440c814d0bad06c606684d4814b15ac05284250b3e038c205856f0ace154c32c85dd06c21d6c0d889151b32221443e885510e2271c2fc80b1016608640178453087e01ca1b0c0cd0e1e157c2b5856f0d26275c36685c71a4e1bec0b3845b103e1ef420d89f6836310942cf802907d22104421818f109e271c0598734814b038c20580cd0ade154c2d4873b09aa00a427b80a5055e06c415982b5008e336a0d8c70f0ac60a6414283ad028a06c419ec0e507bd02962b780cd0e1e16a439d856b036613540db855f0aa60cf42b18299050a0eb40a2836116ee318c2c981b101ca23d466f80a5147d06c60b2812d17b6206c0d843618fba0d8219ec1b30e7616a4387833d0d26336c2e384e30d8a011c0248c2e867b16a426a80d7036e1a4419e86c5050a099c412886902a90cf63ad85950d2a23e45bb878302ca04b440f894c860b300441b837283671cec2d482251631038e06684d50ad615bc2a980e3016606cc212849b117d06ce2b780e302ce15ac05980cd0e1e154c39d850309ee06cc663822f0f8a024c61f8819036a171c09688f8836700a42d481b30d8a158c2cb80d7097e0c1441282891b1506ce0b380b30366003400980d7011a0a6461f83ad028a250a0d9c2850b52059c0598029060a0a641d6814501f6206c0d9430580520ad434882670fba209443481551039038e27e89d70eb60334071873b0b5200a42b7850309ee055443f89d507c6108c1828ca70f720eb43e387bd15d10c162c98b7682ab09843ad81a3035208946d940e38ad6154c21288bf1086213c241865909f9033628180cd01c62ce208bc33d0c29038e28180cd060a038c2af856b0ade159c2a98117178205542a985670ade15ac2af850301c60c14066811713ae188411985ab0fbe05143ad84db00fe14840af878313351f7e1e882ed05d2253c26d47b78d16168401486b107d21cac211881482ab154c2b3856f0ad6157c28180e3060a033408b859d13ae1a2c5d7875b172e21fc43e886110e221745bb858d0b262984399833e822f05543db8117104e22145f987350c41045e0aa8b7b022d18865d98a04822f05543db811718c6114c31083a50bd61f7a3dbc2af05660ad42bd84f518a5188642a81550d1a07644128ca9180221a463f88370f6e134c1ee85a11152275c5d782b50eb621b4310855506e122a613089d70eb6068a3dbc6590bba1d3c24480b1077d1d3e21284d2877f00bc2ce85f50bf21ccc10c815900dd055614680d702aa1d3c412882710d21cd41df474f81ae0a3434685cd010a09a415988e6877f0f842d5802901f1055606b828d0d1a04b40aa822d077e09a441286ff10d220b439a81a9174a1a5c10c89268e6b275c3ad8914877f0bd43db821682ab04b40aa80d702c20efc4128c0110d220dc39a874f06e21d6c4eb474f825a0abc15a8dc08e6b0da40d186590aa9055606b828d0d1a055417b88e682ab1cd44548268819b0c1407185030abe15ac2b785530166059c0aa822f012630fc1848819107606cc0da80cd0e6a0bdc3a7812d11cf31a43dbc59311f11d3e1178093187e213405984d3138e1552066c22f012630fc42680cd06c204b432043619a3e03940238809103e048a066c143016605140668a5f005e116c20d84d3004a01dc03889c7007e089c06841558ade059c2b580b3060a038c2af85670aa623f43db81550122023411680130bd224fc10982170e66086410e82f506c20c54189874f030e2ea4473820501a10d861458cb91a0105562a9856f0ad6038c18283610f6e00bc3f7882302aa0a2c17b883f10c61c243b184f5126505562b7856b0166154c0b38c3f103206cc0a1855f14be040c28284f7052220740c08875007e012449d82b905c634540aa89c892771d8c4c886f914d11ede1b087b691fb00ec40ecc9711f11f2e01d8d768f6f059c2eb8963061220ec32085af0e6b) (ReplayFast.packedGroup 6 0x70e15782b3052d05ae02e856d02d61dd40c0876d02c6159401e81c3046a072424884a3086e36643a3812d129508d61d883d51a4907260e1877503021db40b189630392198c31b8747137907260e1818102c607243a389fb142a17cc63289ae839323f42ef8be31bbe0cfa0e1c72b0e5a1cbc331843711fd05ae27b816a837b201c42d86b0836b24e40b7893c82d70174282816a82df092c1ec416b8aca15742e0888b13221bec37c869d02de359c0b58d990922127c223416f892e12ac64e405d8a0601720a5c707119d017601e805d036a134439684cb09ee03dc32e850509a6130c44580d50e8e05bc2a0814b0ae626944c887750c6a05a45928a1508ea0704497416f8066132c01e8421169225b4096810b0ac2280c29581c302de07040de8af700de0ebc632414b807a132c268850511161d1c26184d30e5a00cc215865d0b8215042b981c907de10e45fc8023046a1bec53687d9026e16bc0a542358b8218ec3ba8bbf0b5e1f620e4c3f3167e18d44c841b580ba10ac27b80f7007a154c2128d2708a221d42a0801f0a5a14146198573111606bc1f4802909aa131c43d872d0e8e07044fd896702162cca0d7c65d108627544278873091202c4038807319ae032610c8c3c80bb13dc0d7805d019202c40a8802f1135032628181af00ba01fc0b485df007a03dc0668c270fde208c0e480c9075e0d8c083c2b301b20e92064c07f02d206bc07b8c270bbe03343f788230b82141468c8235036a070406281cb0192277c0868107074a27245df85ad047d06d60e48169036a226a11ac2351196070c46642358382072c49e41c9803e336a0dac1c7039206f446f41b180a6255a0d7c05d01e700f429685030ae615046cc407f98b224fa02ec05d00fe140c2b481af01e616aa0a5c2ff029506be3ba85c118e613fc34f40f38eea177c2e086cd184e1684146868d02d61c0435780f3111105ae37d869d09b5044601485a10d1a0f9c42080f38dfe12f203fc5df0b8201fc22086cd1a4e103c2098415184e102c28480db14da2efc19285ad047e199411a864c81b70acc098407f89ee036c0b4805d0ac215a42ef803d0a0603cc613807f108204fc19f82251a121cbc1d78ba505ea0c4c18a836f03161d2c0868a0a80ff37ac2d080290bbe17041f383e9084611cc23a8cdb1a4e2efc00f803f009216b42d1807f0e1a0824408816a80ff29b40b485c1064a1bec03f823f0c6a062c06488e481e705a415985ab0bbe00a46138085026216844128ab706120fa423a80cc81b7036c01e40e78d26166206dc6cd11fa309c0b480d501b60acc6ee811081b705a42ef85c11bd629b406d8839044a0cfc6848ba5075e0bd41b78375055e09c206dc02901aa30ac3fe8cab01f20a1412e8cda819b2514048405d91fa00f42a980b302c604b402e83b1036a206463085c302260abc15984dd14da0c94284870701ee03ca02ec12d01aa177c2e0877500ba11043668d270d3e309c20587a5081d01760b180b3080e04b40b180b3007a154c3f78c3f1856328c40c884d0226112c02e81af036a13741578143075230a43348a370b221a243498509036202fc2d580a58e561684358403d819a00f40528704807b033427e85030ad60b042128423019a23f42b784f701ce02943b580f71afa26942c685910a0a33b406d8c590b4e16cc2c7858d006619dc07380a5019a1dac2af856b0ade159c3258d1b0f8e19ac4e18527004a011401e82090bde2dd417983a300e2057c1a140db825a036c3f78c2b0226112c36c86d312fd036e0b180b301b608b404842c1819a13dc07380a50ade0b046308c97103a112c55d82b70e810b062b580e710820b04234c40b117e103a160c56f0ad602cc2a9884d019a13dc07b8489014a1dac160442b8b3a36da180c02902990b0632a8c5904a717a4091cc970c9503de2208c4481cf033427e84f7019a029462c85530ace15bc2b5855f014a033426980d3016611043b584d5098e039c61f884d005e325c2288875184610fc01f84250912195432585e5059e21ec03b825301a1039e47e8441103a036e38d8013046e24fa069c5031b31033606980cd014a157c2b5856f0ac6103c0bc84d301b60a3c0a284f70602116c5bb859301ce03dc3fc86ff09362552073c0a501a6103c0bc856b0abe0c0422d817f09ee04ac63189d70ade159c06684d301b605141478845024632fc0af80e7058214ac15385050ec2263c4c686cf13150c062b785670abe029406984d301b6051420781790a4e114c20d815f060223e42c68468860304b40c181631269036e2b5855f014a034c20781790602164c20f80da860315ac2af80a501a6103c0bc830108b633da180c0a501a6103c0bc83010b1a106c2344301860215ac2af80a501a6134c20781790ade23e409684f716ee22ac0b1845b003e149c28f841b0856060c32c88a71291120e2c88595081e0fcc00f86a6860315ac2af80a501a6103c0bc85250602036e22d84f716ed034e06680a50ad615bc2a980d30906036a2b1c68b0d1a1b3452d44838ac61a342414563978203ac05984430e6616d2241c3b70b420f74145849b104a120c4eb88950bba0d3a241c0b30442120a24dc0d902f6099c2e386cd1575120e22188530612271c203c261012108860b08163008e20245c140db81a602942b5856f0aa6036c220850302f1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15b416b8261007a0ecc1628385021a15943b7849d02c624f44d9819b025a0e741cb898109aa03fc5fd872f0e960a2c532449d87120b141edc4f50f090e2602e856d04c200f41d982c5070a04341d083990bc628aa16bc56d007a0ecc02e82c5070a04341ea85650aba243428288cd121e1e2c3cb891312221c643a5877909aa051409688d505ae370409a83c4870b12b424f8178821b0b140868389127e0b1424e8d8700ba00f432b82c5021a32c41c2838d07120f542b6873109562db43aa8217041e164c2cb83db05e21d7a24ec05d007a195c162810d070a0e341c483d5092e15742b688ef14a61d544a8819b130e04d40c184f50cd21c1c24e87490695043602e82c507aa15b401e84fd0a46195c086872d0e922854497819112f1043616284a30706017401e85230cae043427e837d0716158a086c05d058a0f5424b856d09fe32fc0b189d3129204345044563807a1cb42b2805d18ce164c2cb85eb0ebe1d1c3aa870316dd148e25182c506fa01f227ec4fd0b520174162849107aa1efa27ec05d058a13441ee84a307160f5424b856d007a195c27e85b90eaa24c450b808302c61f5c29144fd858a0e0c1c5870709ee19a2251c05d058a0f5424b8565007a13f417e893f0cae1cc461b84a314a113f602e82c507aa125c01e84ab09fa085c0d486571b0e1cc425144fd842e017416283d5092e15b401e85930352195c4dc816311f112ae1628565007a085c0d4871d0e9a2f1a251c92f0102285224ec72d0cae2942248c4a3092205e21eac4ab093a05e2162c4970aca15742b6805d007a08bc0b382c509fa1dfc39285210a4a14a43918719030e15ac1ea856318d226c22b5c18702ce0ec44f3872f0a6513f601e805d0ada125c2b381810ad600f402e856d092e15bc2b1855d0ace061c09a8759076213f22b7c4970aba15b401e805d0ace061c09a8759045e26242b788f10336254a2b7c56d092e00f402e8567030215ae256849f1a3d0b1601e805d0eb215b41d88497045e157427b84d5058a159c0c08187026a04ec2b5856312a626240cd80f111e2289412b82ed07b115ae1178a3509fa34140f281e719bd0b1626a84f70a0a140c24b856d02ce00f402e83b10aba04543bf85290e32061c16289e513ce24f43cb812d13c6127468f42c582ce08bc2b18939137626f40968797197e26e4162825907b1159e0b38759076208bc4f489bf0ac705bc12581f5048d157e62b86f88a670c1c633452d825a259227ec9611226066c4cd44db8e4a1dfa26bc285051e0a346de44c3954a043459844a18e561cbc47f44978a061226226805a888f16a429587370bc2184a02ec05d09f905ae2a0816a884329b437d8c290e1608fa19bc72f075e2f3419b8285051e050c52f8102880f0a2c5e643ef8b3a1ac2182c2b50eae0c146f1405d80ba2072033c06700490ed61d8814507aa26021d1c4171b710c3618687d886ff105c6b3430d85ea3422179c077038e01ca0b5c52d0ae503ce3458be8819300a40b5408d895a127c6cc405d8192134c064825d019200bc02e803d011a1a442818d990a8203cc27b84d50e06168443a802302060a14069cc7d02f5023606480d3019200f42a0808d01e714cc2b98150811b114464b80350192297c017808d016202cc2b481030a0a13dc1488875007e01246068071087e3464408408d861a1104064805d11fa00f4079829d1112328c61f82f3011a05a43a042f380060bcc0a6807e81e70324079430d93aa0bcc3a0429d805e0d8c26a872f0d161c0c2d086aa84e30a1444c8a6284bb2e4c0e4cce51b310326064805d04ba1d0402e80c9035e097406a830d09a106be28185aa819306bc344859701aa017401e80c903920adc112807f07261d5c0b48ba50b5e0a720e4c0290d12165c01e86990d461c0c2d0833f051e1abc44883e101f605142b484da819306bc2cb805d007a167c0e482710d320adc1d1844b0ada197421280c9104a0dfa064cc7f18b231b406482128747201c600837e84e3167c01481af0d12017401e87030e5a1aac444888f18c22adc0a6856d19ca0d0c26e8112839306bc344805d11fa00f42a9875705720724138865d0ac20e8c381872d046a1eaa1d1c2b902d21d5c34a86990efa0b7c2d789d915120dce09e818a8687325c5c98400864b0f7426b42ff856e09aa0d7c0d500ba00f40d7825d0052072417989d51046328c64b814d0bbe166425f859b0b521a2c381833f051e1aba179c05d057205a401e875710720a5c1d7896306f20b062d786a8852f0ddc1b9822d181d09c60b480b3025a0ec462485c28393017415c8169007a1d5c47e856d0aca06042e181c91a7d0976207803d0eae154c2d584d108561a2c381872d046a1eac3d7865d076215b211acc9b116106be02e803d0aa614b428184f7192e21d4200801f0a822e4c2b982350052110403f8971186610940d7814c846b16ac268842b0d161c0c39686ab11121bfc2f483b4836b335c03b416b8b420f9a00ec3dd0052007202ec5c102d61c1c349805d0eea128202ec16b09aa01742b68181007a0ec40b586930e0e058c2b285c10aa604b40e4823504ba31846158819107226140a2827106ee1d4c3af8b3b036909c614c8693055e297212ec113089613741578324846b058c2e08c8b0b5e310c22541c9876208b44b183d5028a17a44c08cc102bd) (ReplayFast.packedGroup 6 0x255411683bc880721fc4ea83578816103c1ee8cd1008102ee1dd87d2815f096c1f8407b81ca0ad420140438816196405d8a7b07e2010c03d842513ae010401484cd0a5a2f7a020c9d7005e2f0402082b701b20d5a03dcc63008601ec6384043815e10940198677008502be63180fd18c600d432c80bb07e2102c20e875b168202bc2a78c4f0f0510766318659118229ec2ee822d013a0ef44fb887f02ca27541db8cd10e510fc62ea8680878b110c17942998b520a6456a4195982e12bc6cc416d888212bc0db8662821f03043758a950dca1b9c39283c515f633a408782b302da279a060c7250efa150c2a78b01032a075439283c50efa152c2a78543160206544f38af70ef6030458386371466022460d419593ce06544af40c18e4a1df42a58af70a862c04235854f13ce1dec1e280c102d20224519864319d10f162a3877d0dd10e761ce890b121a1e74488439d873a1ea43d0892e873b24943cf8928869b24ac3d4893085e708bc04887f303450b8602380248587325c6744235805e133a114c06f094e01da0e5c6a9005e297c0a88bff0196040c038806f050a0a7c2118437043216845c98bad1b32102c5cc41af8b76168c66441a5845206320cfc833067100b60168151044a03140374193807e03f20bbc02f07fa00920b6c54f0c6505ae52f8699053e33720a4c5e919b2194a085c02f02d208945d2882881ff318c05440fd8d9a336a071c441033d01762dc875b045e33c201ec193044a05ac07e8a7b02da01d40a482f301fe0174085803d01c600d41a6819318c615a42a0845309ee13145bb87e9088e17240bb416d807a017407f834d01c611040c9819d031e22b408585a901fa00d40b58a7b0a821d5432d8553085e318c27b84c516ee164c2e485bf044a05dc30a872b0e6e1ec40b68149075207320bbc7550d0a05dc161419d8eaa196c13081a282ef07fc127817102ee045415c826105c628a20c9c0fd02d629ec2b4810b007a0174071803509a211041a680ff0cb617746be842b079221f42298871087e2e9c2fc873104322ad20b5c03d01fe05ac071410b89ee017401e80ff0cb6154c1a6810b035e1674396819282170d3401e805d01fa03fc32d855302161684381875503261cbc3968a37033a22b43d983b11b91067634585b911f61b740ce82e083271a2c38182350325042e2a9803d00ba03fc32d80fd069a06942d087030eaa16e42b4856114f6042c01a82d708a62ddc0e5858d0b260e7401480c907d211d421189310ef21c641808612834b210442188fb115e06921ceca7b0b42235c0178151178210fc03782b712b228da16bc2d717c9072e5bb85bf0395042e07e8a7b00ba00f407f865b00b6375c284810b0712093c6ca410b8eaa042c5b5811502ed0e262ea8684869b03f44eb410b96b225dc0858a1285af1a2c0b88cbf11ea0abc36841cb8cfa08cc34241c181ae15546f141a58eaa16e4345870303261b74397872d1b76067615a8cfe83271d5438187aa81c7038c07ec19d0a0603fc02e8443007a196c0d280fd0cfa1cc426584d100661d245928b530a82072c2b9852508360fcc0c9858d08ea13dc47c892f12f22d6c0e0810b142906960ce850301fe01740d28941035206dc51b854108b6106c30b84830d2e08542cc824f05fa0b162e48246834b0674281805d007a03fc32d867d034a134439682c505ae150422d85110e8e15cc59f89a507e2319417942d7807a1cb402e80ff0cfa0674221865b16a6132c3a342c58a36144c16241a58a5e069428d82c58a4214942f58532834b14bc02e803d01fe19f40ce85030886196c0d284d10e5a1d1c5a981cb8a82116a0d2c519083605e43ac877f16a9067628180ff00ba110c01e83dd01fa0674297843f0a4a106c20e8ceb1a4e0cfc2dc87d6833b03fc07e842500ba00f433e85dd0886196c2a98b2b0a82116c29285110ae6064c0cd89c70b6a247c426872d0396063c57784850f361c1c59e419b8162319455a41938e621d3459f40fd844a00f428180ff00ba06dc2a0845b0a22106c20f85250426064c5f18197049e1a142e585a30c3603f42cc41938a0603fc02e81b70a82116c20f821505ea00f40c98cff05fa035c274887f1046378c2e38bb90d1a12f20c9c50301fe01740db854108b6107c20d85110a4a00f40c981978c2e18643a585a88327140c02e81b701fe150422d841b007a14442b982f3083e084c10a851f0a4a093c34281f90b96168c3f482470b3223e430d86cd01d60e3c1cb86a50d6e0adc3aa88bc8323196c5aa8cd31491007606a801c821b0bf463340ff821a03fc02e82c5070a12441ea8a370c3201d41a2807c821b03fc02e803d0cae01741628385021a0f5424b855d0ada00f428284f70322065c468892d032606743c7879b11ca236c498892f026a0e7c1cc834d03062404484827b04be23da0cbc1a5032e361c4a4895112ee0e843c7897a832324344ae81911b0e278c51883a107362c243aa866881ff01741628385021a0f542b2856d007a0ecc16b80ff0cae1cc458387490e9a14a44ae819b13320f1426a40ff81fe0e2402e82c509220f5428284f713221efa1c4c0ff00ba15b416b8261007a0ecc1628385021a1d5451a850509ee25845868afd03221b4c4f4839b122d03fe02e82c509220f542ae803d01fe1de438c82250c3103fe1c4805d092e)) (q (ReplayFast.packedGroup 6 0xa401e850b0e021c1c1f48c9316e1026e212859f014e00f4000817f034e06ac07e86cd0326007c011809b14f2142c698810309aa1c04396862b050a028a0d5c01b014e05fc0d384250886196411081ab115613745d0880d0b7200ec2cf83dd0bba0764348834f01b21f5c193886d050a0eec437880f17b2046c0b18a788443029c1ee859f02fe069c21285dd003e008c01f809b14f2040c1b18285069d06ae053880d0b7210942cf83dd0cb217742c9859517ae076434880d9064e21b44378ca90bf232ec13541a7808e23e44048c530b2635bc5c18391042d05fe01e800102fe011c39c88f91012314c2e4850b05d60b745d0417f830621bc00d8425088600f4000803b02d21354315805102fe067e366850a82ff08bc2cf83dd0bba16e402e868b110a21f46048bf701bf005404a40518e021c242dc805d0eb60ae4345805110fd029e32c85dd014e060c420886f033e21fc411817f174e167c21285f9065a069c25a802f076e037c4318bc2834f05fc0538001003608bc18f417f814e060c43786590bba05fc21584d10e6617d20cfc0a7030621bc00d822f088619642ee83bd09d218a40d180fd0d9a171c38485750ea6007c0d586f90271060e00d822f0886000432c85dd031e30fc1de84e901261b34698417f800213443998033003610ac053822f088619642ee89a5015e1d3c2c7828f027221bc439818f194634bc31441398e6617742fb80410432084c080c1e71a09029e00086590bba10ac08080a709a200cc39981390bea17dc211842c8273040405384d1051e1ccc215887319463074268842b01fa008c63b84ba814f040421584250052029c36685c7027226ac5d341398e661cc466a40a7820200a421283dd003610ac2218139014e23e42ca83e906a6210209cc029084a26aa053c5b9005210941ee86590bba17e42fa8dad04320cb41a780a71bfe21fa080c00102f210ac32c85dd076e1d3c26983dd01be2e8407e81d90d220adc06c85b910da0c9c654886f04d617e419185f481bf0004017874f076e10ac01e8023007e0ff404d815109aa142c08187330e020a145d380a3994a1aca04dc01b007a000432c80b30442028c22d85270836060c04d40a3803602cc01e80010cb2153441a809b91c22dd4122401b8bba0004215809b0cb2028c2fc82190202016c4eb845701be0764348801b0426083c2c985eb05ea187c47c84e501b20adc13588251952162c45083dd034e217418784388037275c06f869103b2026c32c85dd000210ac05185f50bf204041168947027221fc411886110ce217400d8b771bc6164c1918c6881bf000402d845308ae275c04d86590bba10ac05185f50bf2086408084411782029c43f89d510c2037c0bf82150b26187c42e868b096a13420bfc31306060c543998ce081bf251c1fb40a78cb217743148b97045a1d6c1fb40a381360004215810100b6110432c85dd10de21cc0c786ff13aa18a45cb822d0ea6028c26883dd18c6275c1e4875b014e05fc2cb8327096a037a0bfc21712aa0bd434880b781b20bfa053c17f11f20e9c05385930b9216fc05b881681470004080805b088221bc0c78b9710e6328c631842b13ae1a2c3ad8dc90e66339a04dc00100b619642ee8423084a0a544d28d7d015e00cc10c8c6509a6163c04d80a300821ccc370828f042e21e417a819e834f0f7432c88a7118104e6000805b088219642ee862902032ebc4eb40bb806601ca057c423084a00cc12080248003000401a80af0886318c05580bb0bba1964420818f015e110c4eb822d077a251a05dc0af08860d5a057c40f084a167c2058d5d0176103c212859f007a040401a86590bba2e9c2fc872b0e620cb4191870f0552069c59580af14e62b643e4883502721c9418b878304da171c36684e2834f0aa405d840f174e17742cf84250cb217e4194803507e209640d3853d15d5069e20780bb0bba167c21286590bf22e9c1948219006a0fc412c81a715d6084c2f6843e855302ec2078ba70bba167c21286590bf20ca46d68035133e265c12c83f08177103c15480bb174d0aa620784250b3e0aa205dc40f084a167c01a80010cb217742fc80bb07e209640d38d95006a00041a880b311d60efe1178d8686a300f466b81d6817700f40808035000219644918b4b015e02ec3ac879916aa2d4408a87068553102c6ae41a7849e0fc2080c40f0b3a102c2128d5d084a0f7401a8001081619642ee8ba70e6604042218c63077e02ac668822d1082063c4eb83bd1b91040608083f1049e07fc0fd8259174e1ccc395842507ba00d4000840b0cb217741df8cd11086213c2438d950bba167432c85f9043202cc66b8bd906aa0aa418141018bba19645d387330e5633bc01a80011246040405983cb0a0e00f43e94101806a196421283dd0002102c2ee8c6301560efc1168cd11082063c27c86290b6e187a05dc03d0e1e2d2c08081a712d502be395803d169602bc05d85590f420ee457940bb807a1c3c05d40af8e5600f419483230e622bcc56c870f07021f22020c59d0e662002000c041015e00d42058001081d010e0b483508003196422188c50162167c21284871656018c4268851109e267c61f89d510e236b466883e5076e00040018c6b1b0e023a020c40b0cb21774021840318c603f42078065008200a4266841d0b2613e430f441d8426) (ReplayFast.packedGroup 6 0x20c11780c30159020e041825704b232f44dc4083946226cc516825b015a020c4744199815209340f940cf815207cc0c880010762033c0cc824d89b630ec3bf419987620ea408a851b0a9e150c2a581d3015a08bc0cc87a70f420aa44de82c71375066605688ed136e020c52240a9832207cc126824b049e195c16a890d0152092466b819909b61dfc568872318d106662a7854313c6066457f42498e622c1c38c853f0e9902a616a8a211332303405484db04920c8456840a98a9e150c2a589e303a6059c05442d587620ebc14a82490a9e150c0e9424989b61dfc38c835483e71d640c8865703e60b54126824b0492093c584829500e90b560f987590322000432b82d5062e01d414a8b9b045e294c12c8a34862f1d640c8865704aa094458482ff875e086a16ac0c304b608bc52942c78e7e1ae214ac3b1075e335a0f9c191000207cc11780c3045a2e6a0f9c7590322000432b81ff03e60a5452984a50926349c68f82e3057228a214ac03d03220b1c127824d05290b1e3ac81910cae093c1258b0916c61e845b689a9084611040d1887d10e218ac35c429580020bfa120caff08fe11bc572803515e1080e6728d2683ef153c3be419183ba08cc1178759007a0a5405882c7165207dc101823305fe110c0c841f796520b1c01e8759046608bc120854d0ace0c5c16a832303ee0f1c58487a316050c5e1638233048215342b38295016200f45fe43078b52273a16ac2c7046609042a68567052a02c401e82d5078e075216ac2410a36143c1638759046608bc16a874b0e5e295c1258b0e85ab06a41138b290b521ae430a4241852a2ca416380b1007a1d64119822f044e06a41838241062e0c7c30a82d50e8a0ebc0fb86b9064507de59482c7007a1d64119822f03ee092c52687a314a507de1d78b29058e00f43ac81f70f462c22191cb0d0496295216ac20303fe1c5c38182d4863f080c0ff85a90c1a1c5c3818cb2862f00d425c4241816206a422d807d085e1494288819704810c1e2e382330eb20b1c0d482271b2207fc0f980510d9a05a45c8821504960c1c2c88c2905b60c0c18983af031627a2183c1a90c2e18542cc841b0a761c7c3a5869d060d0b565b58b6714aa1ea41258b0c858f089c0d482c70a961b0c3bf42c7858e1dfc392807c858f0b1c127824b022a0a54058803d04660b5422182ff99ca12da16ac5470a9e2bd437582d505c327744ff87a914010b561198169197d0b1e1138b90852b00f4119822703522e441178759052a0454126824b049e0e7438c877f0a9e0b1c1d883af03a60d1410a42c791be0aa60b48050852b0a54126824b049e0d344894295949a23c412d825714a61ea451a42418c320d1403a42018a9e153432741f7844e06a411983af0402278451183af046606a4113820113c207dc0ee4201840608040ff81fb02d2090466c8759160609d608a8050848305a4517821101120db45788b030a961c94110c77d00a107de1d78759160604542a7877f03161c9439086f5159d07762f481f303fe08040ee41f18cba0f4c10382e90d0e2af20f7c13709a9077610181dc83d700ec69041ab8882325c5f641238bca048a0d3c7190e9a060e287877c8293007c03981b900ed02be00080af009207ba057c0af00022072057c03b03d60abc000887509ba02bc16382d501b21a442f48be705ea0e441bd826b104e1f9408d8163042600f4030c06103a902be057816903d6000443a84dd00760abc2e285e9042e09dc13a8cc9004a2e84638859b004e0354212811b1a92202a057c1eb000221d426e82af0b8a07d40f881f903ee1f2c16f880b0dde1bcc63f85e919920524109864b042e166c01a82190caa0bd40578d6b0b0a17e20bfc0d5117e200c08d40a7884a1ca204dc4ed0cdd010e11784410346294c442854b00362fdc22d80510086149c20d816908ea062c4fb408f8a9a062c293845a80a3011c39c401b8a961e0c292845a802301242e48404800300040088d270022026c00080fd003e014400d83f30b1e023a00dc09b09a6006c05380510356116c2a6803d02fe0ee466b81d082ff029c00d80511b0e108c00886cd0b8e06ac22d854b029603f402384430166058c0d3809115761fb4438862a80a3004400d86cd0b8e06ac22d854b029603f40238443007a00040c1886f02fe108c31580510a1505fe00d801101fa011c0b481ab08b6153404d803d000219640bf41ab8036004407e8047013600f400086590a32149c20d841f011e05a40c5817f914e0912047c0a7021900460bf80a71b0e006c04d85b9088619642ee862910fa00442dc86590036110c2ee8629110a2fdc43f80a70136028c047842b09a2005400b868b10cd028e05980a28023003c0088dd882ff006c053809b088601744428bf702fe21fc41184d100662eac170417f845e110c0498043014702c401988208137000404d81791a4e05fc68f409b814e026c05188f90b2a088416481830355088605180470e7216e404d8029084a167c1ee85dd064e355a051c09b0036029c22186590bba028c2dc817f060221040c78d870c5106ae01484250b3e355a0d3c4430166058c2258d87185905fe00d80a708861964117816900ba1d6c15c888705e620f405880b306ee0ea41a840a3813600a4212859f0146060c6ab40a381fa008c366809b084a167c05380011b7e))) (q (q (ReplayFast.packedGroup 6 0xf4032806308ee1e7423d846b01e22c5c01a8b2e81e3018c01e806508ee1ea423d846b01e2018c01e806508ee1e8c3d4847b08d6053c1a08256829f020c07883d305e22c5401a8b2c81e32b8c01a8aea814f2bc42318aec80cb020c031806501e231940a780a700e601dc0688cd6814f007c0c8865d014e2cda0c8c02f03521efc03e8ca719fe166c17a84a10fb1053e0418205005601cc03b804d018a014c14a83d915e2041e2218c4681e3019403180f10cba196c0f987bf044a01f42d486190e4a34ea078c06300ca041c1d78083166e2bfc1e983d7037e07141768a0d1342230c53b816901e20eda083c10702de19745a58465166d041e492892108c62472032c06300ca1974083814f02df1efc112807d0b52186403a871f0a7e1d2a0a7c10700ca19740318a37010e186403a83b101660d2c485410780ca196c32e8035020e11cc0a78b230c8e24fa0a7c0830f261e2c3c38ae5163e2c8417883d907a606fc1a089eb06d22b4a083c0650cba196c2ef8063103a05a44fa8225030206e4035c61700d601da032c1070eae2d8c00d864700c9041e0a780010332152c62a8106829f019431f810780c6041c12c807c820f2cdc21288d900661cb45b08749029d01960318b371496258c49f873111b21d245b0406382de00f40c8806500c6041c323854b0c76085c39281f10441041e0318065032200f45b187570b823244031816f007a01943ab8107032218fc0f0825980a207c60b48a0d0a9a0dca0f0c08300fa319c1d781f115fd041e1b58367141a2b6c2a6837300a1018e032819102de041c0f086470eae00f411e82590a9a1514508816702d2018c65f42598c8e1d5c32e803d00fa20740b483731421078632e893e822f0d0408b4123950a0d0454741078322170432e85df00ca05bc01e84410106115401a805102d2309c09181e108fe03343f78823020e094e2e085df177e16b40c986cd084107860b48b2313d62c741b98b2115a618342aa8bbe8247110401a84550c8e19740288c2702d2177c07e812308fe03343f6882f04a5048e0b48caf13d501960c8816f0882048c323854b0c7600d440e816900ca19743ce848108f603343f6882f03c21df461380fd04a7007c10b8b910d2e0bd410c8407066d07860b485290e32062c4f74065832205bc091854b006a18ec323881d02d232bc4f6847d0426019447241238322048c1168252824706440b78123006a11ec3d484810f22156448d8ae9037e27c40d5c1691039048e0c881ab0246294c3ab87890f1a17045288a4f0c9614ec6208706835706440b7803d010618fc32281ab0eae09642a68035103a064c07e86cd06e6130402481e104be0acc2d78a8684bf0b6c386850a83c329b45df842103c2337212cc1ab0f1a1e243ca8757032205bc31f808300a205a44f18a1514261c341e9834106920852031c08300c6073c0ea84eb049b0f4c66b4063810601940318d0903a20ba416e83d3060506ae0c8816f0c7e156422a8035103a2c9c0b4847d142e24c41b981bf16120ebc633419182de106c04187590cb608bc22d854b0a9a294c50b824702d207a447c416f810606440b7865b088608bc08a8a47048e079c07e416f832200f4126865d0bbe06ac2e0876d17da193412c829d05522b5c12f86eb02de2ab41b289fe84bf2ee457a8b4d0f2e2d3c29d874b0c1a0d1c2cc8bbf14e21bb412f8aac82df17042ef8bb915ae1b943758599155a1844306835d169e2bc439782f102de06fc4908c790b5e0a0a154c65d0ea612043d4847b055202443f7830913aa20ec1bb8c27055e01441598deb01922fea14ec03d049a19742ef81ab0b8206445f682590ea61dcc02882f502d20dcc5dc89ff04b61e745df860d140509663b9876d0b8219742ef875308d611bc028816900fa0bd41b988e3177210f40328063135a260c12c8cff04b70acc06c868d1bc20de212cc74b065e283a0d5c24d0356095e32e807c8357093432e81910ea600f404182f50e4a1df42a78547058605a415c8257035611ac23780f7192e21d41bc8a0713a2238c0298beb009220e416f80d1020a328c1818d53053a0a3c4e24257810627fc17089cd0f3a0ba41e983411405094653682d101ca0a0a126c24d032220740b48a010a9e062c29485150a4e04f43be8d27081e10fc03e424d83222074128824d04ab153c0c5813d00f909361288c97007a0644126881d02d2020c506846708da27b44728413082a019412a8a150c1a166412b82b913a60b7c13b807c84af29b437682b313a5095639587a10f3218544f18a130b5a0bc460280ce84a3325c01e8191049a20740b48251199e349c3be85290e4a1c640c58c670e622852128c81d02d200f4207883504a228340c585150a4e10fa128c40f106a064440e816908da094428985150a761df40c58a150e5a1e643838a1284a3103c41a881d02d210fc2928527031623940328d0904a2141c50942518f4e1e644f18a150e9a0d02126c81d02d206ac2f3863d0bbe26e4525854f0316119c28a8a39087e103a0f9c65d192e122a0ccc7590cb62d8a0c8c1910eb2196c2218b548323325c60340cf992e141c202408381060772061c40b167102b6694877c815329b46bd408381060bfc041825104aa07cc0c8865704361cc458387190e9a143c3bf408383e6064400086570152033c0cc854f0a96) (ReplayFast.packedGroup 6 0x17ea01cc40b0036171c041804300f617a4028806308ba2efc06c82b300ca108c093840e8037010c041806308ba006c64b8cc9007218dc390877d199e17543438c1e8073006c2f48c970eae010c041806308ba022440e8169057200f401c870318620b7c56189d91562156423687a7120e06fc54b403980c6010c3ab801b0112207415c8c970bd2194c11e808308ba332401c8acb05be0b8c13b82070d0e01f201cc01b192e022402180830ba61a1c28380388113010c041806308ba006c64b85e908aa18e440e875702d20ae465789d905be30c43818a1b0ba60b6200dc75700c6010c04180010d0a08bc03d801b0c1207e42e9803d048e2954526879914ad018e0a4875700c602bc04180430712325c47c8169082a23f40788637006a0224112814f078600bc26e80e6829f020c03b8073052a03440dc81c513d1052603180af0106010c1c48c9711f205a420a803d006a02240c8822500ee01cc14a80d1037207144f0846113b903c6041804300c6022449f40ad8a9e02b2057c0830086018c04480f10eae05240a78685045e006c0fc8247015d053e078804300c6020c044814f0293010c041807b192e00e2078c1490106010c03180890b8e01440cc807b0802309c68e84dd01e1066602881690106010c0318089044a0664238803d032603f400f807300ee2dd40e281b9052a27820ccc05102d2020c0218063011208940c880fd033201cc03b8559038a06e414a89da833300fc039807716ea071c0dc89ea8323007c07e41498292349c041804300c602242e78685029f18e449f41498106010c03180890c0e163c5d285cf0d0a16343ab80390c6a18e4057ca3b08e200f45264039880a10046cc8d9f007213740b480e68113109434380330832173c1f940638086020c031807b192e022434381f9040e17542e78539080a10046cc8d9f07e600e426e8169007a1b3415c82e302fe2a7c2338aa28113020c021806300f6325c0448405080236646cf803909ba05a40738c27015e1d4c12980f185661a342fd40e781aa1d5c15c811b100e203c60088a103821b7c3818d528113020c021806300f6177c64b840b01e2039c0a48c310b321c0c35085070eae2d1459686370efa29042a7808913f10526073840b01e21d5c041804300c601ec2ef8c97056a052447c859902d20b7c34a8aab03ee272a0a4cc970e06141c15a8757168a2a9c2cc82df0e4233a4279877c81cf102c07880830086018c03d85a90e06039c15a8507154e0b7c40e40e78b521c0c02186030b221d5c041806300f6197c07380cf0e2e008c17582ef04fd039e2ef8b45168618dc07340f18106010c031807b0bbe197c64b80af0ea603c42c885ad0b5225040a486cd081230a401f823e8293014415980d9024f0e944128ab718b503c6041804300c601ec64b85df1a3a1664344805101b20acc041804300c601ec64b85df015e1d4c329822d02d219542aa826b104a3004429883706de0ec41d7879503361232057c05102d2020c021806300f6177c64b80af0ca608b403280f11a3a155412d40f18106010c031807b192e177c057806500a205a44fe865f0c0e180c2d68b470e5e03c42a484091322012401f870d041103c60b489fd147a062a057c637015e181c5c840e78e5e0d62057c77300a2177c64b8d1d0566166402881690dda32bc4e5407b80020e240db40638086020c03180010d0a1d6411781f90b4616fc1238a430a96045462a85990d361dfa031c0630086325c31a807b0eae1c0c5a285d30e2e23e417582b9155501ee02186390c6218d464b808300a224fc0578687040e173c2e9806b977e0b6c366866880c7010c0418063192e18d4318863900d61d5c032406b992e010c041806500d61a1c49f406b8b9e30c417282b5155501963498c270b32173c34340638086020c00086850eb208bc2d481f90b7e091c521854b022a3154073404380c600f4032855901e201ec093806b029211c423e8b2b123e053c000875900862d04682854b022a31540f48bb8829f115440e816913ee06fc0c5861d15de14a438387950efa2d020a4c07b00c601ac0788b131afa2cd2035c0f1007a0194031807b024e01ac5958149103a01443ac801b1681052603180f100d600f4032807b162611f448f8127165615640b489f7011e06fc30e8aef12ca13ec3ca887509862d0402486eb05d60b8a035c06b00f603c401e806508e211e43ac83c5164e05a413a406b80f603c401e806500c611c423c89190ab201ac1d78ae7037e06ac122406b807a0194238807b01e21564031814919ae01aa0a4cb250e5a23fa035c0630a6e052421285df146e01aa0a4c07b0b5601ec078803d00c626943a3858d0a3614a4609818b02d2091203dc0f1007a0194031807b000200d40c88149029e0664230853709f2141c3a38b510e06222a0ccc07b00c600f403280f1006a00042ac8198829f00d403d800101e200f4032855900c6053c0cccb2b08da207448f816913ee06fc283861c83231e64396814f0a0e2cf20a7c42509a105265a98461167d01ee0d480f100c601ec01a8b2b0886325c40e848b02d209544fb407b806a00f4032846108f203c449180f1007a01942ac806300f628dc30b858d11f205a450081bf02922bd428088aa80f703c401e80650ab2020c1d78af307a606fc1748a01155e05a403d83de81e3)) (q (ReplayFast.packedGroup 6 0x224018801b07460f742cf803903b21a4402180bb0b5d010e04480390d22010c0538304808700f4018801b02c2059c0658043039e050c66b82f70e6217341448cb7066900e601e80890036020c01c806702c2059c0b480cb02460192033c0390d320224018808301e21aa41e9871101cd00e634c801b011200c409380f10d52022401c80310d32006c09380f10eae00f406787310276019c0d389e9161a1aec53380ad0e9a30dc28d852902d6160c0c580e4815b00f428785150a7e061c03cc0cb03ad019e06780890eae006c58789e7161601e4056811d021e032c0eb811f00ce342209dc7310eae2a5c0d38a948073033c04487570062020c15782b9056a027c07281230d321cc41e9828304fe0c5409d8039161904ee35d810f161d033e38080cf0d32039a093c03d02c2059c43241238d320a4c15e8df4822f00f428540e781121d5c018801b19ca039c078881d11fa2e4c1a182b91b32137414b80d51aca20e2078c757045e01ec443883d06ee35ec15c80e481cf00f40b488090a15033e018801b0746167c1ee808903b20ad434880af017708bc2dc85dd133a01ea057cce50b5e20741a184dd1ad5029e06b84d4811f1cb438187570cae023c03d40898036021e2268ce500b501ee2dc8d0e8063029c044801b017a021c03d8757086e020c0c48225127e06a411d816f017601cc32a8671004200c4015802f1b4e02bc381868b0e5e0a3c2d08994815f1a64588827f02320632053c089010e01ec00d8437132628dc0c481a91b4e33fa044c5e30111023e15d87ac811301ec04482af05720ad40478a810b2e0cfa04fc2b505721a646ea408f80f6023c08a8089056a0ae41578261010e1d5c041809f0d3237d414983d3146a091c0f48902813f01ec043826101120abc15c82b5011e027c2dc8757003610dc0578ab7014e103407183b707ba16840148b9c815f1d5c41d889d06ea1b6c0b08d5a814f21a42e8409f8b3616342c885a91bea0a145b2809789ba33a2047c07b01120ad400d86631726023a044c01b086e025c04f85df0cc602240b7833e813f025c043807b0eae09841b888391046006c21b8083022a089449f81a900e6091c01781f503ca070454b83d3067d025e043807b0eae09841b8883b0612006c21b80b10196059c048816d012e04542b3807d0f7e060409e81870b1a13cc6744097803602c4043807b0eae09841b8883b0612032c0b3809102da1104044808f8bbe01ec00d843700fa089419f83150f7e065c0c188a28113006c04b807c810f006c1d880cb010d01ee00d808904c2023c065816700f6178c04f87590b8e014412d8530813f01f403d801b012f198c21b82250f7e18642cd85a90e561c7c186802f17c602e403b407b80a201f418a81a9067e24fc11280970112006c04780cb02ce0ec406384370302027c3ac8d0503ce01ec5d0409f835229b400d80830b82198c11e8cc9035e18640cb85ad041214fc1da8d2a812f022400d808f0196020c1ec83d703ea025a04ec03b00a1025e51b843700fa24fc1a08d050cc61862047c191003610dc5594089803601ae226806a810f006c21b83b1075e021a03dc12d028a258449e89370a9e04d40c2406b80b613e4337405f805e208200dc01b00be275a032c24d039d017e035805f0036019447c81711012172465f82dd11e9019600d8c63007a020c15c808900ca000432e8c1b08b22ce427380cf18de01ea032c089057201943ab803d0106196c08a8ac315921a141c485d3153a2b2c2388799155618245664089857201ac3ab808305c60b7c0fc81e503da0224047865b0d0a04540d48359075e2702047c01b0c3e13743ab85df08b22ce46a9864d081e1c0c6a786df190e2412044c01b0c3e139c04180010d0e1164326864f0bca1df203dc75715922af4562877d0f321c64563406b840e006c631806b0e021c44175807b08b2033a03dc75700be006c041865b0d0a16e408a8ac90572202416b406b840e1d5c01e808300d6019432d8685022a26a4584406580360192035c20700360ba403287570106196c342811515922dac15c86d310122d7202fc01b00be019660d84f91671018e27c8c1a80bf017c2ac83b1007a006c04187590d0a081c1ec8b03022a275a02fc559007a020c035805f07b20bb417480630cb600f42ac806b0106017c1ec82ed05d20bc403d83d700ca006c2ef8a37060e1c0c4eb406392e6018c55e407b92ea018c55f405f80d605942ac83b1007a006c57f89e10cb6017c04f82411215017e0b289e115fe029c578846f1216017c04b809d004a080409d818480d715641d8803d010601ac1ec807a80d701ac2ac83b1007a01ee57f865b103901ae2ac83b1007a006c04183d705e20ba40358abd157e196c3cb8c1502462b02035c06505da020c1eb82e900d6006c15a89d680d703946fa8bdd0b2e164408b40658ab20ec401e80830002197457f83d905da0ba455e8973103a018e0968b72808705840b38146807304943be401b8086020c031803900361a1c342860b0c022de200dc0430072018c20d8065003601442e3808308ba07e410385d300f618c4035407b808600e4031841b00ca006c028816901061d64117808f048e26fa032cb890c6900e600d8043007217546934039803601442e380430106018c22e807b0bd22efc1598cc90d121a1c01c840109ba) (ReplayFast.packedGroup 6 0x2c440778d9a82530abc3ad83b70192210409f813d1119049e006817111e9048e2d484b281bb003461a40cf84da08ac0ed8cfc816b16a469e40a78a960faa007c5b90c5218bc32a8755014d0036007800d01d5003e00680f3076e039406780b50bba049c18580dd04a2160c13d85970d121a642dc87330b3a04a41ee8029189600640078015024608540a18145099205cc06581cc8253003406e8591019e0dfa093c0f3076e222409386890d320a3c39983ee824f003406e412588820572090c3a91792051419840cf800202d60068740814f15c42084069928210ec3df404b8b76199c2d385d8808f0a3c479400d903a014407983b701ca00341668047000206a449f8225016a341414780a717a231c2023c045001a0af416682af0eb608bc00d80f3076e03942208047006a31c4012802b00d2091c5c5804b075a059c1bb883b10d201740d480b5051e029a034c8f90b2616fc40b404b8ae2032c1e7867b03ae01a425c404599ca347a009c24f048d00360728127001a04943c1400d80960394093801b01e60edc006828f002606a411280a7128231c421d8617008a19d412340a78d161d6c117801b019e110c090872b0252210444480a70f6d04a60c780a702a904862d080290d622864444888f031e2adc0d184730191033e33984370c2e029e2c688f880270edc079828f0eb616e407285dd0e6616740238c7107ba033c69b88c8801b012c117801b01e6039434c828304fe0bd4105820d050a02d400085dd014e011c63880250b3e003422081210ae2004c43f83bd0caa1af436087c8824317743ad85b9045e0eb40b38b95026620dc41783350be20cc2009c9d5076e00a42b880cb176a0fa420584b0801b0edc0148047045e039402e887f110a1ff45fb812102c203ec0068013012902d600d85a90e76185433a82c51861029e1db80f3028a050c072869905060c4c025820b024e006c000857117fe032c014859f00ea30342118429086a0fa4420818f00ba1104053852b09de337a053c4f3014d012e3ad85b9045e006c07983b701ca04a40b0813502ea02d445b88b50096050c49f80010bba15c45ff859f025e0bd40b5827f050a033c3ad85b900361af43608a570f920cac32a8132819f1a2c399858b019d05ae34c8273051e2892097cc11050502d61f5816a809704a41db80f3026a1d6c1178a2913120ac40dd81b9146a23c44a983ab009624fc00080b50fee204c09741358eb608bc0a281830a3a14a409a87831311060e0a281870a1e153c0af898882d70a0c35087828253011c54140f39bb606140c1816b025221040c780f3103a0174672818c825303cc094881c82db02c40488167019504a60c182e70b3a1a2c0b6816b076e03943ad822f0bba06641ee802901920fa42058423031a18bc43f8885025231943fe886717ee0a1400c8b8f191e03ea0ccc1830bba05ac117875b06060b9c345816d082e0634317887f10c2105c3ad816d007a039447c88090b2a0a0c15787810db906362208d1e831700a46d1418583060004354418382d6207447c858d0b261654164801b060628dc11182110cea0b120b6c5b711f103ce07982c882d733fc04380011bc9053e5d98a371ba1052633c85d8827b089c0d2413b8196051a09cc5e90c92194c00d8c58824f1a84440412387ba168407d87f90dee1f5444985890d61047e64b8ce5080904762268d88822b15f42c286dc821f03040b4803b0572046c26e834281e7165447c40f19726080a01cc03d0072142a073c2a10545033e44786b08183113c02d40bb9726367a056cab707cd029e0ba8550813f0acc0284037882e00da047c16904b500e63808c9507d100c6632808e8037006c01c80310405023e017815904523662018c03100362e4a044c02100e1020e2d78067856635aa02fc0d903dd00c601c86cd007200c402f80350e0e045a021c02f02b21b1a018c0310cae1d6401c801b0e5a167402183af00ce21f40c78871115a1eb4380805f0892275c07e86cd003e157c09c407b8882080a033c0310cae1d6400d805f089a11045bf4043808600c432b87590072006c028805f088211340b48c6505e602c45bf803110fa21c45dd862a80bf00e400d82028087007c07e80398062006c3ab803907520ec41d78295008616e408a85dd00be019c041803300f60f742cf87030d161cb439386ab1112312c18188ba8107032c410407b813e17742dc802100660f742cf81df18ca076434880d70b16209445c406780be010c2dc8039052a0ebc1d4803106be0d7403d887f1046218407980670042077c632869101ae22e2033c03900360ec406583af1041010e00d80390762032c1d783a9008600f4628404380720ebc021809f052a0ec4018801b01961aa42f4882118ca1f8c3488393004e01d42cf882508463522021c039075e0b04021405f803600e41d880cb075e017a021c031003600e41d883af0e5a167406586a910421f6401740398062006c041808900721c0c345872d0b3a010c033822d12c62f9c2f4874905ea084c10c808f051e029c14583d70395029e3ab8b0f01822c2a047c6ad12fa2f32033c031011200e4021806705722072033c031011200e4021868b0e061d5c00d806702d20ddc41c886117d21b7c2db84dd1726339420040678062022401c804310390196142828f0469010e117808e8073)))) (q (q (q (ReplayFast.packedGroup 6 0x3845838ae1063a269a072c6570036068c04a887d02c2058c43888310e620f02037c06b003601bc05440cf882e16aa054c93f072e01f204dc1450a69023e2ed810c80df01ac00d87750ea6000432b85c700de049407684171b7204d42ce872d0b1e023c6c38dbf03462f8443f8ca30d6204ac269408f80d6006c3ba8051000201ec0378125082e05e46dc81350b1e023c2ce80ed0066195c3a98d1310de21cc0c78ca3034631dc11682cb061604ba047c72d0cae000400d80cb182e058c08683b30e9228541c68b0680df01ac00d87750002195c037808f0196080c07e8c17003e01dc04d83b304920e041c5820e813701bc047806b00361dd4028800100f6032c07e801f00ee050c1018441026618146c3853504de35e2047c06f032201ca037c21900dd01ee22680bd17360e8407f406f8b3e01ac00d87750cae00040378d870e62183c10e8c7f116601ec035801b0eea000401e8ce50d9a12e433f870b0a1501ee035801b0eea1d4c1c280cb07661eb43808ce5033d01be2cf806b00361dd432b80010ea63194307886f031e01ec0d1406b8ea61d9c3b1813d005e023c054806b00de01cc1128001023901be46b80bd0002025c13085e300a22f040b2825a80d702a409e808f1b3200bc3b1875d0eca039403580bd000210f46128c3880d7014409e802f0ece026c0b2815100de01ac112409b8ec602a409e808f0eba1d943b387530136033c130406b8ec60004054806a813700bc04d806f0b8e014407c8bc1012e28dc17b825a8137039404d82ce815304f40478d990ec61d743b287670ea602a4072845b086a30942ab8d9907fa116c69940a98152025c117802f0bc601440b4825b044a2e84039810117210576339815d0ae205ae06584b882bb178c1178b95044a20ec039830902d902a66cc84410002014422280a9098e0b3a054c169000208bc0178cad02da032c184883b00ee31940ae83ad05ee297c054408f827a135409e87630ece1d4c0b58159005e023c320817302e1023e0ac802f0c8208bc04781738bc63194000822882d71d8c3b3875302d60bdc0b9822f011d05ce17b817180d600d4000817104c20144631825b02c205946da417180020984047c08f00a105ae3b187670eca04f40aa800119c905760b28d9c82ab00345e081690b8e29b46958a5f005e06a4012807d044a24fc2de8599007e01241b985ad1a0a082403780730496054421b83ad0166237a0a9c11b02c205940a94131881604c420b413d8ec61d9c3a985c700a21b343848abb00a2275c0b4822f0d9a00f4285840b19ca103c00080970c5a032209dc0d5008a0acc0428c03195504d60198134804f009c014813581ba0fca099c159005e01da095c28d0596135a094c03d0e561cb43b38d5e823300f40b08163027501c601e85fd0bee108c32a841080830a2c34685a1005e366439980010bba010463b8889111e1bfc63f849b07661d246898657160e29fc17686fc80831ccc145868d0caa124c60b8cb500e201040a1886f10f21bfc419833b093504262d0828b0d1a035c01481450d6237ec0be40f998c62ce40008b8681e7000459c40cf800201aa022c04500a2171c04b801b007a1b3407e8cc709c601240008ce504bd030e0a2828901ae134401480fa8183035c60084be80b71c3c08b4045808a025c26a80d700b617a415a869109a2030441284be818300a455b814d015d016e02284d501ae025c60a8de3104a2adc02d80c1081e2ce2060c3dd0186334202dc0970182102c0c580ce808b16e404b80010bba135402280cf089a0f742cf802900b60c9c2058bc4808b03cc34881d90b72025c00085dd008a110402e84d110fe0f742cf886681e716e43ad80970002006c07784dd007a1c3c672850a81df0ad434886e3113e1f943e5811881c710946ac40b587ba167c2c5409f9726192204bc01b0b521cec0718825113a03cc07780b50bc6027c3ad85b91bc61a4415a80d90dc6099414286c50b2a025a04fc09f016a03bc071882500361cec2d48693054a1b14142886300a1027e2f180b501de038c412801b0e7616a406b8de30d261b14142809f04c502d609582af0252003400d80ef016a0a7c06a8699050a0a64071883b0ffe00f4268802917b603e40a18145021209842f181330ea61d941ba83a91bda07443198a7a826704ac077869902520abc2e3875e8257003400d80ef016a0a7c39d8699050a0a64071883b0ffe00f4268802917b6050c0a282610bc604ac1b7837907520fe2095c16102d2123a094c00d057203cc3ad801b01de02d414f8699050a0a64071883b0ffe00f4268802917b6050c0a282610bc60de46a38370824f0ea40e840ef80361c3a071c01b0352049c071866101dd038e09389d70b721d6c0d4801b10d22adc39d85a909a20984091822502aa108c30a80e30caa102c31385771731049e434801b0e7616a4079858102460554221843681e7006c0d940ef992e11643a840cf889a033a072c429000210ba06ec433000210ea067c41700b5003640e803d001a2024095801b01ba00d444b800d01ba113400080f3101204ac09383ad00a21d6c47c8595076e03941478233067a0af406783d119ba029c53340dd81ba03cc00688090256049c1d6801b11f217242df85930b1a01442bd80e500b601142058415000203bc0948cde81df00f4387873b016a) (ReplayFast.packedGroup 6 0xd840148d70805b004c04b807f044a16a401b81a90caa196c5c04013802601a4026802d127e013c046823d03ba01fc0c4807d076e020452f82350cda09cc0d74013844a01a4017804d02a201dc211804f011a01fc00d86610312168403e82f5002606a42208d99076e325c20582b902d2350c6658838809b24fc027808d047a01fc0c48069002600dc0598167009a010c1d683b70572060446e88df05d20b8a026c04f011a077403f818900d201f417a893f045a004c345803701a2014c026810701261fbc411812f0aad013e034802f044a24fc01b843b10ae16ac394807302a2013c6448098811b004c01b81a90b42027c221808d003605c438180eb021a21fc6518cf8813f01a403e82f5127e08b400988950eb60edc5e0817502c2059453d8124811b00dc221806900fa0bd449f822d002606a41db808d0eb6042c15c8c82811b01a41db802f127e08b403e80130d1600dc075837d072a023424d806b9afe20940b18309105101a603e82f5044a00dc0d4806901d6043406b828d034201ac4128827156e0f8416985a1005203241f4817d0fb211c4197803d143901a603e82f5127e08b400980370352006c04f800d067e0a3c05381890cc2029403485a1005203241f4845f08e611c401e81f1169502960b4801b0cc20ae43458841156e04fc447837906de1d4c1d4803d05a602943e740a78352027c19f828f0026003415c80d5044a01f449f868b006e1d6c16985a1014e21044258ab7027e1bdc447888d0a2e05f2053c5a1005203241f4840b08e206dc01e80a7158629f40f28104813f006c49f822d002606a40a58825156e21a404f86550cc216e43ad80a90afe068c5e580c905a5027e00981a90296209455b809e815300dc00981a9029620944348ab7127e08b4221875b0346195404fc09f05a501d63b583ec80cf066c36e401380fa0bd4033801305a6168403781a118422dc2037c6cd0b8e29b407280dd00361c22033c06700de06a4086807d127e0e541c784d307b603645488074813b0ff41fd8178811b0a14145811480df019c4eb80370036014403780818566036401b81a902da2df4085406f8882110c69140679a5a006c53685c700ce1c2406e40679a5a006c5368cfb14be13c40bb8d2302aa3662009c9d700a21c04009808d0d1a03642e0801d006e06a449f807d044a01fc2d78261047a006c0b482b300ce09ac6d084dd104a1104037808111160c2416d8c850172126404980cd079a2ae2009c7010026023653685c70d9a0372009c03708861c040d4808d0006089410a82130026027420586cd03160e3c037409d8b4206a410a82f501b21a3404e8269015a209204ec1a90222168401b828b05fa0f9c62e810a811b00dc221809d0e0206a4130808d01b205a4159809516fa05b2046c07d127e0e3c03ac6cd00dd004e03e893f128210ec2d5867718e21efc0f38013071e0fec0374037835200dc08680a9006e10dc49f807d044a01fc187839506fa031c1ea811d00ea02340af81d4811b089421b803700fe031c08e80750152023406780bb02ae0a1c3978108823b305c2578178818f00dc03e8311044a10dc054808d019e02ec0d4816f0c32065c065872b02121d0a054c08d006e06a421b807d044a00bc188807700e6056c0ca8196811b033c05d8437044a048c6e885e30b421cac3ec8673086e1efc2d185ad044a00dc49f807d06fa08c411c80a9005e01cc04680c7189a1c541044115946e0bf415f40bb806e03aa04fc2b5012e1a2c2d08029010a0a341f482250dfe108c435403799ca006c0a78097013e1a2c08a800d017600dc2e6811d19521c044508173022d045604f8087022a36645c9875b1b32110400d8437005e057208ac09f0572021c067801b0ce6025c014828f0fba15c421b816a813f1b3466d801f013e03b620b8430813f006c0a780970352021c00d801d013e1b3466d8049022a0bd407680290b42008c2e380510ce60a3c1128b91048e341412581fb03fe0ab44d187dd0ae21f3c208872b0c1a1f645df4115842a2e2c10b40ed8b8e045436680ec822b006c0d48d41006e2efa076c01b0e12020201bc191006e16841ee868d03b233946cc8b9303160ad4076875b0b722094654858b114204540b9819b8e02045a0c5c01b00a21c2407e86cd0092062c037419989ba045a0c8c5a9086e00bc11287bf032a01ca01cc5a10071047e5c9811e831700f412f418780020c62023c59d008d0616138829e817b358405e418387ba1f5a0bec02902f905d612d804482e7217436641718792067205fc28f017d05b61d280448297035c25f4147800235520a0cd930e8904f66d880bc813f325c04f40db81b6011209ac2b9028104be6ba8a5e824b00f40a3411d8e4e0112053c0a70039012e20c804a820f110408340f7888603da080c01d029503fe1df896281f320340e140ed907e0112072c01d0d3d038600e8c2881bb007437d4081803a2642037c01d0cd101ae15381fd05550076035801b0eea007400080a8803b01bc035801b0eea01ec00e84a7092a05e203dc493094a05e200ec20300d6006c03d844100d6006c3ba806f01ba10dc2cf84350922108c3bb876f0ea60274028808110922fc400e40818cae006c43b88851062068c3988d86803b167c32b801b0ea62fdc0728d870e621d3449788c70102007450a838d0732)) (q (ReplayFast.packedGroup 6 0x6f40068001003600ac0258033051e10ac0b4803b01aa112c08d8059009a137438a80f710ea002402488890bd2205c61f8770804f0034003801300aa009c444804701fe006c01d80d500ce043c5c9880b00ae341a033c00d000e004c02a80271112011c07f868b02d200ec01e85dd00a21fbc43f80bd012a0ef42208d6280ab003400980070572006c06a84d10e1e00a402a805b80b2202c55b814c80b300340b4803b0332046a02ac00d000e006c01d80d500aa043c5c98c971762202c6838bed00af0c2405e4055801a001c00d870f09a2004c0b482b9007a1d6c11785dd00ae20e443f805506ee0ef439e83a91009015e006802907ba00ec06a80510b121f6a02ac00d0bba08bc3ad8169057200ec3f7883910fe025405e8377077a11041d6814680a30034003875b0b720ae4430817300cd009e0068013000e0ae406a8c610896043c00685dd045e05a401d818f187e01741de808b088202c40a34007800e004c0008c6d11a61d0462c85e905ea0a2462f8c970426209437f8219156e31fc416805308d2000421580271afa01442ff4053800217a432a865d00e9014601e872b0e621c3c3b581210f99013601f80c500a900ae399828f0052109450c4027801a000406a8020801f003406a83dd00521f4445f4007801a03540078007004308dc0094007801a3394003808f077e003c0bc84410b721a2c01d804d021a31942c7837f004e0f74010816300560eec1f187f9187e037c625402b809a004c345872d0e060f243f586aa80430034086858f06fe0f742cb8c65178e0134047803d0196335c1dc80bf03a633341a7839b1b99002668b8116800f05e4220800f051e16e4345803d002601342ee8047111222440c783e10792008400480071895008600680d501f6026c0a180cb1919003e0078c6d001a003c64b8b93002600f43a088d318b219442f48139056e0a243da8c5f0e62084c1cc88270dfe08643f2882d08960142007cce500260e8c0bc8441088a112400782fd18ca01ec01080791b8d008600685dd0b72167c1ee834f03060a1439e827c801f004c1d1859f0052003c4ad800f0746004c2cf8ce502f211242228021001a00a41f486f10135008600983a307ba167c2ee807100fa01b2007c00d07460f74009859f0bba01c434c805b00ae016400a8ce502f21124222803d08460204007887f10fa30ac43881130196104436480210e1e2f2433c867b005617dc39587cd0ec20224185803d00a60a0a010c30b007a183c68982190042083c141838307360752007cce500b6005402c80570102108c1d183dd0026167c2ee80710616003c405880718fe1fec0424081801a004c1d1842708460f742cf85dd00e20c2c2dc803d09c2137c03e887f031e30ac43388ad0d1e1b5c36a86cb10b21434225885f1056032c2ad82f908221b2456f8add0f761cc43d5407d89ba004c0bc844100f901c60068289069d016e67281790892111400985dd0b720e8c2cf802907ba016c0388dc700f201ee2f5810c80f303a46704071801a076434887e710d9016e6728179089211141d180130b3e00a402d807112b6003403880d5074600a4040806d025a044c0a287e080db05e4220801307921c3c18586990bba16e401e80cb179201e421a807b189a1d4c3b0862f183208b4141820f073e01b40e9407982f2110400983c9061617741d1859f007a003c20886c9101619e433d8c7f005617e2038c00d01aa0e8c1ee80290026020434c85dd0b72167c01d803d084601c443f887d185621843ed88710226162406584110d9201e43878bc90cf219ec01585f70e561f343a987610dc604d4044c08902ae3062015c30b0d32086465a820f004200ac11c807f9622337203cc00d0b721d5468986e3004204d2038c00d084603541d18029002602041858179088216e41e480790e1e003c405880718fe1fec038812d028a03d2007c00d02f2110400983c90bba16e401d80d50226032c5e4800f0d9208b431287531b09016e1d1801319ca05e4220859f00fe016c39881ad0791016e26e805a80ff108c26e83a301023394009859f00fe1fe4437830b010a22145fb808d0c1e016a046c00d043208541078593045a22ac09e801f19690216006842302f211042dc83a300520f2403c870f013601c2040c00d00520c9203fc4dd02f21104009818f00fb0f2402d407182f211042ee859f007a032c5e486c900e2189439583f880f3177410c85f307ea083a03bc01300d30004636400d801a2072028c3390666050c093400d809e0edc03480130bba102c0068051082e16e41ee859f00520c9c5e24069809e0edc034800d03b2014434885b911f220242c685931ace004c21585dd016a1ffc412888f021a003406b8069051231dc13382af018609e2039c2af01c101a6006804500260edc02882b5010a2094434881d000204c4034808680d71fc40224069831a0172029c39f070e0752027c001002500b65e4815100f1004e009802d1129004e0098096809b16740094037808a1a62016c013012e00dc49f807f045a110c016804f10fe16042dc8171009a18a2027c82300fa0bd40d48013012e043407585810d220d8405b83b6809b004c01b809700fe110c49f807d072a0bd41be822d01d616142c0804d005e0edc15b80d900d609aa026c5850aee004c091843b0846025c0d4810d01d6) (ReplayFast.packedGroup 5 0x1c02e802710fa005400b8c0b09a9000e009800100063394007400380260004672800d000e004c0008d990882134c08c842b002200ac0198a5f0d160f7401d802f0bba16e4012830b007e0ffc024809d006a08b41188641000600dc00c87ef012a00546f3800a8033003461588670032046a01bc00d000e297c157813517ba16440a4866c80070034345800709a60f74009800102323664220803b0bba16e43998037012202540588003002a302c43e86290d92108c01c40378d16001c6cc8441002617742dc87ef0fea328c443862f0d9e12a2016c03d005900d610b820f0b1e165c10e814912d100ce006802b0d160f7400985dd0b72001c0ec80d9056e0d3c05a828b104a05641dd8c65117100ae34585b90026001c1e481830eaa1c0c43f8a5f10c2328c18586dd030a352a013c00d045e05a401d80131b2e0172008c00709a900260038235050a003434580d2800f004c004800719ca0004031400f81e61222004c009000e03cc00940098912001e006803b000e0ae40b480090006004c007840b19ca000420780350826105464b80db0b3e10940bf83e50d521374420887518c204fc011804908960044345802a802300342f481dd02d2006c01e80370e1e30c458885b10d7e337413f820905ea0ba46a187cd0ed218dc1b980610425003e00680090026003c00085e90856000c00382b900221a2c013880710b60304354828f19e5009e006800705720024001800f00221a2c0098001192e07740b4801b0076035408d80590096137438a8713005621d4019803f00922fd4104806b1992087c0f182731a110046006801300360354268870f00b5003e0068013000e0ae406a800f0d160044057810f0d52201c42d804680230034007868b0012004c2158017002a001c15c85b9045e1774028858b10fe202c1de805d089611040658146801f0034009800702d20ae400d80d5008a00dc3878059101630ac434830918fe20e40078b931762047c64b81dd0bd233240088d43004600fc2d282f500fd003e006801b0e1e10ac0b482b9007a1d6c11785dd077a01741bb8655030e11041d487d3084612dc0a083ad01950026006800702d20ae400d803b007a00242058ce5081e104c20a80db0026167c45f800102fe003c212884113aa325c26e85870b1204fc43988750d5207742f48023009200ac6188b11006e1c3c2d8827f04121afc17487d30f9a19543a98b8d0bf20ca414b4009801a009c02a868b0026001c15c800901fe012c4058ab706120c0405181ea809700340008c97000e05a415c801b007600f406a844b0236335c1e584dd03a210042a6837316ad0026215828f0e66))) (q (q (ReplayFast.packedGroup 4 0x31d444486ff07261b3403940098006001c0378003001a004c399812b0b3e0004084868d18ea032c444888f0dfe31fc07e849b003e344a003c0030b8e1b340804005803a000e0068013000e000c005801b057200146318b3908b2306c20584dd178203643488045182a09ac2ce8825104e1bfc55b87e5105a0024007803d081e038c0a9400f82b200bc59c8c65045100261218ba30e662f3c19986b50155001600380050c8200340078005001603fc0b480030026001c34880450b5e005c2ce81750086077426e86cf10ea008c01f80d10011003e003800500062e4c0184005801a002c15c8003000e003c00c8a5f000a00340598181075a05a40ee8557007e034446f8daf11b9001600680070032297c00980110e661674345800f001605a401d82b90036000c11a806509a60a4414d84250d622864444888f000a318455b811b173213740ee85570816045c01f80490c45006600680130006001c02f401781060032005c00300161d0200ac159005e008c606821b01ce040a005c00318da004400780070006325c0098c590bd2014c10982190e9e002a007c003000e0972005c00d00261674399828b0bfe1a0c0bd4003801a004c00385b90002000c3ad800b18c62f042268bb701dd002e00180130002001c00584410391002e00985dd0b72) (ReplayFast.packedGroup 3 0xc004800d01fa007c03780f1000e03b43f1812d0015001e001800d0012001c07e801f00de1a3414680290b420bec0948c651432003c211812d0369003e00680d51bfa1ac2005c009001a04ec0008417063500260098003000e01bc006800905661fc2004c003001a002c0048d2d01b2004c09b88d303ba000c3498311061e2fbc6408b9308a233142d28687198e1364452400b80060024696800d0026002c2ce8001001200bc2698ce5008231dc01680cb111e31fc689400b89aa0026006800901aa008400340098006004c000800908660dfc33b859100160b2c050400b8006004c000837f0b22163c2c683a30d1a)) (q (ReplayFast.packedGroup 2 0x366407e81930826008c024835b002a039c0d88234801b00340048011001e03fc0b480070502010a008c009001a002c0098001000e003c07c87ef104619042f480d902d9003e004801300d2002e00480070062001c004804318ca125409940078006003403780070316102c06d840e800f001c0048076800f) (ReplayFast.packedGroup 1 0xe000c000800508b234e2003cc970007013c04380018006002400280070016004c000800d0882))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok529290 : (runProg 6 (evenMask 217) (s529290,get4 s529290 0) p529290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112256.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z1007 := (m.upC 19 1 [18, 17] (by decide))
  have Z1008 := (m.upC 19 1 [18, 23] (by decide))
  have Z1009 := (m.upC 19 1 [18, 27] (by decide))
  have Z1010 := (m.upC 19 1 [18, 3] (by decide))
  have Z1011 := (m.upC 19 1 [18, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 23] (by decide))
  have Z1013 := (m.upC 19 1 [17, 27] (by decide))
  have Z1016 := (m.upC 19 1 [23, 27] (by decide))
  have Z1017 := (m.upC 19 1 [23, 3] (by decide))
  have Z1018 := (m.upC 19 1 [23, 51] (by decide))
  have Z1019 := (m.upC 19 1 [27, 3] (by decide))
  have Z1020 := (m.upC 19 1 [27, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [18, 17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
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
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4365 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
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
  have Z5651 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5873 := (m.poolC false [5] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [6] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [9] [] 0 0 (by decide))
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
  intro h6 h21 h35 h44 h76 h106
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u20 := Z989
  have u84 := Z990
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u70 := (R Z5873 u6 6)
  have u85 := (R Z5878 u21 21)
  have u99 := (R Z5883 u35 35)
  have u108 := (R Z5885 u44 44)
  have u69 := (R u85 (R u70 (R u65 Z226 65) 70) 85)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s529290 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3418,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1017 84),Z5288,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u99 (R Z1812 u97 97) 99),Z2763⟩,⟨⟨Z308,Z3822,Z308,Z308⟩,⟨(R Z1286 u81 81),Z5583,(R Z1286 u81 81),(R Z1286 u81 81)⟩,Z2050,Z2889⟩,⟨⟨(R u106 Z505 106),Z4834,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1477,Z5745,Z1477,Z1477⟩,(R u108 Z2276 108),Z3052⟩,⟨⟨Z771,Z5062,Z771,Z771⟩,⟨Z1583,Z5884,Z1583,Z1583⟩,(R u49 Z2497 49),Z3262⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3555,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R u70 Z1110 70) 85),Z5369,(R u85 (R u70 Z1110 70) 85),(R u85 (R u70 Z1110 70) 85)⟩,(R (R Z1920 u69 69) u97 97),Z2791⟩,⟨⟨Z336,Z3857,Z336,Z336⟩,⟨Z1326,Z5619,Z1326,Z1326⟩,Z2066,(R u113 Z2937 113)⟩,⟨⟨(R Z559 u76 76),Z4878,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1508,Z5781,Z1508,Z1508⟩,(R u109 Z2323 109),(R u109 Z3143 109)⟩,⟨⟨Z791,Z5183,Z791,Z791⟩,Z1599,(R u49 Z2530 49),Z3280⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1170 85),Z5478,(R u85 Z1170 85),(R u85 Z1170 85)⟩,Z1977,Z2830⟩,⟨⟨Z388,Z4607,Z388,Z388⟩,⟨Z1373,Z5645,Z1373,Z1373⟩,(R u109 Z2122 109),(R u106 Z2991 106)⟩,⟨⟨(R Z665 u69 69),(R Z4928 u76 76),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1530,Z5813,Z1530,Z1530⟩,(R u109 Z2410 109),Z3199⟩,⟨⟨Z812,Z5223,Z812,Z812⟩,Z1640,(R u113 Z2612 113),Z3304⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3763,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨Z1248,Z5519,Z1248,Z1248⟩,Z2032,Z2868⟩,⟨⟨(R u65 Z441 65),Z4775,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1391,Z5703,Z1391,Z1391⟩,Z2208,Z3024⟩,⟨⟨Z724,(R Z5011 u76 76),Z724,Z724⟩,⟨Z1560,Z5864,Z1560,Z1560⟩,(R u108 Z2468 108),Z3241⟩,⟨⟨(R u84 Z924 84),Z5263,(R u84 Z924 84),(R u84 Z924 84)⟩,(R Z1733 u42 42),(R u113 Z2712 113),Z3324⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3425,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1022 84),Z5299,(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R u99 (R Z1817 u97 97) 99),Z2774⟩,⟨⟨Z320,Z3842,Z320,Z320⟩,⟨Z1294,Z5597,Z1294,Z1294⟩,Z2054,Z2893⟩,⟨⟨Z518,Z4845,Z518,Z518⟩,⟨(R u85 Z1482 85),Z5749,(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u108 Z2285 108),(R u108 Z3084 108)⟩,⟨⟨Z775,Z5101,Z775,Z775⟩,⟨Z1587,Z5889,Z1587,Z1587⟩,(R u49 Z2503 49),Z3267⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3561,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u70 Z1121 70),Z5442,(R u70 Z1121 70),(R u70 Z1121 70)⟩,(R u70 Z1954 70),Z2810⟩,⟨⟨(R Z348 u69 69),Z3875,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1338,Z5623,Z1338,Z1338⟩,Z2072,Z2959⟩,⟨⟨(R Z563 u76 76),Z4896,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1515,Z5787,Z1515,Z1515⟩,(R u109 Z2327 109),Z3153⟩,⟨⟨Z796,Z5189,Z796,Z796⟩,Z1606,(R u113 Z2553 113),Z3284⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3639,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u84 Z1209 84),Z5487,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u99 Z2008 99),Z2834⟩,⟨⟨(R u70 Z393 70),Z4729,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨Z1379,Z5649,Z1379,Z1379⟩,(R u106 Z2170 106),Z3000⟩,⟨⟨(R u70 Z699 70),(R Z4933 u76 76),(R u70 Z699 70),(R u70 Z699 70)⟩,⟨Z1541,Z5826,Z1541,Z1541⟩,(R u109 Z2421 109),Z3206⟩,⟨⟨Z819,Z5236,Z819,Z819⟩,Z1647,(R u113 (R u99 Z2617 99) 113),Z3311⟩⟩,⟨⟨⟨(R u70 Z291 70),Z3771,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1260,Z5546,Z1260,Z1260⟩,Z2037,Z2874⟩,⟨⟨(R u65 Z449 65),Z4802,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u84 Z1425 84),Z5716,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u108 (R u99 Z2223 99) 108),Z3031⟩,⟨⟨Z741,(R Z5031 u76 76),Z741,Z741⟩,⟨Z1569,Z5869,Z1569,Z1569⟩,(R u108 Z2474 108),Z3245⟩,⟨⟨(R u84 Z969 84),Z5267,(R u84 Z969 84),(R u84 Z969 84)⟩,(R Z1737 u42 42),(R u113 (R u85 Z2720 85) 113),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3433,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 (R Z1071 u81 81) 85),Z5306,(R u85 (R Z1071 u81 81) 85),(R u85 (R Z1071 u81 81) 85)⟩,(R u108 (R u99 Z1849 99) 108),Z2779⟩,⟨⟨Z324,Z3848,Z324,Z324⟩,⟨Z1317,Z5604,Z1317,Z1317⟩,Z2058,(R u49 Z2908 49)⟩,⟨⟨Z533,Z4857,Z533,Z533⟩,⟨(R u85 Z1488 85),Z5756,(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R u109 Z2315 109),(R u108 Z3094 108)⟩,⟨⟨Z782,Z5119,Z782,Z782⟩,Z1591,(R u113 Z2508 113),Z3272⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3601,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u85 Z1157 85),Z5460,(R u85 Z1157 85),(R u85 Z1157 85)⟩,Z1962,Z2816⟩,⟨⟨Z353,Z3889,Z353,Z353⟩,⟨Z1348,Z5631,Z1348,Z1348⟩,Z2077,(R Z2971 u42 42)⟩,⟨⟨(R Z591 u44 44),Z4900,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1521,Z5803,Z1521,Z1521⟩,(R u109 Z2358 109),Z3173⟩,⟨⟨Z800,Z5210,Z800,Z800⟩,Z1616,(R u113 Z2557 113),Z3288⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3691,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1219 84),Z5504,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u99 Z2015 99),Z2838⟩,⟨⟨Z404,(R Z4747 u76 76),Z404,Z404⟩,⟨Z1383,Z5659,Z1383,Z1383⟩,(R u108 (R u106 Z2176 106) 108),Z3006⟩,⟨⟨(R u70 Z708 70),(R Z4962 u76 76),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1548,Z5832,Z1548,Z1548⟩,Z2433,Z3210⟩,⟨⟨(R Z826 u76 76),Z5242,(R Z826 u76 76),(R Z826 u76 76)⟩,Z1653,(R u84 Z2670 84),Z3315⟩⟩,⟨⟨⟨(R u70 (R Z295 u69 69) 70),Z3811,(R u70 (R Z295 u69 69) 70),(R u70 (R Z295 u69 69) 70)⟩,⟨Z1267,Z5561,Z1267,Z1267⟩,Z2041,Z2878⟩,⟨⟨Z471,Z4812,Z471,Z471⟩,⟨(R u84 Z1438 84),Z5727,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u99 Z2232 99),Z3043⟩,⟨⟨Z755,(R Z5046 u76 76),Z755,Z755⟩,⟨Z1575,Z5874,Z1575,Z1575⟩,Z2481,Z3252⟩,⟨⟨(R u84 Z1007 84),Z5276,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u106 Z1758 106),Z2749,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3469,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1076,Z5310,Z1076,Z1076⟩,(R u108 Z1858 108),Z2784⟩,⟨⟨Z332,Z3853,Z332,Z332⟩,⟨Z1321,Z5609,Z1321,Z1321⟩,Z2062,(R u113 Z2928 113)⟩,⟨⟨Z537,Z4864,Z537,Z537⟩,⟨Z1500,Z5760,Z1500,Z1500⟩,(R u109 Z2319 109),(R u109 Z3134 109)⟩,⟨⟨Z786,Z5144,Z786,Z786⟩,Z1595,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3276⟩⟩,⟨⟨⟨Z88,Z3609,Z88,Z88⟩,⟨(R u85 Z1166 85),Z5469,(R u85 Z1166 85),(R u85 Z1166 85)⟩,(R u70 Z1968 70),Z2823⟩,⟨⟨(R u70 Z381 70),Z4445,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨Z1360,Z5641,Z1360,Z1360⟩,Z2082,(R u106 Z2984 106)⟩,⟨⟨(R u109 Z654 109),(R Z4922 u76 76),(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1525,Z5808,Z1525,Z1525⟩,(R u109 (R u106 Z2362 106) 109),Z3193⟩,⟨⟨Z805,Z5218,Z805,Z805⟩,Z1635,(R u49 Z2586 49),Z3294⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3733,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u84 Z1226 84),Z5511,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u99 Z2022 99),Z2843⟩,⟨⟨(R u1 Z420 1),Z4760,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1387,Z5683,Z1387,Z1387⟩,(R u106 Z2181 106),Z3018⟩,⟨⟨(R u70 Z714 70),(R Z4985 u76 76),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1552,Z5857,Z1552,Z1552⟩,Z2455,Z3220⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5246,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1657,Z2675,Z3320⟩⟩,⟨⟨⟨Z300,Z3817,Z300,Z300⟩,⟨Z1277,Z5578,Z1277,Z1277⟩,Z2045,Z2883⟩,⟨⟨(R Z483 u42 42),Z4824,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1473 u21 21),Z5731,(R Z1473 u21 21),(R Z1473 u21 21)⟩,(R u108 (R u106 Z2270 106) 108),Z3048⟩,⟨⟨Z760,(R Z5052 u76 76),Z760,Z760⟩,⟨Z1579,Z5879,Z1579,Z1579⟩,(R u49 Z2492 49),Z3258⟩,⟨⟨(R u84 Z1011 84),Z5282,(R u84 Z1011 84),(R u84 Z1011 84)⟩,(R u99 Z1798 99),Z2757,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3420,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1018 84),Z5290,(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u99 (R Z1813 u97 97) 99),Z2771⟩,⟨⟨Z309,Z3823,Z309,Z309⟩,⟨(R Z1287 u81 81),Z5584,(R Z1287 u81 81),(R Z1287 u81 81)⟩,Z2051,Z2890⟩,⟨⟨(R Z506 u76 76),Z4835,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u85 Z1478 85),Z5746,(R u85 Z1478 85),(R u85 Z1478 85)⟩,(R u108 (R u106 Z2279 106) 108),Z3053⟩,⟨⟨Z772,Z5068,Z772,Z772⟩,⟨Z1584,Z5886,Z1584,Z1584⟩,(R u49 Z2498 49),Z3263⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3557,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1111 85),Z5422,(R u85 Z1111 85),(R u85 Z1111 85)⟩,Z1924,Z2801⟩,⟨⟨Z345,Z3861,Z345,Z345⟩,⟨Z1331,Z5620,Z1331,Z1331⟩,Z2067,(R u113 Z2939 113)⟩,⟨⟨(R Z560 u76 76),Z4879,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1509,Z5782,Z1509,Z1509⟩,(R u109 Z2324 109),(R u109 Z3145 109)⟩,⟨⟨Z793,Z5185,Z793,Z793⟩,Z1601,(R u113 Z2549 113),Z3281⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3633,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u85 Z1171 85),Z5480,(R u85 Z1171 85),(R u85 Z1171 85)⟩,Z1987,Z2831⟩,⟨⟨Z389,Z4633,Z389,Z389⟩,⟨Z1374,Z5646,Z1374,Z1374⟩,(R u108 (R u106 Z2164 106) 108),(R u106 Z2992 106)⟩,⟨⟨Z671,(R Z4929 u76 76),Z671,Z671⟩,⟨Z1532,Z5814,Z1532,Z1532⟩,(R u109 Z2411 109),Z3201⟩,⟨⟨Z813,Z5226,Z813,Z813⟩,Z1642,(R u113 (R u99 Z2613 99) 113),Z3306⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3765,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1256,Z5520,Z1256,Z1256⟩,Z2033,Z2869⟩,⟨⟨(R u65 Z443 65),Z4779,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1392,Z5708,Z1392,Z1392⟩,(R (R Z2214 u35 35) u44 44),Z3025⟩,⟨⟨Z729,(R Z5017 u76 76),Z729,Z729⟩,⟨Z1561,Z5865,Z1561,Z1561⟩,Z2471,Z3242⟩,⟨⟨(R Z934 u81 81),Z5264,(R Z934 u81 81),(R Z934 u81 81)⟩,(R Z1734 u42 42),(R u113 (R u85 Z2714 85) 113),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3427,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 Z1051 85),Z5301,(R u85 Z1051 85),(R u85 Z1051 85)⟩,Z1818,Z2776⟩,⟨⟨Z321,Z3843,Z321,Z321⟩,⟨Z1295,Z5600,Z1295,Z1295⟩,Z2055,(R u49 Z2895 49)⟩,⟨⟨Z519,Z4854,Z519,Z519⟩,⟨(R u85 Z1484 85),Z5750,(R u85 Z1484 85),(R u85 Z1484 85)⟩,(R u108 (R Z2293 u76 76) 108),(R u108 Z3086 108)⟩,⟨⟨Z776,Z5109,Z776,Z776⟩,⟨Z1588,Z5890,Z1588,Z1588⟩,(R u49 Z2505 49),Z3269⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3595,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1122 70),Z5443,(R u70 Z1122 70),(R u70 Z1122 70)⟩,Z1956,Z2811⟩,⟨⟨(R Z349 u69 69),Z3881,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1339,Z5624,Z1339,Z1339⟩,Z2073,(R Z2967 u42 42)⟩,⟨⟨Z564,Z4897,Z564,Z564⟩,⟨Z1516,Z5792,Z1516,Z1516⟩,(R u109 Z2328 109),Z3158⟩,⟨⟨Z797,Z5190,Z797,Z797⟩,Z1608,(R u113 Z2554 113),Z3285⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3641,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u84 Z1213 84),Z5499,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u99 Z2009 99),Z2835⟩,⟨⟨(R u70 Z394 70),(R Z4734 u76 76),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1380,Z5651,Z1380,Z1380⟩,(R u108 (R u106 Z2173 106) 108),Z3002⟩,⟨⟨Z700,(R Z4935 u76 76),Z700,Z700⟩,⟨Z1542,Z5828,Z1542,Z1542⟩,(R u109 Z2422 109),Z3207⟩,⟨⟨Z823,Z5238,Z823,Z823⟩,Z1648,(R u84 Z2661 84),Z3312⟩⟩,⟨⟨⟨(R u70 Z292 70),Z3773,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨Z1261,Z5549,Z1261,Z1261⟩,Z2038,Z2875⟩,⟨⟨(R u65 Z452 65),Z4805,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z1429 84),Z5717,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u108 (R u99 Z2224 99) 108),Z3032⟩,⟨⟨Z751,(R Z5032 u76 76),Z751,Z751⟩,⟨Z1572,Z5870,Z1572,Z1572⟩,(R u108 Z2478 108),Z3246⟩,⟨⟨(R u84 Z970 84),Z5272,(R u84 Z970 84),(R u84 Z970 84)⟩,(R Z1738 u42 42),(R u113 (R u85 Z2725 85) 113),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3434,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u85 (R (R Z1072 u69 69) u81 81) 85),Z5307,(R u85 (R (R Z1072 u69 69) u81 81) 85),(R u85 (R (R Z1072 u69 69) u81 81) 85)⟩,(R u108 (R u99 Z1852 99) 108),Z2781⟩,⟨⟨Z325,Z3849,Z325,Z325⟩,⟨Z1318,Z5605,Z1318,Z1318⟩,Z2059,(R u113 Z2921 113)⟩,⟨⟨Z534,Z4858,Z534,Z534⟩,⟨(R u85 Z1490 85),Z5757,(R u85 Z1490 85),(R u85 Z1490 85)⟩,(R u109 Z2316 109),(R u108 Z3095 108)⟩,⟨⟨Z783,Z5121,Z783,Z783⟩,Z1592,(R u113 Z2511 113),Z3273⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3604,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u85 Z1158 85),Z5462,(R u85 Z1158 85),(R u85 Z1158 85)⟩,(R u70 Z1963 70),Z2819⟩,⟨⟨Z362,Z3890,Z362,Z362⟩,⟨Z1353,Z5638,Z1353,Z1353⟩,Z2078,(R Z2972 u42 42)⟩,⟨⟨(R u45 Z628 45),Z4901,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1522,Z5805,Z1522,Z1522⟩,(R u109 Z2359 109),Z3176⟩,⟨⟨Z801,Z5211,Z801,Z801⟩,Z1622,(R u113 Z2558 113),Z3289⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3692,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1220 84),Z5505,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u99 Z2016 99),Z2839⟩,⟨⟨Z406,Z4751,Z406,Z406⟩,⟨Z1384,Z5667,Z1384,Z1384⟩,(R u108 (R u106 Z2177 106) 108),Z3009⟩,⟨⟨Z709,(R Z4965 u76 76),Z709,Z709⟩,⟨Z1549,Z5833,Z1549,Z1549⟩,Z2435,Z3211⟩,⟨⟨Z827,Z5243,Z827,Z827⟩,Z1654,(R u84 Z2672 84),Z3316⟩⟩,⟨⟨⟨(R u70 (R Z296 u69 69) 70),Z3813,(R u70 (R Z296 u69 69) 70),(R u70 (R Z296 u69 69) 70)⟩,⟨Z1268,Z5562,Z1268,Z1268⟩,Z2042,Z2880⟩,⟨⟨Z480,Z4817,Z480,Z480⟩,⟨(R Z1443 u76 76),Z5728,(R Z1443 u76 76),(R Z1443 u76 76)⟩,(R u99 Z2233 99),Z3044⟩,⟨⟨Z756,(R Z5047 u76 76),Z756,Z756⟩,⟨Z1576,Z5875,Z1576,Z1576⟩,Z2485,Z3254⟩,⟨⟨(R u84 Z1008 84),Z5277,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R Z1761 u97 97),Z2750,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3470,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 Z1104 85),Z5311,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u109 Z1899 109),Z2785⟩,⟨⟨Z333,Z3854,Z333,Z333⟩,⟨Z1322,Z5615,Z1322,Z1322⟩,Z2063,(R u113 Z2930 113)⟩,⟨⟨Z538,Z4867,Z538,Z538⟩,⟨Z1502,Z5763,Z1502,Z1502⟩,(R u109 Z2320 109),(R u109 Z3137 109)⟩,⟨⟨Z788,Z5147,Z788,Z788⟩,Z1596,Z2522,Z3277⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3610,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1167 85),Z5472,(R u85 Z1167 85),(R u85 Z1167 85)⟩,(R u70 Z1969 70),Z2827⟩,⟨⟨(R u70 Z382 70),Z4509,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1368,Z5642,Z1368,Z1368⟩,(R u109 (R u106 Z2110 106) 109),Z2985⟩,⟨⟨(R u109 Z657 109),(R Z4924 u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1526,Z5810,Z1526,Z1526⟩,(R u109 Z2363 109),Z3195⟩,⟨⟨Z806,Z5219,Z806,Z806⟩,Z1636,(R u113 Z2602 113),Z3295⟩⟩,⟨⟨⟨(R u70 Z284 70),Z3739,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R u84 Z1227 84),Z5512,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2027,Z2848⟩,⟨⟨(R u65 Z434 65),Z4764,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,Z5698,Z1388,Z1388⟩,(R u106 Z2187 106),Z3020⟩,⟨⟨(R u70 Z715 70),(R Z4988 u76 76),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1553,Z5858,Z1553,Z1553⟩,(R Z2457 u44 44),Z3229⟩,⟨⟨(R u84 Z920 84),Z5258,(R u84 Z920 84),(R u84 Z920 84)⟩,Z1658,Z2681,Z3321⟩⟩,⟨⟨⟨Z302,Z3818,Z302,Z302⟩,⟨(R Z1282 u81 81),Z5579,(R Z1282 u81 81),(R Z1282 u81 81)⟩,Z2047,Z2886⟩,⟨⟨(R Z484 u42 42),Z4829,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1474,Z5741,Z1474,Z1474⟩,(R u108 (R u106 Z2271 106) 108),Z3049⟩,⟨⟨Z761,(R Z5053 u76 76),Z761,Z761⟩,⟨Z1580,Z5880,Z1580,Z1580⟩,(R u49 Z2494 49),Z3259⟩,⟨⟨(R u84 Z1012 84),Z5283,(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u99 Z1800 99),Z2758,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3422,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1019 84),Z5291,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u99 (R Z1814 u97 97) 99),Z2772⟩,⟨⟨Z314,Z3824,Z314,Z314⟩,⟨Z1288,Z5593,Z1288,Z1288⟩,Z2052,Z2891⟩,⟨⟨Z512,Z4836,Z512,Z512⟩,⟨Z1479,Z5747,Z1479,Z1479⟩,(R u108 (R u106 Z2280 106) 108),Z3079⟩,⟨⟨Z773,Z5093,Z773,Z773⟩,⟨Z1585,Z5887,Z1585,Z1585⟩,(R u49 Z2499 49),Z3264⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3559,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u85 (R u70 Z1112 70) 85),Z5430,(R u85 (R u70 Z1112 70) 85),(R u85 (R u70 Z1112 70) 85)⟩,Z1936,Z2808⟩,⟨⟨Z346,Z3866,Z346,Z346⟩,⟨Z1333,Z5621,Z1333,Z1333⟩,Z2068,Z2942⟩,⟨⟨(R Z561 u76 76),Z4894,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1512,Z5784,Z1512,Z1512⟩,(R u109 Z2325 109),(R u109 Z3147 109)⟩,⟨⟨Z794,Z5187,Z794,Z794⟩,Z1603,(R u113 Z2550 113),Z3282⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1173,Z5483,Z1173,Z1173⟩,(R u99 Z2004 99),Z2832⟩,⟨⟨(R u70 Z390 70),Z4635,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1377,Z5647,Z1377,Z1377⟩,(R u108 (R u106 Z2165 106) 108),Z2994⟩,⟨⟨Z683,(R Z4931 u76 76),Z683,Z683⟩,⟨Z1536,Z5815,Z1536,Z1536⟩,(R u109 Z2419 109),Z3202⟩,⟨⟨Z817,Z5230,Z817,Z817⟩,Z1644,(R u113 Z2614 113),Z3307⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3767,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1257,Z5540,Z1257,Z1257⟩,Z2034,Z2870⟩,⟨⟨(R u65 Z446 65),Z4780,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,Z5712,Z1393,Z1393⟩,(R u108 (R u99 Z2217 99) 108),Z3026⟩,⟨⟨Z730,(R Z5025 u76 76),Z730,Z730⟩,⟨Z1565,Z5866,Z1565,Z1565⟩,(R u108 Z2472 108),Z3243⟩,⟨⟨(R u84 Z967 84),Z5265,(R u84 Z967 84),(R u84 Z967 84)⟩,Z1735,(R u113 Z2718 113),Z3326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3428,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1064 85),Z5303,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u99 Z1845 99),Z2777⟩,⟨⟨Z322,Z3845,Z322,Z322⟩,⟨Z1298,Z5602,Z1298,Z1298⟩,Z2056,(R u49 Z2902 49)⟩,⟨⟨Z522,Z4855,Z522,Z522⟩,⟨Z1486,Z5751,Z1486,Z1486⟩,(R u45 Z2312 45),(R u108 Z3088 108)⟩,⟨⟨Z777,Z5112,Z777,Z777⟩,Z1589,(R u113 Z2506 113),Z3270⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3598,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1129,Z5456,Z1129,Z1129⟩,(R u70 Z1957 70),Z2812⟩,⟨⟨(R Z350 u69 69),Z3887,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1340,Z5627,Z1340,Z1340⟩,Z2074,Z2968⟩,⟨⟨Z566,Z4898,Z566,Z566⟩,⟨Z1518,Z5793,Z1518,Z1518⟩,(R u109 (R u106 Z2356 106) 109),Z3169⟩,⟨⟨Z798,Z5203,Z798,Z798⟩,Z1609,(R u113 Z2555 113),Z3286⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3689,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1214 84),Z5502,(R u84 Z1214 84),(R u84 Z1214 84)⟩,(R u99 Z2010 99),Z2836⟩,⟨⟨(R u70 Z395 70),(R Z4740 u76 76),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1381,Z5652,Z1381,Z1381⟩,(R u108 (R u106 Z2174 106) 108),Z3004⟩,⟨⟨(R u70 Z702 70),(R Z4936 u76 76),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1545,Z5829,Z1545,Z1545⟩,(R u109 Z2423 109),Z3208⟩,⟨⟨(R Z824 u76 76),Z5239,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1651,(R u84 Z2663 84),Z3313⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3774,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨Z1262,Z5554,Z1262,Z1262⟩,Z2039,Z2876⟩,⟨⟨Z455,Z4808,Z455,Z455⟩,⟨(R u84 Z1431 84),Z5720,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u99 Z2229 99),Z3038⟩,⟨⟨Z752,(R Z5034 u76 76),Z752,Z752⟩,⟨Z1573,Z5871,Z1573,Z1573⟩,(R u108 Z2479 108),Z3248⟩,⟨⟨(R u84 Z971 84),Z5273,(R u84 Z971 84),(R u84 Z971 84)⟩,(R u106 Z1753 106),(R u113 (R u85 Z2726 85) 113),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3451,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u85 (R (R Z1074 u69 69) u81 81) 85),Z5308,(R u85 (R (R Z1074 u69 69) u81 81) 85),(R u85 (R (R Z1074 u69 69) u81 81) 85)⟩,(R u108 (R u99 Z1853 99) 108),Z2782⟩,⟨⟨Z326,Z3850,Z326,Z326⟩,⟨Z1319,Z5606,Z1319,Z1319⟩,Z2060,(R u113 Z2924 113)⟩,⟨⟨Z535,Z4859,Z535,Z535⟩,⟨(R u85 Z1491 85),Z5758,(R u85 Z1491 85),(R u85 Z1491 85)⟩,(R u109 Z2317 109),(R u108 Z3097 108)⟩,⟨⟨Z784,Z5124,Z784,Z784⟩,Z1593,(R u113 Z2512 113),Z3274⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3606,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1159 85),Z5463,(R u85 Z1159 85),(R u85 Z1159 85)⟩,(R u70 Z1965 70),Z2821⟩,⟨⟨(R Z379 u6 6),Z4365,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨Z1354,Z5639,Z1354,Z1354⟩,Z2079,(R u106 Z2978 106)⟩,⟨⟨(R u109 Z648 109),(R Z4904 u76 76),(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1523,Z5806,Z1523,Z1523⟩,(R u109 (R u106 Z2360 106) 109),Z3188⟩,⟨⟨Z802,Z5213,Z802,Z802⟩,Z1633,Z2574,Z3292⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3694,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z1221 84),Z5507,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u99 Z2020 99),Z2840⟩,⟨⟨(R u1 Z408 1),Z4757,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1385,Z5676,Z1385,Z1385⟩,(R u108 (R u106 Z2178 106) 108),Z3011⟩,⟨⟨(R u70 Z711 70),(R Z4974 u76 76),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1550,Z5834,Z1550,Z1550⟩,Z2443,Z3216⟩,⟨⟨(R Z828 u76 76),Z5244,(R Z828 u76 76),(R Z828 u76 76)⟩,Z1655,(R u84 Z2673 84),Z3317⟩⟩,⟨⟨⟨(R u70 (R Z297 u69 69) 70),Z3814,(R u70 (R Z297 u69 69) 70),(R u70 (R Z297 u69 69) 70)⟩,⟨Z1273,Z5564,Z1273,Z1273⟩,Z2043,Z2881⟩,⟨⟨(R Z481 u42 42),Z4821,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1447,Z5729,Z1447,Z1447⟩,(R u99 Z2235 99),Z3046⟩,⟨⟨Z757,(R Z5048 u76 76),Z757,Z757⟩,⟨Z1577,Z5876,Z1577,Z1577⟩,(R u49 Z2490 49),Z3255⟩,⟨⟨(R u84 Z1009 84),Z5280,(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u99 Z1796 99),Z2755,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3471,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 (R u70 Z1105 70) 85),Z5335,(R u85 (R u70 Z1105 70) 85),(R u85 (R u70 Z1105 70) 85)⟩,(R u109 Z1905 109),Z2786⟩,⟨⟨Z334,Z3855,Z334,Z334⟩,⟨Z1323,Z5616,Z1323,Z1323⟩,Z2064,(R u113 Z2933 113)⟩,⟨⟨Z550,Z4871,Z550,Z550⟩,⟨Z1503,Z5779,Z1503,Z1503⟩,(R u109 Z2321 109),(R u109 Z3139 109)⟩,⟨⟨Z789,Z5161,Z789,Z789⟩,Z1597,(R u49 Z2527 49),Z3278⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3612,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1168 85),Z5476,(R u85 Z1168 85),(R u85 Z1168 85)⟩,(R u70 Z1970 70),Z2828⟩,⟨⟨(R u70 Z383 70),Z4553,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1370,Z5643,Z1370,Z1370⟩,(R u109 (R u106 Z2115 106) 109),(R u106 Z2988 106)⟩,⟨⟨(R u109 Z660 109),(R Z4926 u76 76),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1528,Z5811,Z1528,Z1528⟩,(R u109 Z2364 109),Z3197⟩,⟨⟨Z807,Z5220,Z807,Z807⟩,Z1638,(R u113 Z2603 113),Z3298⟩⟩,⟨⟨⟨(R u70 Z285 70),Z3756,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1235,Z5515,Z1235,Z1235⟩,Z2030,Z2854⟩,⟨⟨(R u65 Z437 65),Z4771,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1389,Z5699,Z1389,Z1389⟩,Z2189,Z3021⟩,⟨⟨(R u70 Z717 70),(R Z5008 u76 76),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1554,Z5859,Z1554,Z1554⟩,(R u108 Z2466 108),Z3238⟩,⟨⟨(R u84 Z922 84),Z5260,(R u84 Z922 84),(R u84 Z922 84)⟩,(R u49 (R u1 Z1669 1) 49),(R u49 Z2682 49),Z3322⟩⟩,⟨⟨⟨Z303,Z3820,Z303,Z303⟩,⟨(R Z1283 u81 81),Z5580,(R Z1283 u81 81),(R Z1283 u81 81)⟩,Z2048,Z2887⟩,⟨⟨(R u106 Z492 106),Z4830,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u85 Z1475 85),Z5742,(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u108 Z2273 108),Z3050⟩,⟨⟨Z764,(R Z5054 u76 76),Z764,Z764⟩,⟨Z1581,Z5881,Z1581,Z1581⟩,(R u49 Z2495 49),Z3260⟩,⟨⟨(R u84 Z1013 84),Z5284,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u99 Z1809 99),Z2759,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3424,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1020 84),Z5298,(R u84 Z1020 84),(R u84 Z1020 84)⟩,(R u99 (R Z1815 u97 97) 99),Z2773⟩,⟨⟨Z315,Z3825,Z315,Z315⟩,⟨Z1292,Z5594,Z1292,Z1292⟩,Z2053,Z2892⟩,⟨⟨Z516,Z4837,Z516,Z516⟩,⟨(R u85 Z1481 85),Z5748,(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u108 (R u106 Z2282 106) 108),(R u108 Z3081 108)⟩,⟨⟨Z774,Z5098,Z774,Z774⟩,⟨Z1586,Z5888,Z1586,Z1586⟩,(R u49 Z2501 49),Z3266⟩⟩,⟨⟨⟨Z35,Z3560,Z35,Z35⟩,⟨(R u70 Z1118 70),Z5437,(R u70 Z1118 70),(R u70 Z1118 70)⟩,Z1941,Z2809⟩,⟨⟨(R Z347 u69 69),Z3868,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1337,Z5622,Z1337,Z1337⟩,Z2069,Z2946⟩,⟨⟨(R Z562 u76 76),Z4895,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1514,Z5785,Z1514,Z1514⟩,(R u109 Z2326 109),(R u109 Z3150 109)⟩,⟨⟨Z795,Z5188,Z795,Z795⟩,Z1604,(R u113 Z2551 113),Z3283⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3637,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1180,Z5484,Z1180,Z1180⟩,Z2006,Z2833⟩,⟨⟨(R u70 Z392 70),Z4713,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1378,Z5648,Z1378,Z1378⟩,(R u108 (R u106 Z2166 106) 108),Z2999⟩,⟨⟨Z694,(R Z4932 u76 76),Z694,Z694⟩,⟨Z1539,Z5816,Z1539,Z1539⟩,(R u109 Z2420 109),Z3205⟩,⟨⟨Z818,Z5233,Z818,Z818⟩,Z1646,(R u113 (R u99 Z2615 99) 113),Z3310⟩⟩,⟨⟨⟨(R u70 Z290 70),Z3769,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1259,Z5541,Z1259,Z1259⟩,Z2035,Z2871⟩,⟨⟨(R u65 Z447 65),Z4782,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1422 84),Z5713,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u108 (R u99 Z2220 99) 108),Z3030⟩,⟨⟨Z732,(R Z5027 u76 76),Z732,Z732⟩,⟨Z1566,Z5867,Z1566,Z1566⟩,(R u108 Z2473 108),Z3244⟩,⟨⟨(R u84 Z968 84),Z5266,(R u84 Z968 84),(R u84 Z968 84)⟩,(R Z1736 u42 42),(R u113 Z2719 113),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3430,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 (R (R Z1070 u69 69) u81 81) 85),Z5305,(R u85 (R (R Z1070 u69 69) u81 81) 85),(R u85 (R (R Z1070 u69 69) u81 81) 85)⟩,(R u108 (R u99 Z1846 99) 108),Z2778⟩,⟨⟨Z323,Z3847,Z323,Z323⟩,⟨Z1307,Z5603,Z1307,Z1307⟩,Z2057,(R u49 Z2904 49)⟩,⟨⟨Z531,Z4856,Z531,Z531⟩,⟨(R u85 Z1487 85),Z5752,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u109 Z2313 109),(R u108 Z3090 108)⟩,⟨⟨Z781,Z5114,Z781,Z781⟩,Z1590,(R u113 Z2507 113),Z3271⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3599,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1149,Z5459,Z1149,Z1149⟩,(R u70 Z1960 70),Z2813⟩,⟨⟨(R Z352 u69 69),Z3888,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1341,Z5628,Z1341,Z1341⟩,Z2075,(R Z2970 u42 42)⟩,⟨⟨(R Z590 u44 44),Z4899,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1520,Z5794,Z1520,Z1520⟩,(R u109 Z2357 109),Z3171⟩,⟨⟨Z799,Z5206,Z799,Z799⟩,Z1610,(R u113 Z2556 113),Z3287⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3690,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1215 84),Z5503,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2013,Z2837⟩,⟨⟨Z399,(R Z4742 u76 76),Z399,Z399⟩,⟨Z1382,Z5658,Z1382,Z1382⟩,(R u108 (R u106 Z2175 106) 108),Z3005⟩,⟨⟨(R u70 Z705 70),(R Z4957 u76 76),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1547,Z5830,Z1547,Z1547⟩,(R u109 Z2424 109),Z3209⟩,⟨⟨(R Z825 u76 76),Z5241,(R Z825 u76 76),(R Z825 u76 76)⟩,Z1652,(R u84 Z2667 84),Z3314⟩⟩,⟨⟨⟨(R u70 (R Z294 u69 69) 70),Z3810,(R u70 (R Z294 u69 69) 70),(R u70 (R Z294 u69 69) 70)⟩,⟨Z1264,Z5557,Z1264,Z1264⟩,Z2040,Z2877⟩,⟨⟨Z459,Z4809,Z459,Z459⟩,⟨(R u84 Z1435 84),Z5721,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u99 Z2230 99),Z3041⟩,⟨⟨Z753,(R Z5035 u76 76),Z753,Z753⟩,⟨Z1574,Z5872,Z1574,Z1574⟩,(R u108 Z2480 108),Z3250⟩,⟨⟨(R Z988 u81 81),Z5275,(R Z988 u81 81),(R Z988 u81 81)⟩,(R u106 Z1755 106),Z2734,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3452,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z5309,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,(R u108 Z1855 108),Z2783⟩,⟨⟨Z331,Z3852,Z331,Z331⟩,⟨Z1320,Z5607,Z1320,Z1320⟩,Z2061,(R u113 Z2927 113)⟩,⟨⟨Z536,Z4860,Z536,Z536⟩,⟨Z1496,Z5759,Z1496,Z1496⟩,(R u109 Z2318 109),Z3100⟩,⟨⟨Z785,Z5140,Z785,Z785⟩,Z1594,(R u113 Z2515 113),Z3275⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3608,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1164,Z5464,Z1164,Z1164⟩,(R u70 Z1966 70),Z2822⟩,⟨⟨(R u70 Z380 70),Z4367,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1357,Z5640,Z1357,Z1357⟩,Z2081,Z2979⟩,⟨⟨(R u109 Z651 109),(R Z4910 u76 76),(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1524,Z5807,Z1524,Z1524⟩,(R u109 (R u106 Z2361 106) 109),Z3189⟩,⟨⟨Z803,Z5217,Z803,Z803⟩,Z1634,Z2575,Z3293⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3716,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u84 Z1225 84),Z5508,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u99 Z2021 99),Z2842⟩,⟨⟨(R u1 Z414 1),Z4759,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1386,Z5682,Z1386,Z1386⟩,(R u106 Z2179 106),Z3015⟩,⟨⟨(R u70 Z712 70),(R Z4982 u76 76),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1551,Z5835,Z1551,Z1551⟩,Z2449,Z3218⟩,⟨⟨(R Z829 u76 76),Z5245,(R Z829 u76 76),(R Z829 u76 76)⟩,Z1656,(R u84 Z2674 84),Z3318⟩⟩,⟨⟨⟨(R u70 (R Z298 u69 69) 70),Z3816,(R u70 (R Z298 u69 69) 70),(R u70 (R Z298 u69 69) 70)⟩,⟨Z1274,Z5577,Z1274,Z1274⟩,Z2044,Z2882⟩,⟨⟨(R Z482 u42 42),Z4822,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1448,Z5730,Z1448,Z1448⟩,(R u108 (R u106 Z2269 106) 108),Z3047⟩,⟨⟨Z758,(R Z5051 u76 76),Z758,Z758⟩,⟨Z1578,Z5877,Z1578,Z1578⟩,(R u49 Z2491 49),Z3256⟩,⟨⟨(R u84 Z1010 84),Z5281,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u99 Z1797 99),Z2756,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3553,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R u70 Z1108 70) 85),Z5344,(R u85 (R u70 Z1108 70) 85),(R u85 (R u70 Z1108 70) 85)⟩,(R u109 Z1911 109),Z2787⟩,⟨⟨Z335,Z3856,Z335,Z335⟩,⟨Z1324,Z5617,Z1324,Z1324⟩,Z2065,(R u113 Z2934 113)⟩,⟨⟨Z555,Z4872,Z555,Z555⟩,⟨Z1504,Z5780,Z1504,Z1504⟩,(R u109 Z2322 109),(R u109 Z3141 109)⟩,⟨⟨Z790,Z5168,Z790,Z790⟩,Z1598,(R u49 Z2528 49),Z3279⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3613,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u85 Z1169 85),Z5477,(R u85 Z1169 85),(R u85 Z1169 85)⟩,Z1971,Z2829⟩,⟨⟨Z387,Z4601,Z387,Z387⟩,⟨Z1371,Z5644,Z1371,Z1371⟩,(R u109 (R u106 Z2116 106) 109),(R u106 Z2989 106)⟩,⟨⟨(R u109 Z663 109),(R Z4927 u76 76),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1529,Z5812,Z1529,Z1529⟩,(R u109 Z2365 109),Z3198⟩,⟨⟨Z811,Z5221,Z811,Z811⟩,Z1639,(R u113 (R u99 Z2604 99) 113),Z3299⟩⟩,⟨⟨⟨(R u70 Z286 70),Z3758,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1236,Z5516,Z1236,Z1236⟩,Z2031,Z2867⟩,⟨⟨(R u65 Z440 65),Z4773,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,Z5701,Z1390,Z1390⟩,Z2205,Z3022⟩,⟨⟨Z720,(R Z5010 u76 76),Z720,Z720⟩,⟨Z1555,Z5863,Z1555,Z1555⟩,(R u108 Z2467 108),Z3239⟩,⟨⟨(R u84 Z923 84),Z5262,(R u84 Z923 84),(R u84 Z923 84)⟩,Z1712,(R u113 Z2708 113),Z3323⟩⟩,⟨⟨⟨Z306,Z3821,Z306,Z306⟩,⟨(R Z1285 u81 81),Z5582,(R Z1285 u81 81),(R Z1285 u81 81)⟩,Z2049,Z2888⟩,⟨⟨(R u106 Z504 106),Z4832,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1476,Z5743,Z1476,Z1476⟩,(R u108 Z2274 108),Z3051⟩,⟨⟨Z767,(R Z5055 u76 76),Z767,Z767⟩,⟨Z1582,Z5882,Z1582,Z1582⟩,(R u49 Z2496 49),Z3261⟩,⟨⟨(R u84 Z1016 84),Z5287,(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R u99 Z1810 99),Z2760,Z3417⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529290 ok529290)
