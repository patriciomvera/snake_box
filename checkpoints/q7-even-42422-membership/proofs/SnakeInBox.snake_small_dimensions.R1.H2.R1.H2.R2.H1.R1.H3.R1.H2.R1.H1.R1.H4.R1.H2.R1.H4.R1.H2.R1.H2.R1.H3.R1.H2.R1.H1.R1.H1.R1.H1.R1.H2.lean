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
private def s529290 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16846332147) (lf 57349) (lf 57349)) (node (lf 87046201075363972785569808) (lf 3277089) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 9298023808194401697948) (lf 1135017065582231576) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8120885273) (lf 9150593972437638709312) (lf 8120885273) (lf 8120885273))) (node (node (lf 13758734493) (lf 8121147509) (lf 13758734493) (lf 13758734493)) (node (lf 12685025453) (lf 3162467) (lf 12685025453) (lf 12685025453)) (node (lf 106115691421857) (lf 9371729702649489375262) (lf 106115691421857) (lf 106115691421857)) (node (lf 123710025113761) (lf 9371954913417183887446) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 14161436819) (lf 69827243663423) (lf 14161436819) (lf 14161436819)) (node (lf 1482805) (lf 918844280247222339) (lf 1482805) (lf 1482805)) (node (lf 15772278987) (lf 9298122878036193493036) (lf 15772278987) (lf 15772278987)) (lf 16175145189)) (node (node (lf 103914654638235) (lf 141304358904001) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711622837) (lf 8855401004873196158992) (lf 16711622837) (lf 16711622837)) (node (lf 101553901283135817486237712) (lf 8855301946572114755638) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 110621361578709332567834670))) (node (node (node (lf 1204359) (lf 13724918087124272316468) (lf 1204359) (lf 1204359)) (node (lf 319523) (lf 3359035) (lf 319523) (lf 319523)) (node (lf 34638576082975) (lf 1135030259721961496) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056413) (lf 7896134315027861192776) (lf 2056413) (lf 2056413))) (node (node (lf 81605370723237347941498886) (lf 1153058410315186360) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879702671) (lf 3260783) (lf 11879702671) (lf 11879702671)) (node (lf 9445602264933595480224) (lf 9371810767442782191646) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 942183) (lf 9372081032898448162936) (lf 942183) (lf 942183))) (node (node (lf 810733704834072708) (lf 140204578889967) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134702322573477) (lf 1144052852273938467) (lf 134702322573477) (lf 134702322573477)) (node (lf 14832771277) (lf 7600959373956556062766) (lf 14832771277) (lf 14832771277)) (lf 2056427)) (node (node (lf 34636831121431) (lf 9482770504547611443392) (lf 34636831121431) (lf 34636831121431)) (node (lf 105015911276699) (lf 783713199668314136) (lf 105015911276699) (lf 105015911276699)) (node (lf 114912724066449) (lf 8855401025763917086774) (lf 114912724066449) (lf 114912724066449)) (lf 140203773255855))) (node (node (node (lf 13221798021) (lf 9298276040563618513076) (lf 13221798021) (lf 13221798021)) (node (lf 466993) (lf 3522881) (lf 466993) (lf 466993)) (node (lf 106115691372703) (lf 8265006121918684200988) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843421) (lf 8855365009061525962828) (lf 1843421) (lf 1843421))) (node (node (lf 1187857) (lf 70926889558125) (lf 1187857) (lf 1187857)) (node (lf 7583834161) (lf 3228023) (lf 7583834161) (lf 7583834161)) (node (lf 13758931077) (lf 8855401012569777553438) (lf 13758931077) (lf 13758931077)) (lf 7852564549)) (node (node (lf 118208171532435) (lf 70927023841377) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772796951) (lf 8264852992934283558928) (lf 31339772796951) (lf 31339772796951)) (node (lf 16040730831) (lf 8855446057362144362542) (lf 16040730831) (lf 16040730831)) (lf 132507057873101)) (node (node (lf 105014032031887) (lf 3449251) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860077) (lf 1008900880973791256) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990867) (lf 9298023806540972556346) (lf 1990867) (lf 1990867)) (lf 111225898279995991999184976))) (node (node (node (lf 13490004103) (lf 140204444672183) (lf 13490004103) (lf 13490004103)) (node (lf 1908921) (lf 3260753) (lf 1908921) (lf 1908921)) (node (lf 9371810785588751548590) (lf 9371954881531346681884) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 14967038159) (lf 9150548944137946316878) (lf 14967038159) (lf 14967038159))) (node (node (lf 14027202705) (lf 139104664527069) (lf 14027202705) (lf 14027202705)) (node (lf 92484965266054652776169490) (lf 3211649) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1646665) (lf 7379562415175108132908) (lf 1646665) (lf 1646665)) (lf 7986798631)) (node (node (lf 84626873552489231146975240) (lf 70926620958785) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 135801968418967) (lf 7600923328666862616592) (lf 135801968418967) (lf 135801968418967)) (node (lf 44535523123217) (lf 7896125296833490157620) (lf 44535523123217) (lf 44535523123217)) (lf 9298240007368015970476)) (node (node (lf 18144022437905) (lf 3293461) (lf 18144022437905) (lf 18144022437905)) (node (lf 95509714816837451367415836) (lf 1116992771199516696) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7986733143) (lf 7896125303430559924288) (lf 7986733143) (lf 7986733143)) (lf 141303419117745)))) (node (node (node (node (lf 548869) (lf 16577880275) (lf 548869) (lf 548869)) (node (lf 106113677910161) (lf 3227943) (lf 106113677910161) (lf 106113677910161)) (node (lf 1564735) (lf 1080976068271767576) (lf 1564735) (lf 1564735)) (node (lf 8120770585) (lf 9298239982621621616704) (lf 8120770585) (lf 8120770585))) (node (node (lf 112161730035856) (lf 8121131065) (lf 112161730035856) (lf 112161730035856)) (node (lf 15906349229) (lf 3309923) (lf 15906349229) (lf 15906349229)) (node (lf 106115691323553) (lf 7600878300367170224158) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345474209) (lf 9298276023513268551766) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 83417800140907063963435012) (lf 115457138711704186634616894) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64324987412501) (lf 1080976068271767619) (lf 64324987412501) (lf 64324987412501)) (node (lf 59928820162629) (lf 8264961095818015064110) (lf 59928820162629) (lf 59928820162629)) (lf 16175145161)) (node (node (lf 10805813397) (lf 141304224751809) (lf 10805813397) (lf 10805813397)) (node (lf 94905178124558541550665754) (lf 9298167898639304491024) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 114912858317001) (lf 8265042165009354391606) (lf 114912858317001) (lf 114912858317001)) (lf 110621361574202983892762670))) (node (node (node (lf 4630585349) (lf 16712114419) (lf 4630585349) (lf 4630585349)) (node (lf 12148121765) (lf 3244349) (lf 12148121765) (lf 12148121765)) (node (lf 69823216607263) (lf 1144046255204073496) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056415) (lf 8265105225299742343240) (lf 2056415) (lf 2056415))) (node (node (lf 96216999387271) (lf 8523833403) (lf 96216999387271) (lf 96216999387271)) (node (lf 12819226791) (lf 3375473) (lf 12819226791) (lf 12819226791)) (node (lf 680003) (lf 8265042151815214858270) (lf 680003) (lf 680003)) (node (lf 942115) (lf 1310752) (lf 942115) (lf 942115))) (node (node (lf 30238247673863) (lf 140204310388927) (lf 30238247673863) (lf 30238247673863)) (node (lf 134702591025301) (lf 819734300642705424) (lf 134702591025301) (lf 134702591025301)) (node (lf 15906480325) (lf 9371846805035894243374) (lf 15906480325) (lf 15906480325)) (lf 68727060930605)) (node (node (lf 86441664369572614550765582) (lf 3219847) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12550824091) (lf 864777994168942616) (lf 12550824091) (lf 12550824091)) (node (lf 132506252353737) (lf 8855446061760190873654) (lf 132506252353737) (lf 132506252353737)) (lf 9372026984762365821102))) (node (node (node (lf 1122439) (lf 66528440148023) (lf 1122439) (lf 1122439)) (node (lf 1368229) (lf 3227973) (lf 1368229) (lf 1368229)) (node (lf 140200686117023) (lf 7527172387765978988572) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810637) (lf 9298122895628379537484) (lf 1810637) (lf 1810637))) (node (node (lf 82209907429036952849072136) (lf 68727329366077) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11879702673) (lf 3342711) (lf 11879702673) (lf 11879702673)) (node (lf 15503843529) (lf 9150593953745941037086) (lf 15503843529) (lf 15503843529)) (lf 16443613413)) (node (node (lf 819742003734659206) (lf 70927023808577) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 65424633258007) (lf 7600833256674315042832) (lf 65424633258007) (lf 65424633258007)) (node (lf 13893197967) (lf 9298276001523035996206) (lf 13893197967) (lf 13893197967)) (lf 139104396091621)) (node (node (lf 122608365592719) (lf 3211535) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723839311925) (lf 1008901980485435416) (lf 68723839311925) (lf 68723839311925)) (node (lf 14161584277) (lf 8265060181606887161914) (lf 14161584277) (lf 14161584277)) (lf 132507192107241))) (node (node (node (lf 900799099506311300) (lf 140204310421687) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15772016813) (lf 3195219) (lf 15772016813) (lf 15772016813)) (node (lf 9371806279240076607646) (lf 7084324430306089467934) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14966972575) (lf 9150593980134220103758) (lf 14966972575) (lf 14966972575))) (node (node (lf 1543675923) (lf 9445872513900345131228) (lf 1543675923) (lf 1543675923)) (node (lf 92487031319406406267060242) (lf 3342721) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 5436416009) (lf 8265006130714777223212) (lf 5436416009) (lf 5436416009)) (lf 1908967)) (node (node (lf 10537361555) (lf 116061638510497148659564608) (lf 10537361555) (lf 10537361555)) (node (lf 135801968320663) (lf 9371810759746200797200) (lf 135801968320663) (lf 135801968320663)) (node (lf 53331750395977) (lf 9298086853637220974644) (lf 53331750395977) (lf 53331750395977)) (lf 69826572574823)) (node (node (lf 53328528793617) (lf 3227927) (lf 53328528793617) (lf 53328528793617)) (node (lf 139101174472891) (lf 1008908577555300376) (lf 139101174472891) (lf 139101174472891)) (node (lf 14430134423) (lf 7896134310629814681664) (lf 14430134423) (lf 14430134423)) (lf 9445818464107209818288)))) (node (node (node (node (lf 548871) (lf 9224480056519836713138) (lf 548871) (lf 548871)) (node (lf 123705863938193) (lf 3424553) (lf 123705863938193) (lf 123705863938193)) (node (lf 69823350956091) (lf 1080977167783411736) (lf 69823350956091) (lf 69823350956091)) (node (lf 1549304248285069336) (lf 9372081002112122585152) (lf 1549304248285069336) (lf 1549304248285069336))) (node (node (lf 25840603766799) (lf 141303956300009) (lf 25840603766799) (lf 25840603766799)) (node (lf 15906250925) (lf 3195245) (lf 15906250925) (lf 15906250925)) (node (lf 106115557105825) (lf 9371765731446508404766) (lf 106115557105825) (lf 106115557105825)) (node (lf 1153045214564941984) (lf 9298240000213807661152) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 10182836931262867980292) (lf 141304358985967) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 64325524299813) (lf 1135020364117164067) (lf 64325524299813) (lf 64325524299813)) (node (lf 130306155323595) (lf 8264979110216524578862) (lf 130306155323595) (lf 130306155323595)) (lf 7449976939)) (node (node (lf 14832378013) (lf 141303956250849) (lf 14832378013) (lf 14832378013)) (node (lf 105016045559963) (lf 9372026932528314974224) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709085573321) (lf 8265060179407863906358) (lf 123709085573321) (lf 123709085573321)) (lf 140203907735759))) (node (node (node (lf 1122437) (lf 16980582645) (lf 1122437) (lf 1122437)) (node (lf 88859811120685952352403462) (lf 3244351) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 96114251527134608856825886) (lf 7084324429206577840156) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1728667) (lf 8855446071655795523656) (lf 1728667) (lf 1728667))) (node (node (lf 113811198713999) (lf 16980598971) (lf 113811198713999) (lf 113811198713999)) (node (lf 16040583343) (lf 3178869) (lf 16040583343) (lf 16040583343)) (node (lf 97926681079912863791333380) (lf 8855355976573503766558) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 1605700) (lf 1990885) (lf 1990885))) (node (node (lf 47832446984199) (lf 9445881521099734106302) (lf 47832446984199) (lf 47832446984199)) (node (lf 134702322458773) (lf 1008885487810838544) (lf 134702322458773) (lf 134702322458773)) (node (lf 61028331806735) (lf 9371864819434403758126) (lf 61028331806735) (lf 61028331806735)) (lf 68726792233005)) (node (node (lf 88521357582479) (lf 3285391) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738222026805) (lf 963857187447488536) (lf 35738222026805) (lf 35738222026805)) (node (lf 8855446076609906966728) (lf 9150666024534118629430) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 70926084202605))) (node (node (node (lf 1237127) (lf 113039213253971786519461942) (lf 1237127) (lf 1237127)) (node (lf 1908903) (lf 3539273) (lf 1908903) (lf 1908903)) (node (lf 105015911243935) (lf 8855364982673246896156) (lf 105015911243935) (lf 105015911243935)) (node (lf 14832738461) (lf 9150666036628746534988) (lf 14832738461) (lf 14832738461))) (node (node (lf 88520417992841) (lf 141304224768189) (lf 88520417992841) (lf 88520417992841)) (node (lf 16174686381) (lf 3391869) (lf 16174686381) (lf 16174686381)) (node (lf 15503794311) (lf 9372062969021915398174) (lf 15503794311) (lf 15503794311)) (lf 16443547813)) (node (node (lf 963870386419851398) (lf 70926889590897) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015777091735) (lf 8264925050528321617936) (lf 105015777091735) (lf 105015777091735)) (node (lf 16040714383) (lf 8264961099116549947444) (lf 16040714383) (lf 16040714383)) (lf 139104396091565)) (node (node (lf 8191210140627843104910) (lf 3326223) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 33538661785629) (lf 1008905279020367896) (lf 33538661785629) (lf 33538661785629)) (node (lf 16443482261) (lf 9150548933142830039098) (lf 16443482261) (lf 16443482261)) (lf 141303419363561))) (node (node (node (lf 11611021445) (lf 9372063017957968363734) (lf 11611021445) (lf 11611021445)) (node (lf 128655344124076) (lf 3277145) (lf 128655344124076) (lf 128655344124076)) (node (lf 70922862583841) (lf 7379481342685233922078) (lf 70922862583841) (lf 70922862583841)) (node (lf 6510338129) (lf 9298239990318203011150) (lf 6510338129) (lf 6510338129))) (node (node (lf 10134659219) (lf 9335178535360133824700) (lf 10134659219) (lf 10134659219)) (node (lf 133603213615283) (lf 1080943082922860560) (lf 133603213615283) (lf 133603213615283)) (node (lf 13490495625) (lf 9371810775139363586092) (lf 13490495625) (lf 13490495625)) (lf 2023655)) (node (node (lf 12550627475) (lf 141304359002361) (lf 12550627475) (lf 12550627475)) (node (lf 9076626847213796245654) (lf 7896125277042280857616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53331750395921) (lf 9150666023434607001652) (lf 53331750395921) (lf 53331750395921)) (lf 69826572574767)) (node (node (lf 53328528777233) (lf 3473689) (lf 53328528777233) (lf 53328528777233)) (node (lf 139100906021037) (lf 1080969471201902616) (lf 139100906021037) (lf 139100906021037)) (node (lf 135804653068439) (lf 9298086860234290741312) (lf 135804653068439) (lf 135804653068439)) (lf 7986913395)))) (node (node (node (node (lf 286739) (lf 68727329300533) (lf 286739) (lf 286739)) (node (lf 1008911880453079196) (lf 3227955) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 69823350956063) (lf 1135024762163740696) (lf 69823350956063) (lf 69823350956063)) (node (lf 104576584825608356753915930) (lf 8855355999663247949896) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 43432789794827) (lf 1153058410315284712) (lf 43432789794827) (lf 43432789794827)) (node (lf 15906349229) (lf 3342701) (lf 15906349229) (lf 15906349229)) (node (lf 141300197630113) (lf 8265006123018195828766) (lf 141300197630113) (lf 141300197630113)) (node (lf 876645) (lf 9372081019704308629600) (lf 876645) (lf 876645))) (node (node (lf 12147925139) (lf 141304358953151) (lf 12147925139) (lf 12147925139)) (node (lf 103915996995749) (lf 1117010363385823299) (lf 103915996995749) (lf 103915996995749)) (node (lf 15906480331) (lf 8855301942174068244526) (lf 15906480331) (lf 15906480331)) (lf 1941739)) (node (node (lf 121508719730837) (lf 9482770506747171700960) (lf 121508719730837) (lf 121508719730837)) (node (lf 138001394393267) (lf 864776894657298456) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709085573265) (lf 7896134305132256542774) (lf 123709085573265) (lf 123709085573265)) (lf 140203773485231))) (node (node (node (lf 1351813) (lf 16980549861) (lf 1351813) (lf 1351813)) (node (lf 12282290311) (lf 3350935) (lf 12282290311) (lf 12282290311)) (node (lf 106115691405487) (lf 8264961085922410414108) (lf 106115691405487) (lf 106115691405487)) (node (lf 9224371956932425629850) (lf 9150666034429723279432) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 927828394321764486) (lf 16846250171) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8781505959783715618958) (lf 3309941) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 125907840344261) (lf 8855364983772758523934) (lf 125907840344261) (lf 125907840344261)) (node (lf 133056612319460) (lf 1998964) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 84023517546404981246148614) (lf 9408965512754617893054) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002839869819446395028) (lf 7600761199080276983824) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14027448523) (lf 9371873826633658515502) (lf 14027448523) (lf 14027448523)) (lf 110016824881924623630434348)) (node (node (lf 122606352326799) (lf 3375365) (lf 122606352326799) (lf 122606352326799)) (node (lf 33539064504365) (lf 1134993975837704216) (lf 33539064504365) (lf 33539064504365)) (node (lf 8855446076609906933904) (lf 9372062982216054931510) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 62129856716849))) (node (node (node (lf 1677795333) (lf 140204444672243) (lf 1677795333) (lf 1677795333)) (node (lf 1515697) (lf 3539279) (lf 1515697) (lf 1515697)) (node (lf 140200551833775) (lf 9298122869240100470812) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101321431) (lf 9372062994310682837068) (lf 15101321431) (lf 15101321431))) (node (node (lf 10805715081) (lf 141304224719037) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 3408255) (lf 1466419) (lf 1466419)) (node (lf 117661570236550) (lf 7896026213243641315372) (lf 117661570236550) (lf 117661570236550)) (lf 7449944167)) (node (node (lf 2214797335) (lf 70926889525313) (lf 2214797335) (lf 2214797335)) (node (lf 105015642841239) (lf 7379517363785671557136) (lf 105015642841239) (lf 105015642841239)) (node (lf 62127843434573) (lf 9298023803242437673012) (lf 62127843434573) (lf 62127843434573)) (lf 130307497500845)) (node (node (lf 18144022470681) (lf 3178773) (lf 18144022470681) (lf 18144022470681)) (node (lf 95507501207548606221221916) (lf 918834384642424856) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 134155184259220) (lf 7600959383852160712768) (lf 134155184259220) (lf 134155184259220)) (lf 132507057856721))) (node (node (node (lf 13758734481) (lf 9372063017957162926262) (lf 13758734481) (lf 13758734481)) (node (lf 1417261) (lf 3490139) (lf 1417261) (lf 1417261)) (node (lf 96718788228421268288176160) (lf 8264925058224903012382) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8657838113) (lf 9372081009808703979598) (lf 8657838113) (lf 8657838113))) (node (node (lf 10403111059) (lf 70927023792239) (lf 10403111059) (lf 10403111059)) (node (lf 1089973376620331187) (lf 1144009971319816227) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1663051) (lf 8265069181109560524844) (lf 1663051) (lf 1663051)) (lf 7584161865)) (node (node (lf 51131384569877) (lf 141304358969585) (lf 51131384569877) (lf 51131384569877)) (node (lf 12416639157) (lf 8265069165716397735952) (lf 12416639157) (lf 12416639157)) (node (lf 62127843385361) (lf 8855274924974350483510) (lf 62127843385361) (lf 62127843385361)) (lf 69826438291535)) (node (node (lf 87046200935750735069642768) (lf 3522847) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 139101174472877) (lf 927851479636181016) (lf 139101174472877) (lf 139101174472877)) (node (lf 8120967255) (lf 9150548936441364922432) (lf 8120967255) (lf 8120967255)) (lf 7986896947))))) (node (node (node (node (node (lf 90117) (lf 16443662547) (lf 90117) (lf 90117)) (node (lf 88521357631633) (lf 3293473) (lf 88521357631633) (lf 88521357631633)) (node (lf 9298023808194401632412) (lf 927853678659469336) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8120967241) (lf 9298167925027583557696) (lf 8120967241) (lf 8120967241))) (node (node (lf 94568470151300) (lf 8658034807) (lf 94568470151300) (lf 94568470151300)) (node (lf 1450157) (lf 3195235) (lf 1450157) (lf 1450157)) (node (lf 141300197744829) (lf 7379508364282998194206) (lf 141300197744829) (lf 141300197744829)) (node (lf 141302345490593) (lf 9150666042126304673878) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 7748434236364146507923) (lf 69826975227967) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864371) (lf 1080973869248479267) (lf 64325255864371) (lf 64325255864371)) (node (lf 128656686547147) (lf 9371954890327439704108) (lf 128656686547147) (lf 128656686547147)) (lf 16712016101)) (node (node (lf 10537361557) (lf 141304358772929) (lf 10537361557) (lf 10537361557)) (node (lf 16711688377) (lf 9371909838938003128336) (lf 16711688377) (lf 16711688377)) (node (lf 101553901350691461298487312) (lf 9298023804341949300790) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 110620845065368920025317422))) (node (node (node (lf 9798992004) (lf 13724936101522781798452) (lf 9798992004) (lf 9798992004)) (node (lf 417827) (lf 3506491) (lf 417827) (lf 417827)) (node (lf 69823216705567) (lf 1144037459110920216) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810587) (lf 8265069196502723313736) (lf 1810587) (lf 1810587))) (node (node (lf 81605370723245044590043146) (lf 1153058410180968632) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 16040468655) (lf 3285391) (lf 16040468655) (lf 16040468655)) (node (lf 9445602264933327044768) (lf 7527172388865490616350) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 843843) (lf 1163278) (lf 843843) (lf 843843))) (node (node (lf 1237015) (lf 140204578889919) (lf 1237015) (lf 1237015)) (node (lf 134702322573461) (lf 711647907975200784) (lf 134702322573461) (lf 134702322573461)) (node (lf 15906513101) (lf 7896107279136445759534) (lf 15906513101) (lf 15906513101)) (lf 1925323)) (node (node (lf 34636831121423) (lf 9482761497348356702400) (lf 34636831121423) (lf 34636831121423)) (node (lf 138001528610995) (lf 810734797835190296) (lf 138001528610995) (lf 138001528610995)) (node (lf 132506252353741) (lf 9150548930943806783542) (lf 132506252353741) (lf 132506252353741)) (lf 9372026984762366017742))) (node (node (node (lf 1105927) (lf 2023543) (lf 1105927) (lf 1105927)) (node (lf 860209) (lf 3547567) (lf 860209) (lf 860209)) (node (lf 140200686117047) (lf 8855301932278463594524) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101305037) (lf 9150512914241415659596) (lf 15101305037) (lf 15101305037))) (node (node (lf 44531361898505) (lf 70926889558077) (lf 44531361898505) (lf 44531361898505)) (node (lf 7583703057) (lf 3252619) (lf 7583703057) (lf 7583703057)) (node (lf 125907840311429) (lf 9298122870339612098590) (lf 125907840311429) (lf 125907840311429)) (lf 15906709733)) (node (node (lf 118209782145171) (lf 70927023841345) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638307680279) (lf 8855148803294062952464) (lf 34638307680279) (lf 34638307680279)) (node (lf 14027448463) (lf 9150593962542034059310) (lf 14027448463) (lf 14027448463)) (lf 132507057873069)) (node (node (lf 105014031999119) (lf 3514795) (lf 105014031999119) (lf 105014031999119)) (node (lf 68723570860061) (lf 1080958476085461016) (lf 68723570860061) (lf 68723570860061)) (node (lf 1728659) (lf 7600959380553625829434) (lf 1728659) (lf 1728659)) (lf 111225898279995991999184944))) (node (node (node (lf 9731907717) (lf 136905775440087) (lf 9731907717) (lf 9731907717)) (node (lf 1908873) (lf 3293521) (lf 1908873) (lf 1908873)) (node (lf 9371810785588751548574) (lf 9298239962830412316700) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 17114587351) (lf 9298122896727891165262) (lf 17114587351) (lf 17114587351))) (node (node (lf 114910844690577) (lf 139104664527037) (lf 114910844690577) (lf 114910844690577)) (node (lf 92487031319406406334308386) (lf 3244417) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 5436416069) (lf 7527136367765052981292) (lf 5436416069) (lf 5436416069)) (lf 13208400242012188368934)) (node (node (lf 2080612379) (lf 70926084087873) (lf 2080612379) (lf 2080612379)) (node (lf 105015642742935) (lf 8265006115321614434320) (lf 105015642742935) (lf 105015642742935)) (node (lf 62128917192783) (lf 7896134304032744914996) (lf 62128917192783) (lf 62128917192783)) (lf 9298226494919463764140)) (node (node (lf 35736342749209) (lf 3326229) (lf 35736342749209) (lf 35736342749209)) (node (lf 95509714830349899516968988) (lf 1135007169977434136) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6376054807) (lf 8855355995265201438784) (lf 6376054807) (lf 6376054807)) (lf 9445818464107210014928)))) (node (node (node (node (lf 90119) (lf 16577880243) (lf 90119) (lf 90119)) (node (lf 123705863954577) (lf 3260711) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738356244535) (lf 1135019264605519896) (lf 35738356244535) (lf 35738356244535)) (node (lf 1549304248956272712) (lf 9372026958916594040896) (lf 1549304248956272712) (lf 1549304248956272712))) (node (node (lf 112161730035844) (lf 141303956300021) (lf 112161730035844) (lf 112161730035844)) (node (lf 1941677) (lf 3342691) (lf 1941677) (lf 1941677)) (node (lf 141300197744817) (lf 7896026205547059920926) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345375905) (lf 9372062999808240975958) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 10182728842672787832836) (lf 115457138711704186097745982) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33538930286613) (lf 963883575726948419) (lf 33538930286613) (lf 33538930286613)) (node (lf 59929625468997) (lf 9371765740242601426990) (lf 59929625468997) (lf 59929625468997)) (lf 16712016073)) (node (node (lf 103914654638229) (lf 141304224686305) (lf 103914654638229) (lf 103914654638229)) (node (lf 11585104751533025091610) (lf 9371954874934276915216) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 123709085573325) (lf 8855337975369133785142) (lf 123709085573325) (lf 123709085573325)) (lf 132507192090831))) (node (node (node (lf 4630683653) (lf 16980549875) (lf 4630683653) (lf 4630683653)) (node (lf 1026919682631049348) (lf 3326269) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 96111964126363120197550110) (lf 6420178592157042720796) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1826971) (lf 8855401035659521736776) (lf 1826971) (lf 1826971))) (node (node (lf 113809185431687) (lf 17114833147) (lf 113809185431687) (lf 113809185431687)) (node (lf 11745419407) (lf 3441009) (lf 11745419407) (lf 11745419407)) (node (lf 1613893) (lf 8855337962174994251806) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 1458226) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 47832447000599) (lf 140204310257855) (lf 47832447000599) (lf 47832447000599)) (node (lf 103915996881045) (lf 918813493921251344) (lf 103915996881045) (lf 103915996881045)) (node (lf 15906611405) (lf 7896125293534955274286) (lf 15906611405) (lf 15906611405)) (lf 62129722466349)) (node (node (lf 88521357615255) (lf 3227907) (lf 88521357615255) (lf 88521357615255)) (node (lf 16845856947) (lf 900806791724777496) (lf 16845856947) (lf 16845856947)) (node (lf 123709085524113) (lf 9150593966940080570422) (lf 123709085524113) (lf 123709085524113)) (lf 9372026984762097385646))) (node (node (node (lf 10134610055) (lf 69826975031351) (lf 10134610055) (lf 10134610055)) (node (lf 1450151) (lf 3260741) (lf 1450151) (lf 1450151)) (node (lf 105015911309487) (lf 7600959364060951412764) (lf 105015911309487) (lf 105015911309487)) (node (lf 2072797) (lf 9371909871923351961676) (lf 2072797) (lf 2072797))) (node (node (lf 10805715087) (lf 114852675792889672658419772) (lf 10805715087) (lf 10805715087)) (node (lf 16174686383) (lf 3449251) (lf 16174686383) (lf 16174686383)) (node (lf 13893181575) (lf 9298167906335885885470) (lf 13893181575) (lf 13893181575)) (lf 15906676933)) (node (node (lf 963857191810515078) (lf 70927023743073) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 65425170161687) (lf 7084333429808762830864) (lf 65425170161687) (lf 65425170161687)) (node (lf 131405532717199) (lf 9372062977818008420398) (lf 131405532717199) (lf 131405532717199)) (lf 132507057823949)) (node (node (lf 7010483411371519295630) (lf 3244303) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738221912093) (lf 1080959575597105176) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443400341) (lf 9371864826031473524794) (lf 16443400341) (lf 16443400341)) (lf 141303419363565))) (node (node (node (lf 1812062219) (lf 135805995245751) (lf 1812062219) (lf 1812062219)) (node (lf 15772115117) (lf 3178841) (lf 15772115117) (lf 15772115117)) (node (lf 1581121) (lf 8264916051025648255006) (lf 1581121) (lf 1581121)) (node (lf 17114587295) (lf 9298167932724164952142) (lf 17114587295) (lf 17114587295))) (node (node (lf 3422724115) (lf 9445872513900345131196) (lf 3422724115) (lf 3422724115)) (node (lf 102816619602099) (lf 927820693310300176) (lf 102816619602099) (lf 102816619602099)) (node (lf 12101532530700077006856) (lf 8855301941074556616748) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 16577847527)) (node (node (lf 12550643867) (lf 116061638510497148122693696) (lf 12550643867) (lf 12550643867)) (node (lf 7010591510958326464662) (lf 7527172381168909221904) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 62127843418185) (lf 8855401024664405458996) (lf 62127843418185) (lf 62127843418185)) (lf 62129856897103)) (node (node (lf 18143888220177) (lf 3277079) (lf 18143888220177) (lf 18143888220177)) (node (lf 103916399665325) (lf 918839882200645656) (lf 103916399665325) (lf 103916399665325)) (node (lf 135804116164759) (lf 8265069192104676802624) (lf 135804116164759) (lf 135804116164759)) (lf 9445818464106941382832)))) (node (node (node (node (lf 155659) (lf 2007157) (lf 155659) (lf 155659)) (node (lf 123708011454609) (lf 3440941) (lf 123708011454609) (lf 123708011454609)) (node (lf 69823350956087) (lf 1144027563506122776) (lf 69823350956087) (lf 69823350956087)) (node (lf 12691900407449786056728) (lf 7600977402648716738632) (lf 12691900407449786056728) (lf 12691900407449786056728))) (node (node (lf 43432789811215) (lf 141303956299961) (lf 43432789811215) (lf 43432789811215)) (node (lf 12684992677) (lf 3244397) (lf 12684992677) (lf 12684992677)) (node (lf 141300197728433) (lf 8264979101420431556638) (lf 141300197728433) (lf 141300197728433)) (node (lf 1153045214564843680) (lf 9372026976508780085344) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 10182836931263069331460) (lf 141304358985919) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 64325524299797) (lf 1135020364117164099) (lf 64325524299797) (lf 64325524299797)) (node (lf 14027432139) (lf 9150422825756193669166) (lf 14027432139) (lf 14027432139)) (lf 16040960235)) (node (node (lf 121508719763613) (lf 141303956250817) (lf 121508719763613) (lf 121508719763613)) (node (lf 138001528627387) (lf 9372062961325334003728) (lf 138001528627387) (lf 138001528627387)) (node (lf 132505178595529) (lf 8855355989767643299894) (lf 132505178595529) (lf 132505178595529)) (lf 140203907735727))) (node (node (node (lf 10000343173) (lf 139104933028021) (lf 10000343173) (lf 10000343173)) (node (lf 12282355879) (lf 3277119) (lf 12282355879) (lf 12282355879)) (node (lf 96114251527134608588390430) (lf 7084333436405832597532) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 2056395) (lf 9150593976835685220424) (lf 2056395) (lf 2056395))) (node (node (lf 96217938911367) (lf 17114816755) (lf 96217938911367) (lf 96217938911367)) (node (lf 16040452239) (lf 3195253) (lf 16040452239) (lf 16040452239)) (node (lf 11953940559313576148996) (lf 9150503881753393463326) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925351) (lf 1704016) (lf 1925351) (lf 1925351))) (node (node (lf 84022336846697872777953286) (lf 9445881521099733975230) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 6936804533563976614036) (lf 1080943082922508304) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12322920488879407095882) (lf 8265069182209072152622) (lf 12322920488879407095882) (lf 12322920488879407095882)) (lf 110016824881924623630630988)) (node (node (lf 105014166282391) (lf 3293443) (lf 105014166282391) (lf 105014166282391)) (node (lf 35738222026797) (lf 1008893184392282136) (lf 35738222026797) (lf 35738222026797)) (node (lf 8265082710607389065360) (lf 9298239977124063477814) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 62129856946257))) (node (node (node (lf 1368199) (lf 113038991888536552793096246) (lf 1368199) (lf 1368199)) (node (lf 1450149) (lf 3375437) (lf 1450149) (lf 1450149)) (node (lf 140200551866543) (lf 8265105201110486532124) (lf 140200551866543) (lf 140200551866543)) (node (lf 16980353181) (lf 9298239989218691383372) (lf 16980353181) (lf 16980353181))) (node (node (lf 97317584773263) (lf 139105067180221) (lf 97317584773263) (lf 97317584773263)) (node (lf 12953460881) (lf 3416479) (lf 12953460881) (lf 12953460881)) (node (lf 15503909071) (lf 7084333445201925619756) (lf 15503909071) (lf 15503909071)) (lf 15369543845)) (node (node (lf 7896026205551422750854) (lf 70926889590881) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505339063) (lf 8855220860888101011472) (lf 135802505339063) (lf 135802505339063)) (node (lf 8781650092566125297806) (lf 8855256909476329340980) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507057627309)) (node (node (lf 8191210140627843072142) (lf 3375377) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570810925) (lf 1080962874132037656) (lf 68723570810925) (lf 68723570810925)) (node (lf 16443285653) (lf 8855446063959214129210) (lf 16443285653) (lf 16443285653)) (lf 141303419363537))) (node (node (node (lf 13758505093) (lf 9372063017957968363702) (lf 13758505093) (lf 13758505093)) (node (lf 15704899756) (lf 3293529) (lf 15704899756) (lf 15704899756)) (node (lf 70922862567457) (lf 7527055295275178770462) (lf 70922862567457) (lf 70922862567457)) (node (lf 6510321745) (lf 9372026966613175435342) (lf 6510321745) (lf 6510321745))) (node (node (lf 10403094675) (lf 9445872510601273245884) (lf 10403094675) (lf 10403094675)) (node (lf 102816619585683) (lf 86865915133976) (lf 102816619585683) (lf 102816619585683)) (node (lf 15638077641) (lf 7600959372857044434988) (lf 15638077641) (lf 15638077641)) (lf 16577781927)) (node (node (lf 837756402579759250) (lf 141304359002353) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9076653869361651826838) (lf 8265060158517142978576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 62127843418129) (lf 9298239976024551850036) (lf 62127843418129) (lf 62127843418129)) (lf 62129856700463)) (node (node (lf 35736342700049) (lf 3440925) (lf 35736342700049) (lf 35736342700049)) (node (lf 139100906021021) (lf 1135012667535654936) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577650839) (lf 9371873836529263165504) (lf 16577650839) (lf 16577650839)) (lf 8255348851)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13724936103172250681444) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8265006124671624773776) (lf 3277107) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 34638576148527) (lf 1144031961552699416) (lf 34638576148527) (lf 34638576148527)) (node (lf 1827037) (lf 9150503904843137646664) (lf 1827037) (lf 1827037))) (node (node (lf 43433863667727) (lf 9445854497302812360888) (lf 43433863667727) (lf 43433863667727)) (node (lf 1433647) (lf 3162479) (lf 1433647) (lf 1433647)) (node (lf 7121298999747529801888) (lf 8855301933377975222302) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 942181) (lf 9298276037806919712880) (lf 942181) (lf 942181))) (node (node (lf 10537312389) (lf 141304358887647) (lf 10537312389) (lf 10537312389)) (node (lf 103915996995733) (lf 1135039055815114787) (lf 103915996995733) (lf 103915996995733)) (node (lf 130306155323589) (lf 9298023799943902789678) (lf 130306155323589) (lf 130306155323589)) (lf 16846282987)) (node (node (lf 8117414157133615939732) (lf 9482770506747171700928) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685107355) (lf 1008892084880637976) (lf 12685107355) (lf 12685107355)) (node (lf 132505178595473) (lf 8265069186607118663734) (lf 132505178595473) (lf 132505178595473)) (lf 131407411798191))) (node (node (node (lf 1613957) (lf 139104664461493) (lf 1613957) (lf 1613957)) (node (lf 1035927981531652230) (lf 3375425) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 106115691405471) (lf 8855256896282189807644) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321741) (lf 9372026963314640552008) (lf 6510321741) (lf 6510321741))) (node (node (lf 927837190414786694) (lf 9372081034555501134010) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 4362477615) (lf 3342709) (lf 4362477615) (lf 4362477615)) (node (lf 15369576645) (lf 9150512888952648220702) (lf 15369576645) (lf 15369576645)) (node (lf 1876069) (lf 2015350) (lf 1876069) (lf 1876069))) (node (node (lf 84023517546408279848181766) (lf 2105473) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9002857884217955877012) (lf 6420178585559972954128) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 131405666967755) (lf 8265105211006091182126) (lf 131405666967755) (lf 131405666967755)) (lf 110016824868412175078228012)) (node (node (lf 122608365609119) (lf 3391749) (lf 122608365609119) (lf 122608365609119)) (node (lf 33539064504349) (lf 1144001175226662936) (lf 33539064504349) (lf 33539064504349)) (node (lf 8855446076609772716176) (lf 9372080996614564446262) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 62129722695761))) (node (node (node (lf 4899020805) (lf 136905775538391) (lf 4899020805) (lf 4899020805)) (node (lf 1450121) (lf 3178833) (lf 1450121) (lf 1450121)) (node (lf 140200551833759) (lf 9371909845535072895004) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101321423) (lf 9372081008709192351820) (lf 15101321423) (lf 15101321423))) (node (node (lf 14026940553) (lf 141304224653533) (lf 14026940553) (lf 14026940553)) (node (lf 32439284441139) (lf 3506559) (lf 32439284441139) (lf 32439284441139)) (node (lf 126457663258758) (lf 8264961094718503436332) (lf 126457663258758) (lf 126457663258758)) (lf 7986815079)) (node (node (lf 3825410071) (lf 70926889394241) (lf 3825410071) (lf 3825410071)) (node (lf 135802505322675) (lf 7896026197850478526480) (lf 135802505322675) (lf 135802505322675)) (node (lf 44535523155985) (lf 7527172400960118521908) (lf 44535523155985) (lf 44535523155985)) (lf 9298240007368016167116)) (node (node (lf 18144022470673) (lf 3195157) (lf 18144022470673) (lf 18144022470673)) (node (lf 95509714830349899919687724) (lf 963870381587218456) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 134154513055892) (lf 7896107289032050409536) (lf 134154513055892) (lf 134154513055892)) (lf 141303419347153))) (node (node (node (lf 11611119749) (lf 9372058511608756486326) (lf 11611119749) (lf 11611119749)) (node (lf 59927477755949) (lf 3318163) (lf 59927477755949) (lf 59927477755949)) (node (lf 96718788228421268019740704) (lf 8855220868584682405918) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 70925010214945) (lf 8855446079352376918102) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 12013723795) (lf 70927023792191) (lf 12013723795) (lf 12013723795)) (node (lf 1089971177462849682) (lf 1144009971319988270) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 5302231115) (lf 8855364991469339918380) (lf 5302231115) (lf 5302231115)) (lf 16175145191)) (node (node (lf 85837127663781805736280084) (lf 141304358969569) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953526455) (lf 8855364976076177129488) (lf 12953526455) (lf 12953526455)) (node (lf 62128917192721) (lf 9150422830154240180278) (lf 62128917192721) (lf 62128917192721)) (lf 61029808201775)) (node (node (lf 87046201075363972919820312) (lf 3178785) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 139101174472861) (lf 963880277192015896) (lf 139101174472861) (lf 139101174472861)) (node (lf 6510272537) (lf 9298122889031309770816) (lf 6510272537) (lf 6510272537)) (lf 8255332403))))) (node (node (node (node (node (lf 155653) (lf 16443662515) (lf 155653) (lf 155653)) (node (lf 106113677910173) (lf 3326241) (lf 106113677910173) (lf 106113677910173)) (node (lf 9298010295745849426076) (lf 963882476215304216) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6510157849) (lf 9371954901322555981888) (lf 6510157849) (lf 6510157849))) (node (node (lf 112160656195716) (lf 8658034805) (lf 112160656195716) (lf 112160656195716)) (node (lf 1417381) (lf 3228003) (lf 1417381) (lf 1417381)) (node (lf 106115691389089) (lf 8855247890182446678046) (lf 106115691389089) (lf 106115691389089)) (node (lf 141302345474257) (lf 9298239994716249522262) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1220629) (lf 69826438225983) (lf 1220629) (lf 1220629)) (node (lf 33538661834773) (lf 1080973869248479299) (lf 33538661834773) (lf 33538661834773)) (node (lf 1679437) (lf 9371756733043346669614) (lf 1679437) (lf 1679437)) (lf 15638241481)) (node (node (lf 103914386186389) (lf 141304224751857) (lf 103914386186389) (lf 103914386186389)) (node (lf 1531963) (lf 8855446040869469945872) (lf 1531963) (lf 1531963)) (node (lf 101553901350691461298454544) (lf 9371810780636921724982) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 110621361578709332567638062))) (node (node (node (lf 1089541) (lf 13724936103172250566708) (lf 1089541) (lf 1089541)) (node (lf 3020201989) (lf 3178813) (lf 3020201989) (lf 3020201989)) (node (lf 69823216672815) (lf 1117024657037197336) (lf 69823216672815) (lf 69823216672815)) (node (lf 1827027) (lf 8855365006862502707272) (lf 1827027) (lf 1827027))) (node (node (lf 81605370723245044590043142) (lf 8523849851) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 105015240155279) (lf 3309935) (lf 105015240155279) (lf 105015240155279)) (node (lf 9445602263833815416992) (lf 7600959365160463040542) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 843811) (lf 1212436) (lf 843811) (lf 843811))) (node (node (lf 30238650343447) (lf 140204578824383) (lf 30238650343447) (lf 30238650343447)) (node (lf 103916265447573) (lf 783705503086870544) (lf 103916265447573) (lf 103916265447573)) (node (lf 130306960629957) (lf 8265042160611307880494) (lf 130306960629957) (lf 130306960629957)) (lf 1941613)) (node (node (lf 34636696838159) (lf 3162371) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819325083) (lf 819741997224149016) (lf 12819325083) (lf 12819325083)) (node (lf 123709085556881) (lf 9298122883533751631926) (lf 123709085556881) (lf 123709085556881)) (lf 9372026984762366017710))) (node (node (node (lf 1543626759) (lf 69827109511255) (lf 1543626759) (lf 1543626759)) (node (lf 860217) (lf 3178821) (lf 860217) (lf 860217)) (node (lf 106115691307167) (lf 9150449837458353291292) (lf 106115691307167) (lf 106115691307167)) (node (lf 16980386013) (lf 8265105227498765598796) (lf 16980386013) (lf 16980386013))) (node (node (lf 44532435656719) (lf 70926889492541) (lf 44532435656719) (lf 44532435656719)) (node (lf 11879702701) (lf 3277175) (lf 11879702701) (lf 11879702701)) (node (lf 1026932878649892996) (lf 9371909846634584522782) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16443580645)) (node (node (lf 100615985488007) (lf 70927023808625) (lf 100615985488007) (lf 100615985488007)) (node (lf 65425170161715) (lf 9150296708473952649232) (lf 65425170161715) (lf 65425170161715)) (node (lf 131405666967695) (lf 9371954891426951331886) (lf 131405666967695) (lf 131405666967695)) (lf 139104127639757)) (node (node (lf 122606218043535) (lf 3383707) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738221977645) (lf 819750793317302296) (lf 35738221977645) (lf 35738221977645)) (node (lf 14430134419) (lf 8265042167208377647162) (lf 14430134419) (lf 14430134419)) (lf 111225898279995991998988336))) (node (node (node (lf 13490004101) (lf 136905775308983) (lf 13490004101) (lf 13490004101)) (node (lf 8560118009300832780424) (lf 3342673) (lf 8560118009300832780424) (lf 8560118009300832780424)) (node (lf 9371810785588751483038) (lf 9298275991627431346204) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 14967038111) (lf 9371909873022863589454) (lf 14967038111) (lf 14967038111))) (node (node (lf 7674638256168252850312) (lf 139104664395965) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 92487031301390908245950482) (lf 3277185) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7047028805) (lf 7600923344060025405484) (lf 7047028805) (lf 7047028805)) (lf 16040927463)) (node (node (lf 3959676955) (lf 116061638510497148659695712) (lf 3959676955) (lf 3959676955)) (node (lf 135802505322663) (lf 8855301925681393827856) (lf 135802505322663) (lf 135802505322663)) (node (lf 53331750412305) (lf 8265069185507607035956) (lf 53331750412305) (lf 53331750412305)) (lf 9298240007367613317292)) (node (node (lf 53328528793625) (lf 3162391) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557187765) (lf 1144014369366392856) (lf 106115557187765) (lf 106115557187765)) (node (lf 7986667543) (lf 9298077853035035983936) (lf 7986667543) (lf 7986667543)) (lf 9445818464107210014896)))) (node (node (node (node (lf 155655) (lf 16846315699) (lf 155655) (lf 155655)) (node (lf 123708011454623) (lf 3375401) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356244527) (lf 963883575726948376) (lf 35738356244527) (lf 35738356244527)) (node (lf 1549291054145536024) (lf 9298276011418640646208) (lf 1549291054145536024) (lf 1549291054145536024))) (node (node (lf 1171471) (lf 136905775554793) (lf 1171471) (lf 1171471)) (node (lf 12685025453) (lf 3359079) (lf 12685025453) (lf 12685025453)) (node (lf 141300197744801) (lf 8264961087021922041886) (lf 141300197744801) (lf 141300197744801)) (node (lf 1153045214564942032) (lf 9372081014206750490710) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 10182836931263069331474) (lf 115457138711701987074490430) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 64325524332597) (lf 1080977167783411747) (lf 64325524332597) (lf 64325524332597)) (node (lf 12249124504285601153092) (lf 7379535394676855488558) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 9150666052579048063176)) (node (node (lf 121506840682645) (lf 141304224686273) (lf 121506840682645) (lf 121506840682645)) (node (lf 105016045559987) (lf 9150666003643397701648) (lf 105016045559987) (lf 105016045559987)) (node (lf 132505178595533) (lf 9298059833138968330294) (lf 132505178595533) (lf 132505178595533)) (lf 140203907735783))) (node (node (node (lf 4630814725) (lf 16443662517) (lf 4630814725) (lf 4630814725)) (node (lf 6912598055) (lf 3162431) (lf 6912598055) (lf 6912598055)) (node (lf 96114251527134608856891438) (lf 7084261378811794538524) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1728715) (lf 9150548940839411433544) (lf 1728715) (lf 1728715))) (node (node (lf 96217938927759) (lf 16980599027) (lf 96217938927759) (lf 96217938927759)) (node (lf 16040452263) (lf 3482023) (lf 16040452263) (lf 16040452263)) (node (lf 11953940561512800755778) (lf 9298059819944828796958) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1892581) (lf 1540156) (lf 1892581) (lf 1892581))) (node (node (lf 47830836371475) (lf 140203773386943) (lf 47830836371475) (lf 47830836371475)) (node (lf 134702859460773) (lf 927820693310210064) (lf 134702859460773) (lf 134702859460773)) (node (lf 8707854109071898132676) (lf 8855355985369596788782) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 68726792429645)) (node (node (lf 88521357615247) (lf 3252619) (lf 88521357615247) (lf 88521357615247)) (node (lf 9224227824150620029082) (lf 918821190502694936) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 132505178546321) (lf 9298167919530025418806) (lf 132505178546321) (lf 132505178546321)) (lf 9372022478413690945710))) (node (node (node (lf 1171591) (lf 113039213253971786519593046) (lf 1171591) (lf 1171591)) (node (lf 1515687) (lf 3293509) (lf 1515687) (lf 1515687)) (node (lf 105015911309471) (lf 9298059818845317169180) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810589) (lf 8855446073854818779212) (lf 1810589) (lf 1810589))) (node (node (lf 11879456911) (lf 114852675792889672121417788) (lf 11879456911) (lf 11879456911)) (node (lf 12953460909) (lf 3187075) (lf 12953460909) (lf 12953460909)) (node (lf 15503909065) (lf 9298239963929923944478) (lf 15503909065) (lf 15503909065)) (lf 15906676901)) (node (node (lf 963870386419851410) (lf 70927023743041) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 101717107957911) (lf 7379481334988652527632) (lf 101717107957911) (lf 101717107957911)) (node (lf 16040845519) (lf 9372080992216517935150) (lf 16040845519) (lf 16040845519)) (lf 132507057823917)) (node (node (lf 8191075032088930599054) (lf 3260687) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723839311917) (lf 1144009971319816216) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443482309) (lf 8265069188806141919290) (lf 16443482309) (lf 16443482309)) (lf 132507192107217))) (node (node (node (lf 5033287691) (lf 140204310323383) (lf 5033287691) (lf 5033287691)) (node (lf 15772115119) (lf 3211609) (lf 15772115119) (lf 15772115119)) (node (lf 35738356260897) (lf 6715398556030482104350) (lf 35738356260897) (lf 35738356260897)) (node (lf 9371954918370892693662) (lf 9371954909019137376334) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 1812127763) (lf 9445872513900345000124) (lf 1812127763) (lf 1812127763)) (node (lf 100617462112403) (lf 963849490866135056) (lf 100617462112403) (lf 100617462112403)) (node (lf 14027399365) (lf 9150449846254446313516) (lf 14027399365) (lf 14027399365)) (lf 1958119)) (node (node (lf 10671579283) (lf 116061638510494949099438144) (lf 10671579283) (lf 10671579283)) (node (lf 9076653869361651925158) (lf 7896107262643771342864) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 44535388905489) (lf 9150548929844295155764) (lf 44535388905489) (lf 44535388905489)) (lf 62129856897071)) (node (node (lf 53328528777241) (lf 3293463) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100906021045) (lf 963875879145439256) (lf 139100906021045) (lf 139100906021045)) (node (lf 16577716439) (lf 8855365002464456196160) (lf 16577716439) (lf 16577716439)) (lf 9445818463007429755056)))) (node (node (node (node (lf 286731) (lf 68727597867123) (lf 286731) (lf 286731)) (node (lf 864779649745649808) (lf 3162419) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 35738356146207) (lf 1008923970718318616) (lf 35738356146207) (lf 35738356146207)) (node (lf 1549304248956157976) (lf 7896125307828606435400) (lf 1549304248956157976) (lf 1549304248956157976))) (node (node (lf 43433863553039) (lf 141303956283625) (lf 43433863553039) (lf 43433863553039)) (node (lf 130304812884133) (lf 3260781) (lf 130304812884133) (lf 130304812884133)) (node (lf 141300197728417) (lf 7379562407478526738462) (lf 141300197728417) (lf 141300197728417)) (node (lf 1153045214430625952) (lf 9298276029010826690656) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 99516339626131) (lf 141304358953199) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740181) (lf 1080981565829988387) (lf 101716973740181) (lf 101716973740181)) (node (lf 130305886871749) (lf 7600923345159537033262) (lf 130305886871749) (lf 130305886871749)) (lf 16846266603)) (node (node (lf 12684861589) (lf 141303956119745) (lf 12684861589) (lf 12684861589)) (node (lf 12685107379) (lf 783712100156669976) (lf 12685107379) (lf 12685107379)) (node (lf 114912858284177) (lf 9150503894947532996662) (lf 114912858284177) (lf 114912858284177)) (lf 132507191861423))) (node (node (node (lf 13221568645) (lf 16712114405) (lf 13221568645) (lf 13221568645)) (node (lf 11745419399) (lf 3309887) (lf 11745419399) (lf 11745419399)) (node (lf 96114251522628260181950494) (lf 9371729701549977747484) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1663131) (lf 9298167929425630068808) (lf 1663131) (lf 1663131))) (node (node (lf 113811198828687) (lf 17114816747) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015105872015) (lf 3228021) (lf 105015105872015) (lf 105015105872015)) (node (lf 11953940561512599404548) (lf 9371864810638310735902) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990887) (lf 1933420) (lf 1990887) (lf 1990887))) (node (node (lf 84023517438318590189256710) (lf 9445881521099197104318) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759972) (lf 1134986279256260624) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 100949364644900102929465358) (lf 8855364992568851546158) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 110016824881924623630630956)) (node (node (lf 122606352326807) (lf 3318163) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738222026781) (lf 1080950779503951896) (lf 35738222026781) (lf 35738222026781)) (node (lf 8855378520966094717072) (lf 9372026953419035902006) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 62129856946225))) (node (node (node (lf 1122313) (lf 113039213253971785714155574) (lf 1122313) (lf 1122313)) (node (lf 1351817) (lf 3359055) (lf 1351817) (lf 1351817)) (node (lf 140200551866527) (lf 8855401011470265925660) (lf 140200551866527) (lf 140200551866527)) (node (lf 8523604047) (lf 9372026965513663807564) (lf 8523604047) (lf 8523604047))) (node (node (lf 114909770817679) (lf 141304224719085) (lf 114909770817679) (lf 114909770817679)) (node (lf 16174817457) (lf 3359103) (lf 16174817457) (lf 16174817457)) (node (lf 14430101639) (lf 7084360466799689891884) (lf 14430101639) (lf 14430101639)) (lf 9003074085041038983332)) (node (node (lf 18143619768341) (lf 70926889590849) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802102669463) (lf 9371729694952907980816) (lf 135802102669463) (lf 135802102669463)) (node (lf 1712209) (lf 9150404814656219037748) (lf 1712209) (lf 1712209)) (lf 139104127590605)) (node (node (lf 8191210140077751713934) (lf 3457297) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723570810909) (lf 1135006070465789976) (lf 68723570810909) (lf 68723570810909)) (node (lf 134155184259268) (lf 9150593969139103825978) (lf 134155184259268) (lf 134155184259268)) (lf 141303419363505))) (node (node (node (lf 11611119761) (lf 9372063017957968232630) (lf 11611119761) (lf 11611119761)) (node (lf 15704998060) (lf 3342681) (lf 15704998060) (lf 15704998060)) (node (lf 96718788228421268288241712) (lf 7600842271570151194654) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8657838161) (lf 9298276019115222040654) (lf 8657838161) (lf 8657838161))) (node (node (lf 12013707411) (lf 2089087) (lf 12013707411) (lf 12013707411)) (node (lf 133603213631667) (lf 123151745310744) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027399305) (lf 7896107278036934131756) (lf 14027399305) (lf 14027399305)) (lf 1892519)) (node (node (lf 1286173) (lf 141304359002337) (lf 1286173) (lf 1286173)) (node (lf 9076653868811560468630) (lf 8855355968876922372112) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 62128917192777) (lf 9298276004821570879540) (lf 62128917192777) (lf 62128917192777)) (lf 69826438324303)) (node (node (lf 53328528744465) (lf 3490077) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115557138605) (lf 1144019866924613656) (lf 106115557138605) (lf 106115557138605)) (node (lf 1108007568553951382) (lf 8265105220901695832128) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 7852679251)))) (node (node (node (node (lf 1106053) (lf 112434676557187077582389300) (lf 1106053) (lf 1106053)) (node (lf 1008911880453079184) (lf 3309875) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 34638576148511) (lf 1080987063388209176) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810643) (lf 9298077857433082495048) (lf 1810643) (lf 1810643))) (node (node (lf 81604190059559036492267526) (lf 1153058410315284664) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 61027123585039) (lf 3211631) (lf 61027123585039) (lf 61027123585039)) (node (lf 9445602264933595545776) (lf 9150449838557864919070) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 827427) (lf 9372063014101892137072) (lf 827427) (lf 827427))) (node (node (lf 12147990677) (lf 141304358887615) (lf 12147990677) (lf 12147990677)) (node (lf 134702859460787) (lf 1144046255204073507) (lf 134702859460787) (lf 134702859460787)) (node (lf 14027432133) (lf 9371810776238875213870) (lf 14027432133) (lf 14027432133)) (lf 16040943819)) (node (node (lf 1302559) (lf 9482770506747171569856) (lf 1302559) (lf 1302559)) (node (lf 16845873339) (lf 1080949679992307736) (lf 16845873339) (lf 16845873339)) (node (lf 123709085556937) (lf 8855364996966898057270) (lf 123709085556937) (lf 123709085556937)) (lf 140203773452495))) (node (node (node (lf 11074183301) (lf 16980549813) (lf 11074183301) (lf 11074183301)) (node (lf 401447) (lf 3408193) (lf 401447) (lf 401447)) (node (lf 140200686117051) (lf 7379562406379015110684) (lf 140200686117051) (lf 140200686117051)) (node (lf 6241755165) (lf 9298276015816687157320) (lf 6241755165) (lf 6241755165))) (node (node (lf 927837191354318991) (lf 2072701) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4362477613) (lf 3162487) (lf 4362477613) (lf 4362477613)) (node (lf 13490495621) (lf 9298086841542593069086) (lf 13490495621) (lf 13490495621)) (node (lf 7852630117) (lf 2097280) (lf 7852630117) (lf 7852630117))) (node (node (lf 84023517546408279781031942) (lf 70927023841401) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002857885867424645268) (lf 6715326490739862650896) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 114912858300559) (lf 8855401021365870575662) (lf 114912858300559) (lf 114912858300559)) (lf 110016824881924623227781164)) (node (node (lf 87421577519247) (lf 3416479) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570860085) (lf 819749693805658136) (lf 68723570860085) (lf 68723570860085)) (node (lf 12470512451469747699730) (lf 8265006138411358617658) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 70926084186193))) (node (node (node (lf 1677860873) (lf 140204444672231) (lf 1677860873) (lf 1677860873)) (node (lf 1908913) (lf 3211601) (lf 1908913) (lf 1908913)) (node (lf 140200551768223) (lf 8855446047466539712540) (lf 140200551768223) (lf 140200551768223)) (node (lf 17114603743) (lf 8265105228598277226574) (lf 17114603743) (lf 17114603743))) (node (node (lf 11879587985) (lf 141304224653501) (lf 11879587985) (lf 11879587985)) (node (lf 63225878454323) (lf 3539327) (lf 63225878454323) (lf 63225878454323)) (node (lf 126458200129670) (lf 7084387488397454164012) (lf 126458200129670) (lf 126458200129670)) (lf 7986864231)) (node (node (lf 2214797333) (lf 70926621089889) (lf 2214797333) (lf 2214797333)) (node (lf 100617327796375) (lf 8264961079325340647440) (lf 100617327796375) (lf 100617327796375)) (node (lf 53331750412361) (lf 8855337974269622157364) (lf 53331750412361) (lf 53331750412361)) (lf 9298240007368016167084)) (node (node (lf 35736342749213) (lf 3227925) (lf 35736342749213) (lf 35736342749213)) (node (lf 95509714830349899919687708) (lf 1008906378532012056) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 134155184144532) (lf 8265042170506912530496) (lf 134155184144532) (lf 134155184144532)) (lf 141303419347121))) (node (node (node (lf 13758603397) (lf 2039929) (lf 13758603397) (lf 13758603397)) (node (lf 59927477723173) (lf 3375457) (lf 59927477723173) (lf 59927477723173)) (node (lf 96718788228420168508112928) (lf 9150368773764572102686) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 106390194929471084095471648) (lf 9150593984532266614870) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 14161207443) (lf 70927023726687) (lf 14161207443) (lf 14161207443)) (node (lf 1089973376486105234) (lf 1144016568389681187) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 13893214411) (lf 8855401020266358947884) (lf 13893214411) (lf 13893214411)) (lf 16712016103)) (node (node (lf 10478164998020239958036) (lf 141304358969537) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 16711622839) (lf 9298086833846011674640) (lf 16711622839) (lf 16711622839)) (node (lf 101553901350691461298487368) (lf 7896071254737473241142) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 69826438094895)) (node (node (lf 87046201075363972919820304) (lf 3211553) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7084401006900703232156) (lf 1008916274136809496) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8120885321) (lf 9371909865326282195008) (lf 8120885321) (lf 8120885321)) (lf 7718199347))))) (node (node (node (node (node (lf 286725) (lf 16846348531) (lf 286725) (lf 286725)) (node (lf 123705863954589) (lf 3162407) (lf 123705863954589) (lf 123705863954589)) (node (lf 9298023808193998979228) (lf 1008918473160097816) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8120967193) (lf 9150666030031676768320) (lf 8120967193) (lf 8120967193))) (node (node (lf 112161729937540) (lf 8121131113) (lf 112161729937540) (lf 112161729937540)) (node (lf 1548461) (lf 3260771) (lf 1548461) (lf 1548461)) (node (lf 141300197744825) (lf 7527091324072197799966) (lf 141300197744825) (lf 141300197744825)) (node (lf 123709890896033) (lf 9372026971011221946454) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 29139004497941) (lf 115457138711704186634747966) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325524299827) (lf 1080976068271767587) (lf 64325524299827) (lf 64325524299827)) (node (lf 59928551710789) (lf 7896026214343152943150) (lf 59928551710789) (lf 59928551710789)) (lf 16712081641)) (node (node (lf 12684861595) (lf 141304224751841) (lf 12684861595) (lf 12684861595)) (node (lf 34638710399027) (lf 9150593946049359642640) (lf 34638710399027) (lf 34638710399027)) (node (lf 101553901350691461164236816) (lf 7600959378354602573878) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 110621361578709332299202606))) (node (node (node (lf 1409359877) (lf 139104933028083) (lf 1409359877) (lf 1409359877)) (node (lf 3557072901) (lf 3195197) (lf 3557072901) (lf 3557072901)) (node (lf 69823216672799) (lf 1135039055815114776) (lf 69823216672799) (lf 69823216672799)) (node (lf 1827019) (lf 9298086864632337252424) (lf 1827019) (lf 1827019))) (node (node (lf 81605370723245044522893318) (lf 8389615675) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131404458762415) (lf 3342703) (lf 131404458762415) (lf 131404458762415)) (node (lf 565315) (lf 7896107270340352737310) (lf 565315) (lf 565315)) (node (lf 942187) (lf 1228822) (lf 942187) (lf 942187))) (node (node (lf 47830836387863) (lf 140204310388959) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702859493557) (lf 810727101253746704) (lf 134702859493557) (lf 134702859493557)) (node (lf 14832738501) (lf 8855337970971087274030) (lf 14832738501) (lf 14832738501)) (lf 68727060930637)) (node (node (lf 86441664234464075638292494) (lf 3187075) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 16845889723) (lf 837756396002066456) (lf 16845889723) (lf 16845889723)) (node (lf 132505178579089) (lf 9371909859828724056118) (lf 132505178579089) (lf 132505178579089)) (lf 8855513644349823500462))) (node (node (node (lf 9597689991) (lf 69827109511223) (lf 9597689991) (lf 9597689991)) (node (lf 89464347826477860477239304) (lf 3195205) (lf 89464347826477860477239304) (lf 89464347826477860477239304)) (node (lf 140200686117039) (lf 9298023790048298139676) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101304989) (lf 8855401037858544992332) (lf 15101304989) (lf 15101304989))) (node (node (lf 44533509398543) (lf 68727329366109) (lf 44533509398543) (lf 44533509398543)) (node (lf 12953460911) (lf 3309943) (lf 12953460911) (lf 12953460911)) (node (lf 14430101705) (lf 8855446048566051340318) (lf 14430101705) (lf 14430101705)) (lf 15638241477)) (node (node (lf 118209782210711) (lf 70927023808609) (lf 118209782210711) (lf 118209782210711)) (node (lf 30239992635415) (lf 7084324422609508073488) (lf 30239992635415) (lf 30239992635415)) (node (lf 16040714443) (lf 9372026949020989390894) (lf 16040714443) (lf 16040714443)) (lf 130307900154029)) (node (node (lf 122608365592727) (lf 3162383) (lf 122608365592727) (lf 122608365592727)) (node (lf 35738221977629) (lf 927837185984806936) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443400389) (lf 9298059835337991585850) (lf 16443400389) (lf 16443400389)) (lf 111225898279995991730552880))) (node (node (node (lf 13490069641) (lf 140204310421719) (lf 13490069641) (lf 13490069641)) (node (lf 12550791341) (lf 3162451) (lf 12550791341) (lf 12550791341)) (node (lf 9371810785588483047582) (lf 9372062967922403770396) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114587343) (lf 8855446074954330406990) (lf 17114587343) (lf 17114587343))) (node (node (lf 1204243) (lf 139104127525053) (lf 1204243) (lf 1204243)) (node (lf 92487031319405306755432466) (lf 3309953) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 4899512329) (lf 7896071249239915102252) (lf 4899512329) (lf 4899512329)) (lf 16577798375)) (node (node (lf 10671595675) (lf 116061638510497148659695680) (lf 10671595675) (lf 10671595675)) (node (lf 135802505322647) (lf 9298023783451228373008) (lf 135802505322647) (lf 135802505322647)) (node (lf 62127843434513) (lf 8855364995867386429492) (lf 62127843434513) (lf 62127843434513)) (lf 1957999)) (node (node (lf 35736342749201) (lf 3211543) (lf 35736342749201) (lf 35736342749201)) (node (lf 106115557187741) (lf 918836583665713176) (lf 106115557187741) (lf 106115557187741)) (node (lf 16577650899) (lf 9371864829330008408128) (lf 16577650899) (lf 16577650899)) (lf 8892402629997261095088)))) (node (node (node (node (lf 286727) (lf 16309182643) (lf 286727) (lf 286727)) (node (lf 106113677893777) (lf 3408169) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356244511) (lf 1008919572671741976) (lf 35738356244511) (lf 35738356244511)) (node (lf 1549304248956272664) (lf 9372062987713613070400) (lf 1549304248956272664) (lf 1549304248956272664))) (node (node (lf 17043571204107) (lf 136905775554745) (lf 17043571204107) (lf 17043571204107)) (node (lf 130304812916909) (lf 3178861) (lf 130304812916909) (lf 130304812916909)) (node (lf 141300197728441) (lf 8855256897381701435422) (lf 141300197728441) (lf 141300197728441)) (node (lf 1013431976714698912) (lf 9150666047623862812768) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 10182836929063844724740) (lf 141304358985975) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33538661720085) (lf 1080977167783411779) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912724082885) (lf 7896044228741662457902) (lf 114912724082885) (lf 114912724082885)) (lf 1925227)) (node (node (lf 12684894365) (lf 141304224555201) (lf 12684894365) (lf 12684894365)) (node (lf 12819341499) (lf 9298239956233342550032) (lf 12819341499) (lf 12819341499)) (node (lf 114912858316945) (lf 7896125297933001785398) (lf 114912858316945) (lf 114912858316945)) (lf 132507192058063))) (node (node (node (lf 9592613182896179576837) (lf 139104933028069) (lf 9592613182896179576837) (lf 9592613182896179576837)) (node (lf 6912663591) (lf 3211583) (lf 6912663591) (lf 6912663591)) (node (lf 96114251527134608856891422) (lf 8264852999531353325596) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 2056403) (lf 9371909869724328706120) (lf 2056403) (lf 2056403))) (node (node (lf 113810124972175) (lf 16980599019) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819226767) (lf 3506545) (lf 12819226767) (lf 12819226767)) (node (lf 11953832472922519257092) (lf 7896125284738862252062) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1925349) (lf 1556542) (lf 1925349) (lf 1925349))) (node (node (lf 47832447049751) (lf 9445881521099734106334) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702859460757) (lf 963849490866044944) (lf 134702859460757) (lf 134702859460757)) (node (lf 1695823) (lf 9150503890549486485550) (lf 1695823) (lf 1695823)) (lf 59930162339885)) (node (node (lf 105014166282395) (lf 3260675) (lf 105014166282395) (lf 105014166282395)) (node (lf 1548349) (lf 927828389891653656) (lf 1548349) (lf 1548349)) (node (lf 132506252353681) (lf 9371954895824997842998) (lf 132506252353681) (lf 132506252353681)) (lf 1974385))) (node (node (node (lf 11208417415) (lf 113039213253971786519593014) (lf 11208417415) (lf 11208417415)) (node (lf 1368201) (lf 3342661) (lf 1368201) (lf 1368201)) (node (lf 140200551866551) (lf 8855355975473992138780) (lf 140200551866551) (lf 140200551866551)) (node (lf 16980353229) (lf 9371954907919625748556) (lf 16980353229) (lf 16980353229))) (node (node (lf 14026940559) (lf 141304224768245) (lf 14026940559) (lf 14026940559)) (node (lf 11879686289) (lf 3219847) (lf 11879686289) (lf 11879686289)) (node (lf 14430052487) (lf 9298275992726942973982) (lf 14430052487) (lf 14430052487)) (lf 16443547845)) (node (node (lf 963870385950048390) (lf 70927023611969) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802102669491) (lf 7600842263873569800208) (lf 135802102669491) (lf 135802102669491)) (node (lf 14966972559) (lf 7896026217641687826484) (lf 14966972559) (lf 14966972559)) (lf 139104396091597)) (node (node (lf 8191210140627843104918) (lf 3293455) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311901) (lf 819754091852234776) (lf 68723839311901) (lf 68723839311901)) (node (lf 14832672917) (lf 8855364999165921312826) (lf 14832672917) (lf 14832672917)) (lf 132507192107185))) (node (node (node (lf 10537279621) (lf 140204310192311) (lf 10537279621) (lf 10537279621)) (node (lf 12483674284) (lf 3227993) (lf 12483674284) (lf 12483674284)) (node (lf 70922862583869) (lf 7084333437505344225310) (lf 70922862583869) (lf 70922862583869)) (node (lf 1843297) (lf 9150666037728258162766) (lf 1843297) (lf 1843297))) (node (node (lf 3422740499) (lf 9445872513899808129212) (lf 3422740499) (lf 3422740499)) (node (lf 102816485367955) (lf 1080943082922598416) (lf 102816485367955) (lf 102816485367955)) (node (lf 15638012101) (lf 9298023798844391161900) (lf 15638012101) (lf 15638012101)) (lf 16040911015)) (node (node (lf 12550660251) (lf 116061638501487749844697152) (lf 12550660251) (lf 12550660251)) (node (lf 9076653869361651925142) (lf 7600977371862391160848) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 62128917192781) (lf 8855446060660679245876) (lf 62128917192781) (lf 62128917192781)) (lf 69826572574799)) (node (node (lf 35736342732817) (lf 3326231) (lf 35736342732817) (lf 35736342732817)) (node (lf 103916399599773) (lf 1008911876090232856) (lf 103916399599773) (lf 103916399599773)) (node (lf 14967038103) (lf 9150512907644345892928) (lf 14967038103) (lf 14967038103)) (lf 1990771)))) (node (node (node (node (lf 548875) (lf 68727597867061) (lf 548875) (lf 548875)) (node (lf 1008894837821505680) (lf 3195187) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 69823350956079) (lf 1080981565829988376) (lf 69823350956079) (lf 69823350956079)) (node (lf 1007643) (lf 8265060189303468556360) (lf 1007643) (lf 1007643))) (node (node (lf 25840603750411) (lf 141303956283577) (lf 25840603750411) (lf 25840603750411)) (node (lf 15906218149) (lf 3309933) (lf 15906218149) (lf 15906218149)) (node (lf 141300197695649) (lf 7600923336363444011038) (lf 141300197695649) (lf 141300197695649)) (node (lf 843877) (lf 9372063005305799114848) (lf 843877) (lf 843877))) (node (node (lf 10537312403) (lf 141304358953183) (lf 10537312403) (lf 10537312403)) (node (lf 134702591025331) (lf 1080981565829988419) (lf 134702591025331) (lf 134702591025331)) (node (lf 13758980293) (lf 8265006131814288850990) (lf 13758980293) (lf 13758980293)) (lf 15906726091)) (node (node (lf 14832345237) (lf 141303419248833) (lf 14832345237) (lf 14832345237)) (node (lf 103916399648923) (lf 819740897712504856) (lf 103916399648923) (lf 103916399648923)) (node (lf 132506252353743) (lf 9371864823832450269238) (lf 132506252353743) (lf 132506252353743)) (lf 140203773485263))) (node (node (node (lf 1220741) (lf 16712114357) (lf 1220741) (lf 1220741)) (node (lf 15503581351) (lf 3326271) (lf 15503581351) (lf 15503581351)) (node (lf 106115691405495) (lf 7896026204447548293148) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056347) (lf 9371954905720602493000) (lf 2056347) (lf 2056347))) (node (node (lf 783713206245908614) (lf 17114816699) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 131404458745999) (lf 3277173) (lf 131404458745999) (lf 131404458745999)) (node (lf 13758963909) (lf 8265069173412979130398) (lf 13758963909) (lf 13758963909)) (node (lf 1990891) (lf 1949806) (lf 1990891) (lf 1990891))) (node (node (lf 84023517546408279848181778) (lf 9445881518900173848766) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 9002857885867424759956) (lf 1143993478645219344) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12322920488879339945998) (lf 9150512897748741242926) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 110016382146554406048989228)) (node (node (lf 105014166282383) (lf 3350935) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723839311931) (lf 1116979577059786776) (lf 68723839311931) (lf 68723839311931)) (node (lf 8855446076609906966672) (lf 9298276005921082507318) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 70926084202577))) (node (node (node (lf 1140924421) (lf 113039213249465437307715638) (lf 1140924421) (lf 1140924421)) (node (lf 1908901) (lf 3490127) (lf 1908901) (lf 1908901)) (node (lf 105015642808479) (lf 9150548916650155622428) (lf 105015642808479) (lf 105015642808479)) (node (lf 6375989279) (lf 9298276018015710412876) (lf 6375989279) (lf 6375989279))) (node (node (lf 114910844559503) (lf 141304224719069) (lf 114910844559503) (lf 114910844559503)) (node (lf 16174686353) (lf 3383707) (lf 16174686353) (lf 16174686353)) (node (lf 126458200178888) (lf 7084369473998944649260) (lf 126458200178888) (lf 126458200178888)) (lf 1892455)) (node (node (lf 1677910037) (lf 70926889525345) (lf 1677910037) (lf 1677910037)) (node (lf 105015642841255) (lf 7600869285471334072336) (lf 105015642841255) (lf 105015642841255)) (node (lf 53331750412365) (lf 7084387492795500675124) (lf 53331750412365) (lf 53331750412365)) (lf 139104127590573)) (node (node (lf 1318945) (lf 3522833) (lf 1318945) (lf 1318945)) (node (lf 68723570745373) (lf 864791188308672536) (lf 68723570745373) (lf 68723570745373)) (node (lf 120960373522580) (lf 9298239979323086733370) (lf 120960373522580) (lf 120960373522580)) (lf 141303419347177))) (node (node (node (lf 13758603409) (lf 9150697582724241866934) (lf 13758603409) (lf 13758603409)) (node (lf 15704998062) (lf 3440987) (lf 15704998062) (lf 15704998062)) (node (lf 96718788228421268288241696) (lf 7895990176750040891422) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6510223393) (lf 9372062995410194464846) (lf 6510223393) (lf 6510223393))) (node (node (lf 14161191059) (lf 70927023825007) (lf 14161191059) (lf 14161191059)) (node (lf 837769598330101906) (lf 131948912074776) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1044949476249731208) (lf 7896134299634698403884) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 8121098345)) (node (node (lf 33537319477269) (lf 141304359002305) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362543129) (lf 7896134284241535614992) (lf 4362543129) (lf 4362543129)) (node (lf 53331750363153) (lf 7896044233139708969014) (lf 53331750363153) (lf 53331750363153)) (lf 61030076637231)) (node (node (lf 87045020344130017658339344) (lf 3359007) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 139101174472885) (lf 918844280247222296) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510272585) (lf 8855401031261475225664) (lf 6510272585) (lf 6510272585)) (lf 7852679219)))) (node (node (node (node (lf 1204357) (lf 13724936103172250681396) (lf 1204357) (lf 1204357)) (node (lf 1008911880453062800) (lf 3326259) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 69823216705591) (lf 1117015860944044056) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810635) (lf 9371864833728054919240) (lf 1810635) (lf 1810635))) (node (node (lf 81605370651179753903570950) (lf 1121531563521933496) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12819243183) (lf 3244399) (lf 12819243183) (lf 12819243183)) (node (lf 9445602264933595545760) (lf 9298023791147809767454) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 876647) (lf 9372081028500401651824) (lf 876647) (lf 876647))) (node (node (lf 12147925125) (lf 141304358756543) (lf 12147925125) (lf 12147925125)) (node (lf 99517816152213) (lf 1144046255204073539) (lf 99517816152213) (lf 99517816152213)) (node (lf 130306960662733) (lf 7527172397661583638574) (lf 130306960662733) (lf 130306960662733)) (lf 1958123)) (node (node (lf 18144022421519) (lf 9482770506746634698944) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819325107) (lf 1134992876326060056) (lf 12819325107) (lf 12819325107)) (node (lf 132505178579145) (lf 8265105215404137693238) (lf 132505178579145) (lf 132505178579145)) (lf 140203773452463))) (node (node (node (lf 13221666949) (lf 16443547829) (lf 13221666949) (lf 13221666949)) (node (lf 466983) (lf 3506497) (lf 466983) (lf 466983)) (node (lf 106115691372719) (lf 7600923335263932383260) (lf 106115691372719) (lf 106115691372719)) (node (lf 8389369885) (lf 7896134317226884448332) (lf 8389369885) (lf 8389369885))) (node (node (lf 927837191354310790) (lf 68727732084845) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 4362477585) (lf 3211639) (lf 4362477585) (lf 4362477585)) (node (lf 15369609413) (lf 8265105202209998159902) (lf 15369609413) (lf 15369609413)) (lf 7315693637)) (node (node (lf 100615985488019) (lf 70927023841393) (lf 100615985488019) (lf 100615985488019)) (node (lf 1499191) (lf 7084261372214724771856) (lf 1499191) (lf 1499191)) (node (lf 14966989007) (lf 9371909855430677545006) (lf 14966989007) (lf 14966989007)) (lf 139104396091627)) (node (node (lf 105014032031895) (lf 3424517) (lf 105014032031895) (lf 105014032031895)) (node (lf 33539064438813) (lf 864785690750451736) (lf 33539064438813) (lf 33539064438813)) (node (lf 1761491) (lf 8855301948771138011194) (lf 1761491) (lf 1761491)) (lf 62129722499121))) (node (node (node (lf 9731907719) (lf 140204444672215) (lf 9731907719) (lf 9731907719)) (node (lf 1515657) (lf 3244369) (lf 1515657) (lf 1515657)) (node (lf 7084410014100092207262) (lf 9298167905236374257692) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101321375) (lf 8855401038958056620110) (lf 15101321375) (lf 15101321375))) (node (node (lf 14027071633) (lf 141304224522429) (lf 14027071633) (lf 14027071633)) (node (lf 63225878470707) (lf 3178881) (lf 63225878470707) (lf 63225878470707)) (node (lf 126458200178822) (lf 8264979109117012951084) (lf 126458200178822) (lf 126458200178822)) (lf 7449927719)) (node (node (lf 3825410069) (lf 70926621089857) (lf 3825410069) (lf 3825410069)) (node (lf 135801968418983) (lf 7379535378184181071888) (lf 135801968418983) (lf 135801968418983)) (node (lf 62127843434569) (lf 9298059832039456702516) (lf 62127843434569) (lf 62127843434569)) (lf 8855504637150434525356)) (node (node (lf 53328528793629) (lf 3277077) (lf 53328528793629) (lf 53328528793629)) (node (lf 95509714830349899919622172) (lf 1080963973643681816) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1761367) (lf 9298059838636526469184) (lf 1761367) (lf 1761367)) (lf 141303419314385))) (node (node (node (lf 13758734469) (lf 70926621139061) (lf 13758734469) (lf 13758734469)) (node (lf 1351112876781576228) (lf 3514795) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 106115691421881) (lf 9297942726354516951070) (lf 106115691421881) (lf 106115691421881)) (node (lf 141302345490641) (lf 9298167937122211463254) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 12013756563) (lf 70927023726655) (lf 12013756563) (lf 12013756563)) (node (lf 1089973376620322962) (lf 918844280247222307) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 15772262603) (lf 9150548925446248644652) (lf 15772262603) (lf 15772262603)) (lf 15638257865)) (node (node (lf 10805813403) (lf 141304358904033) (lf 10805813403) (lf 10805813403)) (node (lf 12953526453) (lf 8265105194513416765456) (lf 12953526453) (lf 12953526453)) (node (lf 101553310987325458780586000) (lf 8265006136212335362102) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 110621361578709332567834702)) (node (node (lf 87046201075363972919787536) (lf 3244321) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 9298023808194401697964) (lf 1080973869248479256) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 5839069209) (lf 8855446067257749012544) (lf 5839069209) (lf 5839069209)) (lf 16577896691))))))
set_option maxRecDepth 524288 in
private def p529290 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ecc3768fb58f4e1eb43d788f50e6a0f3c2174fb38d3e1a9c42b8fb191ea1bb43d64faf910a206a7d6c48106360e341fe4fab800e00143fc82e89f530d243fc81331f4f0ba47d2c9e71f472b3c50b48ad8d9614a4389875f0ec61f2c2e785d311da22b435c4fa181ea0c6c1c682f69f3f26d44f64f9d9d563e6e07a831b02413e5637589291f293e6609989e71352285c17487f71ed13e5e37581cd0cca19a47cac87b0d6e1eb27c9c11d1d493e4640582fe9f1f1c641cf82749f1b28740508f8b936a273a7c4c9290f593e1e18383051df33be475c4f858d321a5c47a89190efe1edc75e4f8381de0c147c0c157021d3dfe3a286b89efb240c14e87889ef7202c38c86b89ef30e1c1714f6b860e3ae27b2c69b0d2e3daa34ec69d0d360e1c7b24f7780420cfc1a58f7585f6202c75d4f738042007418a81209ee30bc40904f6f860e0b9a7b6cacf13913dae42988811ed3174c75c4f679102214a7b2c0ef1e793d8e0288ea69e9f3d3c7534f618cea3d7e441860a9ebb0074294808a9e9b1a7434d840708060c041c2838d1e993d6e1c988d308053d6638c828b04e5044e089800502193d5e074815502193d562468ea89ea71c4c3e5875c9ea3067404f4f4f80963a8a7a6c2e71d553d2e4618eb89e930b447a04def959a296a4afcf491bde39a44af8dea9bdf25744b18dee9e9339bc73389611bd93d1e17b8eaa9e8b03a40884f4388ce3aba027c04f1d4d3d0638c82729e7f05d410b4f3d86860ba279dceab072a3ab279cc6eb1e413cd600e8529010d3c3e18b832104c93c3623788c307b51f6e36487db11aa1d72785c2af073e09da77fcea7009a150c7878ebb0de2137c26d85df09c213b427a84f31d623bfc7868f351e153cde1c7826e9e6b0cfc253829b055e0a841558eaf06863aac4058f1f1e663a940748157005612cc5228a471496269c4d489b1145a29b44ef86110216043c43e830110e60be447a8385072a10c41e38eac9e6703d401182fb007a0c541324f318d16125410f4f2f9d563cb607a80229e571c84794c7230c713c963ed8eb49e43202c35c4f1d917a1cea786cf0f1d7601342a186f109be3a9c2ef8eff1e4204dc0ac8ea901aa3b3c14d81571d4a3c3475784db1e3a00dc0c4846b0046020c07a8f25050e3aac4d38ead070e28b42154f219e1a3abc7538eff009a150c7878ebb0de2136c2768eb109be13842f68f111d6e27944f489a7135a29145188f0b05363c847928275070a10d447f8ebd019e02e40b781cf0d163ca475a86bf1e463b2c28280869e53148c3ed85b69e4f1ffc36486b89e4b01342a18f0f1d761bc426d8a4509c213b475884df0bda3a9c067828b01723ad435f8f230046039c792816d039d3c9602685430de2136c27084ed1d62291435f8f23019e276479380850a0a3c92793c17503123a940ab802b02153c9635f8a451d953c8e253802509653c86785804d0a863c3c75d86f109b613b475884e109be179c2f686b70e421c8c1348f1f019e02e479081cf0c7214840c880889e43129c0b6816700460224012850509613bfe2a1804d033a3bfc05f82af1d5d3c7e35d86bf1e331ae478ac7191d693c3e78a8f0e9e2f00ac2594f159086150c0268ea7067e0d241a58eab1d5e0e7c15780bf04ee072435986b709be0bfc08085f49e1f3a9c7878f15009a150c7538f0f1e2e0a6c78c84d91086035405c81b91e253c667868eaf1e223adc4818eff0a86179427084ed1d6205640ab8ea91d4a035478c843308d63c760c48037010a167410f4f1b85123ab2005c00b002604f278cc4a70dba28b45188a33134e26b44d88a4515822a8442b88510d361a9c4418781095a3af43d785050d1616da78bcea71d9e035478ac1591d513c462a18ef70dda0acc38f8ecf0b5a1e9a787cea71e1a3abc77f8f111d6e0acc38f8f0f04ed3c46753804d0a86179409b89ed136a2b1c75788430ece1b74481885710a21fbc3f887f910fa3ae47558f1110863c545dd8663127218bc2fa4f158cca3c4e2df85f49e23137c5d88c1b17b61ab437a866b06e624e418b88ab10813c3e7578543009a3a9c76780bf01aa05bc0e786650cd6137c3768eb70bca240c60d4f0d855e3c2e0678ece9e130c140844f07860a0b92782c38505d13c0e07a8f01873e0bfa77fc543009a06740d080b901aa3aa209dc435146226b44f48137826e003409d485190a21a8442a4efd917a206c40f86bd06263bee75a88dd1d593be62e98ea4807f00fc7524ef7809a154437684da9deb1b5c36e8eb70aa2013426d4ef38d2e1a7c39d4ef18d361a9c39d4eef867e0d2475588051ddb0c8c07a82fa9dd70d6407d81529dd31fc407380fb01e23aac752822306120d141724ee78fe222042f288508633202c17f835f10160bfc17e834f0632099275fc7110f663afa772c0cf0b6d3b8e13c803b01153b8614d82729dbf0c1c1898edd9d563a9407a8037004521b6180830706263aac752880b01ea1ae443682fa9db7131401f85d89db3088c3fb86aa9daf0e6c13a4ed589c212b2769c4e109da12cc7584ed189be165426e4ecf809a150c05d4ecd8e222a8454a87350d2e1dfa765c4a709593b260c480829d8f11b40d184309d8b012c06a81b101713b0e1c283871d560d8407d82fe9d83030406780df1d463aa414e80a58346028e051800b01493afe35f85090e65) (q (ReplayFast.packedGroup 6 0x3dbc33385529edf23d475b8eb51d661ecc78189191d761b743fc85e510ae1dfc79bcac115862a7a781cead1d6e3ad475987b31d7a23bc3f488c51ce12c9e7568eb71d6a3acc3d9848d1d7a23bc3f488c5184d28061438f368ef728747cf813885bf196c10c411d8536009c75280291d62015c02c8a011d6e0a7475782df04e609dc1c2839f1d563e6408e877a8d3b1fdc7b742df94023adc14e8eaf0d3a0a6c0138ea500523ac402b8059004a001400180010d5e1acc35b82df032a06247568ea91646027c4e389cb134e26b44fd89e903ee11cc75e8b2702663aac19f8f02964f0164002800100ae000c01280291d622c8c04f89cb135a27a409a85df004e3a9408e826f070a3e6419f83491d76246443d4b238a621dde759851d09da131208ec1951d5a01d408e8f87164d0b7e5008eb70e323ad40148eb1004e3a942e787210d6e0a74757869d0536016c02a82df1d5603d41cf85d31f120bf417f826f1d7223c47568315063e0d5c14188c904ca13bc62642df94023adc38c8eb50d6e1acc14e8eaf0536009c75280291d62015c02c8025000a000c0008fbb13522a443bb809f139626b44f48133026a0cfc3bd83490bbe0e1416f8ebb10f609bc48c82871d7a23147564a018d3a0a6c091808d004e3a9402b80590e3e3f740ca818903063ab450081cb04e601d45914a019d52048c02b8059000a000c0008b5f067e280475d85e5026a27944f489a7135a27ec4e581f7013e1bb4239852f0f5a247475e4a019d52023402b8059000600044948f651f2e14bc233809f08d627340fb89b114013f7638f8fdd0d3a0a6c0148eb1004e3a9402b8059004a001400180011ed63abc7e2827304f20a2c1438ead1fc23aac07a85d300463f9451289a7138e279404f8133026a14bc19f834b1eee177c75d831505e21bac79c87ad10ee1b1c48a88a29fcb3ab475a8eb911920f847f1c30102413f860148eb1000e00147dd83431352285c17082e91f560c1c3f78ebb1d721bac7efc6cf0d713dae7b58b5e9fbb0a6c7e34b5f80ae01640028003000204cc4f489ed135a26d44e58ac7013e14bc5af4fdb91923ab23b6c30105c91a7614d80291d62009c752805700b200940028003000205d43b6813313ca27a44d389ad151e272c04f87771d6e3f1c34e4fd98fe2208a7ebc8bd118210042418ebc9f6b1af476c4fb190fe3da27c4c0f506360e3417e4b5f804e3a940148eb11eca3aec2e98eb90dda1eb42f288f5123a214443f8ebc8d3b00940148eb1004e3a940ba8005000201643b6813313ca269c5478057000627a44d689cb013e1ddc75b852f1462279c4d48a1705361c7c139827905160a1c75a8ead1f123abc34e8eab16be3aa42368fb1085d1a7600380051f560ba434e8ebb0d4e1bac7da4f898e3e3f347558fab1d763d963758f888eef14c43b987771d661474276808b098a174c13c828b050e1aec75c8eb51d5a232439a476d85363d943b68fd59f8e3ada7e9c59b1d651db67b28385067e0a6c0138ea504de09dc14386b71d5a0f0c16f8eab01ea0bfa16fc385053609bc1458eb504ee1c3c13c80271d4a00a47588009000e3eec16f89a915062a447e8876d1f9e1aaa7e8c7351f9f1af47b44f65867e009c7528fcf1d5e0d0c14e834b1d563adc75d80f510160bec18a8f649f9f05d414d877b1d6e3dae7b58eab1f9b0e7c7e24f0181ea202c7804f6b867e0d247b58eba9f87179c2f686389f73141428e85811d653dae49486eb1f8626a450b805700b2001c002800300021c7c7e287ad071e14bc756809f139626b44f48f6b02691dee19f829b004e3a943bd8eab01ea0e7c17f8f4b8d6e09da3bdc33f00523ac40138ea500ae01640128009000a000c0008fbb069226a475d8a1715062a447a585df026a27a44d689cb013e14c43bd87771d66147427684c50ba61aec76c8eb89e9700a47588f4b0a5e3ee27e5c4ed09ad3d2e0148eb100ae00940018001013e271c4e789a7136a296c56f8aa50de23d2c28e8fa901163aa414582871d6a3ab47d9887b10ee23d448c887d1d7a1ec42398fc9918a259a7e3c3851f8b1c7c13b4fc380ae01640028003000227244f3809f026a14bc2ef8f951f83179475d4fbf8fe21af47dec9a915061aaa7ddc0291d62015c02c8005000600044e489e7013e027409981350a5e0a6c19f83490686177c75d8eaf1f2a3adc7dcc5311d6613b437884d69e973acc04680291d62015c02d80250ece14c43788f4b1f6f022c28285290b021ecc75a4f4b9d6e3acc0148eb104f20a2c14382831d6a3ab43d98fb310f63d2c48c892b0e4609ac3f485531b9d3d2e3d9871110f61ae448c8f850d9e3af47a587349f67001c00287ef1f0e0b9a7d4c0df0a3a02127ccc0271d4a00a47588059000e00140008f989ed7177c43d87ef0ffe3dac1734b5f96be3aec0ba80271d4a009407a880b00463dcc7b28eb7053a3abc1cf835b05fd3d9614d80291d6200940138ea501ea008c02a871f04e63ce414282830d8e014c1324b5f80b2001c002800116be3ea47554b5f853600a4758805700b2016c00280030002179409a89e9135a272c04f852f1eca3adc14e85311d5e3acc1cf80df09da2d7a7b2c059000a00042f2813513da26d456389e9135a28c44f289a7151e00a475880271d4a3d6475a871f04ee09cc1ca839f04f23ab4757834b1eca) (ReplayFast.packedGroup 6 0x2a9409a85df1f663dc47ee8fe91d7a24647e04fed8f121b2c3888eb49fd3280413b8ead08aa10f42398c6e9fbb177c19f80591fba3aac7f28ebb10962f327f2c80b0de221ea7eec33f06923aec378887b0ffe3ae413b8fcb870a1a745008eac9ee3177c35786b30d6e1c3c2f28ebb1ee221ea7b7c8ad1d6e04740148eb1004e3a9402b805900b6001400180011a92067c7548f6f169a02844e589ad13d204e42ef8fdd1f963aac07a85d30bca3aec40586f106b6246417d86b910ee0c5436388a29f97000c000805700b600a47588b4d1f953f76000800500b20474001805700b600a475888ad1d6e35240cf8ea9169a02844e589ad13d204e42ef8f6f1fba3aac2f28ebb10161bc47efc35b10f53f76001800100ae3f2e05089c91352285c13b83851f563f1c75d4b4d8a623acc06f84ed16993f1e0148eb100ae001c0028003000202844e489a9142e0ba43788d738fde1fdc6b94fb38a5e14c45918eb30d5a3f2a7b7cd49033e3aa40ce88ad1d6e047404680291d62015c02c8025000a000c00086af0e1e2c8c05089cb139e26b44da89e9154a04e42ef85e51d763dbc7b8c8f512321e143bbcebd0f6e1dda7b7c6b70d6621ec1ad8f6f1d55352608e805700b200140018001013a04cc5afc9cb124b2b0c4f448ad823a048c0138ea500523ac4012871f16be0cfc456891d125224944968ebb06923bbc7558fa11f66067c0978ea91fe235243768f709a933af475c8ead11863aec43f86c70d9622644758d489f6722b44948f6b9d76047402b8059000a000c000809d139626b44f485e5026922b65af833f0e3e04740138ea500523ac402b805900b601547d98fc71d562c941c28f6b033a04bc4564b2588c211a41048b249f8f2d7c38f83491d763d942978ff5033a3f1c7b54fb396be0cfc38f811d011a00a4758805700b2016c02a8025000a000c0008ea9033e02744e389cb134e26b452d8a6b13d204d42ef8fb31d76212c3768b551a521e942d682d701c93ece3758f6510f21e9443d852f10fa1ebc3588fb9098a164c7598f038cee185273ac9b713dd2d7e7cc871f16be067c754819d023a00a47588057000600047f98eab1f8a0e147f28ebb0dd63d947ee852f1d5a02844e489a9142e1a747d98d739fbe3ae2379c87b1d75047604680291d62009c7528059004a0a6c08e819d034a067c04d8eaf1d5206247818e751d6e28047d4827704e63ab47598385073e0e9c13c828b050a0a0c7558eb50f661bcc19f83491d76354c23388f512323af44628ecd1362286c6afcf690d3b001c002869c9aa73adc7d48eb31d6a1ecc2468b270fd2186c30f855318211bce75b8eb31d6a1ecc7558385004e3a940148eb100b2016c02a8fe51d761bcc48c844f0fd22f7a379cfe91aa6357c37986e704c9354e75b8eb31d6a1ecc7558ead0d8e1b3c3f382651d720cd41b283071aa5357e7f48eb71d663ad43d98eab1d5a173c35c8b270ffe119c75c88f1066a0d9418388c904ca35cc3848d5e9ceb009c7528ea91d5e067414d812300523ac402d8055004a3fb419f812f1fea3aac2e98fa11d723ab4456891d125224944968ebd1d76220c4618ff11fee173c7b888ed0dca1e7444c8e749fef3ae47568ebd11863aec44186c70d9622644758ff71ce93dc60c480f51ee21ae27f8ceb91d5a3af44618ebb110603d417f82f7101e0c542e785f5113a23b474448ad81ea174c75c8fa108d2119c7f883a3090a12242468ebb113a220445686b50dde1b9417d831f04c922b675c8ead1d7a230c3d687a51fee23ac3a888ac9fef38f42638e889feb0cfc0148eb106923aec37589291eca3fa43d2846908ce0e142358481091212347fa86b10d8e1b3c45188729feb3af475687af0dd600a475880271d4a015c02d8025000e001435c87ef0ffe3ae418388c305ce28544d38a2514b60f6c7dc8279098a22b438485930fd93fb67548eaf05363fb47558f991fe700a475880271d4a174c75c805900b600140008ff11d7622042f2813913ca269c53586109fe3202c1ad86eb1fd21ae443984670d8e12344514fed9d5e0a6c0148eb100b2001c00280011f323f141c28fe51d761bac7ee8ead1fda1ac435d86cb0d9e3ad475c88c90fee0c1c1748a15142e269c4d48ab113ce207409c887d1fdf177c4384fed9d5a0e1414d8007000a1ae43f787ff04e60ba475c828b142a0c1c75a89a70d7a23247f5cab110453fa61a9848508cd3f9e06e82d101053f9602c800500023eac50b89a913ce3f862f281389fbb0e3c7e242df85be17242a386389f631b1c36982649f3323d448e89291d7a3aec2f280271d4a00a47588059000a000409c89ed136a2b1c7d888509e07009c752811d034a3abc0148eb100b21adc7818eab01ea174c7c48eb91d5a1c641cf8eb505fe1af4464833f1f313eee2a686389f33001400082fd05fe0c041ad8ebb0fe217944408139103a27947cbcacd15613c0e01280291d62009c75285cf023a067c7548189034a3abc04d819d0536023402c871f0e421c8c38c8fa914023dbc19f83491d763e5c135808301ba2c9c233892b1232154c7814f97940209bc22f8283164d3dbe5008ead1d6e1c6475a802500523ac40138ea503123ea475987b30e461c842e7870f00ae016402d8007000a3dbc1c2826b01163ee452d89a7142a3e1c1704f6f940209bc1418b2708ca))) (q (q (ReplayFast.packedGroup 6 0x198c49085e7200a008a7e7c025004e3a940288ea3009a3f3c8054def9bde2a027e7cfcf1d7600940138ea500523ac40288ea3009a3cb475583490a523ad402c8009000a00042f2813913ce26a450b8a831f56047475b87110dba3ed47b44fcf80a23a8c02680271d4a009480580291d6214a475a851d1d66141401280271d4a0144751805700b2016c80d8eb70e221ecc80680cb0312020c13c901f0a5e3ee452e89a915223f3c39b501f809a032c0c480830a523ad428e8eb31d6e1ecc37884db017613bc16287e7166540764cf8ebca01b00a475885291d6a1474759901b1d6e1ecc37885270a2e14140288ea3009a009c752805700b2016c0128ea90cee161c52d8a5f134e26b44f28a6f004603cc80684df09ba153c277868f183a2cc406687e6a01b1bc40138ea500523ac402c805b000a00042ef85ed0272184c233900ca03700a475880511d4612dc77b501993423af27c2cf851d5d405e06581890109402e8058ea6a02b280c53d8ae6a02707fc4f28acd13f540465518a60a01f0acc751500d867e21f4439500b81e2008a804c023200f03dc802c0f30c71400e15980ba8f9b1f3475a411d870a0acc7e24051804e3a94012811d1d4e03c40288022a0032c8c3568fe89fff2b344e34ffd91661ae27fdc69710413fe614d809c9fef2b345354ff5923a3aba7f8c6cb1d693fb60288fdc9fcb269c7dbcab110353dc62e488ac9ed73ab479bc31b1d551dde28e87769a93269c535860c9803060c0b94467900e20242334b4d8a2e140a4e7c59b01c922b638d871d08cf173c31c411d811a009c752805700b20154012800500060004091811d08ce3abc0d2809d1a92272c4e6833f06860d2c4d689b11d563aec4f48a3301ea202c592813505f60e142ef831b062a0c7c75688ad11ea10c4763846b08de3aa475e8189122e1bc41d4887700460754448897b00a6086c06e8264915b01642338eaf034a001400080570006047404e89cb135a27a409a85df1a920d2c75d83431d560cfc7f2446780523ac40138ea500b2016c02a802508ce22b419f89cf1d760d247778eab1d7203d47d08ead169a067c7548189053e0aa41cf802305ee0bfc7b9831f0d6e203413285cf04ea13bc1458eb511e223246004d5f9e6e1e225a6cf6b139f2d3475b8467023a009c75280291d62015c012800300023edc47a845312323af47b8819f1d5206247d48eb30a621edc05089cf136a2a946af870f0f093dc67db89191d7a119c22988f5169a3adc456833f023a00a4758805700b200940028003000202744e589cf135a26d44f48aa5026a177c7d98f7104ea0a2c75a87110f621e127e3c9cf14f62a927dbcb4d1d6e22b419f8467023a009c75280291d62015c02d8025000600047e38ea903123ea475985310142271c4e589cf134e26b44da8a5b156227a455286f11fe23fb41338fb69fdb009c75280291d620164012800500023fb42318ff3833a04d27f8c48d1d7a1edc33a85849fdb2c9475585df1ee221ec43c82751ae61ffc43e8f991d713fa629785311d663f7627684da9f8f2d3475b88ad067e04740148eb100ae01640128005000600040cf809d138e27244e589cf134e26a44d689b51562285c4f48aa5026a177c7d98fe50de23dc4755887b10f21fbc3ff887d1d723e647e0c275070a0e3c34e8eac9f330a2c1438eb51d5a1af4464830710393e464058eaa9edf1af46a94d8b8fa63aca6a9c7370e6609e445e840696b322f440d48ad88ce04740148eb100ae016402d8025000a000c0008d49033e3aa445688f508a611647cc8eb716b202844e589cf135a26d44f48aa502723dc46af8ebd12323aec36e8fed1aa5357e0138ea5031200a475880251f5209d4759828b0f6e3ad43888784915b04740148eb100ae01640128009000e00140018001169a3adc4568ebb0dba354c35d86cb0d9e3ad475c87110fe21aac54189a91392279c05081390bbe3eca6a9c11d00523ac402b8059004a001400180010bca2c8c09c8b5f014122b65a68eb7115a009c7528d49033e3aa40c4819d08ce04740148eb100ae016402d8055004a001c00280030002354c5ac80a11392272c4d489ad142e27a409c86f10bbe21ec7f287ef1d560ba41c28d5e96b314c475980df09da2d626afceb708c61214244848d1d7a0aa47d482751d660a2c14287b70fd209942778d8a9aa73adc0138ea5031200a4758805700aa0094003800500060004225823306b60d4c7558d531f622c8c7d4827501423f1c759827905160a1c14289c713923ad47568265134e26a438887b30dce2a3c50b8d731fa20ef41724d5381ba0b140414b4d8562119a592c0f51f2122b60138ea51a92067c754818908ce04740148eb100ae016c012800300021abc1588eb7164602844e389a714b61c641348fa901163ad43bbceb30f663ee2233c11d011a00a4758805700b6000c00088ad1d6e3dbc19f8fc11d522d3405089c91396273c4d489ad136a285c4f48aa508ce09dc0138ea500523ac41c28a01073e3ab46af8eaa88cf3adc0148eb100b2009400280010d5e1c3c7b88135033a119c47a87890f0a1b7475d89190eed119e0138ea5031200a4758805700b2009459284671172120424487191aa53f067b7833f115a3adc08e80291d62015c02c8025000a000c000819f013a27244e589cf135226b44da8a1713d2) (ReplayFast.packedGroup 6 0x3ab47548eaf032a12547eb839307220b7a1f8ceb90a523ad40128005000214146a48ea903120fc475b87b30e2236345478a91134e26a44f28a9b20a22974755906b1d4614c42be85810f060304048902d0bf604ca835c04d1e5941a6012800300023ecc832c1a5053a029a6c6c6bd0012001c00287330e6e22f446482791d5a1254203840306020c6c1c28eab05c23ed450d8aa3150d0fc628285291d6a3ae46a48ea90312149c3788025000a00041f89065134e2794828813d1d56067407a880b20ce048475184b7097e0c6c0d286b91d5a3abc38d88c906b623c46c650658a0a14a475a8d491d521bc4002800114b6415c09e819d20ce41947515067819601342a880b8a0cb0004002813d033a062481681a501823abc24682190cde161c2bf87af0a5e0152831c4b709ad418638f802309aa1e8a1f8c5291d6a3ae437883f1134e4154828ca81142a41421f8c6f10bbe14142948eb51d72352475481890d7a009455883f101ea202c438887d20bf0484180831b1fb73f6c41243f19d7214142948eb51a923aa42ef9057156229ac52d86f1208a3a8c0c486bd0a4e145c0128eab0fee417425b84dd09ae0084297854d0afa15fc3d780c101060fc4300905f02410fc60028001026618540ce81a510fa3abc438848d100e119c4cd8c0107e223c282fc3011041417635e8005000219bc2fc85fb103604cc41088bd119206741808ead092a416e10d905980f2101a82bc6f10a523ad44f389a920a64156755880b097e1c7c35c50539506285c828c009000e00147da87f70e1e0b941748307209f0e14826c2751bdf0a1c7564d49800a00040ac86771bde177c09c8d4913c9412e0268ea29bdf1bc401280091ff23adc3d9871120923a8c0268f2d09be3aac2978fb51bde15f2824c0050002067c06281332092161a7fcc6f1000a00048228ea3033e3fe4099904994b6411e56689e4a08b01342a884de9ff300140018001033e0314099857f0b0e27a429787af135a40844e58ff8a0870014000813d033a069410b904181963a8a81fc6430d1940f60ac86790c2540ee758850500121afc25650398d8212b281bc7f11102213281ac6bd15622074180839f05ed40ce35e8009000e1aac38882b31d6d40c635e87f10012001c00280011ece2afc56389a9136a2a0c4f686ab027a1c440d2902f9d6e0ac47574f678fe23d9a816c005000204f40ce81a51d5e123410a502b8f661c443bf4ec98182009413c8ec8a04f1c6446e82890eb93cf600380051e7940963a9874104e510963bf8783000a000421484250279408637587aaa01700140008159034204d27f0c3870d393f7646e8495133d3f3e27f84fd0f593e9e0128005000204f41a18f9c9ee30acc13c871f04e53cc614d871f0f4d11a61ad839f08d11dde46088c91d7a3ab40c58f3080b700140018001026a01665af80a680af00140018001026a2d7c04f40558e3e1e8a028c67500531ef42be4027804a009c75280511d460134805877700a23a8c02680291d62009c752805700b200947b88fa71d761bc402a805b202e3f3c2e785490a9e3aa47598677009a1a3c01180f701e6409449186389f9f1bc480b804d09b6137c27785ed10be3f3c2e7868e9f9f405c7548eb30cee409c0118ea91d6619dc2e98eb901e6408481289191d7a1fac4428e8e9f4f3dc475b8025004e3a940148eb100a23a8c0268f2d1d56174c75c87f700b2001400083490bca1b7444081392036214a02ac0511d4601340148eb10de2015402dc5431fb901567b88025004e3a940288ea30eee00a4758805700b2016c02a8fe10b9e15242a790171d523acc33b804d0d1e409c7d384c717f93e9e37884dd09de1a3c7548eb30cee3adc01180f701e618e4233902510e221ec7e7837d06ca1ecc7d88fa71d693f8601280271d4a014475187770de23dc40148eb1009a015c02c84db09be13bc2f685e70b9e3f82814c9b514e53f8680b8ea91d6619dc34790270d1e3aa47598677004603cc8108fe0a04f0334598502582463aa475781cf204706845d95021980e40162ac8c0e9fc31a3c7548eb30cee3f3c5a687170fce30727e7c68f1d523acc33b84670c7230743f386cb1f4f1c5435c4f7182460144751804d00523ac40138ea5004a154437684df1f4e3abc15b80bf038207247b88f650bea2d343d6861d20093e9e37680511d4601340148eb10aa2137c2ef8025004e3a947968eab0ba63ae43fb8059000e00140008343023a3e9c09c477780a23a8c02680271d4a00948058fcf11ea00a475885270a2e00940138ea500a23a8c0268f2d1d56015c02c805b000a00048028eb71fc2032c0c4808304f21ddc75d87f90692179436e813910ae406e4f68a7b158d1dde026802301e603dc2948eb50a3a3acc3d987110a4e145c28286f1203614bc2a787770c72119c52e88b513521ae454886bb0e6d3f860148eb10a523ad428e8eb3004a016402b80271d4a014475185170a4e3f3c8028eb70f6614140268f2d1d56016c00280011d5219dc2c38a5b134e27948108ebb06923f82810c51d1d6614a475a8eb70f66141475486770b0e296c4d38a9b0e2223d42938517009a008c07b80f3203614bc2a787850c720a6c80fc8b5116e09da80dc6f109b6137c25c866310ce18e4806c8b50d71401602685510dda137c3318123200a17d42e28022a00b)) (q (ReplayFast.packedGroup 6 0x2afa1f8c3f11d55427e43e881aa0eb232435e87f720e9427639d873d0e1e1c443d78eb705621e9284dd08f038218e284cc8070e2a22ea84bd08f1d4542561588460a1271c6435c8023100e401a848c80b072d40261ce9008a11f013437885ed0a9e137a144c2890805423600180010a62028404f829b033a0e3c232508b83163aa2844cfad1d51421e8428fcb800600047e54425892a10940d08ea8a10b41ac751507f800e00143fb830705c941ee7ed8eaaa0cb0d6c7d04fdb901603d418d8fc1872a0bf2212c46b092a3aa40ac867703fd0fc61ad8f0080af1ebc3378586805b1bc4012800900060004759850500ae3ac4271802d067e41a475c86c1207229145238a4b134e26a44d889c7142a2a0452e8a6d156e109475a85190a560fc475b8fc11d5e0d0c755906b1d463f2e29890649f8300247e18eab1db21c3c1458fc087e3000c00087cb0e261e943d1829b0a5e154475183f1014e3aa40978125034a18443068eaf10fa19bc24689a0884b0cfc0048fdb1d563f2c7da87111d6d00b675980571d62138c3788009000e0014282802d1d6e109475a85190a5641e475c87ff11161b2446a884106020c8c755905505c228544d38a451e3e12b282ac3850e32415283cc4e3004a002400180010d8240e452289a7138e2854540905f1d5641ac75185311f8641947574fc390161bc41ad8b2510f60e841d18fc2a0bf002400380050fee3b64174870f070a41561458274884b3acc75884e30de2002400280010a0a1ecc38888ad1d721ffc44588710bbe41547578d49134e279454d813d201610940ce81a51d5214bc75180cb009a02e282ac7111d661ecc3928eb109c6002400280010a0a35244d389e5153604e409e8159033a3aa40c4848d042a086406580790d123a8c296853109fe3b843c14d498d7e281a456c6bf09c6002481c8a451496269c4d88ab7115900b602b8eb10de23acc282802d1d721ffc5558eb50d921c4c35c4aab8de21ffc44588710bbe001400087251556269c4f28139027a05640ce8ea920ce062475181a51d5e123410c8689111214b2555ceb10d7e3acc27180090a0a281e52284ac91130ac47e7402d8ece138c01686f11276009c0048007000600043609039148a291c52589a7135226c44e389e5140e29745368ab7115a3ad43e587130f4a1e8c14d852f0aa208c47518fad0142029c75480c1018e06740d28189205a3abc093848d043619bc30a857d1112221c3e1824715562b2c50848ad93ca1bc40128d4920a23aa4755818901ea202c8358ea3115a0694757835b1f420bec83c8872915b03d40128005000204f4099860120bd015e3788eb30a0a14a428b85271d6a015c19f90691d7241fc75b88ad20f6269c50a90551f970d0c7e58eaea0f741fc75b84e10de20cfc8348eb90d7a2ac483d8eab1fb703d440582fb10e60c0418d8fdaa0f742142f685e720f54216378833f10f6135c404854d20f541fe378833f20d23ae435e80250012001c3d9871120fe2a3c4d389e515022a6c7da86ab1d561fbc835887b1d46177c2f685e70a6240842128eaea0ff1af419f873311923ab40ca907f21073aac840c0f510160c6c17d507f8d7a1ccc4648ead0e6e09e445e8009000e00141a187f71f6a3abc543848313623dbc2018a1b20fb0c041c282e6a0d31ffc4458872915b0cfc2948eb50a4e145c37880251d7241a42f685e720f63aac405906b164a40841cb8ea31d5e3ab40d288c9096e12fc35c871b115a23c40b78caca0f70d0c75782b11f8a0e941d38638a0f30c047edc87d1fb541de4649075860e208a839c1af20e30e446005069867e1bc443d88790d6e1fbc405887d1d560d0c7579069134e28547e5c2b11f963f12834cab120d141be01090070a9a137a834cf99102b0ac413943f18cee03142c3857f0f5e14bc3d140578ba614a475a86f1004a00140008eb30a0a3ae41f884e100ae3adc3d98711102a269c4f28a9b20a23aac8358ea30a6241643c1813d084a0a6c0ce84691d5d205638887b30d7a0094004800714d62a3c39988c91d5a06546c68ea902b219dc83689e713d226a44d68a8320a6272c3558eab0fde20548358f890c1e3a8c75785df20d141b60ac800500023eb409c8ea30bbe013426e40579d660fc42708eb90a523ad429385170de200140008ef71d46015c4d389e520a23aac4059059027a069475785c906b640842f6887aa0b3202c00280010bbe17fc43d813306b6415e0d28eae9f5b0014000815905bf067c09940579d660fc42708ef71d4614a475a8eb90d7a009400280010a0a27ec5478ab105be3aac07a905900ae062482b8139027a40b430481a500f204847578fad06023f6a82bd0571d710e5e07a831b05fa0e5c1cc8638a0430d6c59283a1074618e202bc4e11dee3a8c3788025000a000c0008eb31d52056433b819f018a04e402b81f913d214bc2af8175135a136c4e58049013a0a6c3d690210e1e1f5439b80e504f2020a82cceb91d660fc455882df1d56202c2708ef71d461bc400280010bbe17fc43d835b1d5e069482b813285bf138477b8ea30a523ad435e8527000a00043fb90531352279c16f8139027a056430481a51d52208440d8eaf03120c0418388bd091a40b482c8eac85bf1fdc2708ef71d461af437880050002177c2fe85ff09ae2084099881b06020c1c0ce819f034a) (ReplayFast.packedGroup 6 0x137c26b818910e23dcc27788a288433af475c88851d2a3a446d6837d08412f964428eb520f6230435e90510fee3f92153c02d1d7a0a9c75d903117ca3ab2818c8830bca3acc75a87bd0cea001c00288c520623aac3fc8853157a2afc4d389a915be285c4b782e507623eaa5f2c5051d7a3acc33a8eb50f7a3aec2f28be51d72048c2e98eb109c63e2475590db0c9e14b4313862d207e17d486ecebd1d76220c7148d9f1cf639f4384837d11413e264028f88a1b7220c2f287f910a62af486089a7090229ac81e8ea89fef3fdc4f24be591061fc47b386bd11822af44d38a8f15622b7c39e8733103a25bc13c870f0e220f1475b8ead071e0ac413847e989fe1ae2210c70711450a9e75a802d1d7a3acc1538ead08423ae43ff87e906b63bb23f4ceb3005a3af475a82a71d5a108475c86f117ca17b481f85d30fd2193c47786330a591fa675a8eb11d66138c75e88c50f7a19d449e8e350fc61c2444490bb0a59108628288ad21663ac475585170a4e3f0a153c6f1005a3af47598eb50f7a19d4282819520ca3aac5f284210bda3ae481f832f0ba63ac427182a71d6e1f8c6d48e311d2621942638e8f1cce25243be8dff087e35023f1c7e904ba1f8a49ecda91d223a4c432893d1d1d434e3ff86b8854f1ffc869864f0a5a13fc27e8fcf0f460a9c3f690d98e021ae2869d0d321af192429650d38ffe13fc27e8fcf0f460a9c3f68701111a2102866c2e520b7269c50a4fdf93de416c40d4f6990163f7a5f2c6f1005a3af47598eb50f7a19d47558be51d5a23148598eb90ffe21c44468f69217614b43138633111240fc47787e31d2142ee7598eb109c63af475a87bd0cea190c3278e351d2213dc12d87ec9ed33af475a8eab1d5a3da4859c8c50d7a41fc18388850fee428650f881d20b726dc55d4be58de200b475e8eb31d6a1ef433a8505032a108475c87ff10e222342e98be50fc6416c7548481071e428282dceb31d62138c75e86750a0a05648248ea3211e40fc60e4be59d663ac427186f10ffe21ec438832f032a14145f28ea909024284225844d1f9e14b4321864f20b542861978195106210025f2c1591ff1108635e838f20a2221446087f7134e2a3c5588adf0e7a20744b78279060211ac1fe402d9d6600b421090a11d763abc1a585e5004a00240028001024614142948eb109c6434c75c86c911aa2f948358323100a3a8c7768841034a225c09e837313d208cc4d690d513963f2c75b4be59d763abc1a585e5000a000475587f917ca42ec7564be59d5614140048ebb0bca3abc1a585291d62138c8698eb911aa1b240918299219a3d4c24a848f1d6e3aa41b7890302b22f92850c02d08423aec2f28eb321420d247778eab1d7203d43f88881215d06be0d78ea8a15f009400485050a523ac427186c12072291c52589a9136229b455b860b104219dc18090aea14317948508eab01ea002428285291d62138c86990b31d71435637687cb0e261e92869cf672072434655e90cf959a2912853cac3143142862f290a11d5a429c75c88d50ff20014000850520aa14a47d58eb1142a285c27189a71352296c4f38abf027a04e4429819d02b2181c43e8ea9091a06244cd82150f5e03042c350a1890623748668eab06360e3485050cd91ba1fe48608f6710a63ae443e832f13361d4c0ca8406a1831fe40038005157e26a450b82e51f560c041c290a1832a1002210cebb0bca00947598eb521423abc1a584211d5a42f475580f521823ae4191880505fa0e148618eb71206432e84290c9853a3f2c0d28435218f2734862caa31465430e75985050dda201475d8eaf069617940128009000a00048358ea3034a04f44f289a7148a1c7c35c86bb0d9e3ac427184aca18317943f888811ece1af446490bf9fca2af285ec34b000a00043fc90bb870e3eac50b89a913ce2afc09e8857033a06944818ea31d6e42e60268551056602fa210cebb1d5e0d2c2f284211d5603d418d90b713da26d45638f671d7220147e050b7804a402c754818b0241108675d8eaf06963acc09182d908423ae419788d9032a0a1c85584071d6e125424787b312063aa41b78db50cee265c6d750ab8e3e3aec757834b024606541438ed7080e09cc24a848f05663aa40e5836f02b206845d2442186961794004800500023d9c55f8ac7135226d450b8a8313da3eac7da900b027a1c4475481a50842108c2078eb7092a3a8c1598d1ca1433ad4004800721423ab48558eab01ea40c419f8eef1d721fc444086bd206b40d44d38a810d561c3c388839f1d6e0ac413b5035919240d2818ceb51d6614148184a9593622a52818c5e5004a41ac75190b51d723d9c35e88c920622af475b89a70f661c445478732a16b03d4859c323100a42c61cf82fca15f3aa40c48120a06317948188fcca1573acc75a850521423ab41a485e5214e3ae43fc8009000e422475b87b30e2242ac4d38a810d561afc856c5d31d6142ae1a487f90bca00140008a5b151e42a450b89a913ce2afc09e813910a606740ac86090c0e3aa42c38189091a030410a50a98ff2001c00282e51f560ef41dc8738a1130d242f286ed0e3e0ac47e287ad04e60e142a8808100f23eac7518a171352279c8169088a14f3d9c83f90a59f462afa850c025032a3e740ca84830bca0d248508eb9065e2364851c38f080142867b39053159e)))) (q (q (ReplayFast.packedGroup 6 0x14bc3c3505180120014000850502b2068409989e513d2269c4d68a4513963f2c751804d09ba138481c9098a0672b3c5174d8d9d5e1bc447a802510b21c6435c87590a3214ac803802304ea01346c4c38521923a8a44ec8f50012001c00280010d7a227475d85e50fe222044268abf158e26a44da8a8313da1aac3888eb7123a3abc1a5813d033a0694751804d2066154405f489d8d7a009448a89191d6e3abc3d98711113a0cfc1a18eab01ea420475688c90e662a3c4d389c71f9633fe751804d0045227638887b30d7a0094002800119fe269c547873311923ab40ca8d8d1d5205640d0813313ce27a44d489ad20a6272c44e4cff804a271c828889d9f961d168428eaa854f17ec5ef402d9d66048c0168ebd054e22743648d891d5a3d6c75d85e511063bbc3a290ef0cb6196487b90f91b463a2c47c88fb1d6e3abc37687a30f5a1d4c3a7844b19fe3a241e08dd0a1f343e441486b8a1f33aec75e86e90dda228475b837d11f2369a87bc7130e823adc3db88f91d0d43be75e8ebb11061b2433a90f721fa3af475d888321f23a5c47c90eea1f343e435c50fd8fde20144298eab157e26a450b90fba0aa3eaa87ccebb1d7a1ba437688a11d6e0df447c8daea1ef1c4c3a08eb70f6e43ce47c8e928e8b3af47598675207e3c4c3a250ef8d72209e3768eb68e8b3af475d88830d9239f46cf90ef06fa1d1441388a10dd21ae26c4c6c91d663af433a812311c60cbc7ad8ebb0bca220c77790f31b1239f474b8e95108236ac2df88f911f6250c35a86b70bea3adc7578e010cc210fc3d64d899eb63aec75e8eef21e60cbc4718eb30cea048c2e98eb109c6065414c8405080e0e0c45082510e16362421b8372a1eb05645ee50f3865e238c01286430d2a062c14c840721e3084c04150ef9d7a3a046cf8e7f127e0df473d870711413d6e37887191e4d2276759802d1d7a19d40918eb9110a3d6c75d85e511322274877861b0c3a190c2fa8e7ca1df3ae475e8ead118622644428eb30cea43bc87886290cb223b474a50f19d723af475688c3113222147598675207e17d474a862f11d943be75c8ebd1d5a230c4428eb30cea39f4744868d0c5223b244ecf5b1d7622747d0c33f06960d247578fa11d5522760168f5b11323aec2f28ebd1d7222141538eb30cea001400081231ece2b1c4da89ed027204f40ac819d1d52062c44e85bf0bea196410c8e97090223ec757489d9d663af433a8da31d1639f447c88fb0c861a3432d8eb71d5e1bb438987a30f5a12043a9874f0896100a44cc89904c222727adc02d054e43347ad4f7f9efe1ae438987411d6e1edc74850ed87020cd412b88a2a19b141475980091d7a19d475c8885216741e484cc5291d6141e62719039148e26a4536860b025618527adc2a71eb6179c29490358a5617527adceb9005a3af47ad8ead11860a9c75986f11d7a3ae444280090246141429485190a563ac483c86c121ce3adc3f787f70e2621ec4388eab06b640d27adc02d054e3d6c75948d38726234c84c4fe394b60c048664f5b8de23af475c88850cea009400481230a0a14a428c852b032a0a6475884e320f21b0481c8eb7148a291c5258713134e26a44d88a1514da2adc30586150bbe05647548f5b1fc621ec81a88709fc71bc43f78807104241bc7f1503586fa228c12886c321653d6e3788025000e00147b484811d563d6c3fb906f1fc60b92153c2a7206a3bbc75d86f121c143ae7768eab06863abc874cebd1d6a3ab446286f10ffe21ec2f6903f10e6223475987bd0cea174c85d852d0c66222447787e31d2143867778ebb067e1ffc43987ff0ba6174441a87e98fd214b205cc0b91d45437e3ff88350fd140d6153833f005a3af47598eb50f7a19d40128123206a3abc1a583431d763aac378880b20d62c9443d88731d4617b487081a5207e331c0b781d4a06b00b475e8eb9110a3ad435e82a7067e002400390df1d760d243f88eab01ea3e8481a8eaca1bf3af475a8eb91182221419f8eb30f7a19d428286f121be3ab48748eab10163da459288730bda0e8c870903f11d63a42874c8c10d7a1fdc183881d15622acc55a89a7135226b450a8ae115261a744b783b32139437e75e8eb51d72230444286bd00123acc28290651d561fdc86f8eb121cf138c81c90e59036438e5258aa3156d437e3788ebd1d6a3ae446088851d6619d429390df0bda40fc871880710b623a474a50e39d7a3ad475c88c1067e3acc3de867510e6438474888e9116222bc6e986b905b61c0c6b783251145438638387ed04b2228a86fc6f11d7a3ad475c88c1067e3acc33a887b100e23a4456868d20c7196c83148ad9cfe04ac61042a7805a3af47598eb50f7a19d40028001054e3abc4568ebb0bca220c47d8855157a2afc56389a7135226d456f8a1713da25944b6813d118223142078eb91d5a3eac19790b721b703d475548ad854e00b409190311159435e26b804909ed40c63ff86f10ba640c42f6903f127a193c869c52d09fe41ea859cf2106d541ee41c86b8927b3acc75e867521ae3af47598eb50f7a24f43f184ff1f9e434c16586c50fd940c63ff86f110f621c4447888d17ca0dac2e888350a5a13fc7904be5849e08e427b84dc915b1bc40168ebd1d663ad43de86750a0a3ae446088ad17ca3ac47568527216623cc755842110161a3432d86950bda) (q (ReplayFast.packedGroup 6 0x2314748864f11dd1d168548eab065e35bc16d838f1ba5110e75986751d6a1ef43ff886108863a3c6ff89551d2217442e990d2884300b40b28c571d663af433a800902463ae44428421123e1d1475d88990bca39f433185f50c5e24ca3a2ceaf110a19d447a80090a0a1bc43a28ead118611bc4b48adf15c2269c4d48a15148e3f84755880b20be3ac43658f7ea0bf138c81c47459d5e1d14829c33f0686420a3a2c6f11d5e221433a80250012141478987190d721aec36587451d623adc2718921124e40e428c852b032a292c80389b1156e0484180831b10421fdc7554fc190c23a3a48fcebd1d72221462b8eb30cea23d42828eb50f7a1af4460896515c226a454887330e7a1a9c387871104f2439c75b8eb104e6149c13a8793116e23a4748442182ca3af475c8885005a315c759867511ea048c48f84211d7622642f287f11cfa198c2fa80f7215d315e32e903e884300b447a8165123e3af475c88851d6619d40048505125640fc8598ebd12523adc3db89231d7219d462b8ead1186108432788ec98af3ae48328c571d553c4e42c88691b55315e00485050a523ac427186c1207229144d38a151502417a48fcebd1d72221475986750a0a3ad43de86bd1182259457089a915221ccc39e870f0e2209e440a8eb682cb00b447a8eb30246059462b86c911aa247c7578f131d7617947778fc11d5a414c7558323100a3bb44208897112a174c2e583730dea2f9433185f4a0a71fe41c38857214a3cf27e0ceef0bca2354364832f1f823aac07a8805216e21044f6887d136a2b1c42a4fc1865e3bbc2f288d50ff2215c55f8299032a26a42028a17070a3eaa789c8d50d9223d401286f10ffe245448b888b113a3adc42086491d5a0c8c7558343070e146486490531d45247e47a8007000a00040918919123e42a475d8eab0bca3bbc3fc908510ae3ab455f8ac7135226d450b89ed1f560b9409c83bd07620564754848d1e2637ea62bc165005a23d475985051d6a315c75d85e51dde424c7578fc1100a3aac85e90d71d593f062828eb31d6a3aec2f28eef21263abc47a80251f823ab485e8eab01ea0c8c86182fd1d6e0e148654fc1865e435c75580f51f81435e46c8eef0bca00943fc8857157a43040ca90b1850e10964d3808313f60304212509391ea247475b87b30e22421475690931d5642a6402832301ea3bb484cc44f05f9424e3fc8857157a2afc4d389a9151e285c854508589063e2446c8eab0ff2430442b4df981ea0c8c8584c5782ca00b43ff89191d5e315c6bcc33f06863bb47554c579d6a00b448a8eb70e223acc3d989191d5e243c0b287ff0de223d4012850518ae37e42ef886f1dda3aac7418ead13860e1c75490c91d46013435c86c50312032c041802301e60eb46bc8ffd85a21f9a741ceb50e223acc3d980090a0a0cbc44e85d30d763ac40ca84e3095a29145238a49134e26a44d689e513fa2a4c80587371aa63aa476484249bf300b448c8eaf122a3adc0b287ff0de23ad447a80091d66141435c86cf1d62138c6a489a7138e2a6c7e5902b1d4614bc02684de9ba32b3c54e4d8d8de222742e885d30d8a14b427e90d709bd315e27f86491443174c29649c3800a00040ac867708da068409989e513d2269c4d689fb151e28c40fd842f07860efc39c489d91161ffc19788d9108105960168eb30a0a3ae444e8eb51b1a3aec2f287f1110205941a4863f9d5603d485742898cee30520b2ceb91b1a3aec3f8802d11ea1794440884d158e26d44f68eb3000a0004091813d212642648428eb70002001475d87f111ea1794440884d158e26d44f6813902b23aa40ad813d033a2b044d689cb157e26a450b85051d66227475a80250246059435a86f50c7e3abc7e58ea3009a0a2449c865d114e3ab47f08f2e914f12543dcc18b04310a2675788b711560a247568fe11d5603d417e82ff062a0dca144c49503160a2231fcea9033a24ec0828409091a062410c897f12f625d47448e831bf2315c3dc847b0c7e0f3c0b18a3f02f60e264e189f482cb3adc00080051d761fc447a85e51102213456389b513da04e40ad8159027a2b044d689cb0a0a3acc44e8eb502ca3abc7e587451d46013426f86671ffa24e20b2ceb71d52067449d8eb308121234877897f12f625d46d18e891d0637e422787b908f6374451d8165114e0edc4e28ead144243041c450ef8312086284cc1230dda246c48e8eaf034a3a8c7899044a127141444e8f14a10b198c7894d8d8a0a3acc0168eb9113a3ad401280090de2245448c8eb71d5e363481ac3431d561c6479086cb1d62138c81c906b148a3a8c4d389c71f95363601689191d5e245475b85051d663ae444e8eb5206a36344bf89750e321d14145875ca0a701348494745804a002435d86cb1d62138c81c8a45134e271c50a8a811f96417c3a25051a0d63aaa81ac6f10bce219c38c86b90d9640d26c6ceb3005a141444e8eb51232245c48789151d6e363475786f111ea0094004871920a23aa48298ead210a202c755838720fe432450a8ea3134e013452284df09ba008c27e84e1200e40e42928eb0a10b1bc4012812310ee1ae436586cd0d861d543a58be513460dec24c836b04ca146483580490aa6137a829c6f111ba062c24a89a30f5e1d4c3a584031e420e1475590c90fee3cf47518a17009a3b844d484df153a) (ReplayFast.packedGroup 6 0xfe6464869f0d2e00947cb8733018a2a3c75189a720d6285483f8eaa872b3aa40ac8c20847b00b41168eb50dae0094759850507f2190c212818b0d0608f445e88d11316221c3d98eb7209214b480385c90c720e540c5820b18020fb409048879d6a1a7c34b8eb30a0a1ccc54789a713ca42140608395804a417211ec22d072a3abc24a86830316190c4218eb50dae3acc11e87af0f663adc824852d0b9209fc1cdc39d073618e213fc287080508f624a86830316075c32183af0dae1a8434f8697020a00940048007000a14147fc830106363aac1728a15142e269c4d48a4514b62a3c4e4905f0e661cdc4638279080608f475b8fcb1d46013476490090b0e13f427084da847b08940138767005e08f44df8991138227cc509817d213a310a11ec225004e00bc4dc89bf138a270454689f3142605f462288870dc608f413f4c45844a311484ec2bd04fd3fe61438406872b1a0c3218eb50dae3acc1ca88bd11a2262c7fc87b31d6e41243b6c52d0b921db2824c4ff09fa1e8a7fcceb50d3e1a5c0048eb30a0a1ccc54989ad1492417c75885c91f6f145c3b6d00720e618e21cad0651d56120c0c58eb50d421a5c0038005072a1ebc4cd887d0843428c180842088871a8434f8697000e00144f289e7134e26a45478a170eda354a212ceb31d521a3c0ac85ed211e196c75184d709c241247fc87b31d6d0fe675a802d004a3acc28284431d5e065411f8fb7092a0fe4754896d084a27927dbc5051d663ad47578195047e22f43508697210625b4754821f018242143d789a110fa3edc180831b1e7a3aaa7dbc87d004a3edc75580f502413ede00380051f6e269c50a82e9070a01e41fe5093834a3a8a842c6d70d421a7c34b800500021ccc5488a93135226b452e8ab50b0e160c270852f09ae177c09c86091035420e350869f0d2e27944d38a8f15621ccc3d7909f134141b64f481f9135a27fa11fc025047e1254754896d2162279282ec287010508fe3508697000e00144ce823f10fa0c0418d84211d5525b6002800102b2068409944439d6a00b436b86a10d3e1a5c00380050a0a120c8328eab088622f40ca896d10fa26843d78733151e269c4f28a1505ca0ba4180838507fa0b4483d87e70e1241b482e507b9d6a14147f2905d9d5201e410f4fe5800e1a84002869f0d2e1ccc54789a7142a0ba44f28fad023b0474751496da0ca3aac36b86a10d2e3cf4180896c9f771e8c75b4f978dae1a7c34b8733151e2a444d389a913ca297483684e10b0d25b64b68c329e7b1a8434b8007000a42841724c3f9f2e2852619c5051f8242724b6d0651d56001c002827907fa0e141748fe5142920567e0873288873ad4016819508851ee616b8b3088fb1b5c44444438906267c3d78395a0ca3aac350869f0d2e001c002850521460c041728a15134e2a3c39b8279071e100a116c8431d6a1a8434f8697000a000475987b91d5e08b475688c9072a2a3c7f089a70bf2181c4f28138872b232433b8ea90cde000c00085050e661cec3d9857b0ac63adc7b881891d46069404f89c71396269c4d68ab113d24174821422d9d6619dc754866f1d6a1b5c350869f0d2e041400180010a0a062c24a896d088608b411f88bd1fc21ccc3d787b30af63adc3d187a50aa20a6c751881b034a02747ff8ab0847f1a8434f8697133e10043d783851aa60e545478eab134e285479e422d8a0a3ad475986771d5212544b683af0ce624ec350869f0d2e009c0048815117a439c7f087330e761ecc3dd87bf0ac608940178eb7137226ec4df89c5137a27045468a3d13e61b8c0be823f045a11f4619879b187d110e180831b08863aaa40ac40704d610023dcceb30cee3aa475a869f0d2e1414246896d0f723ab44648fe10e661cec3d982791d6e1c7c40a47b98a0a3ad475986771d5212344b686d70d421a7c34b80090316419475584430f720c0485188bd0c9e23448738eb10b923f84399873b0f5e1ecc13c8eb707fa1e8c1c884fd1f753f8635086971f832a4c54cc9ad156a206a4b6c66f0d3e1a5c002800110fa17e430389a1133a04e43d788bd13de1ccc3f4c9b715311ee675986771d52123475a86a10d3e1a5c00380050a0a110c180871f1d6e1ecc6a98a8f1526269c4d68a15156a0ba41c28fd71035110e3508697000e0014210c2e502cb28544d38ab1104100b600280011d6600b447a81651d7a19d462b842108861ee475d85e511063bbc4288ac7136a27b409c81591d521fa475781891dde410a3f4cabf1352285c55e89a715be23d4003800521523aac3fc8fab05ca1fa475683b1077a25a23f4c8e3090243023dcc4211eb6110a39ec6c911c60cbc4204443884200b40b28c571d663af433a88f5000a000475a87bd08863aec2f288831dde214455e8ac7134e26d456f89ed12ca25b409e8139118a11ac0ce81591d5a1ee47544443884200b40b28c570de21ffc146c4431d5e35e475e8eb31d6a1ef462b867511ea14141468ead118a11bc4b58ae113522a443f486af0d761b3c36287330e7a42ec296871104f218cc75b88ef04e61e4c748428d9d7a3acc75a87bd18ae19d43f486af0d8a0a346d4874510de3dfe73d860118390a360ca832f0ffe1bc43f6828d05aa41ec20347e98ffe1bc432485d30fd11d167e08da888873af47598eb50f7a19d449489230fc6110c6d487451d5a))) (q (q (ReplayFast.packedGroup 6 0x27944d38ab10d421a5c0ca8b59047d08b675a802d0a0a0fc418186430ca208b21f8cebb0dba11f475b4303890600b475d8eb911023ad436b86a10d2e3acc282852d095606541f882271d560c6c1c683fd04f230ca113c6db0dc22204350869f0d2e04140138f3d102a089c18187bf005e091c4dd8ad3141d0fc645e83f11d560c6c1c68fd687e3120c75d88810d421a5c0038005084108b62418ebb0dba3adc2f28eb90316420c45e90a3133e267419287d1113d062e0028001027204f40ac819d114e3aa202cc0590a0a3acc75c8eb51d7a230401686a10d2e221434f87bd1029016675c8eb5005a1b5c0128eb30246016419f818b1d5a232411686430fd2189c319863509fa23c41f88eaf06863aac4058f2d10e621ec02684cf13223a8c0ea81a5195a32f42af8ccc87e3232428287bb0eda0fc23f4c6431d6a232419f802d0dae1a8434b80251d6614143f48eaf06863aac07a880b05f641ac439887b06023a8c43e8991103a2ac44d389c71f96418475b47e991923acc7e18eab0eda1eee36b869f0d2e1ccc3d787b31d6e0ac438f87a48edb0c1c3508697152626b455a8822845b3ae475a8ead11920cfc01686d7004a3acc09187bb0c3e189c319863509fa23c41168eaf06863aac4058f2d10f601342678ea303aa06946568ccb0aba32f2116ceb91d5a232436b86a10d3e1a5c2828889045a3adc07a880b05f61ecc43983010ed91eee75c833f005a1b5c0048eb30a0a1eec75783431d5603d440582fb05fe21cc43d830110fa17b42f383951d620eac1d485270c711eee75a802d1d6614143dd864f1e0208b23ddceb91d6a3ab4464802d0dae1a8434f86971d6614147e18eab060e08b44788807115e22c4439887d103a2ad44d68a930e7609e413a422d9d723ab4755830711921a8434f8697045a12344cf899d0f5e1db643e8733103a1096549827f95862ad2116cea902b219dc610418b80b20cfc75c8eb5005a1b5c34f869700123acc28290811d560d0c757822d0c86062c45e88d1130e262c43c85ed0d1e1db48248eb70f661ccc54989ad1492417c117c5171d61062e321802d067e420475583431d5e120c36b86a10012001c0028eb30a0a08bc313868f0316145c75884e3207229144d38a15214641f413f43ed936e2742117c643090614b40ca822f0d061db41c9827e845f190c34785ed20c508b60168eb900b20cfc8408eab06863abc2418eb50d3e3acc282822f0316109432788d1045a1eec3b6422d837608b44e084631d6e271c1f687b3134e2a3c7b7442583160cfc8408eab06861fa4757422f805a3ae402c8ea9084a193c11787bb8c5a145c2ea46e38fa23ada117c8d10c9e22f40ac833f21023aac1a18eaf1d6a1b5c350869f0d2e3acc282852d0b9208bc75b87b3137e1cca117c33f21023aac1a18eaf068208bc42186d70d421a7c34b80270ece2714399873b0f761efc11286e3048e2a3456b8a0c938b17244dfca8f1526269c4d689e5156a26fc84f8878937f001400085df0bda04d48038639033a41c2212cea9005a0cfc8408eab06863abc4df848300123acc282899f133a21f444890791d62172428b89c50ca210924e2c48321023aac3508007000a3acc0ca90a3060209fc1c2839307220b9c31c8a17211e26a475189c9138a03148468eb6938b17b42a68f9508a219b24dfc4831d6a1b5c759866f0cee3aa44df87af0f66267c75b864f11a24124116876c937f3acc33b8ea9031619bc2418eb50d3e1a5c0048505137e22f432788d10e662a3c54989a7135a271c524905f1d6217247db89c1a11e06ec1168ea304363adc060908c937f3acc33b8ea9031619bc3f4c483133e26744488425871e100c16890950fcd0e56350869709c640e411ed0e3104108b62f681bb0a9a19b202cceb91d6a00b436b8eb30a0a08b411e8ead119201643218425072a1ebc3d98eb7209214b44dc8eab0fd223c445784bf1e411fa601288c913723aac8358ea3101603d40c486430dae001400085050fd23abc0d289bf134e279409e85df20b221c443d8121132a0bac25b8ddf1b8e0ed462649bf91921a8434f8697151e2ac439d881b04f221f4878899a93731a8434b830720fe268650a89a71fd51fa67e1848d1d5626e44cd43959d6a232434f86971d6614143998a8f134e285483f83951d550fe60d2813c872b202c34f86970e662a4c4d68ab5151e269c4f286d70d4200940c4906b210a206c75180c110fa3fbc81640599d723ad475688c9005a1b5c34f86970006000475981230a0a01641ca864f11e218a43198637115e22c40c483f90f5e1ecc75b87a30f4a14bc2a8829b1d46268475781d5034a324c61780a7077e27443f4873a93433f0c2468eab134226e6183887d1e790fe60c488c90d3e1a5c01281230e662a3c4d389e5142a421483f80c11d563f0c83581d5042d0e5675a88c90dae1a8434b80091d6614146d683950f5e1ecc4cc899f1d6e21f4432848d21ce41147578eb11d4606946658209171215e425b8e34872b3ad44648dad0d3e1a5c2828733151e269c50a907f1d56202c1ad8eaf03121a7c34b8733152626b455a8a8f134e279436b86a1103621f443885df2085016675c8eb51d5a232401686d70006000475985051d520e5432788f1115e0fe43d787b31d6e1e8c3d2852f0aa20a6c7518fad033e0162443c9b11399) (ReplayFast.packedGroup 6 0x26e2116ceb901ea3af44428eb30cea002428290b31d7203d475e8eb3005a065444280251f3a089635086970012001c00285050a520a640ca8eb109c640e41ca90e7148a0c0445e89a7080a285478240f5805a1b5c350802500123acc28280f5122a246475b8eaf044a3ab481a82b2844b414c11240f5805a1b5c0048eb30a0a08b419f828d1d5a0fe475783431d5603d440582fb10e60c0443e83951d621b2c7bd43f980123acc28285290a3214ac7588fc309c640e47558a4520aa269c50a869c851b08b419f802d0d423acc46e90811d560d0c75784830012001c00285050a520a640ca8eb1080e100c271903906020e14527818b05cd08b60168eb3045a3ab41468eaf056700940048005000214142948eb109c640e452289a713ca28544b6907f1d523aac0c480f520d63a8c0d2813d02661804090830107290a3675980090a0a14a428c852b1d623f0c27190391d56293c0c5907e845b00b43508eb3045a3abc112c19511ba0024282852905323ac42719039148a269c4f2896d1d5212541128f37080d08b646e802d0d423acc24190651d5608960048007000a14142948299032a3ac420384e320720c0452782e5031726dc50f40279d66048c75a8027047e062c1128ebb0bca3bbc1168ebd18ae19d43de90dd0cc617d430e862d144108b601682251d761b7475b8eef0bca062c0028001123a3abc1168ead21863aac1c38fab142e26a44f3813d033a069485c8ea2845b00b41128ebb0dba3adc0c5891d1d5e1794759823f0d2e0024282822c844b062c01686d70ffe089462b828c844b1ffc0c588f51d6a00b47598505122a246475b8eaf044a3ab46bc87b30d3e270c754802503120acc75580f5064641ac6c482fc85671ecc350869f0d2e00940038005070e0ba48648a151d46269c0658a8f010609e439b42258316246475789151d6e36342ef8e8283173acc11f8eb5005a1a7c34b850503163ab41128ebd0cea1ef44628733152226a453682b31d7617947af42b3844a00b40c581230ffe0acc19f90ea856740c42828eb31d6a08fc75e87bd0d3e1a5c75688c50e662a444d48a5d00a22b8454789a7142a19d43508007000a43a41ad8eab05ca0ba41c283b112d61de475b82b11f8908960c58ead005a1b5c0028001044a3aec2f286dd1dde3adc1fc8eaf21863aac1c38fab142e1c7c4d489e7027a0694751855105661eb21fcc02d044a3aec36e8eb7211242d4755422583163ab475a82251d5e1ffc01686d7111621c42ef9069067e1a84012800500023acc1fc8eab20d63a8c0d2813d13d226b44e58fcb1d6e174c55543f99d6608fc0038005070e0ba450a89a7148a174c81d4225805a1b5c834835b1d560cfc759823f0d421a7c34b8009000e001428285d31d622aac75b84ad0f66352452489a7135a285454982e50f760f4c39b418b805a1b5c8708eb3005a1a5c282818b1d7617941128ebd110619d411f80090ba63ac425683f18c160c6e5238303959e29b2112c02d03163aec36e8eb70bca3acc11f8697001214141128eaf045b06541f889e5134e174c52284ad1d61089646c832f09060654851418b8246062c818864920ca3aac75a8eb303163af43de832f047e00b434f86970a0a089445e81950e662a444d48a5d00a208b43468627144108b675a8eb31d7a1ef433a822d1d6e1f8c3bc8e92844b0654112423f89c642b2116c0070d42001475a8eb30f7a1a7c28286970e662a3c4d38a1505d20e147f28ea9090241ec1fe42258ffe0cbc36b90a309021a542e9852d21be24f4438418b865e3ad4016869f0d2e00247598505113a363436785df1d62138c25681951556292475b89ad0f663a0c5498d53005f120c75740279d6a00b434f869700123acc2828eb9004e247c0178ead119208940c58ebb0dba0d2c113cff51d6d062e48c818b1d5e0d0c7554225919223d4350869f0d2e001400089b91d56062c75d85e50dba22047738eb71f822b1c48e873b136a3abc7b889ed07f23a8a0c5c025122a246475b8eaf0f661ccc54789a7138e421a017c009123e23d475c8025005e3aec2f288811f42214456389b5032a27b40c5897513063e6c8608eaa805f002448f89191d5e414c7ed8eab0c92002448f8eb9005a245475b89191d66065475a87b3121e245c350869f0d2e00942828287005e020c45e897712ea03043998443031642142fc8fe0805f00940048007000a3acc2828287005e13fc28b82751d620e14271903905d2016682d8a44805f0a1c0ca852d200e1724011839b009a014c201826f09260ae2013ceb91d6a00b4759850500b23aec2f286dd11021b8436d8eb7044e3ab400486a10d2e232487386d70d3e04140138fc10f761ccc39d8eaf0f5e1efc13c82251ee200bc75189bb0e3e09cc0d289bd0f460a6c507852f048e056c02d42279d723aec4408eb5005a1a8434f86971d6614147d082271d7a1ef44608814844f3ae475a802d1d6614141168eaf044e190c328864f047d089e757802d1d761b7475b88810bca1b5c0918303032a089c313862d09fa41242fa89971322262c26f8ff91b46014c18d8374844f3acc75781951d761b7475b85e51d6a1a8401285050a5a12ac1f889e71352285c7cd8eab044e22f4003800505b20b9418090aa87e3402c7d38ea9033a06948338ea2860700b475d88810bca3ad475985050316)) (q (ReplayFast.packedGroup 6 0x1c443d8873293071fdc0758309104630fc1734877918a11cc623487390e63aea21ec43d1d5d1f4e38088390e921b523d1ceb720063a8a241c3cf104510ee35d86b10d5a00ec75884a7006e3a940188025003e00742708705096629145238a4b134e26a44d889e5142a2a6c53689df123e1e8c038807f00f621dc2ef85db098e26f427b86c9107220fc4cf85b70c36188424187d31d7a10ec75385f31d76220c308815d1d52085c0a381b305f63abc4998eab11f60d146dc443b8bbe01ec038803b1d621aec25380250966292c4d889df149226b45148a47135229b435880371d4a007c07481570c22043c3068953050e10ec756448380f601c435780371d4a00e40188025003e007475b8483053602ec751829d1d5e0a1c13b8ead070a0e7c755822301d63e0c1828ea705ce17cc3fc8eba89073ad475b871105a21f943d785df1d4a120c4ce88f50f021b7475d85f310de24647538eaf01d21e3c0ab8139026e011449ec19d0171120e75a8eb70e220b443f287af1d4a260449e8ebb0dba1e044818eaf090612342438ead1d5209940bb815d05522e5249ec5df0d621ab443985f3067e0dec753826501d2055c11981390176011475148778d5a007426f893d0f4600ec01b891f1d621aec253802509c212cc52489ad152629144d38a9b142a1c1401c803113061b5441c89c313820a1c43b487190e23aea43bceb51d6e09e435d8ead10ee271475e49c18b2213da43bcead0d621abc35680371d4a00e401889a313820b3475d8877067e0dec132823306d20d7c13b8ea71d560e140748223060a0b824e2c7110f62231439a49c38b263ff24e0ceb70dba210c75a87110a5e268c4cc88f50cce1e2414d8277116e10f449c49bf90ee3aea49ec03b0e0a00c44bb893c93070a2c3d149778a8213da21dc93b075e09e41828eab05f60bf41c2897702ee041c1e38ea917e6085c166843b06f612724bbcc5f18ca25841ef493d8d5a25da3d1c03b006e1ab400e87a30c9224f42c48982937b16fc2eb49b585fa3aaa49ec03b0e0a00c427b47a3807600dc48f870500621e8c27b491f906a17723d1c01d007600dc356891f0f46176c26f47a38f4623d400e803b006e1ab4382891f133e24f414d8eb10d76129c01284e1096629144d38a2d0d5e20e441f8275070a114c75789bd1d4626fc4da85b6937f01bc06f8ea903463b1c2188ead08d6101a4dec01d007600dc4cf89b51dc91e8e00e803b006e1ab448f899f0d5e1e8c13a49bb82ba18324dcc7f90d55267e32089838bae16fc26f47a3923e24f438286b10d5e1ab401d803113063aec4388873133e08cc22584f70f4616dc77282c90571260e4c1891f00761c1435786ad006e00744dc85db133e20e43d189991d6e23e475e49b98d5a137a3e8ceb70fa23af24c1c91f0e0a1abc356801d13061e8c4dac4df133f00dc01d80310b7e175c27b864d0b5a02224c1c93d0e0a1ac43568037007600c475b89831d7621c443985bf0466112c2eb84f70c9a022416480cf0571260e48f893d053600ec75886bb094e009427084b3148a269c54d87050d5a00dc01886dd12ee16fc2ed85d709ee1b2441c864d1d6a022438885ad0f0226643d88ebc92ef007426f445188a23aba0a7c14f1d4d247e49e829b00763ac435d84a7004a13842598a45134e2a6c51687050d621abc35680370062007429784c704ea177427b853f0d9220e441a85411da2164c2c88eb51d6e0224388864d0bae18bc4bb88711332247c75d4977870a0a6c35886ad11ea114c7578939126a21dc4d1833f08d610b221cc4391d5d25262a08eb2927b1abc1394923869a0d74132491f9d7a23e436e8788880b1014756491d9d76248c757418f9d52063c75645db8b7e176a46ec0250056022c0ca8ea4911316fc2ea487b8cce198c26b46cb80761b2c26245dd8bba18742ed4879806e022c08b80228e330a2c38c84bd0d96022c01186b90ec6193408b85c31056176243ac3cf1e351d960b582748ec31d94357876088ef007c041424188ee090423c40b38166008a40ac33f0686436c3c7404b8096008a17bc35905ed202e35986b710e11fa643a86b510f11f463e987a28f7f150c26d47bb8bbe179426f86f18de23aea065c19d0312086410b848d0196424c757478f86860d2c7ba8eaa829b19ac331814c8edb188430d89350dd624ca29ec8051081143e287853d0a05145e01d80850436145c341863884d709ac35c46e182d609da36dc35b05f118fe35c84c91699174e38485930fce1e2c3c786b8894b3aac84c82fa88fb0534753444388863a744a78e8e888725844a48e928843067405e8ea308422d4c04d8b7a8843024c0488d3487f31644346414d829a00840a84395870a09d216fc04505bd0136021804d0266067c75142af855e3a8a159c941127e38c2146cea11d2e255c74e422d868a213a07ac2d3094900b607f81010c71009e013802d0dae03d4364828d1d761b7475b871305323aac77786970a0a14a411690fa8533201435c422d9d623acc11f8009045a2852146cf5b01e908b64d38a06844b2af44d38a6b0c1503d60168eb31d7203d475d88810bca089475686a10012141429490af1d62008476f8394844b22042f28fa10d42089431f40f59d7200b436b86a10d2e0024759850501ea3af4442822d1d5a230c8738eb10d961c647908eab219a) (ReplayFast.packedGroup 6 0xa061408eac852b3ab414a8eb4851f3ad41478eac85230a4475a429385263ab214bc2971d6920b64168eb8863f3aac18f8ea486473aac75283231d710c767568eb9063a3aaa77fceb91e1e3aaa18acea5062a3aaa178c2f11d550cd616c8813075e0cd219dc2d9020a0ebc409833a906f20dc75c433d875e0414409833c865f3ae4756832f1d490c9675283251d590cae756832b1d490fd61fa8eac87d70fac75642ed85da3aaa08cc1191d490bbe1778eaa822b045475241bb9d5e06ec75441af835e3aba242cea9090a3aba0c4cea903123a9277cd0411d51080e1018ea89dd73ab48458ea48d0f3acc3438ea88d173af4754868b1d6503567548ea301aa3aca762cea91d4e3a8c7628eb282930524753414b82963a9a0a8c1511d4d227e4098843113d0c6675d8ead06323aaa36ac8130e4a12ac36a44f78956155427b4ee59d4a3ccc7554edb9df23ac276bceb110263b6a2dcc5b91d6513162628eb08dcf1b9c75d46eb9d6e1bac75d46ef8dde3ada3ffceb90ffe3aea17dc2fb1d753b467c88eba92533aec75789291d6d3b2675b8ebb1e723aaa2f9cea70be63aea1b3cea71d5e0d9c75d434d9d4e0d34755435b9d763abc1ad8eaa871b3ab4755838d1d5d3b0e7b58ea49d43436c75242f385e63aaa741ceaf1d4e3bac75547a78f4e3ada3adc75b1d691d863b08eb48ebf1d7c75a45b78b6e3aca2dac5b51d651d063a08eb4896f12dc75847478e8e3ad22c6c58d1d65162e2c58eb28b1f163c75945898b123aca2d2c5a51d65168e2d18eb28b4f169c75945278a4e3ac2292ceb10a4a3ad228aceb10a2a3ad228dceb11d66146c75a452b8a563ad228fceb50a3e3aca288ceb30a223ad23acc7591d6912fe25f8eb08eab1d5475a45a18b423aca28cc5191d69144e2898eb28a5b1c9425585550a59148e75a85231d6514a675885291d6912e625c8eb08a3b3ac428e8eb28b3f167c759459d8b3a3aca49bc93b0ece210c20489369bbf3b5c7564dc79e363ad21cfceab073e3aba6dcceaf1d563c2c751438f9d5a0e3c75742af855e3aba145c28b1d691c7e38f8eb69b1b048c7518eff1d6536267f88eb0806b00d475844c189823ac201fc03f1d611b3e75c86cf1d6135e675d8ec31d4d356e7ac8eb49a9323247ec4c9386f60872632d0cf13c9311600e86e909b92a360748133189a042a17ec01f003a0c0476f82fd100a3ae24f4c0e902aa26a4626810e9373007437484da936f007427984da8ddb007437684de935303a40aa82de90731b744818780816f02dc751434f869e0d7c132459b86f20cf22a0c22301d61fdc18482e480f700dc01d807b0d92177221dc10f080f26dc4f1436186020c24624407b951a101c2a0807a85f73a9c1b08eaa80ff01c403f85ba82a7054c753407b807200ec4d684071d6a2a3429786bb0d621abc75884a7006e007c75b871100f63a9c4dc8b53188a17cc75d85dd0dba20e441f82fb1d5626c454189a9153a10ec038859b1dc227a221dc03b1d62129c35d8eb51d6e1c444dc807b1d4e17cc75d86dd188a1ac400f80370bba20fc17d8eab13622a0c4d48a9d080e16fc2eb852110721b145a98039135a2a34297843b0d5a00c400e8a130b760b443d787e50efe1e0c47a890305362674757823b090e0992622c03b006e26e45a98a8d0b7e01ec753840708763a9401c8031028e17742eb86c50c4214843268c65142616ec10b82d11d5227440ae8eaf0cc23adc2a185f3188a3a8a632c621028e198475b80371d4a00e401880e1019e037c4e88ea31d523abc2f9815d188b068c75d893912062eea4f4c7830f121ec447a899993323af24dcc43b0d5a007426e49b1844626e24d6c8350e061b523e9cc45021d123611188c913050a1e82d89d880f7101c546852f08761abc35680370076007426e853f0a72150c2ef85bf16a63a8c4d88505050e3aa406f848d0b761c043e9864d00f605fc31c89a7916e09d23e9c03b006e2d4c04482d10fca260410f4287806e3a94074802502aa067c61989e513d2269c4d689d91396042c0ba81771d5a0a1c0448ee10182028a246c9b10a0a2a342038543007600dc356801d0876137448f8b530b7e00e406f85bb0fa6123432685d687473aac1d18eae98bf03a40858139189b411c4ec448d8e021ebc75180450bbe00dc75280e91d6a3adc38886bb004a022413c82d10fca267424a848d1d5a3abc0d28157026a27944d389d9151e043c0858c4587aa1cd24d8ca8d080e150c7518045007600dc356801d087613745a985df1d4a1aec75884a7004a12d45228a4b134e26c44f289df18663aa406f81571889312617d8eaa988b177c75280e9026a042c0ce8f3e98670114074815516b3067c09a440780763ac475984e3080d0ac614d82b120ae028a203c03b151a2aac7588eb51d66142421d86ad006e007426e85bf16a6385c48f8b590bba175c33b86750d8a20e441f864d1d523af470e8d5b18920f5475684951346101c3c88ffc972b1b748154b599d62142448f8b530b7e385c70f8e1b128e3af42ee85d70cee20e441f864d1d5238744ce8d5b189212541ea8eac96a719044de4aab8c9213f42964a8d88761ab400e84da94430d3c75540298a1200a23a5c74b0fd9284e32686490111283e8348eba941b23144cf4a07880e3ab24f9c16f04e927b619f878e93a30d8c1a88264933f))))) (q (q (q (ReplayFast.packedGroup 6 0x20364068eaa901f203c75548059d722014755478d8f1a3ada3e4ceb70f923ad239fc73f1d691d3e3a78eb48fcb24ec3b387250fc91f8e49d87250aaa1d9c3f147ed9276155439287ec8b27164c75945978b2e3aca3ecceb50fb23aca261c4c31d6120be4178eb8907720ec75c47498e923ad2362c6c51d711b463688eb88d933ae43648eb48eaf1d5c75a474d8e9a3ad2361c6c31d691b363668eb48da71b4c75846c78d8e3ac2436c86d1d75065675281951d5914862908eb2806f00dc752403b80763ac2372c6e51d6d1f5675b87d51d791f3e75b87cf1d690a8e1518eb69e73403c75b4227844e3af229dceb70a763aca3c5c78b1d6d1f3675b87cd1d6513c62788eb089eb13d47594ed39da63aca276ceb109da3aca788ceb71d463c447594ee39dc63ac277acef51d450aa61548eae856b3abc15a8ea29e6f3ddc7554eef9d4a3bbc75c410382460b6408281029d9f3a8c7678eb28fcf1c943b385550fcd23a649d8725102623a2475c93b075e204c39288ea8f371e6c75b47998f323ada3cbc7971d6d1c7638e8eb68e2f1c5c75a47158e2a3ad238dc71b1d6d1c4e75b87131d6911062208eae894724ec0eb84090945264e4c98ebc932b265475e43f787ee3ab21f2c3e51d5911262248eae893b24ec20483af093908161028ea8841b083475444879d5e121c75e447f9d5a11fc757497d92fa3af21f4c3e91d59126e0eb8409075e126a24fc93b03ae10241d7849e894324ec20483af03ae12821fdc3fb1d5912067568ea909023aba109c2131d51123e75e848f1d590f9e1f38eac9303260475e4445888a3aba24bcebd092e3aa24cbc9971d79263e4c78ebc9313262475e4447888e3aba10cc2191d51087610e8ea88437086c754421f843e3aa210bc2171d5116ee2dd8eb28b6316c475945b38b663aca4c6c98d1d79268e4d18ebc922b3af475b89151d75237e75e88df1d59236e75a88db1d791b8e3718ebc92f325e475e4985930a3af224acebd1d52125475647df9d7a1f7c75947d79d7a1f5c75a488b9d7a3aec4458eb891ab3af475a88d51d71235e75e88d71d71224675e88911d7524667578ebd12323aea3e5cebd1d6e1f2c75a4f339d7a3d54757402f9d7a00bc7564efb9df63af2792cebd1e4a3aca6c5cebd1b163ada22fc45f1d5d02fe05f8ea28d073af43418ea88bdb17b475d49179d7a245c75d491b9d7a246c75b49279d6e249c75d45ef8bde3a9a0e3ceaf038e3a9a0dacea9036a3a9a0e2cea7038a3a8a2f8cea70be23aea496ceb7125a3aba495ceaf12563aea0e4ceaf03923a8a340cea90d023aca0dccea903723a8a33fcebd0cfe3aca479c93b10260ebc39288f291df24ec39283af11dd176608288130bb123c639283af102623c2107c20f1d5108461088ea8815b02b475140a981523a8a104c2091d5103960eb8555011a03922ccc5991d65036606c8ea881a33aa40688ea28b2b165475945af8b5e3aca2d6c5ad1d65037e75480df1d65033e75180cf1d65036e06d8eb288c7118c757419b875e04140eb819a9023210c16c881310210eb620483af05b20eb23cec79d1d6d1e463c88eb68a973adc2a58ea28a8f151c75b47a18f423ada05ac0b51d451e563ca8eb68a9b153475b4553811a1d9c2aa8552815f02bc75140ab81563a8a058c0b11d4525264a48eb68aa33adc2a88ea28a7314e475945439d66150c751453f8a7e3aca2a7c54f1d4502ee05d8ea285ff0bfc75542f985f23aaa232c4651d5d1e963d28eb68f531ea475b47ad8f5a3ada3d5c7ab1d6d02f605e8ea29e5b3d0475a4ec19d823aca418c8311d71171e75c85c71d61175e25581050bad20ae4158eb8906b20d475c45cd9d72173475845d19d4a174475c411f823e3a9241fc83f1d71173e75285cf1d61177640984ab020a17722e5cea50b963ae22e4cea50b923ac22eac8130956175225ec4bd1d6120f641e8eb8897712ec75847e98fd23aea437c86f1d7521ae4358eba90c3218475d486990d23aea1aacebb06aa3a9a1b7c84302460b64204836e88b7116c7574a2194423aea0a2c1451d4d0db6421840905b20db21b8c84302460b641b843758246102442182d906e90bae1758eaa886f10dc757444f889e3aba17ac2f51d550d4e75d83531d5d0d4675783511d4d0d667578ea706b23aaa226c44d1d5d0d5e75783571d550d7e75d835f1d550d9675d83651d5d115e22b8eae8897112c757445988b23aba0a1c1431d4d10fe21f8eae9337266c75e4efd9dfa3af277bceb71dee3a8a0dbceaf1d5206dc75145498a923a8a15bceaf1d6e0adc75145459d6e3a8c2a28eb2808f011c75143738812210c091837286d7048c20482d906d50cce16c83af020a0cca19cc10510260b6419c433785b20ebc4098105066d126675e84991d51122e75e848b1d5d1f8675e87e11d651f7675e87dd1d693c6e7a48eb489133aa42448eae89233ab42488ea881a73aa40698ea2853f0a7c75740dd81ba3aa2071cea901c63aca06bceb301ae3a8a066c0cd1d45124e75e84931d5903860708eb2854b3abc1528ea285430a847514f0f9d4a3dcc755412182423a92785ceb51eba3ac24cec99d1d7921064208eb89e0b3af475b8f531d69100e2018eac8803100475643ff87fe3ab23aec75d1d691d8e3b18eb49e033ab47a68eae8e871d0c75a47518ea23ad23a9c7531d69) (q (ReplayFast.packedGroup 6 0x30c440ac6470d1d204e03b8ce2901717ec67346ed99263aa217ec2fd1d550d3e75d834f1d55166e4db8eb2875f1bb475b4105875e204c082859a8e4b3aac4918ea680ff01fc75944ab8e4a12ac4d642b185623ada17bceaf1d4e0bdc75546db902a3a92065cea91d7a032c75244a5894a3aba0ebcebb1d5e1b6c755414d829a3a9a07ac93b075e075c07a476d90163aea287ceb31d46143c7584409927610243b646cb9d621b2c75a48dd91ba3ab243cceaf13a23a9a3a5c8791d49155649d85550e9521d643a8eb48ecf1c943b389c28a2f3af475485171d61270625589c0816702cc751404b9d4e012c75147bf9d661efc751453d9d7214f475543f992760fe2444c813095622222e9c7250ba52aae392855509562aaa4bbceb7095625da31fc63f1d612d4e08284ab16a526f608284ab1379176e40981050956176a38cceb10e323ad248fc1050956247a3e8c7d11d651d163a28eba85333aac14c8eb89e433aac7908eba9f6f3a948378eb69f67401c75248439276210c86e4a0f9d72283c75e48a79d523af475288a71d593e867568fa11d493ec67528eab1d76408475743979d4a3ab41cb8eaa9f5b3a9475d8eab21223ab27d5cea51d563aec8408eac9f133a947568eab1d723e247574fa99d6e3ad486a8ebc9f4f409475a4f9d9d7a3ab48138eb49bf33aac7528eaf1bf23ae27cdcebb1d46426c7574f979d4641447524f959d6e41147514f91a12e3aea469ceaf1d6a3ab44698eba98af24ec2aa8c56805b00b47554f8f9276155481f4f879d523ab475790731d493c4e7898eba9ed33aec7578f691d551cf67528ead1d721cf475a4be58aaa12ac5f24f85a0aa3ad21cdc39b1d5922767568eb91d763a9444e8ebc804f3a942aa8026847f3a9411f8eb885b30b6440983af127643b2600cfcf1d6d1dde7548ea50eee3aca08ec11d1d6d273e6008ea4811b075c04689ce969b2d347584f7b9f663ac2592cea51d562c9475d4f779f0a3aea7bad0011d613dce75e8ead1d6a3f747544f719f723ac2233cebb1d4a119c7584b279d523abc1d787250aaa1d9c5934f6f9d4a3f447584f2f9e5e3a927b5cfe71d513d967c38eb09ebf3fa47584b2396463ac202ac0551d6d3d767598ea91f523ac27adcea91d4a405c7514f599f623ac27aacea31ee23ada7a9ceaf1d763d9475b4f319e623ada234ceaf1d7611a47554f4d9d5e3aac7e68eb69e933f1475b4a019d5a28047574d739ae63ac26a9cd531d593d067b78eac9e7f3abc7eb8eac9e7b3aac7578f8f1d6924ce7538eb31fda3ac234ac1d71276155434a4207840e3aa2105c20b1d5106ce7548eaf03663a9a0e1cea71d5e070c751413f827e3a9a0d8cea91d4e06c4751468d9276155434646919276075c348469383ae24ec2aa8692839f24ec42184091265048e0eb81230812073a347c1d70aaa1a3a0eac123081202340ea41cd83ae048c04681cc83a7075c0918409011a074a342ceb30d0a3af2344cebd0d123aa210ac2151d5125fe4bf8ebc92eb25d475e493192761d9c2048843126124e63b38409108624e249ac93b0ece102449a492f92761d9c421892e88ab115475741bd9d4e06f475141bf9d5e06fc75341c19d5e070475141ab9d5206ac75341ad9d5206b475149139d7a244c757490f9d76243c75e49119d7a244475b49219d6e248475d43999d5a0e6475543ab87563aaa1d4c3a91d550e8675783a11d550e9e1d38eae874b0e9475743919d5e0e4475643939d5e0e4c756439d873a3ab23c9c7931d6d1e7e3cf8eb688bb1174757445388a63aba2f5cebb0bd63a9a0a3c1471d4d219e4338eba90bf217c75d45e98bd23a9a2fac843024617d22f3c5e71d7511862308eae9147204c49d88a2913724ec42188131135228649d8843114125ee4bd8ebc930f261c75e499193223af2431c8631d7521964328eba90bb217475d48999026210c49d889890b7216c75d485990b23aea776ceab1d4a3bb475c480190023ae2401c8031d7120ce4198eb8905320a475c48939d76224c75e43299d4a0ca475c43279d5a0c9c75c43179d720c5c75548979d72225c75e488f9d76223c75c432d9d720cb475643319d720cc475243219d560c8475c403d807a3a92020c0411d611fae49d87670aaa1faa15cc767011a102415c418d9d4a0634754417f82fe3aa20c1c1831d49061675281851d59065e0cb8ea483033ab40c08ea887df0fbc75641939d5a064c754419183223aa20cccea503323ab20c3c1871d59046e08d8ea492e325c475e498b93163af24b9c9731d79234675688d11d7923b649d8813075e23b2467cebd119e3ae2470ceb511c23ae21f9c3f31d5923667568ebd11b23ae2472ceb911ca3ab2473cead11ce3ad2471cead1d6a238c75c4f359d6a3cd475847db9d723af475a87db1d6504060808eaa822f045c75240ff81fe3aaa079c0f31d4903de07b8ea4828305047534ee99dd23a9a07ec0fd1d4d03e607c8ea681e33a9c0788ea481f73a9c07d8eaa87fb0ff475641d183ae023420481d08397075c091808d0812072a1aecea706ba3aaa156c2ad1d6d0aae1558ea286c73abc1b18ea686d33aec1b48ea6912b3af444a8eb8911b3ae44468eba806700cc75244f389e63aca277c4ef1d6116462c88eb28b5716ac75945a98b523aca793ceb51d723c9c75d480990123aea403c8071d75) (ReplayFast.packedGroup 6 0x17ec0b08ce08ecb018c2cb8ce90b261d92405c8b504e1200e0fa8bbe8ac3211c66b455584660daa274c6250c56040a121cacf13f902ae055802283bf200c27541a98076012a064c01d0105018e5df806309d206a406481df048627520efc4e9101633a40d480c919ce2efc03189d1041601cc63482430aaa008a0d4c4e9101633a45df806313a206a410581df18d2339c09382430b4d06a64058ce909d2190c2b08bbf00c606a44ea49f1836e02da274c56109d2138c67044e98ac2338c5df806309d233942ac855b19d62d1c38480d909ed202e4058bbe8ac32efc2b08ce9101727dc4054561977e018c2b08b4714a227c467380c903bd294601d8bbf00c615845a38211011515862b08ce30ab613a4672456193e2339c064856119c927c62ff89f093ef03246728bbf00c6155c2b28ce303be2d1a2b0c56113e312dc67049d78baa3c9a4eacbbf00c600dc4e9c1890105204e33385528b4f03c40a544e999c6032467384e919d63a942b78ce90cb619143468bbf130e180467644e98192339c274865b0b4d13a60648ce709d2169e6498ce889d31904673868d132233b43008bbe819303245a385a719c615b427445a79026169c67048138cc203245a385770af233a46758f8f0df326446768609177d169e25b84e309d3131c67040c98192018c5df40c9898e338433084e309d213542d38211177e182467686410d1a26444c3897b19d603246778ea519e208fc01f84fd097e1be42a98f051192281c3e2c11900451be60588ef70ee2334a2d3c5a719d1157e0d880b68aab049c07841df977e077c2aa806719ca1be467485630abe33aa37fca7b152d1be65df81df0aaa019c4e8864304161964634868d0abe12dc27b86ff0e161c145a985bf0baa1be42fa80f100e6008a3e0c8d50eb91be62f987ff024a1ae466b84ff10de14b446a899a8abf1c242aec4f7096d155667289d119c2157c2ae8ceb19d20b5c75784db1dee1ba43f589910c1233b222cc7010aa9077e07180d50b42274426d88270dea116415c81de89d7200431c41a9937a090a0b0c4c719cd01766708ce90b42167c5a381f500ba087c064818882bf22ac47640c98f82057c0ab80c913aa2ab44f8816119d2275c5218a5113a62b5c52a89f719d616fc5a986410bb206a425b8ce10df21824676883719aa041c6188211168e15e427541a98c821f042df85d90cb2055c6758ce31d4a07ac41e8ced19aa18240838ce1186208441038b4718d215cc3458591128a33946788657012613ec45581a9126a14d23e0c15713a2339c2fd85ff0c0233a46708ced0e16090c75281eb130e20c42e1889911460d540a7424399ce17ec67486410c0233b42ff8ce102ae274425b859d0bae177448f86250c5a170c4188f8f0a5a052c4bd888b1e0a06cc4818cf0819333ac2df87c119c63a9432581eb0bb233b441e86090c0e33546708ce9020e30c41088207168e31a416185730192164412147c18c92175c2ec84b719c218143048ce919da20dc66a8107186208441038b4718d215e4161858b0192090e0498ce482c3058430286070bf633846768ce70b7e07ac7528649137a12da0f5c64b0bb220c20ecc7c104861f12031c1eb168e204c0338ce103b233a40f285690aba31a46718ce5015e19a40314eaf99ca025426d41d993a21904491406383d62d1c409806700c6274403b84fd1862154c01181d9104e31a426e816d039a05020f5c9d103d607d46188ce90c8e248a409c81302b20574756c0f1006e012a491c15902ba1a3c07886590cbe052a409c0e505ae0b246758cd3102633a4491865f1d5a3a94322868e9d5b197c755c6430d1d204e0f6856f102630c2754c79504e53a9e6c585b88f571bc426b47a98f561acc3d44ea599d6338c67787270ec1248e634809b12463392751c8f31dd527467b189d1177e05647528ced1d461a2c4c88ceb1d4e31a40938ce709aa133c672855f19c13a9e00e82070416020a752c6090c0233842678ce69d4727448258f63177e05647518211040e2d1c63481270126339c26a8ce49d473d8c5df815713a2008400e81210c820e0441b88a311321bf4381870b0e0e338467585ff19ce135432c885f10b616fc4448ce50d1a33c435c8ed70ede24fc28d871b11d233ba4e8cce913a2339c649c5fb177d274667484cf0ecb33842d3c605177d1166359827283bf077c675845919ca134c264859919ce33842fb8ce888b31acc3b78cf108a609d20efcfd319ca025637a86f1104e14bc29881df012a2d1c2d685af19d2169c6778973115624c4497866b0cc631a467384d901363d8c669812f08b2335a0efc8270a621bc43598cf112061df466981df168e024c4e841df8de2209c67888f912061acc2d781df19de2614676884719ae112c13a41df99d222f435986ad0eca037c61881df13a309d42288c688b4f22f441386f50df61acc3568095168e169c16b85ad0ec61f947518ce0812b02540498cd318d20b2c15c845c8ecb1acc677807700de338c3b1872719d61bec16b89d10a12037c2d685af1fa633846748ce519261f94378876519e23a8e4bc860319d91d9632689030efa334c13a8765073e112c1c78cd703360d247b1874a9927362c3c6894119e1274616b86fb098a16b43f388269387412c26e49b785ae02324d6ca89096224ee53d8a4c9247196c5df8c6903b2))) (q (q (ReplayFast.packedGroup 6 0x3b4437989bf123225f420c85dd1f5510662ee8ea1189210642fd8f9316521e745cb44199afe3e4c236821e854f13b40af82a709c210642ee8561060e14343008bdc8ac300dc0ca8084883313b427085fb0bf2143420c83070ac23bec338cdc70ec116be44982648ac315844df897117b21c9c5f14561901221646ca87270baa237c6db44198fee13b436084a709c21bcc35b86b110120af438884190ac21da476c8a89150229ec5668a4d15623b54393881a8ac3365c2ea872711be36ea286c7f704461b04253882115622adc5668aa3142a292c1728005096510663fb86c1094e0c1c464881f15622adc5668aa3142a292c83f84b282bf13b4279815f0de61adc35882bd0f620a9e1538da8857b0a2c3af415f883222142ee82bd1b562d74451838317ba35fc0f98959043e36b4329815f1dd50af644285fb12c6255c28689bf1b6e202415e450d91460e0c5eb4419910a0a9c3a242c18ffe1bcc4df888b058224d445a841888f31b243ad4419906a1ae2160c88b10fa10543d887450cf220c46d9895b118a12046c0411b8992131c08d82c10b22164c4a484f31b3e36844ae87b112c6368c6be83831146105678a8f268583046c26386751b3e196c122c6410d19046e26484c7023626fc3f48da30ffe2024160897f048a367a160c2451b3e25d42b086430baa12da122c60717b5046e26384cb11160914333891912f624544b8897d12f2367c6d28d7d1b420b042c484ed1b1e1c9c3b085dd10ea30dc08d811700450b062b7857b1b1e2d6c27e8553016202bc683841519150916449888b0e16132426386f31b4e1adc35888071da22024160824508f2196c4ca8987132235f42b08411083213f43218d77191605bc31c44799b4e367c33b84790a1a264c6be8417082210646838d7719161e541658669016a1f9c2a984fd04ce1d8a286cda5203a125418388c91a9e1d7427cc229066911e64c489851afa368420884190ade35dc6458d8f0cd205bc27e864f0c710b0626385890b2613b42b082bd8c961752122c4c9098e13e42a689290fd23da43798da70e161ffc2868893048a367c3388677121a3ccc56a8d7d15ae28ec12083071a9e0cd41148cd9057a11ec1bb8bda848b1ffc4948da70fd226544c389911afa36946d088a50582241c56a8ad714762aa42b086430d1e11e423d88c9048a1f0a2b0cda11b4a1ac435b87c71b1d143633a88a31b3e0e0c3468d7d0c8a250c6d244f9898e19fc3bb8561099216bc4018d9f0ce619c433a89191e6635f427c85530cd23d0c231850d1b421ecc2b7857b1b1e2d6c03388cd89ee14a2286c9191b4e26141658da50fce22944848ad915a62b4446683cd04ce336227cc6751232369c33886730ac213e427e8d8f0ae215bc5ad8da100ce261416b84f71b4a1f9c452850d1212294c454cad715a9200e2d7865b0aa6187c28084fd0d1a363c48c898713221bcc6d28da10d621f1e393875a8eef19dc6cf865b0d1e187c2a9467f8996131c33f86f70e7f070c0a8467f898e15442b084cb055e19fa37cc1570312085237bc15917b519fe0db80b701a618ec48c867d9e663d0a31dc7b70fd636822d7c9bf0fd2368c3ff88851231158638587090fd236843db89188a6b1bcc43882c386fa1c2c45141f58e261c5449a419381e2053a0b0c8b5125d0256775821e80c72b3454086aa80bb018c0b08ce519e201743b78ceb012a0b0c674859f0b5a02245a38bbf03ea087429989030326181c676419380c63c944c2819319dd14ce0d981570311064e5a38bbf03ea018c44585fb11921ddc673819303b316fc2ec409580c605846728cf100ba1dbc67585ad168e1df466982cb0e120b0c6748941128e23fc47c87e519de33b439f8749100608744e881b7012a137c42d86b880bb0b0c6748cf100c601744a58941128e33ac6778ced0b3e16b43e68b470112200c5df86530bf6339c2df88310bb23a8a02ec4e10586018c0ec805d177d0766161806302c233a46728cf10caa338c31d84fb03b219f453e8ad714aa14ca0ecc2c319d2158461881d902ce14d22b0c2c319d207b45df41d9858633a40ec853598d207945df41d982c2018c6c582c30b6e1ea46719019203a33ac6728cf10caa02b429a8a7f155e2b6c0ec856103a218943148653106207ac47881948ac30584672865508a2242c4548cdc8a6b13ec52b8532858705846728cf10caa018c2d7868b0cfe1be42ce85a90b56338c7528ceb168e022427d89870ede0b0c67687a90dee1f1c5548ad714aa2b5429a809318d2059c0e884570ac2243237cc5af19e205846728ce119261dbc37c8cea8b5f018c5288ceb0b4616bc04486470b522d1c678816119ca335447c8cd70cb21a441038c6913a2024c05c4cd782c21eaa66ac06314a233ac2d48c9382c22744556c82709b52a2e41384d694a333c449f8cef128a33b441881610f5e3394678876f127e33bc322894519da22643758fbb115e23a438949f78baa3b5a4eac6ad0d5e3eea3cec1f1043d1d963ce87970d7105863b2816119d11d964fb8ced13aa1d94031858b0cb6164432086911d4a338452885bf19ce17fc5df4a51906207ac2ea8ed70d8e362445188e911e60e044588eeb07f927de4fb8bbe93fb2a2c35549d5977e275467689f780c6181c3048ce90b2233824eac76500c60584674858b130e3a920b0cbbf0c0a) (ReplayFast.packedGroup 6 0x19a424581b7035e132426389090cea29f456a88ad0aa624a423386f2915b18cc30f8edb118623b44564ad5831213dc033821e94fb19d412b82610e161c243828131137e24a435b87ff0f6e21b419a8d6e921316540c4821e891719e4239815917de0f06349859082631fa4379870b11461ffa02ec4c70992274418387f7023614bc270890910fa1c2c449897501de0d0c48c86f30d6e1ac453e827700ba118c7998159078220845598acf14da1844097813115aa0aba1e0cf33132a1b0424584ed02f60ad202ec29b01de0c1c3fb82230a5e067405a8445008a2b5435e86c109da13c401f89d313962b0c50c8ab505ce207c14f83b70782017414b82a904c9274e05180c1018a0a2c4e94ad585360c1c3fb822309c220845588ab7159a2a8c50a89c714960b9c0538003002e0a7c15484b3072a13c44c4c28504c9122e4c4870b0d7a1b0427684f1091529f635886b701de1c2c43e83070fee088c26484cb0a5e13841c282e7142e287c5678a39153a29b455d8821103e1a5c34c86bd0d8222f427684f115aa08ec2458f4314fa0564781448b93262654799848b0eba056433b826504522f4256ac6b10d6e0a6c1338f050eba1ebc3c14a7d8cd206dc228823b1f52154c27e875b0ec61f7452ac29704c925d626384cb03252426263811b09961fa448c88038686064a3e2c16f075919ce81787a485831ac437941e19e6605ee33b815902bf067c5d9411b8992132c26382c113a225d443e81e102f625ec4c889870de61adc35887ef1da2088c401811b060e0b9450f8a391576208435e8a7c8237131c2648975058205ec4bd86f31da21fbc358899110fa27443e2811b03c2132c19b411b898e13244ba82c102f625ec3798ed10fde1ac44c8887d13a2250408d85470f8a19047db411b898e1324160894113a225d40f0817b12f61bcc3588ed10fde1adc4c38995132219bc43e815f0236132c27086731212150450b8acf14da18540ae815713eb06cc0a849098cb6064c2f189f50eb6173c3d9868f1b6a36046d98241114a29044848a4315b927d632d84fd0c863eca339c4c709961f140c988030ce60c0452a80f30cb6056409386891dd63ecc2008a070a92099c14e81d518d919ce111867305c91f1618485410ce7287c51c8abb10421af47ce417b83c20b044ba84c70992057c265817b1da21bcc4bc86170c7a03ec0ab8bdd17be15bc25b8bd88c7b12f401146179d420cde01f802282f70b044ba889310fa131c26489d10236132c11187f7100605ec18382e5143e28e455d8617066e0cd4114863d177a207c1eb8f93172d18f62fd881f19b63e4c1eb8c388c2f2f3c2fd8d5082f7131c26584c90582274440187f7044607844ba889310fa057c08d817b05ca285c50f8acf1472279c55d86171dfa208435d86bd0c7a19dc0ae8bdc8c7b088c26384cb10061fdc1728a1d14f6278450b8acf139214bc24a863d17ba044c08784b702ea00040018bd90432087c77c85711ea118f62fd81571aa205440a781b101fa176419c86690c3e08a42a98f048c2f00fc0c98b5b092a229c04a819d015e011409985fb0f8a35420bdc1e10582131c26489d102be046c2658301061200fc0c985e316b6125477588a7012a048433480af096e05b40ea86730bf635fc61c8d91048218f451d8a3f15ae29fc56a89f502f6185c48c89091b5d19ce24a8eeb17ba2f5c5cb8673048228fc20cca7f13ea05f20f0c2c112ea1c2c43e84c7099227444a0815f0236132c27086c109ee019403384190de61adc35887ef1da2200c43a850d06020c1c5948bbf168e125433b8b5d17ba03140f080b519192efe11184a7132226544c38be30a1212b45228acd142a0ba41c2819508012ca65df8991130e1e945948be39b8e1d725dfcb4713261e945948f9c968f2efc5a380950cee03145ae4b478cd215240118fb301e206645ad821e883327444a08915123225ec42c897912fa2ca478a8bbf17c62d1c7708dc7004609dc20c816d07592f8e127825b057202d25dfc21d08fa2d6e33b90f4968f2f142fd8d0896532aac5544975898e132416089d102be046c4df87e90d6e1ac4404897512292b661458762955f26841724aa98a121ecc6c94a579f66294601b802292eb29444ba8aa90c02295c5ee4aa99b56295e32085d492eb294452b8dab12ea25fc6d887b314fb12dc3ad4a578c022f744ba897f14ab12dc5ef87b30eb5294e32085d894a317ec2fc8be093a31ffc44589be935f2874087897194f627824a1c9af0035250648788070de5242e1c2846291bf0b5c3f548758d82129c015854100b212ca401c0e701de053a160c80302be1324263867510ea1bcc4df870b11be0b04451864d0ba220dc61c8d51020e2f72160c70b0cce19d426488df114620c441a88371b5a1ae43b28d510a0222d43db89351b520b043f58cdb04b60b541e984f707fe171c1c8863891bf19d412c825f09ee12ec3b287b70fd636a243ac15f0cea200c26484c7100e1ffc7688809110a36ac789870b114636bc12c825f07020e0c27b8d511afe0c24183894d007e36a42e787eb0a9a151c7db8639030a0482401c65b048a057a3e3caa314951f0e0c780888f3b19fc3c887e305821d8a33fc75b0a121ef44608e5285831e4416887ea854f371c3b1415f8236132426385910b1216542c989490a7e0b04276815f054e)) (q (ReplayFast.packedGroup 6 0x1324263852f09c21ffc4e886f3137e199c43e815707f216442c485950b26150c4a48c25021e042c0ba883710620f5433c8217043e11241a1878f01fe07521eacc1d18421ec41ea867087f3138433a861514e22a8c530802914f905c626484c708361ffc4e886cf0de626fc33381711e421d9428088b5126a20dc2e6802d094905c602e81310836132426387ff137e1bcc33389d10236132c01184ed0cea055c2e388370b9a040c1fc817117a20b6c5f4441b8262046c26484c7083621f444289bf0fd224641a18ed08837017420d867f86020c241898ed11e760be220dc4ef09da017426484c708361fbc3fb86f3137e25041c088931892040433f4941898e132420d87ef0de626fc27788a3123225043fb8667099612ec7908501004600b432689e28837106c265802292eb290c520441b80ba04c40ab84ef09da03a426484c708361bcc4df8975021a05d44f189190b8619fa4f1c4c709921bcc33389bf00ba04c40ab84ef09da046c1a180ff020219fc4a0891512f6176425b861f010a154c0578bd70cee408a4bac4c709921bcc276811b0a5e278c5df8a3906862aec41086bb0d7a157e78a8f2088373b4440481518206188c2ec413180ba046c26484cb098e14bc270897501f604c43f486f310fa1fbc40387ff061208f4276855f0002000c0a8841b13ea057433b80c508fa18540ce8a71110e027a20dc4cb098e1cfa0a8c87d0996131c20d815097af15242a78ef917ae18e220dc4e101f60c2411e80f901fa039c26484cb0a5e0674334841b0a922f8c31c441b844631a44108ab1159a28544e382e70836029a634c6bd186f14a438c455f898e132409886f30ffe017427087e910fa1fbc4ba80fb061208f427686b701ce132c2af88210d7a0c0c61b89f48607057433b810f0c2a0c0c4ed4c37844630c41738a1d14f62784088817515c530c61c283870f3b371c13a455f84462ac455c8acd14f628544f082e7021e0e140ae847d03660e1c826423d894e00ac360823d096504c64ba80fb00ba039c07e81310bba25d407380fb01fa04c402e84c708fa199c26484ed0abe26fc35b86b10bb2187c5f18553122a1e444428675096e1904325879d0eb52f8e32680af14a712dc042455f89de13b44ba80fb00ba039c07e81310612131c23e86670996216433f8893122a25ec2ec861f0c9a154c05780b50abe057433b8be317a119fe4518259070219fc25d87648cff19d43db87eb14a635ba098c4c708fa199c26487ff13a226fc447867f09da13c436781310d72140445a8553126a070a33fc4c9098e1ffc4df89d108fa017408d852f09c2129c0158c3702ba06cc61889490eca19d435d86c9005219fc2594c3995862922618c667186130de61b802b0cce13242708c251862043c0d9845505b60f0433c8be8986f20d43b24c31926a18842eb4c25894e277c5518a4b1e3e12ca5f1c339045217645ecc52701152f5e2938084979f19d424a4bbf93c628e455d89d9159a2a6c48c89291eee22144104ae38a522ad6145808a891b1af42464977894e00ac360810f09661f1c4ef49758996131c0a748038002043a098c70b122a1d944bb88a30d9d017608d84cb098e01747d58803026119fe33f8a46826325d402e811b0992132c2638ae302621bcc4df8667123224a43858ab509ee2efc4518eda977f19d43db82590fd6064c1228bce956b1c2c55a8bbd0cea132c263825b04be228c0c98195024217445eb4b97977e291a33fcacf14b904c6098891910b2199c3ff86b10d6e25d408d84cb098e064c44286750cfe1a3460f812b1cf919fe33f85ce8f3b230474a467f8c921e74384864b0cfd1e76325879c96bb3ecc7cd8639072206140b94131898e1fa438584c912ea132c5de8b97026219d412c825f070613dc2e78023098e132c0c987e90e161324571897500ba046c5ae8bd7898e3ecc1fc85470f6e1fac5e7ce7b025630725dfcacf14ba15f25cbc05d005e2efc5cb84510d6e41325dfc05d168f00bc5a34bbd80ca13dc01f4b97871e11825aec669168f0e3c2314ae3900e24743794ab5865e0c94451497580ba16242ca8560915b185c27b80651e5d017602e886d9d42132c528448b851609ca233c52b0109111e40e896715662b3c57042d985aa1faa02ec11b12ea0d0c02e84c9098e14bc16c89bf0fd21adc35887ef100e1ffc494886d1186221422385890b2622b415e8467090a1ec40ac8c2488cf131c264805d0a5e046c4ba834305b21fa44df87ef0ffe1adc358886d1186111c2ca85910cce119c245821c888f221449488f50cea1edc4b28adf15c62b345618a9b156a3ddc40e42d988ce046c4ba834301de017411184c9098e21f422382d90de6118c3f787ff070a0c1c46182e7143e28e455d881e85b3111c385887d08ce046c4ba834300ba132429784e111ea199c494885909162ca433a87b7168e0c1c45182d904b21fac5e9812519092d1e53e87b1118a25945728aa314c200a476d4b298b222b5e2ca821c888f1c2c43e811b12ea0d0c02e84c9098e14bc23583830262228c47a892910b2111c21e8a7d0f6229f4462896715ca2a8c7668ad584f209ba53ec6c91e31119e08d89750686017426484c708ce11243f483830261119e334805d08ce24261228590915b13cc4618885114626fc35b86b1057a1ec44758e9a88cf25d408d834300ba) (ReplayFast.packedGroup 6 0x26225e7c33513c713242658c3692db076c077811500ba0cfc26589e3179e15041848a17143a2b3c53d89e713c2043c086800102ea25b40994bcf8a5e017419f833509de076c08a89e3179e15440778bbd0fee088c0c48ef91eb6020c282852904f21af438887b30e6e2a3c5668a1505ca0c1c6f74bcf81de1fdc11184e1008a069409989eb13ce2a8c5678a61142e150417282e9177a0c0418383851dd62d766f78b5d179e0ff24f1c05d03b6045419a89e296bf092c12c836a93c713bc0ab8bbd02ae062419f8ae3134226a66f784b70115268618389a092db06740d28ef9042a02dc2aac37b0aa9090e12189da91a72474469411583b6056433b833509de13c402e833f0992132c263852f09c200ec08a835b06be28840d08f2f01d226a430a8a6b14e229b45668aa3159e279453089db05be25b4087810b0aa2153c189817500462d7407f828f0ece048c3d98bb493533b440ac86770a5e21f444288710cce245448789a90a92278a4d4c1a11352031414e8b5f014535f616480e493c7068401180ff005a048c3208bb2822b076c0ac8677066a017419f84cb09c2088c3fb80ef1afa04544f18d910a0a14a435e8da514b629745668acf13ca285454882df05ca0ba42a88301060e0e1438887b3032a101445e87329b4b14bc2bf857d018a1ecc2a84d9193c61d2a674c1750115307e060808693c709e46f781a101de1fdc1118307070e11b41728a17142a2b3c5668a2f144a10ac1ed88c902350456270805d066a076c6be80ef0fee088c01d81590cee0cfc265852f06a6278c18382e5142e2b3c4f38a5d05be153c08a8b5d09f22f442e7868e822b0c1c33b81970d1e2f4408a802296bb022c0418505018215fa4f1c33509e2076c02e835306ca13846be85c901de1fdc01d81590cee13bc19f84b70b9e307c0178b5d018a01140cf82df13c641b25aec02f123206542a885490a9e1a3c5ae878f011623443b3901c983f19dc44282c30d2a307a4f1c19501de088c6c889e7159e285c17282e906020e141fe89e319d136460ac867705be04cc2a781dd0d1e2fba6bec0ef02b219dc19f85410612285c50e8acf14f6279c53689e105be18547ab810f0a9e22140bb800112da00bc09981dd19ba2fba0edc33500ba1324265836705f6076c61b4d519df63c12636c64d0bb10a56060818f08ed0a3e147829504c9076e265852f09c2076c6368cf09a0f3bac0904cf18076008a674c28104c9268635e87f704460e1c46489a105c531b635e87f7067e03c409f85410612285c50f8acf1472297455d8171104622144648495031e14d610c82150cde03042c287270afd076e19f852f0cee33a42a887b30a6a03c463685410612057450b8a1d159e29ec52e89e10b0a076c0894ce9867e068c6368535804600fc0ae853498db19dc078813f02ba2ecc2e9c65b19b914d607585410612287453d89e1021e0094011448b8cee129c2849039148e2b3c52e857d0afe1ecc0628f94866b177427084c70996132402e848b0a6a0974128825704c21c2c384870519d20cd4790871f18da291c5248acf1586297454985d31e290cd6676836b123240640178f33060e0cd433b815917a133b60788a5099d3196c66e86890bba3b7467680f1029606c467489150aa618b42ea4ced8d120dac48c8ce990e220242ea4cdd8c821a3a29ac4c709921384265805d091613dc5f2806500ce337429a4ce3892a025266ec33f10ea33746714ce7843a19dc0ac81e797662fbc0f38b3099c72464671864919cb19340424ce390ea17542e185c110e221f42868301060e33860ca812099bb097c1b58be28a6b13dc03284cb0a69174e768852f09c214243d985d31d7e15f445e88c90cde19dc24a89a310c24072669cfff148914d62ee8f2e8917017426484c719a63b441ad85350cce3354357870509ee095436a8cdd0f42122a66ec9350c42336631785d499ab199c7688f210eca22d449a4cd389c2017419f88850a1a0c1c1808875058613240ca8cd30e121c1466a8cd78cb6242266ac675110a3a3c3db87bd0e261ae440488690baa3a5c325893f1d29334e27b8bbd00ce048407b85d50c9202123c7c0370f1d324e1458ee0991723044cf4c6d8d82129c6364787853a1edc47f87858f0a1a7c3c34c858e3e3d2413a82c5050a0d3a636cf171db931a614182b8986314140454be381e2008a5ebcf6d142d2efe195829304552b5e1398a5585062622520c0c10429278e195829307f927068178f4892830a4452a478f832a371c045467f900e247443844a594be2b0c52484ac883706dc10e43f99e2a30c21eacf3b136904c63c4811b8536356a02ec05d0992131c1fc89bf1da204c43ff87ef0236132c00f83610fd20f5444289190686053a1eac4e107a90fe6098805d0236132426383f90ffe27443798667003e009426584c708360c0462480eb060a0b6c0a781570f1e12941e08679182a2fa40978455176512960ab870b00ca132424084a5097a13dc4e08ad6894b120401284e108aa20c425e8401184a05d4085441b90fa132c263814f099213840748157021e276c5678a6d0c2a19d461284ec87f304c400f805d098e0d8426584e1029e03a40ab897709790f5611e84bc86c30c24768836082e31fdc1848820826301740b884e107aa04c407481570cfe25da1eac05d02e200ac09880e90236)))) (q (q (ReplayFast.packedGroup 6 0x116c22b87a485871bb42a684c70052132c2708c85067e21d4440850d06020c1c6e3819519aa1794161802f1df6281a161c2c30cea242473e4cd5832a00dc0788120990b1fc42708c85069222040c9830904793216270887503262d7644085e51b461e1e385889f04be13da376c029098e13247ca84cb0a5e13841a288750e261fc402e8cec86ab09641b6411586fa226a02ec037044603bc0d283f905d20a2c1398a1705362b3c4e489d28053132426584c70a5e017419f8115005216442c485950b26150c4a484f509e613b429f835505f60d6c1af8a21034a011466b8edd02ea2d721aac4e1190a0cfc20a8e9b1a761ffc4458871121e0a7466a835516be069466f824d06f60ae44d1878711b20e1c68987c50dda05645d04cdf834a0dac11985c10f0e30941c38d130f8a31dc2fc8c7c984b236424a89a286ab0a741aa836919ae05d466f8db3070e05ac6898c69010e009401b80eb060a30940884d139a2617e46874db39bde063c0c3808703a2007c0a54cdf99be063c0ca8187034607440ae8bb299bf0a741c3816b1b9234443958c6919bd05ae0b583ac99ab1afc3888785153e2a6c5508ac3159a2a8c5248a8f14663c8c04382791bde1cd41c388bd085a11ac4d14c85882a13843d88c8506ce0d941a98cd5053e099401c8285010d335666b8a0115ae23143908cd50cf206240c8815711de309a66bc085011200e4141826499ab23145cb8e91006e23bc3298084990b1ec435f829d1a761e1454f8a9b15862b345248a8f1e46021c13c89c51bdd00a608a87ff0992132c26380291b761b3c7908501190a222c4388667121e18f42e6802c990b36cc64287b3098e132408a805d00520d6c69d8dbb0d9e1f8c33a8cd519ae3a4a6ddcc850d7e14246e887b30e22131c264811500ba00a41ad8d3b094e1ffc265852f09c236ec4458edd005612c45228a49159a2b0c54d8a930f0a3afc39b829b117a09e41378ee105d61abc4204dbb990a1afc28484a7005236ea6e8c4c9022a00a475b86bf0a12131c75284a71b77132c29784e11dba00ac2588a47159e29740284d3b8ffe23d447f8dba8e8b1e1452284a5959a2a6a014c11500ba1324263852f094a15442a78c850f661d141b38e9b0fc600a433a89091db62e5e0ab8c1c80533a6c27080288e8b12942a88c850f66153c2a481150ffe017426484cb098e37444458871121e2e5c277803b1a7612dc01d85c70b9a18e475e86770d1e1d1275ecef902fe02123a2c33f1efe1d1269dc7e705960b5c5af8d3a972f37442638115111612942a88c850f66152429784e10a121afc76a8ebd094e394472385f9172e12b276ac7090fce3b3612d84f69ba312942a88c850f66153c2a481150ffe132447f87e30cea374436789091d26403449a4dd18cea1f8c47f87b30a12374472a8f8f1d253af6324852c9d7737bc1394dd18a121ecc3f189350c4222d445b88ab0a5a394c462904c9a87374450b4d3b816e04fc01147879a76350c3008bc88c7f0b2c3f544a5822a1ffc02e84c9098e14bc270878706ce129474d87b7190a1f8c33a80290d9e18fc32d86691cf6331c0938c1c805319d40144e9b8ffe222c48c8870894b01743c383671d76129408a86cf098e132475287bd0cea15343ff8edb1d36055c4848c1c894b131c26481151d4a19d429784e10053129c01485090d7e129275dc11509923ade3898f269d6b20dc0904787822a1ffc26484c709c236cc20a87870d9e3adc4388eb511153ae632d8f8e9d6f199c31f4eb58f6619d447f87e30c7e196c3338e928c7f154c280863e8f0f1ecc14e87ff0a5e142435f8787111621c447a8785153e3ace5618a491d951e1e33a878700522a94758ca7b14c536ce08a87ff0992131c2978db31d5e1414752867509c2129c20a86bf094a00a26d9c4c9022a1ffc6d98eaf8d9e3a8e38f86b89d371e2c35c4db3898e132408a8ea50a9a32142848db309ee096c74d8ea29d4b1ffc445891510e13a8e33a87bd1212393274dc7ff0f221fb46ddc88b10e136ce08a87ff0992131c38587050eca21c2642c1150ffe132453e4bcf84f2021a19ac1d502de09da08ac05d0992132c26381150b1216542a1894909da14fc29c83350cfd2d760158157151919fe2ee8edc8b8306940ac81d317410cd627684e1066a0cfc43a81950312060c0cb83070a1a21f44428b5d0cfe246431c85c110e12d7614e8aaf070e11b40d18a17206610aa557c7f704460c1c7bc45359b8e1d8445e8faf1df50cd6270833f09da21d40edc037010904562658335022a14d40ed803b032206244f0c023020217624e6c045034a04ca2afcd890abd076e29a811503b60cd427784f100ba132c29784e10076273477c8a52939b0d6c19f8045034a3cbc0748157026627ac4f28aa3159a29844e689d900460bb41798c8516ba3f2c4b6cedf021d14d608a896d0a6a06dc2658ef913130abc05b4535931225b40ed811500ba14bc2708045179e2abc35e80ef0fee0cfc2a08309142e287450f8acf14f628e44f38a5d13c22aec099810d104606740ba88c9090214d2557c335179e01744b6835306ca076c077811509de13c419f84b7031200ec35e87f7044636cc06e8f5904ca2efc18388c9155d36ce01d80849b231c7c3d24989866a12dc08a81db02ae062419a84ef177a01744b6835306ca13c4042808b01ba) (q (ReplayFast.packedGroup 6 0x57433b84f704ba1c24072873f0cb62cc26e4cf33043936963f588d491bf140427e828b010e1d7c16b80e48cf71edc33d88f91d26237c5c54a858666371a098cf51005603ac25380290ff2088c02e86dd0a5e13844818345150a0fe41748a1714362b3c5518a9d149612cc34c813099db154c30f862d0bad1f3e78a87ce950b129c36e87110d7e2e544d88a61953e287e5618a8493eb37bc13749c7a14e28c21aac23306aa0ae239fc0c50cee154c30f850109fa1a3c5c287b30f6e0cde46a8478821b00a43fc805d0dba132c26384e111020cdc18483f5021a0cfc6428541142e287c5678a39157e29b455d884f19aa207c47a88f9036622f4799899d0d12052c07e85d8821b00a402e8881066e0fd426584c7021a1cfa181c27f153d0436014805d11020cdc1fa87f90996131c29784e113ea0c2407582230cee057466a80c5060629ac5388a6d0002000c5668aa3159e28544e38a6113b62acc17380a10b0a043440f838507860a6c3d98dc704dd0fd63fc86dd12060d1442790a50a810cde1fa84cb01e20cda1fac4e107ea132c19f887519d9117e6e3827287eb00a402e84cb098e14bc27086c1094e1fe411186dd032603ac184802b10ea12cc11e8345148a292c4238f7f159a2a8c54d8a1513be40ac1738111070a3c540bb904c80bb00a426484c709c23e5402e83f51b4a3a246e488051d5e03a40ab85e5008a14bc25385090d7e00ac2598a45148e2b3456789e514ba04e409a8c3300a20cfc1a5819d1e660e7c22f4dc987ea3a2407481570052179426384c91f2a011411187f9069204e44f38acf142e0ba41c28dc906de2702744cda509923a244028eaf1d1203ec6d288050992132c751870509ee01940114e899b4a0fd402e84c90052132c2708faf1d111b8637081729f5f1fe419f8fc30a8e15347d74fc381d6088c29784a70a121afc01584b3148a291c5668acf142a297417482e51a9e01441c28301060a236424a818f08013a266d285470a9a131c26484cb1d123f0a7e2cf3313393f0e36785cd029e3ee607c80fd09d61c6c31c4faf8b9a1b3c38f84eb19e13a261fa805d005214bc27084a70a121afc01584b3148a291c5668acf142a29746a780511d1206cc33ed02f0cf93a263fc83451f5d36961fa805d098e13247ca8029099613843f886bd1102369474480450bca055c074861114d629b45668acf13ca2acc09c81351866208440d833f0696067418988c1071a120411384629d13131c26583f509c200a402e86bd1b4a03ec2ee8cf09b4b22040b88ab115662b345678a1514da150419f8349068a33544fa445f88be1e842314cd58cee057430a43f589963b7466a802907ea131c26484cb19da3d5c76d4d6d8cee05643478c149a9f19dc6d24cd587ea017426380290996064c2f28eef1db614245558d8e90873a847758cd48cfb089c33e43f589c214bc26384c900ba00a43f888810916132c30b84e10a5e131c264805d00521fc4440848b09de1534265871f19e203c42f28349135232141b78843205e27041138a0104e6113418383f51ad926a61a485e5007e22046d1889f0dee0e040c48d4f060e26a2421c8810f7a19d446088431d123ede322868c89171af42538509091640e40c48a4714962b3c5518a5d156e014440d8821117a232418084951bde281a7d7c71f1f353ea60ea80ff02de0bfa7cdc0eb04460b941748305209d3dfe0d9847c9eef05dc0fb4be5900a3bb24f7c189030607324a0cdef1e7609d2376c2a315ad029606280a487eb0dbc1bc837109f208cc1fa83eb08c90f06062819f013d0dd6128826106d90b0e2e6863880bb0b0c38984c90d920a6402e80eb00521fe411184c71f2a13841ba8045069217940ab813913de279c51c8acf14ea285c17282e906020c141c288e31b8e1014782818f110640f21bac2c30e26132436485470a9a132c26383c106ea0194033814b09d614ac672437587820dd45f2836306a20b0c38984c90d92151c2a684cb098e116c277852912821d8c41586b888b71b2427b87091e9a3e6a1e0cbe506ea0b0c38984c90d920a6402e80eb00521fe42a684c71f2a14bc2708f7708b6115c0d986ed1f5219dc062815d0782019c5984be585861c4c26485470a9a131c2658f7f02961324263854d0a8e1c4c16180290d920a641ba8f7f09963ddc67884f717ca097c1b6437585861c4c26485470a9a131c26583748f9f0a2c3e743759efe053a1b7c36f049a0dd27cdc14b09d703e407e84eb0d711f3e36488e10a561d8a376c35106c6250419f82230e26116c22b81b30dda3ea406287af0f9e19ec43c858500723f8c1154f7f8d9203e407e86b9100218e4470852b15b13de6471884080bb0b0c02e8eda83bf077c35c4f7784a20984384836d0dd93db6471875c80bb0b0c38984c90d920a642a684c71f2a00a4265852f00ba3d447abcf5709ee2f9412f83709eaf094413083709ea3132c676405d8e261b2414c87f903260d242f2805d0d7220a46d18883044e1f2c46a899913363d343478f329e9b238429584789e070c041fe4ed7870a270275ec183032e18e26e8c1d1029537262f28dbb82ae2f6a161c2c313c536ce8178f4c9a270c04189838d1e8d337e01b8ea1032a3356761812090db067c0ac81cd17610e8e1d1880d05fd0b0e2ee82c310d93216385837d113d24260c78a068ddb) (ReplayFast.packedGroup 6 0x131c29784e1150a240c5ca8a9f1586292450a863c851301744f18711011a00a436e84c90996131c29784e1157a01142f28ced09de0a24440861701d2055c3088a6b159a2a6c4f2902b0df230cc09c813511ea240c1cf8f331a170cfc50cc19d08c50a262f287b3100a1b3c14c85010aa6196c3348667143237e41cf81570512342c47c8f3308ca0a7c3f38c1699db1ecc2848ed51c8e13f4296861b0aa52af602e89e30f661c4404680290dba132c29784e10bca33b46a787f10d7a220430b861114d629b45668acf15362af4559902b0df21e0c7b3881b11ea240c14d833f11920e3401784609a9f153c01485e519da023402e84c9098e1b3c14c8edb1a9e240c68588b51271353e02e808d13c600a42f28ced1db6055c27787b3098e0e7c157826f0ece305a685c157183533b602e89e30f66131c2848ed51556391a50ac6bf0a12129c258802b1db9278e50a89e3011a132c33f4c5385160e5261bc189042d307e1cf8bdb9e2a0a2c13a4bd395862b044274b5d9e2a0a8458cc29104e52a160e18e828513055c1444a73922622ea308c1570c21298e01d85cd005a008a516cacd1579285604684c9135127c60aa810a9353201453e48df886a077e8628aa0811b00a404684e100ba03bc1a481df07a6179427787110dba131c46f88811ece2b1455f8aa3159e2a1c50b8fb50a8226a46428b1891bf237c014808d09c201740ef84cb13e228542a94a19920606946624a1581de0d241e98cf109d20f4c76d49f180ba0234014834909c203bc0ef83d30076132c31a862d1db6040c01148df80520234270805d0692077c2f287b30e221b74265852f11be22047b38ac5158e2a8c53d8aa114e640ac3c1882d12060a6c77c89f091bf1384014805d011a03bc1a481df07a600ec2a785e50996131c2e68d6d1df2237c4d7c18f131337bc04148df86921ddc481836f070e369c0988d7687a71ecc38887f904461b7425385090d7e26b44d8802b15022a1c5668aa3151e286c75f873705ca0ba445e827907a60c041c281950809211e6e38270905b19dc0ac86128e8f088c4d782e48def0abc796463b959a28b20efc4c9099630dc014808d0692132426584c70c7615242a785e51eae2d7437b8dbb1df21b2401b81891eb6008c041852b0e8e03cc0ef4777836e26221c8c39102e51c66111830502ee0b9414381088df31b743db867b91f21dfa31dc02900ba02341aa83490992131c14585e51eae2d743bb871909ee19ec12d80670c762f6c79986f88e33131c02e87770d9200a438587091b462a14441865b11aa154c280875c8cf71b241a486690aa618cc28084fd05161d7c3b188d51dc223e43f5892f0496096416583711a150d561a480ef0ff2088c36e890307f20ba450b8acf157e179442b4131916e24e2086c1b1003e01040a9408d80ba0d543d98711011a04c408680290dba132c29784e10cf606c477c80b705361e0c54f8aa5158629ec5608a1914c60abc01d87f904461b74481834510ae213c2fc857d0a0a3b6c04280eb1e0e063a33dc10d0262173401d808d00ba0d542a785490d9e13bc01484c9099619dc347867b004603e407880fd09d618e40ae88b5115e20b425b8718905b1ecc06687e718391c6604380850ece066c744802f203919ee098808d0a9e04342e6868f0cee00ec02e83550f6613bc01487f90dba14bc2708903068a2e5454f8aa5158629ec5608a6310ae213c6a785850c02141460f876718390d5609889e281a706c40a540418362010443c80d3054a02da12bc6cf01fa173407c8ced09d5023609884b7098e132c014805d026213bc12b865b0cd2199c264810d011a30dc1aa803b108e3a24799901d1062406216cc4810439023612b865b0c56186c098802900ba1b7426584c70a5e138433b80c5011a1c443d9858514b62b3454d8a1520561e0c481829b0ff2088c6788a0101ce03c4182817703360b944258c52811b00a402e813109de095c32d80c50cce19ec08688d50cee13c42948edb02ba0a2c3b087dd011a2cc212bc05d04ae1ecc16c84e1005204c4278810d0d9e154c27e8edb0e3206cc28084ef0992131c01d8847105a021404580dd08fa0a1443c482d831e0c1435c882d10522f4c6b886011ad5211e3f3876701ba021a12bc05d0262154c27e82568e33154c28087f90dba14bc33b80c50e321ecc2c28a5b14be2b345618a9b142a29bc8158cd5108e3e6a38cc03b11bd0b66098810d00ba154c76d850100521fe42978903068a0b645ca8a9f158628647cd4355853a240c23e83551a8a2f342fd8d3e85b313f409882578992132c38c4131898e132c2648029021a3d4409882d90a92153c270805d005626b412b81c31df2052c07e8faf0322175a7d7c6c9003e11dc042852b0e8e13aa542c4671e6623544d144678f6e116e44186751d1d095e0ae86770386095c0328067016e11f421f81e70d1e191c23342578d9213dc12b82610e161c240a580f901fa116c35b87150c7223842958841150a1d82676c7150c7126b625386dd0e22142435f89ad13610b66098805d021a3d4439f81b30052132c2638ced09ee019c0a580fd1f5e154c32d8667043a3ccc16c8e889f5f187c2eb4ced80ba1cfc014870b0e1233b432d86671d123abe79990189d131edc33a90f299db33b402e473f8cee0574062873f00ce174c598473f818a))) (q (q (ReplayFast.packedGroup 6 0x1fc435e88c910362ac455b8a2d152a1a7c39987af00a91a7e34f8853069636ca7f3cea10d5e1ac436389d51fba1fb47ac8315189226d41bd837d1e7623c44ce4fe59d42228c1be8fe3862a31227f0c9150fa1329632c86651c46329433b867501953f763d682cb1f751b2e29486ca9fb71fdc1838d7105cd3f6679d8fd79b8e3f4678a82749f9f06c423e4c539d860f525acc9150f492a863fb830715412b4e157827695a303bc1a482e487bf00dc4648bcf07bd2b3e0ac8b58959b1fdc83b4a7b956229ec3b04acb917a407234ecf850d392b0e3888788958303ac1848c5305cd2ace7c282e6954703a40ba89f1031d0f7e0428ea11da205d41ef818887c3019c07243df87c20f7c236835a9543230c40e4a898dd6201c4908870950f0c4c4bb4a7f87560bfa53cc90314f129ee45e882294f30d2c42b4a39868a2aba1efc3df07c60e1418089b4946f28e451b4a2b947228aa502ca391409006e53d801a940729ec50146ab95461aaa4a1caa312850886551822094ef2a8c55049ab958626aa4d9cac3136529be5618a6e93bb2b0c4ee4a6995862b02504cacf1411291e5678ab294872b3c5234a27959e289a4edcacf13b5269656689a489532b3425449f9948627e230cca7f0c31091e565824694cf2b4c56846ab950e1aaa508ca890d55186653c8618941729dc30c44a994ce12a2504ca690951091e50882468443282c11049b39412088200dc9b3003526ae4d5801a934b269400d4fcd918a1ecc3f188ef1ce1178e7b18b268bc3178c7b185df0bc23f0e3788b2789ba00a426f4a858d622a12244c489164d010600e8040821b0074086474781d61d1a42ac6dd10a9079e0f3821c85630ac479c404d809a3d8a4c1c22313053cfe4648f3e9f331fdc7cc4f098d923c2233dc6dd0cf53e1e07786f8977f00f45df4d138612344a645c6bd191534ee4818d3a852b031414a4bd980762f62571c03b15c50bde07d82f69ebb00ec7ae4f7b81e63e1a3b3c7090ecd3dd625390389e6300ec7bd4f2380763dd2591c03b16453c6e14e8f308b7b3c8c01d44b3894e12ca257c4a7095d12c625384b0895312a42de44b585963c6a173c22305cd08c625384b48443088411842e184460b82172c22305c90b8e11182e285d3088c1744faf9da23eba339c71f0ce50e8607f83a09d4b1bac752459b8dd2166a4e7c0f3139d3ed601b8f969e6f0d0c79b491f923e12ea7cac8271f293ebe375835b1db13df615682a304c93d6e28486bf005612c27abc7ff1ea31bac7514f179bde022a19bc7cb066d3c2647182a6866f1c4c19b4f0781d60c146b6c7f9044635b41724eed82ea0222339c6eb125219ca76cc92910e53b5e38487ec9d6f198433388709b7740bc5004da38e1622826bbc8f5129a110a6b8c3871dad35b617383451dad353e4628037179e02140ba818908e60f8a676c8b111dd2f8e1bc836a96531bac75b4ad988d6087255ec8fb109d169e0d885a6811b03ec7a7835901192a6e38f8a9a88bf3ce422f4a9b9e7209da548c71f1e723aea542c6b51f72008a541c6ef047526ee33b89ba8cf71c443d8867a9503067c09b4855910623e442a4a6191b22102526c28b010d1b9e07586e694971ec43bf42bd9e2a0af21f0cc4905fe0c041c283e094930ea431c4a1f81f6052250bcf4f150928560a3821693cb1c8413b49e382ea02124d8cacf15210e861ad83a105fd26a650f86aa8dff293437f873a91bf00dc7ad48dd85161bda436c1b10946070a39fc0371d7a021238cc02b1f051be6111838706860b82373c1771e1119fe47c87110d7e1ec44d88a610efd185e07587188b2b063c10a45938c3e1a322c4c4a5151d14d638286e70d71132e19f885288f3391c3968e8511b220f47b28d6a85133c5456c408d8386052202ec33f08f900a6265802900ba16442c485950b26150c4a48289011a11e2264cdef1e7609d435b89b488f319fc276408d89da1b0444084a70dba023423c87111db22a245408a7b159a29345588ed302e200945f1447989da1b0444087f1094e11e455b8aa314963b4c012802b17c511e641083070a69023627686c111021fc425386dd09c20d24046850d159e0c1c5238ab31da63e6446e428980ba13b4253802912921b742a185930b121324265852f09c20a2423c880513521c4435f8edd005612cc5228acd15363df4263c0fb06b2122e1cf82fe88f3129c36e84790e221afc4d88a8914f629347918f1717c511e678a8a7d105611e2144c05d09da129c4a485430b2a164401484c909c201142f28289100a26a435f848b01d2055c01584b3148a292c5668aa313ca277c09c810f067e0d2c180839f05f1122e02e89490a5e132401485910a8613b42ca828913521c4440286dd1dde3a841918eed136a0e142458903034a0a7446f8788891700a402e85e50a7e150c26383a1086e11344368b288513129c36e82230ff203bc1a4808d159e285c54182e91f0a1c4435f89b0811b0d2407787f90bca01144f38abf027204f44298159033a220c10e81a51e650176046805d09960a2424544ad8d9e0a62245c0fb19e101764f180290992131c29784e100ba1fc444085dd09150176270852f13c6017430b86bf0a12129c144808d00521b7426584c70df21cfc2568a45159a2a6c815890303663a0a37cc0fb14a1185e046828901f6278c014805d0996) (ReplayFast.packedGroup 6 0x3d3c15790b7838602fa858c7f70d3e42c285acfa3157e3d9a859d05d143542c64408ad106923e8c55f8852a15f06941a190ad827a3e9417450ab917a1d8a854c6490ba929ce4688a729e070ba417283851e05428e0d78172a1431474262509f81be021284ec925026929ce1c98a72a137056409a5099924a04f284bc5091d95425611387a8a127033c7a79091838602e2847d0830e6d42360678082a117030406f819f0139422613f8acca10f03c4842c325024115860678560a1073acc54950818bbe11f234ec6c1060e1fdc4118ab1156e416c3e3869d096541fe01f9024a0fb3acc52f44cb800212c20ccc5df099506160c281990c710e460df8390a0f7213c55f8a4710412af643f8abca0f31a2c2dc4c539d42314a83bcac50f8e12ba839c5ef0c7141c636488270e260a62837c6f114f941b61ac82fea0d73ccc10d503991021fc44da82ff06020cfc41090391ecd41a636e87f110fe230c47c881d20722132833c6bd110a230440d50658d7a23043d88734a0c71a7c7b35061a1a2213a82fcac520bb1f1c11850599f761e9c47a829b08693e767928f9ca0af06842388432a0ab1b24445905391aa14f2828c885104941063759040a093192c47650459e721eb2821c64b11e138763758e1c8a233c542888502a0831c4c790503f948a12ca81dca8f145a214a81cca47157d40d6360823121c6208a819c8f9109940c65158abaa05b3c942dc50279dc209d41c2842ca04b362428d84c49c7b05641a581a11ece406c09b4e1d9e721e9a679c71f1b7123ce1138d8b0f510e5e66f8ea1072e0c8c01b88f315012ede38f8ea30f5a2b9e36886c51ef923ce7da839717ca0cfc19180371d4223cc17d835b0de205640cf846d0396135c2ef88650746411c0908bab176e27ec0ba860303f523ce7da8ea1072e0c8c2e5869f11e640347508805064626d41c28be5067e05640cf8df912060a7409d48f3806e209c26b84db1ec605640cf85f5024219643328bab176608fc33c8d8b11e52a060c4812087470564540439799be33cc5738397006e3ed437884d709b622242f985ed0bce012402986210c46187c324864d0c961904045873f059e387406f84e30a620e8c1454e1d9d4205640cf81cd01ca04845dc85b1200e23243ec4cf399be33cc0c48ae70dd63fd41cb803709ae2224324864b010a037c2718e3d1192142470e500992762a5a71ec6eb0e263fac44288c31e421b0c4518e3d19b3192c66c88ec99e7337c57386eb072e3ed426b88890be617b431186490c9619040ac819f039a2ee40bd88c90f9a16c2573c3970d82129c3f888810d3e402436e8cdf15ce06247da8cf30e22232440d8ab1156e28b403187c7206e001c7f488f90462037c34590238a0a16ca679c28b19e6148c810c0df011133ce27185311c42312c67985bf07ae17543258e26a02f232440d500f86020482573d0090dba22043f883970d82129c57387111192206c558904700c600640078fb50d3e3b745678f6295cf40247508fb50d3e2b9c806cf6314a140261cb882709ae136c2df8f630baa186c2fa44c99d8613220e9ca7715c9072e0e9862b0395401e18a831f04c9400e38f904ca0031b0c3e4870c9ffb18dc49a4ff986b60e7c5924ef18f8e2adc61c8a9311923bc44114ff59da23a8418a8a2118913fc61a581a102793a9e3458ea69fdf14147ba4feb8e261bac3e589151f752b9e44081591fd6148c7f785b30b6a19bc3d78f250c1e23e4461847312ce40a45734fef9d4203846ad828b14a208d415c8f3c9fdb411c09b4feb833e046c01b853113a6221c1458f1504ea3cf4519838512060d2c236842e9fd314247f3c4e31ee923ce47985b89fc71c4c3e582271f753ec65348a309f5b067c05c4ee3933e3a562828bce99af0adc05e4b118e3e09d2479c0770b6123ae479862111d50e8e2848e131192389c327852d0c6623c21cbc39700863b721cbc037199e0e8c58885cf0b921bc41cb84d70bda3eb2667c22f169a1abc2624b1187461bc426d805300923b4401b8ea10a3a131436386d3162231241a780e1010e0b442da4b118a3a00dc18a8f931eb2038404243978d963b6c46483a30de2136c029804909ae17b42f985df0b92173c1cb87111f6a1af401b87b30a622c442628505045e1ccc7d88a8f15260a740d284a5208e3ffc13f8783014e1a84005882306023cda588c5310f6617242e78711006e1abc36384bf169a3ec414e81a5162227244d8873504f22f3c1398b1385920ae2588c0a3014a03040c48f0f19ad0e8e1cb8fb50d963b6c34f83a319bd1a7e2ef85e51ec613621d1c8810fe21af4464881b156e2a545588a2d0dba173c3888ea1206e214c481833f074623c434f853116461dbc28e86b10e6a31247c98ee28d3f2c4458986aa872f3ed43658edb006e209c26b84db1ec60e5c28e84c50b9e172435786b10d8e2d3434f8fe10bda3eb444288c11fca3ec447981a5199e074c4f78f5c8d3f209c26d8f6309ae22042fa862910f6196433287d10b66226446088e901be067c6674397904e136c029804909ae3b6c365869f1da217242f685cf1d463b4475086af0d8e1b4c5a683971d2a3f741a78fe31eb13a564648921122a217c47888850cea1a3474a469f904e136c7b180530092135c2ef86cb1db600dc44085cf0b9217d4314887b0cb23f9c262850519be)) (q (ReplayFast.packedGroup 6 0x674041821504f2271479943b98dee3e1438880111db61afc06583bd07620ee439d8735138a14143d7876b0ed224642d88df3131e39e287cc0ef006e27ac50d83a3208a0b9287bc0111db61afc06586f109ae177c022839701de129c111823f0a6214243d98e13004e12c45228a43208e269452e813d011e160287ac0cb21b5424e15780bc95a7240c1a28ef50ff203bc174904b1f46136455f85df10ad0f4e1c28ad281970e5c3fc86f70d3e032c1c3834507a6424c85686e0a1e71afc25950ad81de01148565093868a0e1c3fc80370dba240c14e8857157e2b247d18a37217a0b8c763904586022a021e9c39701960d1437b83870d3e1fe477a83d310ae240c77b4e218e3e41123edc7130f963eea1e9c397157e3e8c17480ef1d59032e3ed86e107a61bdc1cb87db1ae2032c34f87f901de0d2402282e9143a3e8c7cf8abf159e04f40c480df033a3a9c10b88830d02214c36b84d7187b16fc2fa47db81961a7c1cb86f700220f4c80686dd0ff23b6c253822301de0d240228e210fb61afc3888a111f7a1aac7cf8abf14362b3c42a8ad105d2062479983bb076230f23edc34901de1fe47c2828b05d23e8c55f88551e2a1f6a710c34901de1b743fc84a70446424c1748f850d7e1c445088fbd1c41424e50e8fa31c433e7c55f81390c12214a1e9c0cb2126033c01b904b0172136401181c901ee17d2065c3d31dee032c370cf631559032e37b83971ae2004411f869f0ff203bc1a4804505d228747cf9029159e04f441384d70b7e17d432c8f6101950f4e00885cb07a614c4370900c994b3ccc10c46e1802208fc34f8e21194a17d21e9cead0dba004411f869f072e1fe401b8edb01de0d241e986c91f0a0ba450e8fa320ee412c8148abf0d6a3d84429802311aa21f408c8840837f06fc1d286e0a1e3429442b50ef88da10c22d3cf4f0b4d43b632e8690a137067484d81b6a067220c819508d9f8e029a7bdc38f15a53b663d8878099c322f44cf88d88def004419786f70de2136c00e802119c11bde0088edb0dee1afc253839704461fe434f8def032a403407783491db201147bd87110dba1aac4f58a1b21ba3c0a76cc0371db63bdc846823f07a51bde78a80110e7a0e5c78a8dc704ea0e3c806834301de004436488e30ec6148c0138385065e065450387f90d3e1bdc1748fa521b91cf63788f268def1a7c1cb87f900221b244718f151b8e1d8c2828edb1dea412c83b86f704ea136435a83450b7e174439e823f0a2236342f7839a86cf1bac1b38ed8a1d73d8c2f984d8a1d31acc83b50e78a0a0a9a871c22b04c9089644188550cf20892870c0df033a085284bc6bf047e425a86fc919141d437602280ef1a9e2b3c24050db8de241da86bc47f06fa118a83bd04b09b51cf639e887d20ee214a868c0030461432e1958264a0c722c48214d0781e2341a7f7c24714153dee077871f1ef636ea6dbd04f05d10046008882709b63d8c02184d70bbe3bdc38f8fef072e418c18388c9218e40bc4e08f530f5a0e9c4408349044e113c82188991b6d431e7c38fa51a9d418e1cb8011104e136c7b180ef0086135c2ef8ef70e3e1fdc6dd83431ef7353c4f38def1f4609d41c282e89ea71c7c8178f529a9f03bc863468585362802008cfef0e221af41cb87f7201a03bc7bd80110de2135c2f685e720c60c1c4648acd15622adc55d8a4720b61f1c54a8a2b15c20b9c7f490a91a9e42c413c87350f5e16c434285d4a16300dc1ca808b0e461c8475e4d4f91921c443d8888520ca353c1d980df0cf225ba831c0110de2135c2f38f7b006e37bc0ca90a901153dee1cb900d01de00dc7f787110d7a1fdc66780110de2172426b84db0bbe17b4021804900a6412c7bd83072112418c28e84c50d5e2b34558905b05ce0e141ca90d104f2435a831c3971fde00dc80680110de2333c2e484d70bda136c024805320963dec84488c90e221af43d985310e6a1ccc13c8505098a022c35781891d7a27bc13a819f116232f27bdc0371bde0654041808b17b214741cd827504de1c841648639057203947bd4011a01a3fbc38886dd072e0d2407780371fde1af43fb822321621a7c8318307158a2b1c8658def032a1aac7cf8083002204e40ac8ef8a1af03bc46486bd0e761cd428287af0b621a2c566819f02b22ac486ad0470269422635e90891525434e38886bd110a2a842129064a1a31c4435e88c1110a207455b8a95191641942828279098a433e3578274a19b322c2129066a197220434f8fef0d7a0e5c3fb80ef008a0d24858906306022b1c55f8f9f1f46291c09e83a305d2069477590c3870a3cfc40d50af86fe12727f7cfef072e1fdc4138ef709ae136c2ef8f63051603bc0218f151e5a09d48178385215d42b60d290ac9fdf3fbc86150c98dba412c15784d9218b177c53c4fef872e0c1c8068f15051609d43658d5b006e3fbc86250c3872e430c365500d81e240327f7c307070a1b043fb80ef008a0b9c50d8a1d20b61f1c7cf8ab11046208445e88c310fa220437884d70bbe3fbc863c1a5068604f27f7c4390896114c439899b0d623c943b184e31fdd43161cb904b19fe136c07886d721621bc2861cf15051609d41c28d5b006e1fdc0ca878f071e020c28285230592138c7ba8a4520b642f467f8a512183014c15c50bd81ce03c41a182e8a177029c8638430a173) (ReplayFast.packedGroup 6 0x387e48180110a12387a0d7d0ff222a06bc6c64409a1fe412c26c907721b6273c77b8903127a00442048efb205a439c70fc5bf0bae138c30d86210c9224e470f50e78d661ab48734409a1fe41dc82584d921b63bdc49e89cf0022102406a85bf22772d4c2eb851f0b65102648185bf16a6175c2718675081238da87fd04b09b224f400890ff2276033c89ec5bf16a6175c29085b2a277004428485bf16a6175c27186770c92385a87fd04b09b241dc35986ad127a004487f8efb1b8e1d8c29589bca21b28b481b50ffa096136483b86e90d6a1ab486d8ef7221a43fa89cc29304c9319663284b283bf077c21851379dc2409c0efc1df0f0144d61938840a267197449a5131a0b60b9a897c6970e6d44b647d888310a1414635e88c120a144ae6c49040a22b3d3c88a4f578d9e3d5a894cf4f0362448a893c0fb03512a6e79d8a9aa24b1fe41a282e8a003057408749c7938e0ba20ccc6e52001052e0a581990291448e79c80bea2431c1c3f5511f921e245c31c506da0da27fa88ec2fb1da243f607d90fc850f044414382e6a2371ebc3d89078a2331fc41a290f10a81441e4029106a22f371c78a8762a14300ec85050fd9e760bfa4f2c6390736279249ed0fd209624f488ac1b111ad440619f8345220124f66c690fd209613642ef90770d5a436c77a8ef7139e00440d7893ca227141401d84c4a2231c4435e87f114f22b1453b8a9510721cdc884c2791dc124f61a5890302ae3be449e8a79206e21443fc88d92211443e0ce80be835f3bdc86d89cf0696412c26c85df035e0042886d0770d66436c77b89cf1b8e09d41c28ad31e75442643e831d0a7924f61a58ac71f3e24f409b41af82ae19d40d78854a1fb412c26c85df20ee1ab477b89cf21b63bd400890fd2212442e0d481410171442600889cf1dee436c77a90770d5a412c26c85df21fa057437486cb0352033c06680fb02861ecc3f3834517bd441e18e83d4a20b03ac3fc83450216215c881ca2d13b1440607d831d189143fe2ef80110dee0e5c07d87f111c60c7429e8c4906fa228287ec903034205541a581371f3e2b1c53c88510fe21fe443e831d0a7a215446c50fb91023bf287cc6b50d6629ca212c40307fa22f446c83010d7a1fc441184250e6543de2918f250ec143d63fc806293e303a44f850b1871a263a816c68b01aa40b228dc6b30d5a3c9428d875aa0db27740854bb786b60e345db500f871a0bfa78ec29b056e23e476c4ee3855e280273cc38d1b870c746c3c805136933a635e873299af007405c4bb79da20bfa5d3c38d1da20be25d1c87f0fe221324e7d0770d663dea0d7c883035d263e07d906c91af3be405c483f867e0a6c7a1476b8f5e1d7237bc5df00221fe41cbc6dd0cf2220c0ae9033035f2b1c814860e819706dc66b40118022062437b8397035e032c37580371dee1b8426d84d7008a00842ef8f53201e431a008c1af0022032c3b586eb122a283c3ff86f709b601247a98bb708da0dec41f476b8dee11cc3b58485107f43d40d181af0dc205640e58ba88ed706bc0658f528d370114845449fa0b60b82242c49f04b21282220c8c51dc627121dcc37b093506be06581af21d50cc62368188835f0e5c0d783430dee0e1c00880cb0ffe00dc86d86f1008a0a740d284d70bbe431c6a790ad13d6249434d86a7152a28c42158a7d079211b41e290f703121cec194c0df0a0a021216ec7110d7e14243d98ebf07ae1cda0d7d0f5072e03bc00880cb0ffe00dc37b8edb0de2136c26b80210092014c2ef85ed0bce06bc19f90df05ba105435f83310312037c04280830a42144c141828502420ca413286c504d61ae41dc83d18e4218e2198c7b1118a1c440228159033e19e42398acf13d6411c54a89fb138a1ccc0fd82790a0a33a216ec0cb006e004411f85310f6e19d47128e230fc61a347c78f27032e1d0c04541af85ba032c37884d70bce17b42ef84db004243d41cb8011006e1bdc76d8331082a1afc1e8888b1232437c22081890d163ccc06f899d010a086c46b88cf0a2606bc31c444181de00dc0ac83a3033e279c7d182e1060204844f78ba7175e2eec225877d17410f460778037118a0f440c480df010a14144cf8a8f20b6403c17043d181de05641d1819f0cf211cc4f589e7208e2a547d189fb138a0b841e881fa86630b7487a8011047e14c487b8d871b86046c2258d2085bb032c37884d70bce17b42ef90f5008a0e5c07780110ffe00dc37b8edb070a3e1435f82dd067e437c3b58a8f152e411c7588acf03120cc406f80850a42144c1dc86390e42247435c88bb105e21ca1dcc1af139d0cc611f85310a12014216ec6f7072e3e1406586f109ae179c2f685df09b6014c024802121ea01140778037002243dc1dc82dd0662279c1d1813d0312037c0ce80850106085410b81210b460a0c1428485106e20fc386826486633e143888edb0d7e0e1401b89b10ed6222c48c83310312037c3458f33010a020c4ce850504f23c72198c919141e0d4c44587ff02b2067c4c783310ba220f441f86b90e461c8431c89cf08ae1104137899b05061f7c132498f806e04844f78ba28ed73e1446289c5133e0ef613c850521610ee687a86f7072e3e1487b871100223b6c35f80cb0de2135c2ef84db004201140778037094e088c87c8a950d560ee41728a1d1f3e0e8c09e818901be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e2c49289b114b62a943c186970dae1b7426b85df02ae2b3c09c833f1a161414862808b1f0306440ec4d0b8b061ccc33a88c921bd0f066f7806f0a6201147c080030d0a342c1e08481014203040c780a7033a086c06484db09b21bc47e8c6591879342e79e87b30e2201bc2988045002203a44e58f8b124a2a941c787830f0a1b5c47a84d70bbe055c567805b027212046854f8180de00ec008838f140237bc14f82750d661abc262852709ae177c7c08083031e2a8c6268c329f0301dc037801109b6012426b80e509020ff420181d910793cf603785310d962fe6008815709c62fe23ebc2231e79146e6e3838f1fa110ee1898110848703a47c0406f80de3bda0d7c301087501be00881af00de05dc88a8d8d048606bc008806f02ee3be428d9114848706bc008806f02ee42520fbcf4f056e42da037c06f1ded032e01580e902ae042a037c1f71e9e01bc06780bb05560a8400880cb219200ac05c9055222a43fc86d907709b21ba4481869f0d6a051c0a0815d220a312402580311dfd01be0fb9115035e41542368f4f002201bc05d80b9053643a401d912721260c143eb8a2902ba2774089406f83ee44540d7905508da004406080cd048601bc3d9801120ee1ba4271815d0fce2ffa874c06f0f661c4400890db0d3e20e42718a9f14de26ea121d127060a057433b81130486080282ad0b903ef07dc6c645898882162449e41f7a0aa07dc28dc0cb00de43143d990ff0e2206bc86d90772096240c1a586b3017602e414d819d0a3620e413c8aa7226e28dc1d98434a18b14243679112a12709e45e780830ca22e760b3819a83ef41540d78ef9173a11b40fb5055a0aa033c84990c50a0a415406785b3035e004415780bb017a00740e08ed901094156862806f0a124152862d0c51b19432636790a0a18b01bc38880110f66415435f90c50e6e2a4c4ee904b21920abc05d50c9805627c477c50c584f20abc8748272a0ab032c2e38b9d21b6412c26c80b91e8b19942fa4cd7a09602ea5cec01101961b3c01d8157098a01bc3d980cd00ee2e743f386e920ed2b462198431067e0e1417f47d7860a0e1c1ec46f981d20c1437c46fd81d60c141c382e68a371c44481883906962a7455389b1146e1ce421983b7086906f63fc8ad080df01bc0d780110a363d3c0678523222a02e42d981bd1db2185e14580888b6b03ac1c391248a3701bc6c6432182ee4452038cf391ab501be77b80cb0d9206bc00888dd06423d3c88a806f017206f42da880501f6012c01c803116ba1f3c1458a7d0336146c46a87d7062e1bf2037c321222a237406586c9019a16d407d804b00e601c4037851b11aa43a43b1451b835e11b400881770a3516d646e81af06424454236801101d63c54145861721b50c8646e80110d9600ac06586c9035e16d4190846f11aa335c4ec84a5145a3c546ad828b0ed6432266bc1af08de004407480cb19ae0f1c7c04cd7802243141808f44864323742da811b01961b240d78011064205d40bb8ef91e2a356c145827501060e1401c803119ae067488188d520aa0c5c3eb505580224154481834b02ae1a7c09d4321a0961b2c46e85b51e2a0a2c13a83851ab6032c36481f70236004401580b9033a440c46a90c5062e0c8417787d70062008a881d0ff11fe440c21886a7146229a4888510391fe1edc0ef50ff8dae41da0fbc0110056030477c8155034207dc4ff89dd13e1432614d90db21921a9c41c50c591aa004407486c920aa14f443e8157218a440c085451b890a1edc28d8c428dfb03ec402853d18921bf439247d796ba3c54139875d05561f5c13245b5835e0e1c2da50c592060d2c34f88509d4f03ec6244ad381d6185e13a8385120644941a28fa3145e409a2dacad321b5146e3f586fb20ed032e28d91151b1a0044065802b21fe1af428d81af062614241189115149e3bc40748407227e0442065c1af21fe232428d80110626431406a86172292032c08e8ea708de3c345138ae10a3a16d42d987af0cde22144b751498a36431406a90ff0076428428e86c70b6a16cc04382d10fca1a2a862c03b1dee06bc28d90ff11921af484a91150e221ecc8a490c50e69452687f87b30e2206bc28d88c90d7a425488a8ef9179e141439990c5a18a2a3a8a2c4071575424e0db9092a1ff3bdc00886cb0d8200ac87f851b035e0c4c77c9115051603a48a2811102ea02242828231218a291289fc1750a363be4008802b035e0c4c13c83d70112141489f9034a28f23d442b514593b2431651690db2096136477a87f12189450e10c80ad043d45061bf833ca27f1fc486d5111a192436a87fc51b212b06dc82588d69db3191c0cd46178076033c28e8bce8a37185c7a781af002205dc1898ef721b641dc26c8ef50fe2177c440815d022627644ed8971145a29b455c90330c1e208477e86770d7a1b0428d4e1f8f5e1ef484a46178022055407481af02ee0c4c77b90db20ee412c26c8ef50fe21acc2ef86171db200ac70f4ed9802206bc86d904b09b241dc35986ad1dee363418987f10bbe185c77a86cb22261ecc8888db89c3f04244ec8a2d14f236e230bc15501d22b441a48a1d0c2e3e7c0008138939f2d4c2d9493d8e2223fc76c49378c5e073a204c9370c5224c20d7c93d139e004477b90db2096136487f8409035e387c34580d50b6616fc816c6490bad) (q (ReplayFast.packedGroup 6 0x19d433b8e2718963ccc1e78dd88133025c00b8f6309b61acc35684d90bde17a4365803b199e33c426280f90a4e18e41d3827704ea0a6c1e14097802e3d8c26d86e90dea1ad435684d90bd243ac34f86dd002242c411187f9012e129c015809907221c4435f89fd14221aac203893b158a08c48198505005e273c07580df01b603840ae810b021e05d4180830911b22104503889722710e4600b90eb1ec6136c26c85e90d6a42c404b80990ff20f041c885230a2f371c3e143979e4a41e21c8c69f00220e5c1c843c1802e43ac7b184db09b217a435a90b1012e02641c886f701bd0e463568f9c81330044015806f0a62138c4d685dd0bae238c32490e71c25025e00b8f6309b61ab485086cb0e22005c8758f6309b61ad485887f90d5a13642f785e90d3e1b7403785310f6600ec6678685098a1e0c2938a9f14d240cc87c863901f2061c1c8408f873e0c040eb40178c2e145c38883c1002e01bc022801101d2055c0b9873901be446c3e984a5208e04e409a833f0d4a025c04c808f0f061e145a78b7b0dae1b7447a85dd053e437c3ff8873111a1f92352c0110e2201bc39c80df22361f4c0ab802b094e03a43eb86a48fa71afc3d582790fa51a9602284a5208e269409a86a515d602443c147d7802201bc39c80df02ae1afc01584a7008a03a43eb82790fa6411c4d28135012644f457647d382ae1afc01580e913b22a3c3e980ca8faf055c01584a7008a03a43d59047134a04d40498aed142626f23d5c02b13b22914065823102ea1414044473982ee30cc62680ca8c2f005c1e085170d7e37bc1c782750d660044037817309b6007430b8c33031e037c0644617805627ac4f387c713b608c45518c308a2f00441e0801701d2046c291851b0c2e145c1458f1504ea0e141cf83050e721eac4ec87188f57129482d82e70d4e1a843fb87830d921dee3d782bc8e7301bc04c868380de011400880e902ae05cc85b87188c2f0a2c3eb45178a4601bc08d80110056129c02280e9134a26ac4ec89cb2116032c0ba861687433b441d043c1802e1b2c1e090c91192428435690c90022135c1e8c15703b219343258f5d02ee2e7a1e0c01706770e3c8508def219d06ee09a81738bbe1a7c3d54109867e0d242454017802e01bc2988bf8802f3cf41e08017021205cc14d8517050a01bc2988011073e0e941d3830503762324821833b1ad106ee01d8ccf00de14c400886cf0b9a13147e680810b8e0f4431c8f330375145e01d8ccf00de14c400882770d661abc39084d709b613140108527010216fc7e683d11e66428c31c81bb8376145a1e8c177018a2ce20b9c011021201bc298815720ee004479e83c1021209e40b9800300de005c3d987110a6201141e184d709b6177c01083d120aa424c54a85cd11921af439a43d189b6008426b801102ae00ec18283d10d06141486280850c9a0762341c06f00221a0c5b780c51f011a0e00885df02ae09e401d8ccf00de011407485bf1f0617d44ec8739208e3fcc685417380de011479e8017021209e41418683018a1dec03781090a6200440ab817320ef099c5e341738022055c084806f1e7a0f0400b85310786135c26d85df0042016c0ce8f810a4e02040b990930a0a41da849c15703b212b41348bc69b0f0c041898d86a0ef135c0088157021209e41e0803b199e3cf43d98711060a16fc1e886390bea1ce27c0c03b098a02147c086ce9a17149c04081730c711ce64038721123a22ec35c88bd0d9e422439c43c380de09e4141803b0f661c4429886ad0dae1ba488984c50f061f9c0408a9d18a2373c4d883c30e711dee03780451e7a04241e082830f661c44298801101d21dec26b84db0bbe0084685839f01d21a8c68590548d4729dc35186a50f0541560ab80e913be27ac09c833f1e8e0c041214d0b81d2088c35189df1f051dee3d987110dae1ba43c187e7153e2c3c58689aa8d071ecc388806f0a622dec05087e713923e2c36389b1154a444c897878282130f0401d8ccf1e7a004483b852702120a6c137909304e5042601d8017010605d40088f3d078201bc298804520aa135c2ef877b0006342c062808f0d060e7c182815701d2042485bcc4d0269342e008806f0a62005c0ab8b2c8ef7004479e803b078241dc037853120aa135c00b80830a4e333c68580c502fe1a0c1cf83a7060a16fc3bd46a394ee250c35187828d0700ec00b808302fe01bc2988f3d20aa135c00883c120ee149c66782750e423f342df8f330c7206ec3418ce6a0ab1acc82a829f04e5342e0378531008a342c0504017878200ec79e87b300de14c4008801700f20b3c26286cf0d8e23243f38e712086192c31785d8802f0f0401d8ccf1e7a004400b829b20ee09bc139852721270e141cf83a5074e1acc182848d0b8e1dee0ab863907a301bc022801101d2135c2ef85ed037a0d243bd401781820f0401d8ccf1e7a01bc29880450022342c05080a30006005400b819d033e037483b807720aa136c26b802107a141de26286bb0d5e1b3c13a88c9070a260c1cf43d18bbe2f6483b85e70bda0f441d283a70c710f460b983d104e941de3d9871101d21b743c18a9f153a24944ee8fbf02ae3e0c09c839f100a0cfc17f50558f661acc37886e904e609d43f3839f08960d246ce4d0b878200ec79e87b30e2201bc2988045002203a44e589c91ffe) (ReplayFast.packedGroup 6 0x17601080bf1e462e5447a8a010cf6002402287bb0f66039c02e8721038e055c0fb839f04de11941418f330fce067c65c41f786923d9409c8fa50379071e01d80211e5e173c76d81191eca23244788d6880bb1b743d987110012039c13b8273070a0e7c1d282790506088c3fc83490fce0ba45878e5f1c82286c35585c50e5a2a540818f6e801300841b384e103ee27f400480290b9a244c36e805d1436287453b9029164e13b427784f10d661bd439787b30e2220fc79881c7205619ec3c188f505362b5c1a8c351090e3d0a41fc6dd01e200840e188d7017e26ec66a829b108a1e02397c6cf1ab60a2415e829f1b49017600480fb03ee27f43fc80f101ce008402e84791e121acc5934479860a2aca02ec1f713fa244c00485cd06ce00a407d87f909c203c40108b2709da1acc23c872f1e6201740e3c0f1038e06cc347815d0cee303a02ec05d1f351cbe3d980fb0ff203c407380210386235c05f883f153e29bc66a88490e5d26a61808a60907f0a6c38886dd0ff21e04425872f87a60ba223cc91306ce03ec07881f713fa002401486cf09da1ecc0108b270d6613bc38886dd0ff2138411184790e5e28444d49029153e26ec7b081b31e66235c798902b0f063e6c47a883e94270cfc7a1472f8f66008458b8b0b0fce2c8c16b909088f3244c3d9871103ee27f436e80090d9e0d9c01484e101e203ec010872f1646070c46b80b9017e26ec0668a6b0fce129478e84788e5f1ecc71f8e5f0e5e1f9c1688cf6922707dc0108256801307dc010800904ad0a1e85a854084af209c593400983ee27f444080fb0ff20d9c07e80f10dba00240ae8f7f0dba220418487f9067e32142a0905b03162ac4564881f109e23d42ec8641117a23e47e240098076039c00485d90c9a2ad2004c30904461c4435e817115622ae403189710012043a0fbc0f101f6039c2f987f9050e29ac536905b148e07dc184888102e20b9c35e8f8483ef07dc1b385f30dba03ec3fc85df01e20a1c5358a2d2066416c25284cd0bde00a427784ed0286050401085cd1226057433b868f181e301c7af85590172307406687e715d6095a489c0fb0ff203e407e80f101ce008446b8f331e462bb450942878bde0d9c01484ed03ee17cc36e80fb0ff2050c0a085df09c203e407e80f101ce00847b089bb11ae3ccc7918287153e429c5348a1311ea244c81b85cd0c721c8c5a64a1388c63d0c1c28a1305ce0c242e642879ec226ec79982870d122bb42318f4314270e9c31c826d16990a1e79987f9043208740ba8191031e03041828aed08c6284c1c2828695db23d44898b950c722bae38b8b4c9427000c00084631e860e1414d8f8d05cd19f605b852f05361e220fbc5f301e20d9c0a081f714d6050c2ef84e109da3d844dd867c940f063c7ae48118e261f2c19b875b11b617620fbc367099a0d9c0a080fb20b603e407e80f109da00a427885ef03ee3c1c408803b0e3a1c6c31c86410c9a022c04282cf01ca120410c481186ce03e407e80f101f612ec35c8811005217344008b4d20e5204640886210bb10d9e07d80fd01e2039c01d84c50d761ab435786b10d9e35cc1848a0714960504576836715d6284c5584aed8d96025c29785f30e220c2411186dd15d62ac455c84a500c625c433d8009200217640c88f330c820862575c8811041292e01d84c50d5a008426e4a13a0b635b2503c0fb0076131436786ad0d5e35cc36386bb0d96008426e80e701e203ec184887d02e22ac482d82e5067e0b9c1c28ab7152a03f40a085d90c9a022c13c8a071fb6284c42f846321ae228c0174a139132227c11390d6940f177c516871120ca17cc36e9037113e23d4243846293fb00847e1477b8ef61e124e7c7111495211e293822f0c711f5e37886f7a0962c9a373c7091d9a1faa352c7ff20dd1a7e3898fba89b31bc42f98f6309bd06ee0dd8f6309b217a400886cb0bba1f3c2eb451f8b6a0d143fc90f0872f3cec42341bb840201bc04b829d034a3cf40378011037627ac4f3888713b6028c14580c10d96148c77680ca837701bc022801101d2055c0dd42018d9601bc298851f072e43ac7b184d90bd2080434f43978a3e01bc04b81a5008a004407486cb005614c414e815702e61ce409a80df072e279c492846f11fe276c518843101960eec087469fa2760042341d1071e761b0481c451f9fb2025c008869f0a3e1a0c8758903068a1fe42da817321e11a0e04b869f0a3e1b2c03781a50d051a7e04b806f0dae1a8436e84d721d6177c1a1861787f242b228fc0110d9601bc29880970c2e43ac7b1890309b2136c0b991190bd21ab435988e30bae147c1534617802203ac0378531012e0d0c29186170c63055c4e6461793ce3e8c2a08f151e110f0607583f9068a1fe48789124872318c42eb4099952a277a04bc017002243ac7b184db0d6a025c04c8391094e00ac1e086bf0c2e27645228adf046214141e180df223616cc337868b118a23e44418964878705741e146178e221b7426385b1844643d21e1c1770216044c37380e706020d6462443c18022005c1c88099012e3d8c26c90eb0a46273c100c52300221a7c06080df02ee05741008f2516a616c2100c8830cf211cc3078201140a29d21c8c099002e3d8c26d86ad2141026604b80171ec613642f4806f002214c404c84e316a6175c711864b0c9a))) (q (q (ReplayFast.packedGroup 6 0xb240fc836d0bbe2f1414e8256923700a426c41f981e205740fc860c827f03fc07880fb02be03042708009004200ec0678ef902ba19dc49685df123607e430a8ab513fa071409f8cdd17ba0d147e14ab591023f0a48dc0ff01e23be40ae80fb0012039c01d819d13fa15a4184891b011628744b8811302ee37ba4fec92d0bbe033c77c867701fe03c40ae815f097613840048021005202fc14d8ab51436287453b90290c2a27f4441825715d61c443d9883895d723541444ab58bbe03c407d800901ce00847e18ab38bbe44942da84df0d66413a496c0cf1df219dc07f80f102ba03ec0af80c109c20024073803b137629ac516905b03f200a426c8345224a1fe4211811d0dba215a48dc5410fee0c2420e82e683f329d450280f112da07e40ba8f1681ff057c270800900420f4448d80cf1df206840ac86770c1a29ac823813706860d2c7c880ff024633745d9491b80420f44073800902be00ec16789eb01820694443892d104e279c7d184bb0e3e3a8c3f7891b1e421ffc1a18a4b955e36da48dc021001203040d2803b01ce0f4416789eb110e24b40af84bb09da209c75187ef0e3e095c014904714d6279c7d180670b8613841a58f610bea186c32c866512361f6c7ee80e514963cbc76d8a11114d292e7cd81d9053124b679184dd853a028a1e8c5df0bca3f0a167c1a5008a353c09a81571e5d057e004802100761b2c26286bb0d5a1ac436786d30d8e13740af87110ad2022c042827901820b3c79181a5053a028c6f789cb1392232476f90a704fe26c47c388230e6a3cbc35087f10f660f4452542cf807613143678569010a057c26e86cb001201bc06787b3038e0b3a2b4c5c318da045a167cef9015e06840ac8bb482bf00ec26286cf0d96039c010815f1e5e045c496415f89ba00ec2e184c50d9e1b2c00485d902ae186c311864d0c82192c0458ef7034a07540af8f5d175a15a41678cca8ad315a41678cac94df331c65885691955057e0ab815f17662eb45dc86790e4e362c5da44dd8076170c26286cf0d5a1b2c00480e7004203ec07885d90c9a022c26e8a111bdd137626e85f314c322041fa4a4b9d82033c07080db07da0a741a78aa70f1223d4379496d88da3dda496ca111e2d13a638e8b4c82a324a449685f480130544004803b0d9e13140148021002e095c7a98edb0b8a17d42748db282bf055c33b815e88b71ef43f6845a82a3005c004896d02a236ca4b6c96d002e039c010803b1e5e36ec508c6bd159a30fc7ed496d801200ec60f88491569244e03a82189093170c0b48103022d1d9e77d802f07fd005e3b38017001221240a8811715c505462e181509093005c60f476982ee2e6a3b3c0170b86002401d8edb183e040c0b48ab48e970d243fc8852823313b4864405d819e02e200bc01700ba04622e9c4ed012d04662768a4a802f0174388800901ce008401d85df0b8a04647978edb01e6088c3fb86bd09da005c33085cf022e17d40428f5d0a72150c7e98159039a3ecc0228acf033e2bcc48e89eb17762ed43b486aa82330174276803b0b8a177c02e8009002e432429785d902323392167c8c91bdd046607380210182037c0678155008a30cc0cf89eb13ce221c4ed80a3013e1a14001896c80bb01740e387b300120b3c08c81590cee174c60e42cf838e055c16741c78076121c0e386c709890b3e3d98c090b8607242ec864100521cba0e4c0292189046608c805d0012008401d8f2f1db603dc0c4808b010a09e416780d90052131435686b10b9e2c9c33085f503920864346891908d23d641b282a91e85072679990d30901046602e87b30012008401d816d0cd207242a981cd0052187c26286ad0d9e1b1c59381d9090e3cbc4f7811901160214105872f0ece1d2c6b747678f6618146ae874b9eca37ba397cc09183a15a45ff41c98cd21ecc05781b7010a021c0ac8677102a301c5988c1d0ada1d9c5fe405d8f660024010803b012e1eec0e3805d0e5e07240db81590cee30446048c1d182e156c34985c50bea2ccc48c80ad18521df45e5472f80ba00ec04b81c700421ecc3888f23182205b400480210f76397c33281cd0b8a17d401d81571e5e3b6c4f787f70d7a022c04282790912082c73388490cea181c42f901d117a3f047b7405d8076025c0e3800900421ecc02e84ef09e212ec3a584cd0e5e17b441f88d71e4632e46088157024a3cbc08c81171b3a359c045836506a63d9416291389093257c48c9018907f056433b8cdd18391d2e01087bb1cbe2c8c46b8159182d1cbe2e1809709760024010805d053600ec0e387b3164e17d433186591d121cbc35c874b11ae056433b8c1c8e971b743888f23161e32e45868783033e2a747998fbf10524062397c0970012008402e803b038e1ecc13482af0e963c8c396c157182111a61a98919112621ca02ec03b012e01740e3c709090d01762e1805d004202fc79180090f761ecc72f8cb91a6a067c210868509121cb448c846908ca0e941d38103038d1cb633a88c51cce39c432c8fb689133ccc10983678cea399a02ec021017e3c8c00480450f76025c3d9871101ce00ec36e84ef00ba2a7c54e8925159e121c5878e5f1a6a2c347df85c50bea1a1476d85cd0c520d9c0ab8488890f1f9c16882d7010d0d9e2e186dd00421eec3888b0f1cbe2c347df85f51db613a4331839f08c9) (ReplayFast.packedGroup 6 0x219442d887d09c21a2414b821506ee3baa152c7f701de0a921bbc5bf1f26182c2ea8c4914d61fdc0778f6520b60a961738f8712150a5e34481930cb219bc3858bbd10fa13840f981210b7e0c042ea860b096e29b45238f2f0fee208435e8a4c85270a6c05341f3902a081a0f1c677018a2de20c9c02903261c2c0f9806709ee078c12b8f95104e0ebc7b1829312f6264402a429380420a5c14982d701ca1fb429482111b121c4c04586b90ea2371c41488c318310a4e14987bd182d0a5e0ab81590422048476d838111450a4e6c487130d723eec42c865d11323d3434641e38e1607cc03384f703260a4c29887d703c61edc6d188f904b21fac743865d125e188434641e38e16019c298904b164e1bd435986ad0fae064c4c3899512f626440f18dfd1d0e306c74685590f661dcc725875d1a7e190c0568923198a08445e28c5b1b4e0f3c1be828e83c726444ca898700ce1c2c3b7877d12063a146fb8c171a7a0a940568cc1178a078c6d0821106fa32142258c5504ca0f3c19684008527303429989871322397c3d982931ec6055c0ac818915c50a4e6c48b270d6608a6294875a83e7064c385822909ee096c12f804904ae3f0c3c388a1130e26544bd899105262ddc6068bb51cc637a473288a506ee07cc15f890308f628f4533883711960f246b142938a622c546fb8e871702305c0f98903036e02e2114c1930e1608a440c884d04ae3d8c37382930ace0a5a149c293165d0a5e12b8f63075e3e542ad8093018a0a5c50b8879182e14a47b587ec8dcf08a440c884d04ae3d8c1d7819313221b9c14b8c168dcf159c373484d8d9e064c385853120961f5c59386b3109a368c4c38991096e225a58ac5670ede2e0a44bc75b0f662e042ad8e46909b096444b87eb0f6e23e45c08e870ab6315c72348198452064c337870b10fa13845b885310fae227c44c8381130e264430587f10dba29ac5388a2d109a1dbc3ba8d6b1d0a2c5458b88190d552dc61d782571ec6064c1148f9516e21b9e597815702b21b9a5b8c55b0126031425b8878942f081c0c48157176121e60428207195d08a65bb8c0d0452095c7ca83af1ec603140ab86e78312294a114c1930e1614cc4c88e5f0ae608a2299c7b71cbe1fac3f184b4852f095c7b1829382ae3b6a114c4b71c7d064e1498029032619d433b870b181a1b9c72f8979130a264c7328de90a6613dc25e84b71c7e15c45bb82d7052e246c7e1889302ae008402982650312022c1148120852f1c2c27b84bb096e00a47318c0d10f2055c7b18257176a240c14b4879897a1c2c76d889f190a0e046cc8a171ac50a5e60681571ec606cc593847d0d6621e414b87628a6700a4606804900ce095c7e1821f043a240c29946e78e1615bc2bd8e3f16ee106e25b806709ed0a4e0c9870b0ac6155c20d84f7052612dc72342938326155c20d829316e214c437387d696e31c2c27b82571ec6055c25b8c048dcf064c2ab870b083613dc33a89790dce14c43be8903096e0abc69546e7896e392a20dc1930ac6159433a86770092019c12b8fc3170214c44bc89930836240c5c142938e162ef42ab85630aca19d433b84f70dce12dc76d8e47130a264c7248de105260e041be88931ac2363c50bc3c91f42341a149c6751326155c2b18677113e3f0c3eb80530a62062414946e7896e2dc2149c2d7130a1f2c7ac8265177e3b6c4648bcb1c9231641e580791a01064e0148e5d032621f4270860b14d628b460a815d02ae3d8c48d82570a62285c0d88bf8832700a472e819309e2019c3738b7f0ace39ea0c9ce5d182a1c2c5de84f7096e39142ac855b1cf62dfc16b829307020df46cf8bc5197e2ff4298904b0fae064c1a48f2e97fb095c7ca802101ca080c09042939cba1c2c27b84b71c8a156c5bf85591cf60b5c76d8c15177a228c44f898512363f0c3eb8e7f02b2014c29882651fd6062404588c90525285e36e885110a6240c3fc8a16955f0d0c55746e78052397460a870b09ee012403382571f862dfc29886e7132625e46fa8e8103e6240c20d4bf9978a32fa5e5cdf70f9626144648dfa978b0cfc0ce812508f92eee32988e8973f1fc45cf4bb58f661f9c72f4b9f920621325a6c6d70dba3a8a59cc5df04ad2c362f98fc29617045c6784a4b8fee292a579c46d1df12bb61c2838720052ace37589be89b308a48a041f982da19a40ea411782be12ec00480e7004200ec09f8085010e05d408b856903f20f444248157100a136416789e713b6042c5598ab5904e3a8a559c1a51e460a7402d44d9807604fc04281170012057c04381f902ae212401083d10ad200a425d864d02d2170c05d80b91bde09a40cd829903721bc42fa84ed165e30342ad8c0483f300a4326811702d207e488a819b1bdd07e62b481170976246c07d87f903f2286c37e8dee83f300a40108a7709da27f47918903172a0a2a09fc009007603fc07d813f0ad2022c0fc8ee91102416c5588f9883f3246c0af413f827e03fc0af84bb001200a40fc80df09b200a407880fb01ce00844fe8f230dba240c1e085df1566137c50d86f514ee2c4c8158d5a8783240c36e87f9068a215c1e08ac514ee2e524fec5cd09d200844138fb9125b17bc12b436d8ff20d1437e8db683f304fc07f80f101f6057c03380c109c20024010803b0346057448d834509da039433b824b04b2)) (q (ReplayFast.packedGroup 6 0x19c27b81a883d7125410d4181832617cc07f870b03260c6c0c084f704be019c6d181eb137a1a2440288370c9a285475341eb8e16060427b825f1b46064c2f4806701fe0c6c161887d16a6175c48f864d043e12541c388290725060618d82c301fe064c43e84e10d9e12f42e385cd106e20a40f5837706560e4c1c384950bde13340c04393868a1fe4075912503162b245a6885283030e1420081811e561ae21c4c8b91e510dde26780fb00450cae1a2912d158e40a47b0431b858603fc0c9887d0f0e0c6c267863c86371fc407d8ee906120d1482d828715623fea161c0ff0326133c27081b3071203ac3fc82c3061222646428f3302920c6c2b48218863721f4337897b0c16118c535838522610b0e385819301fe0b0c27b806716a60caa161c193099e06cc1c4831b099a17bc1f0801f02860ddc414848101f21b3c0d986b907261c8c1614393872622d423143e1897a064c1dec4cf00450e261ac8a1e86ef03fc3858193099e00a418d84cd0bde0ddc01185cd0bde1334385814301f21b3c0d99115022e27f41de80dd0a5208bc42387b30fce14c427588b50912118a1bbc30501d606cc43e832b06ee3ccc4bd89910d120e2419f814908c60ef608b80f90d9e08bc42388b909d50e263fc82e503162b2442986dd00a90dde2e6868c865706cc15f821d0706228218dc5bf03250afe0d98dc8852f0c040de83228483189c31685f481ff03fc385829701fe3b6c03382410cee064c2678029057e17bc332865902b23eb45d942bf8326019c12080ff0e162ef4267802909c2403433b887d02b220b45388a750f8e281415f8175032a060c40a8b31181e03142ad80b90176301c0ce812308a202040fd8be907662f0215fc5bf1d6a17d423b888b010a3e3c28280271662303c25885670d7e1d4c60e42b78c36189c296424181fe1c2c120829789ee3b6a120c70b177a03fc0c48eb501e2064c2df824110fa13840338217010a199428285f5111613c4013828f8cea182c18d84ae8483062407f870b177a064c32c85bf1db613dc75a80f10bea222c0338f8f010906162fa888a82b70a742988c7482530994147832b045503fe3858bbd0326133c09487871132227c64283810706056c0c285bf0bea199432c84b701fe04840c4867702b23b7c5e840ff81fe339a0c2c193005204a43c388990e16227c6428bbd0b9e056c12f84cd07020964267887d09c203c42f785e9029204840c4816703e61fc433b860b14d629b45168a47030a13a431c81e312221f6a0f1c6bd202d061636e8b9f0386039429881e282b71c2c5de815b032a421a0adcfd11f422d6c45385bf1e8904a6385819310fa246c14b812902b6090433b8bbd099e008c75082b709ee06140338ce2856f12e408b424182b619dc09482971236064c431885b0e16133c43e86b9048222b415b88a70cca1c8c39085cf1f6633c215bc0ef056d0aee39a8e950e650ade18387f70e1e17b42f38f150e3e1af43d988c9103a2ac455b905b152a0b9c39a83bd0e6509065de84cf09ee019c6718f2f030b1b043fb80ef060e20845588ab720b61f1c1738fe91f0905f635d882082b704a444982971236064c42f886310ca216c3858bbd00520ddc4c289930836056c0be82410a620adc61081851b590ade15d88c9056e1d0c3a686b885772fbc6bf818582b20d0c0c242b7879a340c66d8bc1082605640c24241860e39ac6f58d65079a13e467c4185836e0abc7a1417d82b6246c270887d032600a43858bbd10b62194431885f052e04a41bb89851326106c07787f7044605f41a1824102b220b46078c2315ea29ac29887750ef2416c7c885e700c61aec35e8dc70d72234c78087170309090604a806705ae13dc3f385290f1d05f66cd8b5b1b5e14c404a88a70efa02b4684415b8326219448d829700521c2c5de885b10c6217c0948377130a264c20d815b0fee1f6c3ea847b048205f41a18b5b1b5e063c6bf8417082234248569142848312ec735417d918e22fc0be415b8682056c5ee417d82fa241c6118e0502b209047758a3f083231820becadb15ba0e244ba824117de0564775817d18810906120847502b20aec15f8bc916620f8415b44bb984236b474c8e0302b20d0c32a8241121a22a451d447b919236b41a18f5288373eac75082ff0976106c3ed88c91b5a3a6423d8e028977366c7368deb08f7104c1cf441b9d42106a1bbc1930e162ef426783771e5d106e2988cfe86ef0a5c48d819310be21940148377181e30745ee8c2306861dbc81787a886ef04a414b891b0326217c43e84e102b21fdc3058a6b14da416c52383771ee60c1c7c3881f1e662b2a1bbc7f70d7a2b3440d8495159504a614b891b0326217c431886510b61c2c014887d09c219d44518fe504b2097c1c0838301de13dc25d860b14d6411c75187eb0f6e30747338e931b520ddc0ac81290a6223fc84d821886ef30746b78159060e3baa14bc1930cb209140c9891b0cb219bc42f88650e162ef4267887d09c2265414b806709ee0ddc2e7868f0416084409083010c163cbc53587f701de416c17282e70686242a1bbc3770e16064c267829700ce13dc08b437783261c2c267841b052f064c32c866f0e162ef443e84e1052e0ddc0c480850a0a12dc1f8c3f11ee90dde07b868f0c42187c321873e852f064c32c8cdd132a064c337891b10be) (ReplayFast.packedGroup 6 0x3a8c2a5801d007a0f441a78535002228f44a4454b9d422a0229dc535159629d20c6c18d0ba21bac38f8b2915b61eb42a686eb0e3e2f9417d8b2915b61eb401489e307520eac2568ff91582300429d854b0a12138c0d281d519452b6e5f2835f13c61c7c1918ed118a63fd448a886119da21043628ad69583172c31c418d9da21bac38f8adb031a2c6412e82530daa3a8a381c66b1f51063656d8ed118a63fe47fa86eb0e3e0634255846f093a230c66c88851c1a3a8c38188a289571bac3e58b58831b3b4462986eb0e3e3a8401b84ab11d624543d286e3130a2b0443983ab05d623c40c68120895700dc56d81891da2314c7fc8ff50dd61c7c7508121063e3a8c46486eb0daa12ac38087a5122a11bc24e88851c192b6e7688ff50dd61c7c75186d30d8e2b6c50b834f00a608ea56dced10dd63a8c3638ff50e3e092c56b4acb8f420042561c7ed12290a4e3d2852f05252b067688b2506be0c6a55eced113692a2e00887091f7529d6381837694cf138411f8949002128fe4649043195928f676881a50e061b1c75b84e303aa329c26a8edc947714d427b4a179eb23c8250ad043198527f64a484ed0021278e7508805064626d214bca471f460c0414b81bd0d7a22043f88ec3119220724c9c71f1efa1eb2200c8d9080125d684b8eda924723d4113834b1dcd247e2f2834b2259244601b81a505163b844e9490d8a0a148c2718027095d242e253802b1285241e82580b8840314bc10048d38dba240c14e8ac2919723e43db811b0f09231e38487ea917f018403380ba915b03ac1fc9124915322940dd48a78dea0ae2452c65b0aa51f0e0608def0f8522863af876111da1b2244bc189010918fe3db8e730c7e34e200dc0e9003516ae1c7904c8b3316ac2cc809690f316742c5809690db16a42cb809690c7068c47f8471053a328464086e7058e093415c484d916e24d2414c30106260c245d3481f915624d2338c8bd118619c240cc54300dd117e389845e902b3a8409047d58a5e01ba3d4c8c10f471af441147878a2614ec38e8502890b11c40bb848518591df628e81168ef3260c1c28b108eeb022c10880868ee71fc455e471b80561c6a3b8c5ab0b3200423b7c0ef069204f23b5c16503791d6e0b781d48ea30d24174474395da11d2393c433085e0a6c7ea471b8d8212ca00dc4a70056006a38bc33f06863eaa387c8bd1182230c3e685230ce11c2e76886f28dcf0b1c25145918b2216a47dd4655868603bc525419380ce064a31ed02f1ab517ce01586c10fee12cc522905b158117563ff86b88b0b324c051457381d60b941748305070a00bc232456f805614ca2aec52f1515155e01d804b01f203f442344c3805a1ae4261802288f303ac23c45338d7e142411844f9900a37e2275c8d50d9213361458f04897b046c48187851e2a0a2c3b543998e362444468880d073222ea25dc0370d7a1ccc39b88c904f2065404144b992062e5223dc0451a9d11d638f894088c737bc04583f32099106e0c38f168833065401b8f16882f1fdc1f0c30901d60b9a1c9c4fd0aa50dde35686b110e10c6e75090071369071614d871f1d75064e07282c905ae1ea20c2cc2718122f0c39887608303060460e8557182106062b7900482b71adc275802281ff064c07f8181038a056c32c82450309056e0e2825f04b6054407f818102ae00a4385831b0cea056c6d188a306ee2ca43f58c1c8637071407f81810326061627885bf137a177430d8184838b064c38584f7038a133c58541c58e1615720a8c1c501fe060407481570e16064c267802910fa1384060806709ee0c6c0a882c9161600ec03b85050a520e4c337861314d629c48239011059e15fc298902e87270114074815710fa056c1c9819d034a32920adc6750fda1ef460e4151808a03a40ab887d02b619d43098a6b208e04e409a833f033a06940a88bc90136303a0a8c65904261a347a186210c3a217c497815082b703040ab887d07c2056c337897b1322184c3d48a710a6240442c28bc70ee2304a0adc157082e06945d78ba11766056c2ab8bad0e3e01e477044179e66086403b8b0a87c30114074815710fa06741c9c135208e29ac308431b9df207160c981c50e16019c27b84cf058507160c080ff10fa13844168a6b208e30cc07481570e16064c26780290172067409a8001038a0b0e25b8b0a838b29b44ed8a710f8e138427b84af0196019428289e2830303fc0c984cf005221f427081810cee05743098a710f8e0b0c18d83e10172071433b84170d260e4a20bc677017207140e180bb0d2611c41658bef070621b21f0c15d0cee1e8c1f0841915ee105c7ad910a8833264c4c8897903ce2fbc61181470386104c5ee44178cee2ccc60e8c110ab61964347852b18110f8633b83770cb21a3c4bd864307c2300c2b98b2c87c3159c3b78b36872730741bbcb310ace303a195c4a71eb50c6e16180ff0302057433b8029032603145968b31099a17bc298868f0d2625ec4c389910fb6190c59a8b330e4e2caa161c0ff0302057433b802903261c2c03384f7099a246c2f782c301ca096416482d7113e368c2e6868f183a303c5e485311e36387c7f142c383261c2c03385e90bde133427b80c101fe06040ae84e110fa19dc3098a71202200a416180f9022e141429488470b0e1ebc3de87b312221c6c7dd42c38e16)))) (q (q (ReplayFast.packedGroup 6 0x246a095c12b00c9005e76a803b0e12005a032c0290002412c0a8904b016600a400084e10f6601942b886770aca390425b86490d7e14b476591150c5a29143dd85d7208e03fc01b82bb0c0e39ba032c0290f6606e473380290002241c0328509030906e63d981f3037230740ac815d201906e6014904b000202ec05981f30ab61ecc15780bf035a06c40dc81b70f7603fc73d8e8f091237fc2438c2512aa110c40f8e90891306dc0d88c1d02ae3ed41a185551b51121e3d98e4d017e13846ff846f1346406445e88cf1272179c423833920123afa157d04b0052000405c41f38166156c8258029000202e4032d04b017e00a400084e10f661c4432f81f3055e1afc05d829b0666190c755852d036206dc27f8339148a30e42528a9310721cdc3ff82790106019451d43398d7e129c7ad8027804e12c2199c089010a09e42de90090e6d0abe00081858cbe07cc01d8a52816700a400087b3030a0ccc298904b055e02e405d83390a1202ca19ccb850052412c05c865f09c22dd42c38eab14be06c461c8b3302ae009c29984b68667061401480010f662dec5bc8ed50fc62b0c4c582d116fa2d2439884b716dd061601480010f6619dc19c853116f63b5456182d5030a094c12c82d116c22d3c14e8b4900761a1404183c504de06245ab8333073d0ce633b802900021ecc82591150f7602ec07f8185171a181c59942bb81723cbc0ce81b7068604da157d04b005200040a8c185017502ce01d8505022e02ca05fc151209602fc16141dd896e045a0c2c2cb1585054605f812b805214c40958531007600a400087b30a0a045c04281c716f6031401181890e5a3d8a095c4b70f66071c72040bf8d7a138428490830a12129c014800109c21ecc3888ebf119202fc298904b097602ec0158f5b053629145278a43094a101c536812b10723b8a095c4e112361f5c2ef8243102e184205fc0bf15860b2c12c825305aa3afc46488bd0a12129c014800109c21ecc38884bb1eb6290c52e858119ae1c4435e87b30e6e09e4062818f1aa6100c19c8f3a817f1c4435e85090f661cdc13c8ebf119200a40008b7b017e0a54062818f0192177452840bf80521ecc28484a700021384388904b017612ec14d8f5b148a12942ed87830dae1bda056c6bd11920aea050c4951339005e25b84868003005c29881850f6600a4270800109de028401d81170046134426780531ec602b414e8b131a6902b63d98185002e14c472f85e51c8200ec03380ad1a6a0b2407284891bda02fc04587750312055c0c040bf80ea37bc1338c51076a373a056c7b3030a005c2988e5f00ce0a6c34280ad050a0a0c132835303ba04ac60840ad807639040458cfb04e61cc43908e710c9a23bc4788e9a8143005c2708029030a000425b4073834a1372000c7b30a622c3c06086bf0a121604720807714b6297c52e8c511ffe30e44d882dd1eb612c4806800100063f2c34280a0802f2bd400b8505030a030427087b30e2200a482580731df201e401186770b0e296c8238151017e0a6c056883912363e440d08eab198d02fe82580bf04e605b435986f70cca048c0a04151855e42e405f827304de1eec0ac819d08aa1acc35b839f089a054409b834910e52bd600b8505018213843d98aa51d62161c33b8ef8932b22f467488d8830b0b5c5614017819a3be456180170cee1ecc28486bf094e030427087110b0e297c52e8c3913623d6c75f8737201a22f413c81590309005e8258995002e33c24cac9950a122b7601d811719fd26560668ac31df21ecc82589951f222c340d086771962393409186230d1d265682580290f66033456184e1132a240c72a80bf0cd62aa680f8938932b412c3d98b091df21c4414d80ad107232c454f81a1187240347ad8b0a83db055c60441dd8f66077416b80cd0a6200a46ce41dd8f662b0c0148d9d0a623be40ee8aa900ee0adc61d8eab1b5207b45ef41dda09600ec33b80231b52045c32180770d1e1a5461d865d0cb2197c7c88db51b42323c42281dd1b6226546c04ac38e121f9a498d04b161a3634378871f1e723bdc2a887a70f5a02ec38482d715852176364831d1ef10e266ac866510b621946248d83060e0b6c41a8dc107121ae2395c79f0b421cac3b88e0301be01d462381ed17e51cae6f28e0919de1cac3b0479f9fa616b400847038a5e16b40dd87cc83cb03544308d8310b2217445b8add1bf6178c09783430e06327a06ac8b7039e19743358e0303ca087445b8add039e199c335865d1c06079464f8df11262035470487931a36026c7ca41e5993e07945f940d5916e073c3338df10cba380c2b1866b193e24c456e80d5034a026c68d879f0bc52b7633181cf10bd25664ac8b6316ca255c5b3495992b2258c4ad8b8e92b32e144ac8b8895b72e2c4b18b9095970a740518fc70f092b0641385e294eb00dc540470581061684045454b88ea00dc75081891eba037c090808501060c0419185050a4609e436089491de200442708eca8a771c940a742558dca1b0c7514047808e008a0c6c18d04aa12fe019853a84ab3b443758ea3031a00cc13182551d42062406c8121010a0c8c36a84be8a77062414580d9010506363758ed11d46063415182ad0a96401c38f8ed11d421c1429d8011147b00dc26a80228a97063437582a30e3e3ce47688ff91d4226d462483a905f6) (q (ReplayFast.packedGroup 6 0x30c3d986270c6a187c31685d9017e012426a80dd0cee067c0e6868f198d03760c4808501ba09947878469069204842f283791b4102ce0618001018203140a8861f0c5a13f40598509218a00ec2ec889682a3031479980c1018622942a9866919cd02ce06280c1018600043d984fd1c3234b42718091007605446588207010901461e680c300021ecc7b1805104c602cc06281b306a215942a984fd017e34b40488cb086a30c2c36e80c30a5e00043d987110cea19ec5528a9d1d6212242be8b0516063efc86240b38616030c29780010f6602cc33a88f90cf6220c55284a51d622b7c2c1896511824312059cf63018600043d983510aa613f405f8e1909c602ca1a8c30b1ec6030c00087b30cc2199c334865b164e3a0c1a886e90ff213742688fa30a6619dc8068e7b1d26212c2b944dd9c5638ec71888450cee38e4799889f10624072131c0511ec60f3406187e30ada098c2a986610cce19a459383510d661ba43f3825b15ad098e2aa87e306163d8c061852f00021ecc27e8501017e16045b58a5b05ae09dc252905b0fce0e7c5ca82630ff223d44db84dc8adb0f3402885550fc63d8c0618001018a06cc2b2855309fa02fc68f8091194515961e680c50182030c32d82be8aab1f8c06184e30aaa030406284ff03663ccc452821c8aab138c3f1830b1ec6030c2688fa309fe22942a986610cce2c9c37485330fce19dc806815d0f7114ce1858f6303663a0c3fc84dc89ff030c27e81c689bb3ccc0d98f43067e15cc80644d189c61b74061852f00021ecc54e8a5d157e2e5467888f5017e03ec2c187f90c0619dc2fb885303663ccc50943cb860e0b8a028c30b0dba3d8c061852f00021ecc388829b0f062a7402882cb0fce1c0437d85e30cc2154c27e85010d7202fc3f783cb09c6071a1e5c6dd00021c445808aff1f7a1afc585405186161b743d980c30a5e1c4414d8783154a3ac454e83cd00020f2c5828b031f7e43142be858100a219bc33b80c1057d0f2e18586dd0f66030c297871105361e0c5528f8b153a3d8c1e68489014606741e544b78c0a1cba1e5c4b709c62a947588a9f14d21b74061852f00021ecc67880bf02be03ec2c184fd00f201dc3fc86030cee19d42fb855310a63ccc3308667067e315467e8df707962d1a25bcaa51d622a7436e80c30a5e00043d9871115e22bbc7df90c50b061814599448989c626c42bb803b01820c2c7b180c300021ecc38882bb201a33c4056815f01f613f418288a50aa635bc333883d106e3a244cc43cd818614bc00087b30e220b7463482b916260b2c1e68f6306161b744698903018e2a7c54e8e3b17222c7c58e90a71f7e138c15d8edb19e216d407d43cd834a12c46558b4309c615dc01d8087198e13f445242dd853a030c00087b305ba349c1e68903061606942588c7a879b0a7429787851a8e2a9433380c71f16154c18580730c6a13f40d2856d03aa32c216ec29d018614bc0008711079a1b744698903018e2a7457c8afb1a523efc27182dd1db50f363f1829d0186000418581a5079a135424484b18cd2075431a8552891331dc63885fd0bee31f44c88c78879b0c2c0d2829d018600047e186610aa618d427e81d5017e31ca185cf6316190b763f1829d018614bc3d982dd0dae1b7418785e3164e0f340ab80e9003a1e1454f8aa5124a3e2c4e6830b067e27421e6c8f51a76178c593815701d2007418589cb124a273419f83430e150c2e061852f0f661c447e5807301820aec18980ad0132090a16ec29d018614bc3d987110f062a7c55289dd1f160c2c48186f1061e178c69d82dd1f960c4c121430b853a1ecc061852f0e221e0c5538a37154a3e2c54f89dd214e1f8c000830b0bbe0f340638d290bfa17dc6a589911a890f3614e86f11f86178c010815701d2069416e8fcb0df2042c7688ad1078e043a185c29d0f66030c29787110f062a7c492830b0de20c3c7e185e30086055c0748393834a04d2187c4d50cc2154c27e8b0a86170a743d980c30a5e1c443c18a9f14d2000481b90c5018e34fc69886610725031e33389390c66154a061c0010f66004404b806f053a14c40b980c30dba234c4818a9f187229a481b856f018e05e41858d351a721f8c4bf89791a66180c69b430b920614c463482b916260b2c1638b7b19f6397c7398ded0576198c2048939079a233c738417980a61bd426d40c7800201bc2988097053a1ecc7128d2105960ae412887e6818700040b9806f0a62025c14e80110f661c4487586f1008a055c07481a509b604d402d801d13d6279c8238a77110e1a8c3c18785014a01cc036806b0d421b7c36c8901120a030406187d3135d030e06180c713b6042c08782bb02f20c2c1878a091fdd121e14d829d071e09da232c6670cd2119215dc0c505750b7614e8531014a01cc15dc0c1007626ba157c02b06121fdc460903483e72f4c54f41b9846a2c4a0c2c0ef0ea105463d981c716ea15dc726412b8076021a05fc5050a1202ce01d815f0045019614e8684802f063c10f40018e2204ac35f85090f6600a40328531002e061439b82791d7e390405980c5017e00042708151031e26bc14a91070192009401b89ad1f86179c816418589c2420a0a8c8c50256142435f8017016601940628531005213843d987110e6e0b741e68c511d9637b40c48a451e66304425288d302ae) (ReplayFast.packedGroup 6 0x1ddc0a5c6cf0ffe283c5f18840825f00d4061854f0d1e412c01d8ef9021b1ddc020c7f9018614bc48189af172a350c37e4035a09600d401d89e0806b049c4bf89911316265c01a80c30a9e1a3c000904b017e152436788050a7a171c02084c1021a06c409784d3095a052c45c8a488297263c4818cb51bce103c6e5412f8362007c8258001138631140a986b30fce0bac1508276821b0f440ab85f51809010640280c30a92153c8258001224e298c01185f505de270c35988ba806b000482580bf0fae1bc418585e71da221cc2ec86cf0a7a0c7417682eb0046055c2608be718160edc5f5402d80a2049c06185490a9e412c01a8eab0c8614b401d80410fae1bc418585e701e20434011802d0bb204b648786cf1116233c50782ed0a79043677c803b0bb21b3c3ff80230d72040c424816d010609a405b40f180a23be406185490a5a00ec000904b017e1ecc3888edb1f6a034c84489ae80830144061854f006a3aac2a48ef90c8614b4000904b017e1ecc38886dd00820f440788edb1f6a034c3f88881069240ea078c3d10076055c0868023020203c2086c15706920a1c2e380f18bea305a020c6dd00a23be4000904b017e049c061854f0a5e1ecc38881b1224e02dc14d8783153e2a7485389b10082177c06983c10eed034e25d8eda8083449c3fc89c30b4e1acc35a855701d60db45398f6507a60b9a01ac001209602fc09380c30a9e1ecc70c84e30c82034c347823f0d9e171c262803501e201047238c450bca17f40868e51120625ec72a4041806a007c2fa81b1029230243048e5112f6225472a8903008103c60f6830a81a7030c2a781270c821a3c82580010f662c1c58480d3007e172426286ad0dee03c41858c090c1239444c388651ca6364c4648717024a06dc65840f18e221b742fa87f11f7e22040d880f1157e052a069d04b0bb207642e187d71c8e179406941278186153c12286750fc6030c2a780010f6638c4271812d024e04bc0a881611d1105463f186750f6600047188127047e2e5c185412f8d9e04bc2ea41278cea1ecc3f180011c62138c06188c1024e192c748412f9d12119c49788b311321b3c35c412d8cea134c1314127910a23047478e91113223a447587d70de2217c40388b1115e219474986b911fe1b1c451847f21ae02d42304051818600043d980510fc619d40598e3101ba154c330826281bb19d43f180c300021ecc319861f09fa393486288c111d23a42059c65b0b262292028c0c301660144452817b0186229427f80c30cb6229430f868f09fa19bc29787b30e221afc284857d14be297461c89b10b7a1cdc13c877480a302cc02883cd0186000406e812f02a2154c330866903c211940e6850909c6385c6518e15025a17942fc839f0de2049c74d41cd800207343f38701188a13120e6c2d719cd05460a8817b89c613fa0a8c4ff018614043d987110d7e14241398279211d04be02880c300020b2c3f387010df61c1c09786610aa6187c316850104821ae44fb87fe825f000462284c50a12138c70d8e150bf2385a06ec0b300a201141e680c30f661c4428284fd0aa6186c31286290cc2199c33482b7025e05440f081cd05961f9c37d870702f62c9c4ce802103ee03742ec88f103120e3c6f7842483ef08fc74d88d9105620f40ab80e903ee0e7c4da41cd818619a4333804508ca3d0c1c2833f039a08fc0ab80e90272279c7d18a01073e3d9417041cd8f66073450d838f070a0e7c3fb83ca839b1af43888a950e6623245004151825e030c27e85530cd2199c33080b300a20f342f285fd0de23a6c7b480ef03c20374093c7f70cd2199c093412f818613f42a986690cce198428280b300a20f3429780010f6605447148ca90afa17940cf812f025a296c3788e9b1ed23ccc82d80dd0fee0b9469283070d09054606184fd0aa60adc33080b300a20f3400087b30cee3ccc0a881cd05961f9c3838e2d0c0e2fea0e6c6611bb619a465386670a5e348c2328f4301221a141c2839f067e3dc45b680ef14b601e482d8cf5078a0b820a8c3cd0cee3ccc06184fd0aa619a43338661016601442f285f90de23a6c7b480ef0fee0374093c4651e860e1419f82e920b62ac40f18a0081bb030c27e85530cce1984314861b05961f9c448876d133a23c42d540b380a2030c00087b301ba02cc0a885530cc219a40e68e2b1956049c5ff41cd8186037405981510aa61ecc4528661039a098e73d85ff183907363d986050bee305a0a8c051079a030c00087b30c4e187c31684fd1c320734271835102a2098a1a8c0c10076131404286cf0bb206220a8c66f00021ecc06184fd1c32138c280829b0a5e1c442c18a5b14be3024252827f02ae18243c18edb0d42078c2d540b381ba01441e680c30a5e00043d980b302a2189c30f84fd0a022dd4696848704ee0e7c1c280ef039a3ccc6f183510cde084410585831812313c6588a5b024a0f1c24f43519c32098e25b8e4c839b19dc3478e4c82a30f3402880c30f6622942a9866902a219dc0cf8cc682a319a433386610c52186c7998eaf08ca3d0c80e837d073e0e3c1b888f10de23a6a06ec051079a030c00087b30a0a1424862803b2226057c35686b10d8e1b4c0a888a50aa6186c31286610cd217645938a6f0092067c06e41518a12000488986d30d8e1ac4356850502be00ec8628051079a))) (q (q (ReplayFast.packedGroup 6 0x2dc2e2820d035a17d431c911f10ca0d7c4cd8103119e234484484ba8003010400b824b04a21f9c01684e30132190402880c30dea014c593866100021ecc11982ab0d1e154c31684fd1b260d445ba820b196204946044041813219bc0168051002e092c12887e7018614bc3d9871106161b74056829b0f062a9454e8eb10b0612243d98051018614bc04c866f06161b7438880ad05361e0c5528eb10b06030400b86f500a62c9c330802d09c6190434782b50076449c0208eac815b00b427180170dea014c593823b02860d8c16e81a8813300b402880c3002e1bd40298b270cc2092c12887e70a5e1ecc04c80b5015a030405780b10b06331c6a0823b14b61294069830b025e0d8a069c7b300a2030c29780b5015a03042c18a5d1362296c82d801700a61bd412582510fce2c9c330802d013202c411d833f09c61c445cb823f007e3cbc35e87f701de0ba439b838515a902b63d980c3002e092c12887e700a61bd45938051005a198404c80ad09c6177c29784c10046034c18591271d5a050c1e082b50475034e00b8053005a138c3d980c3049609443f386f5164e01443308099016a00d43888b97107e08fc7da80d32112338a05ac7b3002e092c12887e7005a15dc3028b33005a19dc3d980c3002e092c12887e700a61bd459380510cc2026477c40ad9c9a1814604409989c6154c27e8e4d0aee2dd409f8cf0806b030c00b86f500a62c9c33081270aa602cc06e402d80a2030c00b86f500a62c9c330824b04a21f9c00087b31c3200d47c7802c80a3005c0298001017d00d600b824b04a21f9c00087b31c3200d406186f500a62c9c33084fd0aa601447da8099224d00d606180170dea014c593866109fa154c01a86430a59014606180170dea014c5938661049609443f380010f66386427e85530a5e1c44028866f1d56190c2be8ef90a5a296c52e803b094a416c4d880d301320c2c0d880411e6602b2028c0c3002e1bd40298b270cc2092c12887e700021ecc70c84fd0aa61c4401a8e310a4e00ec33b80231df2171402885f501323b6c7d980d3121e422424a88d1203902660ab8bfe80a33be401a803b06163ab402082be805b00043d987e30cea38c200bc0c300a2412c2a78549024e00b401a80f10132043405780b5002e00bc07e8494802f030c05a80af006a049c2a4854f209604b400b80fd81fa149c5854017818602bc00b40fd8076412c58589890076412c0c380810246008c13780fd073504b6057803b0a92153c82581b70386070433b815d07a22c2c5988bef0a4e008c0f7812d17350436078800100a200b401a8099209602fc09380c30a92153c29787b30e22043406080b11df219dc2c18b0b14b62974532852700ee01e425289b1140a26540a881530805057e2f387d682a733c42e1839a82a3057433b80c30a5e11ac01781ff03422f24185812f88522e52086c0f100a200b401a803b0132412c09380c30a9e03dc33b8b0b021a33c44c4816907ce413435987210dee1714423410d81ee05740f340f7831e07aa056c0c30a5e1ecc38886dd0ff22e543c188f512060a6c5098572813303c4028802d006a000482580bf024e030c29787b3007602641859127060a02b407b810d03620104835410d8cee05743b440f781823be433b815d02ee160c08989dd14bd02b600080bf0f6602b477c80770cee071c72640ada24e00ec0008cf102be03e4293819b021902660788051005a00d401d80c30a92153c82587b30e22055c585852701ee3be4056817502fe020404c85c70c7233c43908849075609d2056c051005a00d401d904b01e2055c585852701ee3be405680010f6604bc599857717fd04be028802d006a00ec77c80830506412c3bb8cf101e22c2c29381270186153c09740ad80a2412c01680f1006a00ec0ab8b0b0a4e03dc77c81270186153c3d980ad010633fc3bb8283183a04be3f387010df61c1c37b81d90b86087c2fa8981131a1ffc507814b05da2102056d04b02ae2c2c29383d1007615242a7802302fe04b204cc313015a0264089412d982a16fc2b4884909a617d4096863881ef055c33b81771736008c0b4819a81e3014401680350002412c05f87b30e223b6c35e80f101ee232439990891f6903de0ca904b201a0f4401a80011db602fc09387b30e223ed407b86dd110238f43a5802f158a2afc54a82971e8103de0618035007e412c2a4854f0fae179c67889891bde03cc0588bd913c903c607b8eeb01e103de028802d006a000476d86bd007e412c05f87b30e22232439990891f2d03c6028802d0186049c24a80350a92153c01f8cff01ee03cc2e7914313c900d627186bf0002412c05f80c30a5e1ecc38880350ade290c52e8581018203c4555833281e3000482580bf09c61ecc061852f0ade290c52e8581018215f433b8a4f080e291425281750eee032c25c830a806b138c000904b017e00d470b867711bd00d627186bf094e000482580bf018615243d987110a5a194401b8fb5006a020c13c8737151e2a4c61c833906161b742d8403589c6000482580bf018614bc3d980c10b02403452f8c39067100b60008051209602fc061852f0f6619bc01686bf09c641f42be402d8c8200b406180510a9e1a3c02880f111bd00b606180510a9e1a3c0168035025e1f5c0ec80511df20c2c3788127005a262c4c8897f2096) (ReplayFast.packedGroup 6 0x315c02ac05511fe1edc2988e7280ab209c02a40f1904e095c26d85df01fd02d605a80ac81c7138477b40d7905e1ae205eced115a102d605e813f017a0b3416880f1016a1ec414088c51c1222ac477861b126902f607880b500021ec409780e3025a19ac3338151053a035c05e415182a20b4c16a842118f5054668c8c6f1a2a0b5c05e8093169504b6097815101e1038e09780f1016a000423880e3025a0546426880b126904b6238846b081218a4335865d0cce086c05e829d028625844ad80d318fe04b463e4143817a2d4463c80931a6504be05a80f105920b1c16587b102862d940978151031e054c42689351b7e22d482741538cd6197464d81e91bfd05464628e091156194c477412f828633ac62180c902a2213409783bf1b7d0546335865d0cce326c10d81a30171050e238846f024a04bc335865d043504be42689351156100a078c8ff016a1ec4078812f05920b1c16282cb1c160494044412f81e223fc05a80010f6204bc0a18089024a3b3c14e8d4705aa34720a1c8ff016a1ec416882cd1c1604fe2378280825f035c16b829d1a8d04b65dd8830824b11c4237818e821b16ec01485b681e302d400080f1053a035c07ec29b1d9d03c647f80b500021ec40788d4705aa168c68e8d4512c2256c6a58d4d04ba0964451883081e323fc05a80010f620b2c07e859d01e2162c2ce8011185217fc28e8b531d0d03f647f82c7016a1ec41658e0b08de141408682c70f620b2c7058e9312b60b2407e410d91fe02d43d882cb058e382c749895b1d3e110c282852f0f0a2a744d88c8b106103f63d88e9f000216e427084ed021a1afc8418ce081e334a41658e3a81bb1a5430d8692818735dc0618e0712963802061c947128a37fa05fc66b039d02d60568b5d04ba0a7447f80bf0186030407884b501ba0494096846f016a03f409f412d85223c540868126824b14c431f40fd8b723c5412c8da30249037625a80f1017e23fc5ae829d01ba19a4431812d01fa04fc05a84911c162574702412d81e22d7406e866910c6030c06080bf15b1049e3648f6c81fb03c45ae80dd0cd2218c06180c1017e03f4248821c81fb0374314861b01e223fc5ae829d01fa23b44618d4d058e384207ecf15052212d436488310eb9037606184b501e2030405f88ff16ba0a741488f15024e0374096812f0eba03f4471846f016a20c409f40b5896a03c405f88ff16ba0a7405a82c71a8a25746a340b588de12d407880bf11fe02d44ae8e0a827f383c1638d4a81fb097412c889b10fe03f2097c25d04b21b243aa889b10fe0a32096c0290b7503760608f150aa62f6c28c86330c3e228406e412796ba0a7447f80bf01e23c54092c73d021b097412c8885114603f674e8e971a96258c1638e0e81e30a4478a80f10cce269c49a40f181e224d445b8bda81e303c416582c70812030c06080bf1e2a2d7430d862501fa14c42dc86f113ae13b207ec6630cd6257c43080fd0207325c65b8963197103f65ae81a508f903c61488f2c818702fc5ae82911e2a3cb414e88ff0186102416482c70596256445589350cd603c4238846f04360fcc13a40f1967e034e0d2830a8187030c16482c705962b6c5b440c39a8a2d5416b82d31a8e258c68e40bf91fe2d7414e82911e2a02fc06180f10d92034c5aa82d70ebe351c3db85a481a70a4478a82c905962e443af87b701a503c612e8259114622145c982c91a9502fe1488f150cba24d405f862f115609c4165875d0ec21b248548d88818703041488b5d04ba096c6ad8bdb058e0b2c06180dd0a3214a429184f7115103763b083f30111034e2c5859d0375030e47f846f1c161edc061865f17b6148c044816f03a2081a061c8ff08de382c3db8f1510c6328434380931be6162c3b088a111622f6a05fc8b7226502d61488f1516ba11bc05f8c9913e611bc5ae8f15052202fc64c80b5015902fe12e825b04b2094c0d280bf1efa23fc7028409061502fe0d28d1704e2026c2148deb1c0a199c45b80b7839e0c2a05ac46f11fe3814204866b126a075445b88b3016335e46de40ad8e3e092c12c825b015902be3de849d04c20dec3f68da8815b0974376403588da3ce47be82a3018a072c02f803480b314bc4138f1a80a322ac47780418c36073a00bc001002e014c541403589362cfa00bc0170472000412b81430e3e0d741b487f9067e00d435f84e3004629442de80591f3500d600080170472095c0a18cf0802f005c0228239067e000412b85df006a0d5c1b280ef0ff21c7c020854d00a23d241c2844d074e10dc1748a1d1f3e04f409c819f04e60264344815714ad0266489821c80a3000438f80350dde094412587ed0f4a113c4e0404180021c7c377824d04920944127824b13261e9c3f68226806b00d40d282390002095c2ef8045067e1bbc38f827705ea0bcc75180231dba33c435d802501d2142409e905d13d500d611c800104ae177c19f86ef049a0924128824f08f60dbc4f5886b10de2a5438f8ea3132609cc3d282770d7600a413c87af070a02fc85686a70e6d00b62848b0a802f08e400086ef0e3a18b431382570a8e17d443787ac8003030c00b80530dea2c9c3308041000208ec016855305ba09041b2402d802e014c37a8001047601040618b270cc200d412582510fce00b427180990c821a3c02887b30e22152401d8ef90046)) (q (ReplayFast.packedGroup 6 0x2d4016805501361c043f580bf8f2a356a021c4db09ae004437080430bbe069405f409b8a121fb401d84ef0e02131202ac02d016a015403c809b0fda1c2438089b900221b8426284e302ae2fda04dc0b5005a015403c88270136136c26b80110dc2010c2ef81a5017e2ca406c812d02070d0c3fb8616817f03a447d834b027a279c73a8fa3159222b4428887f20e1026e05a802d00aa01e4389882709c2036408180bf05321ae443f880d113223ec72c8e430f26073c697866b013632ca05fc10309c2036405a802d00aa01e43898827027e02fc4418106817f0d1447d80b5005a015403c882701e23d8c35c81a506de20046cb80bf190d04fe413887f1132041e1a288fb1cb2365435c836f1166178c2f781ce8207138406c80b5005a015403c86c91b1221fc0818345113236541b78f630cea2ce41f841038d9221fc01687490d6223ec05a805500f21f2408180f1113600841be83811891040e3898e591cae1e4c08140d9816a00b402a80790e261f2441380d911ea041c35886cd0d92362409f817b0bbe19d444283f082f7137c379816180920d3a09fc30b068603bc5258a1b0f8e3dd2083c0b5005a015403c88270e26410435c87ef061603bc1a180b5005a015403c88270e26036447a87ad053606943d783f905d2286c7d19011145e10ac238846f129e1f0c2c340d98616069405a802d00aa01e4389882701b21eb414d8077020e41041fc8168820f02d4016805500f2209c38980d900ee0c2c0d28cb50e9a1d2472d88c3020e197c33a8e4e820f069465a8ddf03a903663c980d90e9a3cb2081c8c3072d0366493830b0e26209c82083430d720c2c0d28869066a321a03cc001118e06ea02ac02d016a015400087eb11fe0a7412886c30dd20ae46988667081207d435c88071269015602a802d0f2201e447d887f1132396203cc02d0f2a1e2c4138055016a0c2c6ad80170fda098438087071e420d0c1b588851b29015601680b500aa209c3c8878b0f2a01e447d807680f3209c01680b500ee01e43f68d5a80f31c0414c8375068a365a03bc7ff16521ae438087ec80ab00b405a80010fd623fc14e86c904a21ba415c8d310cce10240fa85d4805b015433a802c80b30df41b94055848a197432d8054805b02d402c807700f237bc06c802d010e022c072818e805b007408187bd005a3932081c0371e2a0af45ed8f091fb21aec1c286711305036605a825f0062021c045805f01b2019c09284a31bd602be2988aac80f301dc02c80790f7a1edc09f82bd05162f6c3648761116e412203cc05900ee01e423780b51c9a37fc24e84a10412083c1bf8cc718ba06046b781a5020e403203cc079016e1ef4733855b1c9901e65c28b790ab22dca03bc05900ee1ef403c80af016f0af41458bdb0d921d8404488b10ca623b2057c07900ee1ef402c8dc70a2e1d840448471018a0fec5b1407980ee1ef402c80791b120af203cc0770f6e1ef401480790ad602bc71b87a11ab502be05a894d128a24fc6ee8e331c6a0e0c251849d04120fa465484231b8901e6014805909c6385a03bc07911f63a4c06387a100ed01e60578001025e199c0fa8078815f01dc3cd807980b201e40bd8bda80f3393428481c90076230474888eb08c501de02c8e4d1a8207146ad88c5039223ac748405980b23ae403b867500f202bc3d086670f2e09dc45b8161016d02be03c867500ee016475c8e9311f61bac6c8807900b23ae433a88fb020601dc3cd80af02f70c2c0b0c1a5198e19a43ad40af816a2f6c826846f015e37fa081c427083e331c6e986690eb60c2a03cc67500ee016403c81030f4223ec3de8eb9005238dc271852882071ef46ad407980ee1bac3de87130cea016475c852f0a9a00a418581a5165201e408185790b0a272c8538655025b138c8954103834a38dc65482b30eb638d46e2875507f23c8203cc7bd06162ca401487130f42221403c84e31926349203cd12b1b120d0c789876480ef016475c84fd0aa6199c33a812e80b304b402c87b70a620d9a02cc055025a01643de871302061bac4908f1b0f4e01dc03c81611b9a061c430817b1b36107465b41879e4e257c73489511cd6193c476875507ee1ae47908d6510d20b6c6cd417b8dd61c4c7938dcd10b2218435c8d9b0eb21d542058e6b1bd6230c1c186e704122de414a8aed05fd05863de88f50af6258c2ba80d30146272c4438c39146610cc594833f06160d0c895871b164901e609680590f7a1c4c08186eb00aa3c6c03b88f5124e0c2c1c281a50eb63c9c65b816912ae3c843aa8cbc80ef249c49086eb0f7a1c4c47a85630ace0c2c0d28bdb070a1d6c5a08f270a5601e403b8c6b185e05847ec8169868603bc3fb89c70869058647683d71995054e0d286eb0e2602d46ea8e331992019c0ea81cb041205b47008aed08de3c8436183188207016408187bd17b5040e02c8055025a22dc0e7866b0cc62b040d2834b0206158c2f28cbe820702d465b81031912255c1bd849d07d232f20a8ced105f603ec17f4059825a0d9c096867500b20c2c7b1888301e23a3a02cc055025a016433a8d410f32209c05a81a5198e19ac0ea86370c4618d40b7816d039e374c0a8852d15da3c8476884c305fe28841af86d30d8e012413241519ba63c9c1fc88851da20bfc4308e8e827f1ef4413869e825f23fc3db8e92825b) (ReplayFast.packedGroup 6 0x1c3c56f8968816701dc02a88ff01660a7401b801d06163f0c022807901d2177c0ab909d146102ce01685231499026e0ba80ca80f33e142184055805a148c0678055051604aa02ac02d0a86015203bc02d0a4611c4237851680ab00b402a8d8d1d8901660aa817717ea2ea45cc866b02ce048a02ac02d0a461444185802d019e1f5c7c885e7120e048c31b8623137a1cfa021c037135d00b601680b50cea010c297806f00aa1ef402c8ed700ee03740ac8c1c80ef0154000802d008614bc77c8f3919ad016605a802d008614bc02a805900f2037403b845b061501e601680430a5e0154000912880ef00b4021852f00de1c2413080550f7a19d405a847101ba128c6ff4059800201dc0374055805a010c297806f00aa016403bc0ff0bbe3e5202cc055005a19d403b8079013602fc0598f4f167239f433180588167179473e8663126e17d204dc09b00aa01dc3c9802d008614bc0378709016622fc27b40b38136015403b878d0e26362401686b910ce1f5a03bc05500ee00b4021852f00aa02cc3758e208167010c2978675005a23ec74b80dd1f2a19643468f8f0c3a191c72c85f518ce04fc27d81630cae14dc0d389f914b1026e02a8713008614bc04d88271f75026e04d865d0489026e03c80550e26010c297802d1c3a026c3318f94813719d402a802d00b3073c45b805880f3015403bc88511062ca202ac02d008614bc33a80b511fe1edc03c807701361bc43eb8f91018e24d4310868d0166221402a40c7805a010c3db80b50a5e01e403b809b1f2219d4122812e813723fc44184091d3901de0168043209602d4297807900de19d407f85df07a21f5c2048da3025e0df406e8fce80870364021809b018e00b4825855101e201da06cc0430136031c33a802d0812045403b80d91d2d045605a9121008610243db80c70cea00b40978e7301b319042a7868c808700b4021409b805a220c021cf91048a00b404d87ff0de2010c2a8800114f9015600080d9025d010e0168f910de2031c04d8675016a01bc73684e10086015406cc1f51e4d031e04d802d0cea02d447f88fb1dee3e44270824500860154594409b805a412c33a8885013623fc47d855101e23e4406c409b910a00b4825867501360c2c7c883d1018e00a407f80d9848a39a2063c02d1f221f5c37888850cea02d477b82450166217c890812e81671edc00080b51d2e3a3c43381f521b21faa04dc8850cea00b444c80770a9e154420482451d2d01de33a8e69017e39da02cc11d1ba901563de87ed1c6200a473340438ffe19d401487091cce14d43de87b70e2500b601680b50086016402a87ed0fd61d4c3a08ea880ab00b402c804300aa0c2c37880b508b20944130870701361e2c790834306d601da04dc02d00b2010c27e809b00aa0c2c0d280b511fe0a7425882b91901026e409879080ef0154185805900863ae40d286f1005a02d433a8c8d1b5612c4442878b00ed016602a830b0de200b405a804308b201e402c871f1e421eb403b8343055a026c130870715160dac0ab888517c1026e02a830b0de200b405a804308b201e438f8f2106863a8c3f787ed0136135c2ef8616813702d401687ed00aa0c2c378804308b201e438f8f2106863a8c03b8675110a026c7e180f10bda21ac7c78daa813701244664059816a00b402a804300f21e4c37884591d46219c02c84d680ab00b405a804308b2026c4138ea300aa1e4c45981cf10f6016638487ed1f4d015604d88270e3e02cc3d682ad008623ec0638055069623ec33a88831b5e016474b40c7904e178c2f786e11f1e0362059c02d016a010c22c809b104e3a8c38f88fb09fa3ae4014854d0f2a02cc7b18675110638dc74b84e31132149c01d815a816723ec0d2834b066a32441b7829910fe33443838114813723ec021802d016a00043f5829d00f2031c3a782510e0e3ae415c8d4b1a8a254c6a64055834a23ec7c7817b0bca19646624043816a02cc14d802d00aa026c02188c70e26209c0148709025a0c2c0d282ad02a6177c1e883af0042012427b8d89225635cc1a180ef07f20ba450e8fa31f3e28bc4e6842b02b2055c23781291dd642120a9c12d016a00b402188c700aa026c0598b29110a0c2c0d286750f2600a427080ff030233247348e7d0ab617b45c3875b02a506060bd80dd034a00b438480b5118e04fc65d8b290ab62d140338213042213dc64e912b08de104420987f71b8e42b478583d082f7197c346862303a904fe73b8cd10ab6082c5c9412d816a00b402188c701661e4c14d802900aa23ec44180d9025a0694022891f069617945628ac701fe221c7cf8e770016156c04e412d904e178c2f7824481b3220c33a80291d2e03fc07885e51ec502fe32e868d0c42073a059c0b5005a015404d8d5a808702d40168055013602cc47d8043017e1fac14e80c704a21c1c15c88831a9502fe059802d00aa02d404d80bf008700b405a8079104e010a059c0d9016a00b402a809b0de20c2c059807909ae2ca482085df020502ce05a802d00aa026c36584e3061601140d2812d0616069405a802d00aa026c14580d90cea04fc7e18661016632a40fc8022816702cc34687130c8a1d8a09fc049010e022c4db8211040632a2096c30b003a00dc074867507a2055c083c60d1fee04d206cc055016a00b404d8d890d9203642ee801081b3))))) (q (q (q (ReplayFast.packedGroup 6 0xc2c0d2829d017e01043d888ff0f0a2b2c54f8aa5153a2a9c06089251f1626c451b80a7002601541e882cf026a055c01b4055804a0c2c34b805111fe010400e80210882441c4d7834320ad014602087b111fe230403b846f00a2129456f805480a302cc03b80410d7a23fc0168059127a01444e7829b053a138429780cf01760074220808715261414759851c816701dc23780410f6223fc46086bd04f2271454a8ae500a901de6f78059008200b403b893d05360a740678ece80ef010446087b111fe2a7425289b115be322c282804300a9016635080410e22419c02c8ab704f22a548324059808223043d888ff219a22148338505148e010c570896680ab22144b3405191fe24f44e7829d0fa9010e0168471024a4082012c041005a23ec028846b08e211bc09280250dba1024388804300aa01dc01d8059094e1afc43f87f111820fd440d8ab100c63cec57e407781be26ba02cc0b30e221b7400f803b094e1afc8838def04461fe407586ab14363c0a02ac043004a1b74028812508de11ac020840d0816016454f90a714d21dcc02a801f220e37bc3fc80eb1e050156028802d08e2037c23789ae804b0144238812508de01540598025006e0cbc42181210ff22bb485e8883214a04a2012c05108de0154059812508e2010401680df08ea1c7c4d78def140e1fe47cd802501121afc50d850520b90156028846f0e860152021c02d00a211c406f846f00850156020802d00a211c423788c10d7a037c23a89af130600da028c041005a02d402a805110fe1fc446086bd00ee03f414d81c51e921c7c475838504e609e4091831301aa0c1c250854a81ab23ec70880d51c19048e40e90311e1903f6020805500a201dc07e8345069603ec091819d034604b4460887f016a226423a88eb062638348578d74825b00b406f80b5006e29d40c483151086127410a4123808223ec02a805110fe1fc403b80fd067e0d2c1a2812301f61af4460802d08620e147a38301103a291c5708969113219e42a5805110fe010402a807708ea0e1402088c111d6383426c8b1082471af44608a99146103f6020805500a201dc35e88c10fe221fc85f887f02510366180831314e901de14e807680a3015447d80411106048c4028051025a0a743d880d900b2069425280fb15be3f248834051900a23ec05a833f069602cc75380fb01ba231424e82ff01fa383c0288e0c825b048c441805511f6010401680b502522b245168a3715be1c9c0ce81a3034a037c06e8475118a12744b4866f043904a647d812c8247220c02a88fb00820d140918129025b214448f85df158104a657687f9068a2afc5648fa3146e4494171872701ce03ac18081a314e9048e3fc834511f60a7436e81f300b1045606f821e81fb20cc0f28e1081bb201418b834d1d4d036647d829d00b22a9c51b843315a20d2c07d405591f6010402a8385209603641a287f9023a0e1c82786dd1bde1acc137829b00b22a7c53488570bbe2c9a06cc02d019e23ec02080d910fe1fc446086bd01ba206a03bc8c110fe23ec3d8807700b103765238ae11d9e3ce43d8896681b3015401680cf11f6010406c834b0a86241c767819d053610cc7d8891e81b320141c288fb016a03ec17f89b5069a0c7408e88c5093a102441e8e1080ab00b4067804100aa28cc53b8ecf05363ce402cc6dd1279015601680cf01fa23ec2168431067e0d2c1a2819d1e9e287a020c0d9008200b4067805900aa23ec29180b500e20a2c6ad8f15055602dc09580870f5e1f6400f8039006200dc56980dd10fe1fc446183130d82111a06ec8051dfe31246c6872481b3010402c8055005a148c2b08dc700e23c545698fd880833e14020407783a6259a020c05500ee0cfc1a58345008243f4069c6b7128102ce1a2834b100a4402020c0550082102403b834506960cfc08d805911f602d405988051d4e0c5c24e8d1d057208dc53e40b380aa016408d8077067e0d2c1a2804101661b7447d802d0a4603643e380d31646080480684a70d8200ac76940d991f628cc56284311746067484040d394ee1dea059c6bb0d5a1ac43648ea7060241a403cc5df0bc5010602a8077068a00b43e68949008101de016852300f202cc38987cd00ee02dc4a040b380f2016402a88fb023610b451890a7005a148c05a84090516356c78a8087057200dc1268233115a361424e894080f3016402a88fb023610b45198887005a148c06080df0346028c38180790812218c5ed82bd039605bc0e886ad0bde178a03cc02d0182016402a88fb023610b4519888701be068c05187030a5e01dc020c71300aa00b42918bdb051625041d582bd114201044ea4077805a02cc5ed4059805a11c406f807680ab00b402a811b00f2037c0d180591f0a034c47f86f1061605a420a40d397b6016401680b38f9a148c14582bd0ec21aec36488bd11621de401b878f02d6022a02cc30b17b60eac78a89411ab60a2c0598055005a01e406f81a308e2036c29181cb01a623fc589823500b23b72069cf151da200b405a86eb0f9a0ab475182550ec2228436682650ca612147fa40c7805603a44d540b380aa00b403c80df016a128c250824d016502fe022830a8167371c2918bdb1ab60fa458987cd0ec101e602a811b01a600b405987cd0e261bac03b852312923eec2db88f50cde01e459488850c76) (q (ReplayFast.packedGroup 6 0x2adc410830107a9070e0f085051e2a42c40128efb201a074c01581c30bbe01e456086ad12060a746e3875d0f5e3c9427185310e8a12ba0f0cf152162009477d81d301f607840ea80790d5a0a9a0f0d0b1004a40340e985dd066d075636e868283a707540e181d32162362478a86b91b8e3bec6a8875d0fba229c1cb41d3a01a0754402880f03c2074a0ead00d01f6009473c90b10d6e203c0f081d511ce17620f0c5250bb107566c482a683a73bec6c4911683873f640e180011535073e24a8908839b21f4440880510b9071e77d8dc721ed070e80680fb220e150c03785dd09d907063558ac4836313b425387f111021b048308ed2835b1bac38f8f53004a3f820d5c71f0fa21eb4012902e834f203453f41878dd2178a0c1c4a70d8204444ec8407134a2aec35488228303095c41385df09b61384059417b8a86436a0b7c71b09d9058e360816282db1c448324163a1ca1c6a0adc5df0271055619290ca82a72adc41141458a8a01ba0a0c9490dc104fe4138949126504be3e384b2825b06d433641298c4a16fc6e841238402029a085c343061503f6276907e816b06940b4403d8d9a00f411540b18ffe223c89a4099855608ea049c715073a1e7203bc02b00de13840ab87d7120e12cc2ef819d1fda291202ac33f05f60694215405190e61bcc43e85df0c25010e35e85050a3a1bfc7ba402d9bde0102012c12f005a01546f78025008300dc0ca870500210096020805500a22a4423a8def00860094375802d00ee037c0c7809880ef0104012805100aa2a4423a8def0086024c01580eb0dd611c40d1867902ba01dc0ba81ff018202664c480890a0a0abc3ff8128812727ec82380fc80ef41b40fd404380a2071401280bf005a147401d8a070116021c02181a30cf205d40ca80c101d605740fe89fb13fe3ffc4ee809d0006042a02ac051005a3c440208051004a00b405a80b1025a0154343809300ee12741c1837b0bae1bac4048b53137d01de04980b1013201da049c041016204b4028871f004a1bac0498ec91d462bb424687fe812700b428e80df02461b3a03bc041016204b401680550d0e175c0588041025a00b402a86810d0e037c462846f025e009402886eb0c5e20244778ea31be22d9c04985dd16a601ec41a85c3193e008c55981d5028901560168041016204b406f805500ee087a04cc623072101de0168041016204b402a80df118a11bc028871f004a02d424e837f07060dec10b8099035605b40b780771e8d026604c81d50615026649386650fd1015602080b1025a231423780510e3e04bc0168787004a02d40c8817f01321274102837f07060dec02a813f0c72202455985eb0b8a01dc624413f8e3e1bac493866d10e617c403b8ed080ab1bac403805481330104058812d02fe064401680df118a11bc097802500a21bac04c8df11c062d9c0498c9f17e6055c2fd86071bf638342f581d9028220dc1c44099808202c4096817f032211bc028802511d633b44778b110c5204fc0ea8098827f1ffc37581511af20c146ab883b1d4504b6462846f016a068c33c84a102ee04b47018c411932194c5ce412d82ee02d4250813f090a21dc32f812c827f3b64323862b0d2102c6028871f025e00943758041005a004409f86790162065c0c1815321da16420a9c0b50942068c462846f1c063264477862903a102c60168041004a0144097871f08de004405a813f0942054c0d18037118a1bac38280850ee216b43958c990f4e23ac0e582670ffe02c20a9c8c50dd614842ce859f1c063eec49088ee827f04bc008803700a21c7c0168787004a1bac05a80df03120214290859d0b3e087c7dd849d06fe249c4908fb3024104be028802d129104b63228690825301ec7514125803e0212091c04100762f3c2378117005a03647ae88c102ea0f8c514827f20a1041e57680d5868642b203bc1a515da0d0c37c830520b63e8c5128a2f07b644242154055924221ca028c025008200b438887b100a2015403b829d127a2a942528f8b01aa041c29780291d82432435f830b0f561f4c6f7410781aa01540208077053a24f454f8925004a02fc028802d016a0c2c07e81a502ae03a4099813507a205cc02980491e6e13cc77f40fd81d602fc18581a502ae0d0c09940d580aa010403b829d127a2a7c49287b1004a00b405a80fd0a5e004418584f30fca035415c82351dba0f4423d40fd808200b40288edb0d7e00dc02a8077053a24f45528f8b1d821624073c037032a262203bc02d004a01666c6830a80ab0094016830b1b1a009418580410f6200b405a80590a5e01dc02982b901aa1f94279801102e6055c02a40d5834a0a7447f8c7b1a8e19ac7fe81d480ab02d403b80530572007402c852f004a0c2c0d2829d017e014434b8041005a03548648011005603a409a89eb13ce24943e38a9513b628c411880cb0a0a01540ba808b01be1ce46f740d58f6213cc26787e51a7901de02c852f004a0c2c0d280bf00a21a8436b8697005a3c8c1e884db09c201dc05980fd01aa039c01140fd82b2037c0c480fd0646205207ec343215a0e1c4d740d58d2e009418580bf034a016479183d10dae14bc26d84e1016a010401684f30fca0a7409a89eb110e1f1c2598ecb020e000c282866f0d3616da059c157005603a4632813480ef00dc2de815701d243545224059804a) (ReplayFast.packedGroup 6 0xc2c80683450ff21b7448180eb01f6215c28f8abf1f4644941c28fd681f70d143fc86dd1206009446a86c900f21ad407d8301108221f44278abf1f4622b207dc0eb068a1fe436e890305ca062c564884f0c021d1c015804b051103762a18150819b144c000851880971474000852880730a0c04340318a3a2c2a00bc6eb122a21ca006c00d224e061c00b900d1e9e049c07d830b009600c401c81a7026244540ae846d036a0374066818309362e645f6864d0bd2175a066c2a1019a02ea0dac31311021fc411e41a7801a449c0c38017061615444818543000200a407d804b007200c48068bdb1e2a2d7404681831c5e134c2ee807b0531061e27084e31031060e0068f4f01f6177c0c3853a82a313b40374131801a049c190900c825b1b2457541298d92414a046c6670261005e006808c802b1b743c187890f5e23e400b400f89c2138c365400d801e003460f400f801a049c80680fb025a04a438881a7073e131c0a88d8705ee1adc3f788050dba232435e81b5094e00ac0318019001e00540c1827502ea05dc26c81b301be08520dac00d098e1ac409681cc834f049c8068ab1034e1fbc402831311921e8a0d3c00d098d059e3c2878311ea1b5c36e8a0e82a714bc2e9414f80560c2c7b184e31672220c147412d800204a60068db280fb1b3c55a40178d160432006c12d001a41c409680dd100a01f400680fb1ec602b409480230da21b1401882651efa005a096c07d0616049c80680fb0fe222040a781e3156e1f1c2b7812c829f0c2c44087f1201a049c189807d001a009438987cb158217a40a78ab70f8e077c6c485291021053e410817d1dfa1b04114414d9b1214a415e41498626352203ec00d00fa050406e8805001a00946c580290e3e04a435687a709ea2b9a094c00d156901f603e830b001a049c80680fb06261fc446486bd10462adc3e38129025b3d8c67841298d7a4034253802b1da6050203ec30b001a0094093900d0a460cdc18987f100fa3624440823d00ff13840a0407d804a148c6c582bc801b0c2c093900d01f600341ae807d00023c546ad828b029e2c4c18981491e6a33c203ec07d001a0d341ae829d004a049c80680fb1ec6008c01880390b36099403f8499058e068c0b3815d174101fe012800d069a0d7407d8f63004600c401c807d0b3609943f0807f018204a43458152825303ec678900d1206049c0bb846d02ba2fd45cc812d0c9a04a42eb407d801a0d341ae833f12060a740128127201a03ec2978f63005214fc67880230062053415c8c6900fa11b40d18433146629dc4698f15029e0c4c0a4414d867e240c14e8d5b11a62a7c534814d0bc6177c4288aa91a5218245e6414d8d661ba456b407f834e00940a6868b01be00341ae8903053a03ec7b180290a7e008c018803900fa0ae43928b550fbe04c403f826e80fb1a2c06f84990fc2087c03e85ba834f00940a6868b01be00341a6835d01f63d8c01180310072166c13284990fc2054e10f807d0b6d0536006833f12060a74093900d08da068c2198a35140605744b6414785960ae2096c62b0c6e24e2027c1470431003607d81a7001a053449c400d836a03ec0d38025024e40340068313025a3c5414581491b1233c4294875f009e1f7415c41498d821fc448186dd053a00940a4853102a622f40e88a4503bf138c38d41d192061b742528a2d097a1ab403c903682a71b040158823206a2ac455b84a50f8e1e142b5871a82931fc4792852321ee1d7c45e86ad104601e48868ab0825b4034093831312061b7407d871111921af47b18cf1094e054c8218b20801b06d414e8025024e03ec40282ff18920e14133826d0602053c0008711025a3d8c67880230d7e003429781d10d16052454f88390f5e20dc41e899883a31c4448186dd053a11b40d18ec703be28bc51383dd0e520f620a4cc39201a00ac34580df0b7a08c42709022801b40340158f63053a03ec4698a9f154a27747c58149033a04440068013014d053e01286c911aa1d743ee88a7053104b6806812702ee05d407d880505fe0ea40da8267034e0094000868b1eba037c01586bf0112032428285130a4208c452284a511a614bc09686390bd2053a096c5ef025906d648186dd053a0094093900d01f607940ce8167036a079c57d8af903a205d46ad80010e221a2c7ae86bf03d20e140f58c490602054c48186dd004a20dc41e8d4d13320f3c3d781de82a71fc446486ab02a507ae40282f1062634120f4cf4b05fd079e09881e683a30794806812702ce240c14e8c35040e35145e6864d053a40346ad80010bf6181469f8d29137a13b20b3c903053a05dc0e8862b0c6e059c49c8c3483a305dc0e8861b0cd6066c61a41e785fe203449c41e59ec6287a093c127223907860008db283ab1fc43d483030cf5074e06080a30346037a093cf3b024d070e01590f2824f03ec0e18dc3024e1af40e98079209a11d435b86dd2071074e44087f10d6a1b5c41382ff136a240c19f830120f5073627690a08387034c8584127a01a03ec0e681d30056049c35a86b10fde201403c86c103860d64689823d104213842718ab1028228b436e90331f39070e0e686b70d6220146e380251df61b046a887630dba2e7c282905e824f40340e9802b039a03ec85880251e2a078428281c303aa1f2c6e38d51024e1aec3f882310f8e))) (q (q (ReplayFast.packedGroup 6 0x7ac4f589e7110e276c03981e5022613541878030822702fc14e830b02ae03a437884db0376007400081d1021e044c00181752116012c04241d1804207420f2c4cf00962c2a039c919061603a40ab81eb13ce276c4f587c7034a02fc03981e509c202cc38d86bf017101ce18580e90de2245448c88f50a5e00a40ab80730bbe07bc0fa81eb03ce27ac00084e30f8e07b20fac12103e7177405c41ef8616055c07486f113b2277c82387c703d604840c381ed8e3602e20f5c0bf072501ce185815701d21bc401587d71f8602fc0d28073021e27648238133067e17744e84073803a069414e80e906023cdc54689cd02ea27ac4928887146201cc21980c1078e26220f3c919122a0a740f2852f06160694074802b017e23d40ab80cb021e05d418081e71f86007479b813313d624944438a3103a610cc21a83b11311079e1858157034a03a4378802b017e177c433886f026a27ac4f390470f8e221c7d181d31e3e1eac1188def0a0a1be40928c4883cb0c2c07486f10056135c26d886710de00840ab810f03a30c041b080a11891070e05c87f707f20f820d4c03b009613120c5c195006e022a0bcc30906b620a20b3c6c1060e1fdc075802b02ee208c8a2843a82971ab41604121a0963bdc00087be81f7000477b40a1817203ec05080b1014202e407d89308163000402c40a1804a062c46c80fb06160d0c44581a5035206b4050812101620ae40a58126816303ec18580b10bbe11ec4928a31068600940d481ad053a069437880a1141e23d421a8385031627d2090c0fb06160694012888b035206b414e83430162177c23d892514621bc40508a0f11ea10cc23589eb14ee02e4388818b11b204843d789a302971a2c0ac81cb1749048602986f1141e23d405f830b02ce1e042978f5f0d2e05e427080b30059028607d80b10bda009444581a9035a0a740c588d9061621bc09082330b821a2c0504121816203ec43781a9004a062c46c830b0de2222c1b5814b091e266c4ce8b530b2e16a400840b181f61ffc012888b035206b414e830b034a062c46c86f11f862744438801d0042014c5af891706d60ae419380b10d5e09dc19a827307de2e840ab8120835303ec18580250ffe02e40008ea50bbe11ec4f587c71ea21b3c2b79096831703ec18580b90316177c0d481c3017e11ec86389eb060a1f1c4ba41c381f602e40d48001126106a607d81a9035b25240d641a9817203ec185818b0bbe06a476d86bf070e0d0c012888b0e22070c05f81a508f60a7486389eb124a2a545188435085623d4235846d07920f1434587350f5e40620e1c0fb00b106a637c8a1d1f3e25c423d81a78e3203720c5c38701f60c2c1a180ef0de2009475287d71f86274469d829d034a00740108053086a0dac5188379214e249437c89cd02a304840ac8188828b222c3ff88d90da20cb4420412789261f844d140fb81f6209c05c81270e3e0d143fc81451ec62b042f78f9b14361f1c0a886cf0076173458586b9045e2a120a8c6bf005615bc03fc07f096505160a280fb068a1fe42f28aed2159051607d812701d60d1408e9125143a3e7c77b802920962ce40a28157026e067489141458172049c07d80eb023a449450d87c7028a054477b8f95104e00a436785ef0b9a13a47dc81a882e70a6c3d64151894e038c7ad41458172051427081c301b903ee1a287f9044602e4388800112061b7407d8857158a042c06e80b904461fe438886dd12060d1407d8857158a042c00084ed02a202e436e8903068a1fe407d8857158a29dc4698f630a5e2afc7d1812701d6136c359836c81f71b7405c80010e22049c07d80dd0a86129c35f802b00de16c4270903e81f7177c0a885e30d661b744818127068a1fe40b9887d01f62afc7d18f9a82e7177c0a885e30dba240c05c8001024e0d143fc81a71436062c3e38a771592234c427852f0bfa05cc0e6c1c309d9069e35a86ad024e03ac1a287f9004a0b942da89a882a31b7448180b9000204c62f28129868a1fe40944127868a1fe405c900d024e000448186dd0bca04a642b8ac71f3e11ec6c64127a01a03bc1a287f9104e2bb4892812703162b2409485511f2a38842ef9146825340341a287f90bca42b2093cedb201a02e42f280ef224a28747cf8a1b0f8e1afc1a287f9215a412c77a855109c23ce405d8ef9019e3fc428484ca8217129c35f86aa81a325243e840b9804a1b2446a80b914362b14068812702523e1408589030dba44943fc834501de215c171830110821ad403c410b821604a409380b91436009446a86c90ffe227442083011f0e0c2a085cf850252049c05c8a1b004a235436480eb224a1ffc420830102160b82094c1270172277c012800d02520c0419180e902ae069c087412781a202e4562802510fa222c48186dd01f600341a585e510a103ee3fc822c81a3009427540b9804a235436484cd14ee009407d800d100a1a94481834b0dba179453e86e90dea049c5ae904b1b1a04c40ab80e902a204a41808eff03062b1c42b86a7034e043c4ec9047026e06740d080d10cfa02e20d3c02b0a5204b20c1c0e91f3e25c4401813882a3009446a86c901fe080425e4131801a00945f2832306e60df4094412781f6003435285e50696240c01281a5053a2f6c1c28435027628c40ab8a690646214443e812881f703ec1aa86a481f7) (ReplayFast.packedGroup 6 0x245074121801221ca05ec00910e1026e004814a80f3179403c409180120dda041c7230a0501367b1892c80371fa4004c04d004a24a4004800101550026004804d004a24a4020801b0b42163c04b40418b1a167c04b401b8036013401289290012012c29080cd125624740108fb3137a3f0a00dc0090a46006c185804d004a24a4290804b0a0a01047e185e70bae2942020c025012e138435f87b10e2200747658a4f1872101c5498737088209e4064809b0081006e0268025010614bc02680251252002402585230d7e148443c85051256247447a80bf0616024449d90d1003502463d88025152e2a944cf8785118a1a1200dc6bf0f62009447a8f8b017a1a1446288ef171e2c6c048801b199a112422a89ef1c12375c1da8c62817b1ec40128785014e2a740ce819f1362267c46282d8801301340128009015502d627686ca8157356c2298bda80e705dc4f84009809a009449488f500021ec4378807302a6002427690c903521abc0558685176e1e146b98a9f04fe419a055c04d004a24a41858001010601cc0a984ed012e43240d486af01561af4004803b0f6223d42208a8f1526129413f8785159a0a6c1ad839f03d102ae46087b10002009406f8fd3033e16ac23988eb199a11247044073809a0094494800101060c2c03980c10b32037c0cf87b1004a23d433c815901561a145e4845d176502ae462847312d640540ff407380e61afc026802512520004044808702ea01340128083017e0c2c495891d1252007401b8fc307a203a406587ab0bce277c82387c7159e16f40c8817f09c218e429c809680e7013401289290002020c13c80728107150c0678ecf08ba241a039c6bf0616013401289290f620004495891d00e61a1446289c515262a544ee8ae50106023c01b8085031227bc0cf81970cf2231447786911995023e01580e90e32055c0878ed1011d020e02688f5010501ce35f830b009a009449487b1000224ac47a8def118a27145478a93152a129461c89dd15ca1e142978283012e138427985bd0fca01cc041c0df0cf211cc4b54073810a16dc0ba864701961a440c4404d91ea246448a8073006e02d402680830156021c145800102f502ae46f80cf000202e408d8f8506163ed40d081688107013403980b5002200dc48a890f122e033404180cf000214ac7d980aa81070c2c0398037123202f40d081890106048414540bd922a013403980b5121e245c48c88f5017a02c408d4121922a00040268058817b00dc05e80830de20c2c0908fb50172371c1c38168817b03340af8ebc809b050c03980b5002224544878917123223d414e80bd0a0a03342a9830b0a4614842c6858f0b16069438886bf1f66039c5288053009a0e141c389e31da22c9446488f110c2268c2358ad114662a5439d827904de0b1c15c404d80221354029830b053a14bc01b804d010631a40dc8c370eb6343468885f71a1d06e60d281cb18f230ac0f88b3a809b0c2c0d280bf031211b476390bb14623e4c009892502b21b6c02640bd817a02e414e80371f0a0c2c0d2816905163b7404381b91e59074e79281d30d16076e06f85ba83a73e1414e8ec7051628cc043888703a502f6008852f00020c2c29c81a5017a06240ca81971d7a27bc2e588c911e205645dc40bd834a000414e803703b6074c06f88871466022c6f781e508da0e1c75080bc828701cc05a8011006e245448789171232012c36581a9022e000435785cf0b92050c18585390e7e447c06f81ed0835050e08b80370156143c39f40b580e6245448c88f5016a050c0f3838700963b6c18584ed155e00047d1811b145e07940b481a511bd079e02584188287245403980b5122e246466f84ed0002011a05ac073122a245c48c80b5017202844458be513c621bc1af8cdf0002079c00080291d42003401b8fb5053a06943ad81ed18d21a2c06f8c7718fa17e40a141e79d42003401b8fb503da07ca05ac073122a246447a81e7032a00dc05a8cdf03ee07d205ac195006e337c14e80b503ef3e146f780010e09079e48a891911ea079c1c381f7053a02d20fbc38703eb0164014800103ea046c185904b02d206740d088d683eb000408d80b5816a0c2a0f3c073122a245c48c804703ce0e14592835f00023b447da8ea1001a00dc27984f5063607b414181f383121c120f3c9151232245c039804700023a84006802909c200dc7da829d03da037c0f341ed834a0a7423681cb02b217040118ba9058e43020f3c00d034a0624345821f11ea11ac4c084310b6e28c42828c391ee907960d090ee808f00347da81a50de23b447fa8ea1006e3c540118bdb0516356c29a86b90092014c3ad86cd162609940418087058e0624291846d018a2cfa019cb5d1d421b0c366834f0066011a04cc03301323b920e8c03f01ba33fc0008fb31df6362428a9116822714143d7810c80e70c2c3788915122e246447a815700e61f5c7e1829d017e0694029811303763b440e8833f13a23ea44df897b12fa2ecc5d08bb10bee17745898bab19ce13b20e8c157034a0a7407489cd13d6279c44389db021e000c0158f31014d06ee07480a1068615047d289cc822700840d280e906023cdc4e68925146210d41c28abd06120282039c9151232219c0398113016207ca089c6f101ba00046c48f1880e721bc43385df0616055c07489151232)) (q (ReplayFast.packedGroup 6 0x371c77d82e9143a40a404984e3105a073a049cefb0126117c6c481d10a4a445a01ec30b01de1fdc05a87d70bda1bc401a800900f23c5446e802507f20d0c01e82e91436416c3e38ab102fa1ae4403885b10d635ec6aa80b71df6445c1f28505133a3f9c755868903a102de82580be816b02d446e830906160d0c0e180f3143902d6185815701d21bc403c8fd90abe0c4c05a40ab9e2a146c1838db8806b3c5401a830b01563dec7ec834307f21fdc07782e9143a036405b80f38fae177c0ab8182816f036401a80ab1fb23c547bd83f90fee0c2c077834305d2286c3e380251df6024c22f8079016e1f5c2f691170a0a3f9c29281d081b300d40558fd91e2a3dec1fc87f7061603bc1a182e914361f1c6e383090416062a055c03510fa02ac1898307006502ae01a904b0de221f478a80ab006602dc35c8807017f2f6c46e8a5101e60eb205bc30b10fa00d401980ef0fee1f5c2ef86f100f21aec3588d890242138c19f82e5143628743e38f9f0966082c46e900b11bd00ce3788f151da23c840198120815700d43eb85df0de20c2c03c80e902ae02ac2af80b589c625da055c7f711ba11e41a180898306287201ecf39037100d6185887d011200d43fb80ef0dd6002403c8f151ab62f6c145863d15da046c1568025034a0d0c06a82e90fb6177c50d852f00360244544888706d635440b587c5014a161424b8a40806b1bac00480791e2a3b448958faf0242138c01281a514421f6c0dc80291d6e06645ed828b12820bac179875b19060c4c76f80d9007a00d2044c87d01563b440448c1f004a0a2c78a82730de2048405e835f028e083a055c0790a6221f405580030516022427186c11e2a09d41c280ef0fee02d4173812f143502d678a85f30d8201e4183838f0966334c48840ab80f214c405f887d1e2a046c04480ab01de06941a180a717ae07e2055c6f105162f6c6ad80ef0446002403c8f150a36112c22884390412048450d86b109c61f1c485869d041642aa044cbdb1ab6362429486cb022e33c415e8235028e112c267801a80f33c5407e85ab015603f42918d5b17b60a2c31e83a508a210e405b886d02ee022403c819b043901e6145852301fa18f405b8177011202ac03c80b5024606443e788c302cd05de7e985ad012d02de07e8bdb074e0a2c29180ab00f202d40918f15016e1d8445080df117a059c47040ab80f203f478a852317b60a2c01b83a70116021c0cb879f114101e605a81230a460a2c09690f71f0a1b0445e89831e4a148c15e86c30d9a1ab414590f7117a02d409686c1038e048c18387f701fa356c5ed8439053e0aa4055863d006e021c3b880db2032099443e8893103a01e436e8ab1145a1d2c80641659b8e0e3c3b34141880e2aec410412381fa307a081c34501721fc4360802b0a820c24118828b20b6141453d40fd8172009407e87f1016a1b0444081031562206c45e828b21ed040e08180fd017202d4360812302ca00342f2834b09c206d44408059208e28b41d181f50a95048e01281c6820700940e380b901fa040c006814114c205da081c0fd00b2040c00889491206004429780250a4600dc0e9410381fa0d2c02c80b5004a3c9405c802b062627a4345852303b503f60818fc3003a03f4276902481fb00940e380b91e2a0164012800900de040c7e18053023e0e1407e802b0d820084378830b1e4a0c4c1458f2d05722c4c163825304b20cf44f689e90d16407408688bd0eaa260c790411f84ea31a413b410380b20c2c0d280bf0de202e42ef81031da2157c78f8f8501fa00ac05984e103de090c1898fd88207040c05c40fd8de20844358830b00b202e40f985df01fa314c3fb80d481fb02e4378821103e6177c36186cd0d62009407e86c1094e3c940bb8ea11fea048c624811f02ee1bc459280b9004a03f479280530476099c107411f8172009408f820f052209940248022841f179c854888911b61d82091c0591e2a0094004806f053a0c2c0d2833f06be083c09180548423009478a8f9d02ee3c820f9cfc30092014c01080591e2a0094004806f053a0c2c07e80b90d621b3436180910136224c19f836b069e314c148820f04ea015417581f28247011451881232131083e78a8025001201bc02c8f2508d611b4345901d0eaa1d5c0868b131e5907ce14e8045034a1b042538a31124a048c09e89cd07a2056400e8a80824728cc4438a31187200140098ed3024505de10780fd0d821fdc183805902ca0c2c0e2834301de07cc50e905b1f3e2ac44e686011041059618387f7110205940bb420f8d92083a041c5390105083e291803705160af43cf8086830325240c0405180120142106c4e30671082e486852884130c1c152420780e60f0a02ac05506b5052635e8148840b422c0674203894e19fa100c02b087505a60b480a083fb248c004417d82fa1b220fdc67b119507e652580a083ef03ac1b641f58dba2e7a0f9c045218d07c636e903283db3fa484b41e9808a2b3a0f3caa30329034636e8a7880df209c06840599b1a037402c8543217200341a2806f0142138443a8eac83cb028419141bf8dca2a2a084c34b021103e607c81be83af42f475041c5955e0282046c08d001102be29780ae83731c4c25541a18a6215720bfc065038905ee7d0871682ef28e4050415f9da2075a0a9c0091ed1052e00486f28287) (ReplayFast.packedGroup 6 0x16ca02bc015004e1af401a804f00ae1df485086b1201d015e0068027002a013c35e8035071a22043f881570056013418080d305f100d60068881069200d2027c00d0d7a22043f885e502ae0c4c0a4804d15622ae4015905b03061df485081bd067e1ac42454015801a009c02285e502ae03a4864802b0d7e00540278805063a0e3473c82f9003e0cfc09c8c5f13d605d43e382310a0a3c5a027c00d094e01142f2815701d2088c1a487f9027227ac6dd86dd01250056006802721921afc01580450bca055c074873901be013c6d9839f002a04e462f89eb13ce05d43e389db0462043c28282fd010900560068157219200ac02785e50e72009c35f80970e2214bc29f800d067e201406f802b02ae03a41cf810905f2008408083010bea043c59389d913be1acc25287c704ee08c414d8014809f00341a487f9060a1d1a026c00d01d20504087400d801a0292018c03b0136052c26288090a4e1762006c30b201a013402f807f009e03140d980c1004e00c400685090ade053c5228f3320b63c1c2ca404f809e0136018805f138240bc38f80f9074e3d8c02682570bd2211c585404f80fe00343fc80270062017c28484e30ade29145218f6304ae053c82d8a5d14da2ce41138f07137600bc027852f01e2015c45e88d91102058a02bc99b00ae2672027c18f00be06cc0178031044e15fc337804f168d01fe018813f001a00c402f807f148a416c7838dba80ff00ac01386bf006201fa052c03100be154485c403180e2403401880270e221384006830b09da1b7425386bf005616c481f403180e240341858f630062009c05487110dba00343fc805f044600ac08589df014a0c04182802f1bde0e3c1ff830911b1029600680eb00be043c088815d02ea06cc79980a481531b7402f80970a5e003410190c906120752052c68b0431005628280148133177c19f814a80bf017c00680a106160d1444080352019024e3558711004d00d601a854080bf003402f80a080f3268405040718002009a030cea10992006635f80010e221b74253806111021fc40f18ab1208e28b42d88063001a3ed400c85e503d207c40334061806e1afc38886dd094e024c030807100f1024e0008058811b088c3fc81c10e9501e656f8a8f00021ec447c8883088223144b3847301bd018635f8001094e019c80685e502b2067c03040718b6213e2033c68b1e66062408a40618e221b74777813713d613e411187f90d5500fe01f851d0067062484f40278066009c46e4033806602e202fc6bd0065011e0508804804f00cc05c80791ab618f414d8531008e017c54f86a50dba07ec013878280bf429c5ed83851e2a00cc05c85ab183e1a943fc8479030a4032013c033025a14a4282807901722f6c1c28c1f0d321a9c352805f201a0d2407782e914361f1c007802680bf1a9c34c8033025a14a428280b91e2a16ac60f8479005642ca023c033017218f414586c900f23c543d787b70f8100ce019804700be12fc6ad8061011a0ab4056863d00e22f6c80680931d4229d480382f104a900ce1458047006e017c0c4808b0a0a0184046863d004a1f2c03886c117b60e140198f150a5e0044806882709c20d2c0d290591d6628c202fcd5b00c20234156863d00e2011c0198079018a068c02f80e708da40341a581cb167a2cfc1bd837280bf018404680ad0c7a01c40238bdb070a356c14d80330fe201e4072806700be02bc05289cb214e075c5284061808e00dc1458d5b00f214a457186cb1616021c0c480611afa02a2046c03300f23c5436080990a62023401281fb10fe307c2d58a9f04fe2a8204cc8dd008e00cc80683551f690236023803705162f6c01980790a622204007900d0bca02dc04c8c1f1e5e240c0d2808d096213546624099808e00cc04983490132143205bd00d006e004407f8e61099e16fc5288edd21522124045404797b60e14145803300f23c5402388dd183e18f429884171436416c3e38a77156207ec0ef87f11b1214a487d8762808f00cc03c8025008e003405b80710f9602fc0ef814c817f0d2c0748a45208e18c205bcf15008e25041898033001a0d2c074828b0fe201e448180b70d82077c5228a4f0f8e18ec2038ab7204e120c10040b7804a0a2c0198f151b1214a436582bd0ec62c2c4c28973099e22042f28e8a808f0094019804714c21f2a023c0331e2a07dc50d87c70206053201ec5e51ecd00d661f817080672f6c1c2828b006600d403c8f15001e0c2c07481570de200f453686150cea011c3fb85f3082e3624294905b0ec62ac477e404780663c544a08a870abd00f60198a431f461c6c20b855e80670c2c019803d008e01e405b8f150b562f6c6ad843908a2112c14d8037051600241048a1b0f8e221c4e9819f0312082c04540b78a5e14c47a940b5912216ba055c4d5099e025a04cc301060e0592023c03d006601e4012830b008e024e1a180ef00f23c540fc8bd71221011e29785311fd500f6019800d1ff206947688c531fea01e478a86f11e42157c36686c3007a052c7e1804909c60d3c27b8291002209cc7be82c7059203242588331192900f67fc80251da2314c75085ed147a3fac023801080673c545ae87d70de2412c05a803d1b723b440198f2f004a22444328098807b02d43eb85df0bda0c2c01a80790fee03bc01e830101560c1c36d802507f2)))) (q (q (ReplayFast.packedGroup 6 0x1f9406f810c806b001c0068121017a0cfc0ad4019801a00641214029800e003476886f10242090c43e8019a28a209200ac00d0486451483a400f800e0e7c0af40098012001e006800700521544825800f002a3ed4050811d06961fe407782e914361f1c013905b144a00d401e80f1032a2874814836f006e3e542ef8ef709c222047f48d7b105a008c77c801907d611da01ec195006e3bdc6f78704806b3d5476f88c91e720f6c57980ba8053003c0148cdf001a00d4014801502fe06940038027001e1fe40508aed007a1af40b480e7015a177c4228257004201240728056806b003c0148007129200b2017c00d018a072c23681a5015a294402480e5167e0ee459e4029801a00a400a81a5069600bc006800f000e005401a87f10bca00f475081a5008a0d2c0128827004e29d438f8a51015a0c5418f82970092014c4f38abf1392099400581fd0dc60a4c0df403d820e003201ac00d005200540d2834b001e07940508ea114ea00be236800d018a17941d181590cee404a014c00d002a0d2c0038027001e00a44648079006a152a014c00d001e001c4a485e5002a00946c588271e3606941a580a1005e23d40d54015800e00542a88ef7104e009c0148007002a3c4201ac00d004e1af43f885e511023f7c1d14015800e36cc00380151b7500660ee8a74802b00340778015000e3f6c82d902f0e3e09cc55888811f3100560038db3004e001c0078827002a00640088029a05e02b438f87ad0f4e3b5c1134019801a003c0148edb002a009c0e480070a9a1fe40778eef14ce00d400685e5004e286c3e3820d187a385200ac00d000e009c00789fd0d7e179400a8db3001a22043f88027001e03bc1a48a11009e065401e830113ce3e8c52390c305d100560038db3001a001c00789490bca3bbc00a8019007b00340078195008a0e8c3b790dd21c10066006800f00221794270904714d640bc4798883207a182c06f84810cde025200ac00d0ff203bc00780071292179402288271ae20ba450e8f9f07461dbc4e081ab0312037c0ce843d0429001e0068027001e1b7400080151206001c0988fb4800f003400a89030696009c38880010dba003c0d2829d003214bc00884ed0bca04a401787f1036200f4003810b158900be0068ea1006e07944f1838502a204ea00cc00d034a01141a5802711a601d454f8013124a179409e4015801a009c000800f005e412c7da80150a860374067805d008e017c2f2834909c200640308ecf088a08940ca832f080100be00680270e22000436e800f008a00bc27685e5094e1afc00c80611f423e2411187f9011a042c44189eb07461dbc06f868b033a03da017c00d001e00442978045004e000436e85e5005e1af4440806121421df401f86b1033e019c1cf903880cf00343a5901b0edd01860068881004e1af42f287110dba003c253808d00c100be00685e5004e1c4400086dd001e3bbc76d801900ca3e2401782230ff2019c08589eb074501d6006829d034a0114013908d11a5015e0078a750602013e00687f10ed500be00685e50dba215447c8d5e802b03ec40c400f801a055c2f28015005e2204027834b00ea003c00080e30c22024c535400f801a003c03a404f805e015c00a804f00fa0034027800f802a00bc44085e5001e184453887c70e36412c2948b0a809f00bc00a80cf014a13840c3807f0a3a04ac0278dee814b00340178881002a17943088a710f8e1c6c06e407f89c2061c365402f801a00bc05c807f002a000407181570bca0d2c0498a450656412c1618ef681273ce4049407f801a00bc05c834b002a01fa049c00d208e04dc8258551221d00be0178075004e02260008dba80ff03740068015019e17940ab802b0a86061c35f84b3148a241c823819d026d01d600a8058805f00540178075004e01f60008cf280eb00342f2815706920c1404481bc805f00540178805004e037400a802b0a86061c35f84b3149e101c103909480bf06dc46b4047819e241c2288ece805f003400a8305037a28744b881a6802b00342f2815701d20054017834b037627344f589e71cea1f1c5238ac9008e1fc44408f6701a21a5c410831308e9011e02380b9000215bc03e402f802a00bc02b81e1004d015e00685e502ae0d2418480890a8100be006804501d217940ab802f027227ac0138057002a000441387c70ade1b3c4028ea280af00340138015008a03a42f28157005e04e44f38fa30ff200d6174838500022702017c00d004e0d240f08015801a01142f2801509c200d401781a5017213b435f80b2806b003400a84e10bca22043088a710f8e05ba017c00d002a138402285e502ae03a4013802f027227ac3e381cc805f00340138349100a00341a4833f002a1384017877d021100be006815701d200ac35f84b3073e293c0d782f8802b00342f2815701d200541a581bb139a279c73a8a471592009c01787f10292034423a402f801a00541a5815701d227344f58027124a28c44f389db0f8e06ec0d28025219200ac35f80cb021e08c40ba83010a0a00bc79d88d91bde1012017c00d0696009403983c70776037c345842f0b66240c4a44015801a01142f2815701d2009c00a87f111021af40278035071a015c19f813913ce411c73a8a4714d62b2441090671036183c7b38301005e3bf479f866f0dba0ffc03a80811292) (q (ReplayFast.packedGroup 6 0x279c4ed8a470486209443e8017017a0d3c2f6804909e2007c057829b00b5008e00680071da2177c1e881610295007e003800d001600540dd80030dd61c7c25680271192069419a8f4920c62ee2005c0070016000c00dc931004d002e00680070016009c00186eb002a006428484e300363f9c0148a431da23a84536818d005e056433b833f00a1006e0068003002a02840f28ea10db600bc53a4019800e000c0d6400b801200340038015034a011401386bf0006009438f806f09c602cc00c85df1d49001600684a7018d000e00380270002000c025811700363b6c01b86f109da00440d4801f0d5e026c593809106fa00a40248053142e038401c40038006006c00a8027000a00a47da400581423ed2001c007001a011400a829d004e008c01480010016129c35f80311da613847ba85050076000c27986f100363a8476888c9006e2944267814b017a0cfc43e8825060226d40028205010e0a1436a826a800b001c00280010036272c4e48925144e011c06f83de8077001c00680030002006c5588abb1ffe28ac10283de8063001c27086f1003600a47508ed111921c440008015053a00dc52287c70c762adc52884cf029602f443e8825060226d41c2805508da0f140c480df00860212005c007001a1bc400d8027004600a47508ed111921afc0008015034a0a740228037002214bc29f801f029602f419f887d0016001400180a71396249413f8047208a2092005c007001a011400a81a5004e006c008852f004600a47508ed111921afc388829d001620940f18301061a0c4435086a90fe61fd44da875b075628fc27284e7007e178401d801301da029c4e583ed187226cc55382310f06141c018403f9192285201dc00d09ce139435f8711008a129c2f085ff026627ac3e38a770442250c118878300da01ac018c50b0f6a3fba005c00d008a2ac455b90471ffe1f1c05384b30026002c2ff81328053003400a83431341008e003801500360284750802511161ffc01b86f1017a007c1de8010803f28f400dc01b0626007c011804b15b9008e006815701d2061c4bb401f800e003400d80150032009c00084ed03521b4c357804b1192045c01d86f102ae06ec76881a5053a008c029811f20c6007c2f681d90eb619345ec8c6918fd007e003800d02ae0c4c0a5810517a90066006800702ae0c4c074801500561b044bb824309c207bc01385fd1192006200dc0150172000408c801501721c440008007001a005405c86bf004a222c3ff86f1028602f419f85df0036033c2a180768037001c006802b002a02e435f815701d200940f5873913d6411c06f868b0f8e1f4c0898230802b001c006801b002a3fe407780271422270405680070ffe0e9c1d28f530ce625242a38f510d8a1fb475285d10051006e00380151ff2009c0008059001a001c01887f7060e009c46486bd01de1bc400f8b2700360124029887d103a2ac455b905b152a0b9c172833f02961adc1ca8279050a0a0c0b680b4803f001c00680310fee009c46486bd01de088c3888001002a00dc2ef85e7015617b4011877d003e129c13c907515622adc8238063152a07a477981890651006e003800d0fee0c1c01380ef00360cfc1728033a0b62ac483a40318062001c0588026806300340038009004e03bc01f888b0f62223c4468001002a3b6c35f87ff006e1bc40198505141a2a3c8238041015617b40118031074e1c8406b88ba8083001c3788015164e052c0248053067e0104023818914aa0322023c00d02b20b7a019c007001a03bc01f888b004e000400a8edb0d7e00dc02385df0bce02ac2f68023003e09e44e28a8f208e07a40194047800e00343788027007e222c3d8888f0002005476d86bf0ffe00dc0a5833f008202142208189151e056482382de8083003400a879f01be03d40ac847317e100fe0138015000e00243ff8001006e1bc409080bd06a60d942f380ab0bda008c00f82850506011c008803f0b1e010443c803101020e9c3908277117610fc22b88cf0186086c3d886791d25011e27984f504c900fe00387ff0de202f42f685e7002214e401f82650d8a1c3435c8fd30e421cfa01fc037007b036c034401f806e007c018808b01063af2018c521019a3eca00fc3a70e4209d200ac0151b660034013801f002a03a4508401f800e007c00a8f568053001c2f385ed0c71007e00a8db3001a001c00a80270e323d4c4ef89490f8e15ba00ac0270002005406e800d002a009c00086bf030e00ac2598a4f080e01cc825854300bd005600380151da20d6c0138001003e05e435e88c9006200ac014401f800e0054768835b004e000400f80318a3a045c245401f800e003400a8ed106b6009c00080e90d7e0e7c04782ff13b2277c3788021003e411c54a814307a207a406f8440802b009c0008015007a037400686bf0e32061c015812f13bd00560038305004e000400a907500562ac428e811720b633c42a086f109da02ac19f8030807b009c0008119000e00343ff8045060a088c0ab80270e2203a425386bf0e3200ac4ec89df080e1294823905b134a1f1c54a8ae900da01ac25982310de2138427284e70a0a142c04b852f006a21f4445888d0f62271413e827b007a0b84173834706821a843fe87fb048e1dfc47e8a0a807b09e401388c50f6200041c283b304de25bc14f866f0cf2) (ReplayFast.packedGroup 4 0x210436286cf0d7605143788143017a177c0598b5309c2138c093834f00f6012401e4005800600340ab8027000a002c0dd8dba8017000c00681bb000213b419d4005801a001c00180050fee0c2401386bd02ae06ec015804d0e8e1bc443e833f02421adc2d54005801a055c0dd8005000636ea002c02700020464001800d004e00040ab81bb0446011435f8065000a01b40358def071e16ac50086b30d5e0aa414f800b0602001c00680270d7e055c009887d11162234447801507a200648238a6b0f56183c33c80de803300340018c3321ba063c1fe4015803a01248714013800e000c3ff80bd1082179c47285d68017003400180070d7e00ac38887ff01d2043c4ec89df094a411c82d87c7006a12cc118888b09c2142c3d880970a5e1e0c3c286a111ee23f43a382e707160cfc511814b0c32177c2544005801a000c032802b094e03a40228005134a272c1028def0f55000e00380030036001c006800900463b440058019002a069402280030dd61c7c0c6846d02b219dc06281ff13f6411c7ff801f0026027c04e852f02e5008e0068027002a071401980a0803f003400380030dd6005400bc9cd013207aa005c007001a00540ab81bb1da203a400c81a5008a009c00580030dd6009438f8f51095a1aec36986c711920c4c0568023026a))) (q (q (ReplayFast.packedGroup 3 0x2e0018005005a001400180e71bde163c0c540079db600160018005000e002c03884748017000c27690a10d5e2502003c007000600340748157000a3b44378800f0026279c4ed89eb110e1f1c0d2800b008a00ac36082310e36090c0f3850509c2138c1808f3b136a0084092818109b614bc7604013801a001c00b400f800e003400186f100160014768815701d22edc1ad83a1071a054c0bc8021020204842ef85ed10fa003c4f3904713b629ac121860f00562c2c3be804b108e19d41cc400f801a000c004804503d204d42408a188017000c0068005008a0c7400781a50006001c006831d001e00944458ed111b2) (ReplayFast.packedGroup 2 0x337a003c003001a002c00780270002004c003800502f600dc42180ef15da1fdc06a82e90bbe0f446f782bb0e3e02b450d802100a609cc4438a75056200540d0400f80060034002801302f6002c0138001001e291482d8cdf0e3e03bc0fc4015800613bc27881548027000c01380890015003e005800503d9)) (q (ReplayFast.packedGroup 1 0x164000c00d00060024009817f034a002c00280270002001c062800f014614bc07381930021003e0068003000e0564002801302f6272c49289cd01de) (ReplayFast.packedGroup 0 0x50006000400485511c410016413800380e2)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.pinC 19 0 (by decide))
  have Z990 := (m.pinC 19 1 (by decide))
  have Z992 := (m.upC 19 0 [18, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 27] (by decide))
  have Z1000 := (m.upC 19 0 [23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [23, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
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
  have Z5886 := (m.poolC false [53] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [54] [] 0 0 (by decide))
  have Z5888 := (m.poolC false [57] [] 0 0 (by decide))
  have Z5889 := (m.poolC false [58] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [63] [] 0 0 (by decide))
  intro h6 h21 h35 h44 h76 h106
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u20 := Z989
  have u84 := Z990
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u70 := (R Z5873 u6 6)
  have u85 := (R Z5878 u21 21)
  have u99 := (R Z5883 u35 35)
  have u69 := (R u85 (R u70 (R u65 Z226 65) 70) 85)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s529290 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u113 Z2924 113),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z803,Z3472,Z803,Z803⟩,⟨Z1549,(R Z5019 u76 76),Z1549,Z1549⟩,⟨(R u44 Z2252 44),Z5744,(R u44 Z2252 44),(R u44 Z2252 44)⟩⟩,⟨⟨(R u70 Z293 70),(R u44 Z3055 44),(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u85 Z1104 85),Z3765,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1635,Z5221,Z1635,Z1635⟩,⟨Z2470,Z5856,Z2470,Z2470⟩⟩,⟨⟨(R u65 Z452 65),Z3226,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1288,Z4555,Z1288,Z1288⟩,⟨(R u109 Z1911 109),Z5406,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u84 Z2667 84)⟩,⟨⟨Z700,Z3299,Z700,Z700⟩,⟨(R u84 Z1435 84),Z4890,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2053,Z5604,Z2053,Z2053⟩,Z2809⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z2970 u42 42),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3589,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1567,(R Z5049 u76 76),Z1567,Z1567⟩,⟨(R u109 Z2316 109),Z5762,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z323,(R Z3103 u108 108),Z323,Z323⟩,⟨(R u85 Z1158 85),Z3822,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨Z1656,Z5267,Z1656,Z1656⟩,⟨(R u49 Z2496 49),Z5872,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z506 u76 76),Z3248,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1323,Z4729,Z1323,Z1323⟩,⟨(R u70 Z1965 70),Z5465,(R u70 Z1965 70),(R u70 Z1965 70)⟩,(R u113 (R u85 Z2725 85) 113)⟩,⟨⟨Z730,Z3315,Z730,Z730⟩,⟨Z1485,(R Z4922 u76 76),Z1485,Z1485⟩,⟨Z2069,Z5639,Z2069,Z2069⟩,Z2833⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2994,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1000 20),Z3619,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1585,Z5143,Z1585,Z1585⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5792,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z353,Z3169,Z353,Z353⟩,⟨(R u20 Z1200 20),Z3853,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u106 Z1756 106),Z5299,(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R u49 Z2530 49)⟩,⟨⟨Z551,Z3267,Z551,Z551⟩,⟨Z1344,Z4779,Z1344,Z1344⟩,⟨(R u99 Z2009 99),Z5499,(R u99 Z2009 99),(R u99 Z2009 99)⟩,Z2763⟩,⟨⟨Z764,Z3333,Z764,Z764⟩,⟨Z1509,(R Z4947 u76 76),Z1509,Z1509⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5661,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z2861⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3032,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1020 84),Z3692,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1601,Z5186,Z1601,Z1601⟩,⟨(R u109 Z2419 109),Z5825,(R u109 Z2419 109),(R u109 Z2419 109)⟩⟩,⟨⟨(R u70 Z395 70),Z3201,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1256,Z3888,Z1256,Z1256⟩,⟨Z1818,Z5363,Z1818,Z1818⟩,(R u49 Z2590 49)⟩,⟨⟨Z586,Z3283,Z586,Z586⟩,⟨Z1383,Z4851,Z1383,Z1383⟩,⟨Z2037,Z5553,Z2037,Z2037⟩,Z2784⟩,⟨⟨Z782,Z3418,Z782,Z782⟩,⟨Z1525,(R Z4988 u76 76),Z1525,Z1525⟩,⟨(R u44 Z2195 44),Z5719,(R u44 Z2195 44),(R u44 Z2195 44)⟩,Z2886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u113 Z2933 113),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,Z3501,Z811,Z811⟩,⟨Z1553,(R Z5025 u76 76),Z1553,Z1553⟩,⟨(R u44 Z2262 44),Z5748,(R u44 Z2262 44),(R u44 Z2262 44)⟩⟩,⟨⟨(R u70 (R Z297 u69 69) 70),(R u44 Z3068 44),(R u70 (R Z297 u69 69) 70),(R u70 (R Z297 u69 69) 70)⟩,⟨(R u85 Z1111 85),Z3773,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1640,Z5239,Z1640,Z1640⟩,⟨Z2477,Z5860,Z2477,Z2477⟩⟩,⟨⟨Z480,Z3234,Z480,Z480⟩,⟨Z1298,Z4607,Z1298,Z1298⟩,⟨Z1936,Z5438,Z1936,Z1936⟩,(R u84 Z2673 84)⟩,⟨⟨(R u70 Z708 70),Z3303,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1470,Z4896,Z1470,Z1470⟩,⟨Z2057,Z5612,Z2057,Z2057⟩,Z2813⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u106 Z2975 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z920 84),Z3601,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1573,(R Z5053 u76 76),Z1573,Z1573⟩,⟨(R u109 Z2320 109),Z5774,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z332,(R u45 Z3121 45),Z332,Z332⟩,⟨(R u85 Z1166 85),Z3826,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5272,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2503 49),Z5877,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z520,Z3255,Z520,Z520⟩,⟨Z1330,(R Z4738 u76 76),Z1330,Z1330⟩,⟨(R u70 Z1969 70),Z5472,(R u70 Z1969 70),(R u70 Z1969 70)⟩,Z2749⟩,⟨⟨Z749,Z3320,Z749,Z749⟩,⟨(R u85 Z1490 85),(R Z4926 u76 76),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2073,Z5643,Z2073,Z2073⟩,Z2837⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3009,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u84 Z1007 84),Z3635,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1589,Z5148,Z1589,Z1589⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5805,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩⟩,⟨⟨Z378,Z3176,Z378,Z378⟩,⟨(R u84 Z1214 84),Z3857,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R u99 Z1797 99),Z5304,(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R u113 Z2553 113)⟩,⟨⟨(R Z559 u76 76),Z3271,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1357,Z4791,Z1357,Z1357⟩,⟨(R u99 Z2016 99),Z5506,(R u99 Z2016 99),(R u99 Z2016 99)⟩,Z2771⟩,⟨⟨Z770,Z3384,Z770,Z770⟩,⟨Z1513,(R Z4961 u76 76),Z1513,Z1513⟩,⟨(R u106 Z2171 106),Z5675,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z2867⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3038,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u85 Z1053 85),Z3699,(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨Z1605,Z5197,Z1605,Z1605⟩,⟨(R u109 Z2423 109),Z5829,(R u109 Z2423 109),(R u109 Z2423 109)⟩⟩,⟨⟨(R u1 Z408 1),Z3205,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1261,Z3892,Z1261,Z1261⟩,⟨(R u44 Z1836 44),Z5368,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u113 (R u99 Z2604 99) 113)⟩,⟨⟨(R u109 Z651 109),Z3287,(R u109 Z651 109),(R u109 Z651 109)⟩,⟨Z1387,Z4858,Z1387,Z1387⟩,⟨Z2041,Z5564,Z2041,Z2041⟩,Z2792⟩,⟨⟨Z786,Z3425,Z786,Z786⟩,⟨Z1530,(R Z4997 u76 76),Z1530,Z1530⟩,⟨(R u99 Z2230 99),Z5726,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z2890⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2942,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z818,Z3510,Z818,Z818⟩,⟨Z1557,(R Z5032 u76 76),Z1557,Z1557⟩,⟨(R u44 (R Z2266 u42 42) 44),Z5752,(R u44 (R Z2266 u42 42) 44),(R u44 (R Z2266 u42 42) 44)⟩⟩,⟨⟨Z308,Z3083,Z308,Z308⟩,⟨(R u70 Z1118 70),Z3811,(R u70 Z1118 70),(R u70 Z1118 70)⟩,⟨Z1646,Z5246,Z1646,Z1646⟩,⟨(R Z2484 u108 108),Z5864,(R Z2484 u108 108),(R Z2484 u108 108)⟩⟩,⟨⟨(R Z484 u42 42),Z3239,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1306,Z4641,Z1306,Z1306⟩,⟨Z1953,Z5449,Z1953,Z1953⟩,(R u49 Z2682 49)⟩,⟨⟨(R u70 Z712 70),Z3307,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1476,Z4900,Z1476,Z1476⟩,⟨Z2061,Z5620,Z2061,Z2061⟩,Z2821⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u106 Z2984 106),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z962,Z3609,Z962,Z962⟩,⟨Z1577,Z5077,Z1577,Z1577⟩,⟨(R u109 Z2324 109),Z5779,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z336,(R u109 Z3141 109),Z336,Z336⟩,⟨(R u85 Z1170 85),Z3842,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1735,Z5281,Z1735,Z1735⟩,⟨(R u113 Z2508 113),Z5882,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z532,Z3259,Z532,Z532⟩,⟨Z1334,(R Z4746 u76 76),Z1334,Z1334⟩,⟨Z1987,Z5480,Z1987,Z1987⟩,Z2754⟩,⟨⟨Z755,Z3324,Z755,Z755⟩,⟨Z1501,(R Z4931 u76 76),Z1501,Z1501⟩,⟨Z2077,Z5647,Z2077,Z2077⟩,Z2842⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3022,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u84 Z1011 84),Z3660,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1593,Z5168,Z1593,Z1593⟩,⟨(R u109 Z2364 109),Z5811,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z384,Z3188,Z384,Z384⟩,⟨(R u84 Z1221 84),Z3874,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u99 Z1801 99),Z5311,(R u99 Z1801 99),(R u99 Z1801 99)⟩,(R u113 Z2557 113)⟩,⟨⟨(R Z563 u76 76),Z3275,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1373,Z4808,Z1373,Z1373⟩,⟨(R u99 Z2022 99),Z5516,(R u99 Z2022 99),(R u99 Z2022 99)⟩,Z2775⟩,⟨⟨Z774,Z3390,Z774,Z774⟩,⟨Z1517,(R Z4974 u76 76),Z1517,Z1517⟩,⟨(R u106 Z2181 106),Z5695,(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z2871⟩⟩,⟨⟨⟨(R u70 Z285 70),Z3046,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R u85 (R Z1071 u81 81) 85),Z3729,(R u85 (R Z1071 u81 81) 85),(R u85 (R Z1071 u81 81) 85)⟩,⟨Z1616,Z5212,Z1616,Z1616⟩,⟨(R u44 Z2440 44),Z5833,(R u44 Z2440 44),(R u44 Z2440 44)⟩⟩,⟨⟨(R u65 Z434 65),Z3209,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1268,Z4035,Z1268,Z1268⟩,⟨(R u99 Z1848 99),Z5372,(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u113 (R u99 Z2615 99) 113)⟩,⟨⟨(R u109 Z663 109),Z3291,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1391,Z4870,Z1391,Z1391⟩,⟨Z2045,Z5581,Z2045,Z2045⟩,Z2796⟩,⟨⟨Z792,Z3436,Z792,Z792⟩,⟨Z1535,(R Z5008 u76 76),Z1535,Z1535⟩,⟨Z2234,Z5730,Z2234,Z2234⟩,(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2964,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z826 u76 76),Z3557,(R Z826 u76 76),(R Z826 u76 76)⟩,⟨Z1563,(R Z5045 u76 76),Z1563,Z1563⟩,⟨(R u45 Z2312 45),Z5757,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z315,(R Z3099 u108 108),Z315,Z315⟩,⟨(R u70 Z1122 70),Z3817,(R u70 Z1122 70),(R u70 Z1122 70)⟩,⟨Z1652,Z5263,Z1652,Z1652⟩,⟨(R u49 Z2491 49),Z5868,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u106 Z495 106),Z3244,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1319,Z4683,Z1319,Z1319⟩,⟨(R u70 Z1960 70),Z5460,(R u70 Z1960 70),(R u70 Z1960 70)⟩,(R u113 (R u85 Z2714 85) 113)⟩,⟨⟨Z716,Z3311,Z716,Z716⟩,⟨Z1480,(R Z4910 u76 76),Z1480,Z1480⟩,⟨Z2065,Z5626,Z2065,Z2065⟩,Z2828⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u106 Z2989 106),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z970 84),Z3613,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1581,Z5122,Z1581,Z1581⟩,⟨(R u109 Z2328 109),Z5783,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z348 u69 69),(R u109 Z3151 109),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1180,Z3848,Z1180,Z1180⟩,⟨Z1750,Z5288,Z1750,Z1750⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z5888,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z536,Z3263,Z536,Z536⟩,⟨Z1338,Z4760,Z1338,Z1338⟩,⟨(R u99 Z2004 99),Z5487,(R u99 Z2004 99),(R u99 Z2004 99)⟩,Z2758⟩,⟨⟨Z759,Z3329,Z759,Z759⟩,⟨Z1505,(R Z4935 u76 76),Z1505,Z1505⟩,⟨Z2081,Z5651,Z2081,Z2081⟩,Z2850⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3026,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u84 Z1016 84),Z3688,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1597,Z5181,Z1597,Z1597⟩,⟨(R u109 Z2409 109),Z5815,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u70 Z390 70),Z3197,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1235,Z3882,Z1235,Z1235⟩,⟨(R u99 (R Z1813 u97 97) 99),Z5346,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,(R u49 Z2576 49)⟩,⟨⟨(R u44 Z572 44),Z3279,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1379,Z4828,Z1379,Z1379⟩,⟨Z2033,Z5540,Z2033,Z2033⟩,Z2779⟩,⟨⟨Z778,Z3412,Z778,Z778⟩,⟨Z1521,(R Z4982 u76 76),Z1521,Z1521⟩,⟨(R (R u106 Z2185 106) u108 108),Z5709,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,Z2878⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3050,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1076,Z3739,Z1076,Z1076⟩,⟨Z1630,Z5217,Z1630,Z1630⟩,⟨(R u44 Z2454 44),Z5837,(R u44 Z2454 44),(R u44 Z2454 44)⟩⟩,⟨⟨(R u65 Z443 65),Z3216,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1283 u81 81),Z4365,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z1871,Z5392,Z1871,Z1871⟩,(R u20 Z2647 20)⟩,⟨⟨Z690,Z3295,Z690,Z690⟩,⟨(R u84 Z1422 84),Z4878,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2049,Z5594,Z2049,Z2049⟩,Z2804⟩,⟨⟨Z799,Z3467,Z799,Z799⟩,⟨Z1541,(R Z5013 u76 76),Z1541,Z1541⟩,⟨(R u44 Z2248 44),Z5740,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u49 Z2908 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u113 Z2927 113),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z805,Z3473,Z805,Z805⟩,⟨Z1550,(R Z5021 u76 76),Z1550,Z1550⟩,⟨(R u44 Z2259 44),Z5745,(R u44 Z2259 44),(R u44 Z2259 44)⟩⟩,⟨⟨(R u70 (R Z294 u69 69) 70),(R u44 Z3058 44),(R u70 (R Z294 u69 69) 70),(R u70 (R Z294 u69 69) 70)⟩,⟨(R u85 (R u70 Z1105 70) 85),Z3767,(R u85 (R u70 Z1105 70) 85),(R u85 (R u70 Z1105 70) 85)⟩,⟨Z1636,Z5225,Z1636,Z1636⟩,⟨Z2471,Z5857,Z2471,Z2471⟩⟩,⟨⟨Z455,Z3229,Z455,Z455⟩,⟨Z1292,Z4573,Z1292,Z1292⟩,⟨(R (R Z1920 u69 69) u97 97),Z5411,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u84 Z2669 84)⟩,⟨⟨(R u70 Z702 70),Z3300,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u84 Z1438 84),Z4893,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2054,Z5606,Z2054,Z2054⟩,Z2810⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z2971 u42 42),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u49 (R u1 Z850 1) 49),Z3595,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1569,(R Z5050 u76 76),Z1569,Z1569⟩,⟨(R u109 Z2317 109),Z5763,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z324,(R Z3104 u108 108),Z324,Z324⟩,⟨(R u85 Z1159 85),Z3823,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1657,Z5268,Z1657,Z1657⟩,⟨(R u49 Z2497 49),Z5874,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z512,Z3250,Z512,Z512⟩,⟨Z1324,(R Z4734 u76 76),Z1324,Z1324⟩,⟨(R u70 Z1966 70),Z5467,(R u70 Z1966 70),(R u70 Z1966 70)⟩,(R u113 (R u85 Z2726 85) 113)⟩,⟨⟨Z732,Z3316,Z732,Z732⟩,⟨Z1486,(R Z4923 u76 76),Z1486,Z1486⟩,⟨Z2070,Z5640,Z2070,Z2070⟩,Z2834⟩⟩,⟨⟨⟨Z88,Z2999,Z88,Z88⟩,⟨(R u20 Z1002 20),Z3620,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1586,Z5144,Z1586,Z1586⟩,⟨(R u109 Z2357 109),Z5793,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z360,Z3171,Z360,Z360⟩,⟨(R u20 Z1201 20),Z3854,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z1757,Z5301,Z1757,Z1757⟩,(R u113 Z2549 113)⟩,⟨⟨Z554,Z3268,Z554,Z554⟩,⟨Z1353,Z4780,Z1353,Z1353⟩,⟨(R u99 Z2010 99),Z5500,(R u99 Z2010 99),(R u99 Z2010 99)⟩,Z2764⟩,⟨⟨Z767,Z3337,Z767,Z767⟩,⟨Z1510,(R Z4948 u76 76),Z1510,Z1510⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5664,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z2862⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3033,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1021 84),Z3694,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1602,Z5188,Z1602,Z1602⟩,⟨(R u109 Z2420 109),Z5826,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z399,Z3202,Z399,Z399⟩,⟨Z1257,Z3889,Z1257,Z1257⟩,⟨(R u44 Z1829 44),Z5364,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R Z2600 u35 35)⟩,⟨⟨(R u45 Z622 45),Z3284,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1384,Z4854,Z1384,Z1384⟩,⟨Z2038,Z5560,Z2038,Z2038⟩,Z2785⟩,⟨⟨Z783,Z3420,Z783,Z783⟩,⟨Z1526,(R Z4989 u76 76),Z1526,Z1526⟩,⟨(R u44 Z2196 44),Z5721,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u113 Z2934 113),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z812,Z3503,Z812,Z812⟩,⟨Z1554,(R Z5027 u76 76),Z1554,Z1554⟩,⟨(R u44 (R Z2263 u42 42) 44),Z5749,(R u44 (R Z2263 u42 42) 44),(R u44 (R Z2263 u42 42) 44)⟩⟩,⟨⟨(R u70 (R Z298 u69 69) 70),Z3079,(R u70 (R Z298 u69 69) 70),(R u70 (R Z298 u69 69) 70)⟩,⟨(R u85 (R u70 Z1112 70) 85),Z3774,(R u85 (R u70 Z1112 70) 85),(R u85 (R u70 Z1112 70) 85)⟩,⟨Z1641,Z5241,Z1641,Z1641⟩,⟨Z2481,Z5861,Z2481,Z2481⟩⟩,⟨⟨(R Z481 u42 42),Z3235,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1300,Z4627,Z1300,Z1300⟩,⟨Z1941,Z5442,Z1941,Z1941⟩,(R u84 Z2674 84)⟩,⟨⟨Z709,Z3304,Z709,Z709⟩,⟨(R Z1471 u21 21),Z4897,(R Z1471 u21 21),(R Z1471 u21 21)⟩,⟨Z2058,Z5613,Z2058,Z2058⟩,Z2816⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u106 Z2978 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z934 u81 81),Z3604,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1574,Z5058,Z1574,Z1574⟩,⟨(R u109 Z2321 109),Z5775,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z333,(R u109 Z3134 109),Z333,Z333⟩,⟨(R u85 Z1167 85),Z3828,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1712,Z5273,Z1712,Z1712⟩,⟨(R u49 Z2505 49),Z5879,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z522,Z3256,Z522,Z522⟩,⟨Z1331,(R Z4742 u76 76),Z1331,Z1331⟩,⟨(R u70 Z1970 70),Z5475,(R u70 Z1970 70),(R u70 Z1970 70)⟩,Z2750⟩,⟨⟨Z751,Z3321,Z751,Z751⟩,⟨(R u85 Z1491 85),(R Z4927 u76 76),(R u85 Z1491 85),(R u85 Z1491 85)⟩,⟨Z2074,Z5644,Z2074,Z2074⟩,Z2838⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3018,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1008 84),Z3637,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1590,Z5149,Z1590,Z1590⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5806,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩⟩,⟨⟨(R u70 Z381 70),Z3180,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R u84 Z1215 84),Z3861,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u99 Z1798 99),Z5305,(R u99 Z1798 99),(R u99 Z1798 99)⟩,(R u113 Z2554 113)⟩,⟨⟨(R Z560 u76 76),Z3272,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1360,Z4802,Z1360,Z1360⟩,⟨Z2019,Z5507,Z2019,Z2019⟩,Z2772⟩,⟨⟨Z771,Z3385,Z771,Z771⟩,⟨Z1514,(R Z4962 u76 76),Z1514,Z1514⟩,⟨(R u106 Z2172 106),Z5679,(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z2868⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3041,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u85 Z1058 85),Z3725,(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1606,Z5203,Z1606,Z1606⟩,⟨(R u109 Z2424 109),Z5830,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u1 Z414 1),Z3206,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1262,Z4017,Z1262,Z1262⟩,⟨(R Z1841 u35 35),Z5369,(R Z1841 u35 35),(R Z1841 u35 35)⟩,(R u113 Z2612 113)⟩,⟨⟨(R u109 Z654 109),Z3288,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨Z1388,Z4859,Z1388,Z1388⟩,⟨Z2042,Z5573,Z2042,Z2042⟩,Z2793⟩,⟨⟨Z788,Z3427,Z788,Z788⟩,⟨Z1531,(R Z5003 u76 76),Z1531,Z1531⟩,⟨Z2231,Z5727,Z2231,Z2231⟩,Z2891⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2946,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z823,Z3530,Z823,Z823⟩,⟨Z1560,(R Z5035 u76 76),Z1560,Z1560⟩,⟨(R u44 Z2267 44),Z5753,(R u44 Z2267 44),(R u44 Z2267 44)⟩⟩,⟨⟨Z309,Z3085,Z309,Z309⟩,⟨(R u70 Z1119 70),Z3813,(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z1647,Z5253,Z1647,Z1647⟩,⟨(R Z2486 u108 108),Z5865,(R Z2486 u108 108),(R Z2486 u108 108)⟩⟩,⟨⟨(R Z485 u42 42),Z3241,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1307,Z4643,Z1307,Z1307⟩,⟨(R u70 Z1954 70),Z5451,(R u70 Z1954 70),(R u70 Z1954 70)⟩,(R u113 Z2708 113)⟩,⟨⟨Z713,Z3308,Z713,Z713⟩,⟨Z1477,Z4902,Z1477,Z1477⟩,⟨Z2062,Z5621,Z2062,Z2062⟩,Z2822⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2985,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z967 84),Z3610,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1578,Z5091,Z1578,Z1578⟩,⟨(R u109 Z2325 109),Z5780,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z343,(R u109 Z3143 109),Z343,Z343⟩,⟨(R u85 Z1171 85),Z3843,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R Z1736 u42 42),Z5282,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2511 113),Z5884,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z533,Z3260,Z533,Z533⟩,⟨Z1335,(R Z4747 u76 76),Z1335,Z1335⟩,⟨(R Z1998 u35 35),Z5483,(R Z1998 u35 35),(R Z1998 u35 35)⟩,Z2755⟩,⟨⟨Z756,Z3325,Z756,Z756⟩,⟨Z1502,(R Z4932 u76 76),Z1502,Z1502⟩,⟨Z2078,Z5648,Z2078,Z2078⟩,Z2843⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3023,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u84 Z1012 84),Z3671,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1594,Z5178,Z1594,Z1594⟩,⟨(R u109 Z2365 109),Z5812,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z387,Z3193,Z387,Z387⟩,⟨(R u84 Z1225 84),Z3875,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u99 Z1808 99),Z5316,(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R u113 Z2558 113)⟩,⟨⟨Z564,Z3276,Z564,Z564⟩,⟨Z1374,Z4809,Z1374,Z1374⟩,⟨Z2027,Z5517,Z2027,Z2027⟩,Z2776⟩,⟨⟨Z775,Z3392,Z775,Z775⟩,⟨Z1518,(R Z4975 u76 76),Z1518,Z1518⟩,⟨(R u106 Z2182 106),Z5698,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z2874⟩⟩,⟨⟨⟨(R u70 Z286 70),Z3047,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R u85 (R (R Z1072 u69 69) u81 81) 85),Z3730,(R u85 (R (R Z1072 u69 69) u81 81) 85),(R u85 (R (R Z1072 u69 69) u81 81) 85)⟩,⟨Z1622,Z5213,Z1622,Z1622⟩,⟨(R u44 Z2446 44),Z5834,(R u44 Z2446 44),(R u44 Z2446 44)⟩⟩,⟨⟨(R u65 Z437 65),Z3210,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1273,(R Z4055 u76 76),Z1273,Z1273⟩,⟨(R u99 Z1850 99),Z5374,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z665 u69 69),Z3292,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1392,Z4871,Z1392,Z1392⟩,⟨Z2046,Z5582,Z2046,Z2046⟩,Z2797⟩,⟨⟨Z794,Z3454,Z794,Z794⟩,⟨Z1536,(R Z5010 u76 76),Z1536,Z1536⟩,⟨(R u99 Z2235 99),Z5731,(R u99 Z2235 99),(R u99 Z2235 99)⟩,(R u49 Z2898 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z2967 u42 42),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z827,Z3559,Z827,Z827⟩,⟨Z1564,(R Z5046 u76 76),Z1564,Z1564⟩,⟨(R u109 Z2313 109),Z5758,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z320,Z3100,Z320,Z320⟩,⟨Z1129,Z3818,Z1129,Z1129⟩,⟨Z1653,Z5264,Z1653,Z1653⟩,⟨(R u49 Z2492 49),Z5869,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u106 Z503 106),Z3245,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1320,Z4713,Z1320,Z1320⟩,⟨Z1962,Z5462,Z1962,Z1962⟩,(R u113 Z2718 113)⟩,⟨⟨Z720,Z3312,Z720,Z720⟩,⟨(R u85 Z1481 85),(R Z4916 u76 76),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2066,Z5627,Z2066,Z2066⟩,Z2829⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2990,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z988 u81 81),Z3614,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1582,Z5123,Z1582,Z1582⟩,⟨(R u45 Z2331 45),Z5785,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z349 u69 69),Z3153,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u20 Z1187 20),Z3849,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u106 Z1752 106),Z5289,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2522,Z5889,Z2522,Z2522⟩⟩,⟨⟨Z537,Z3264,Z537,Z537⟩,⟨Z1339,Z4769,Z1339,Z1339⟩,⟨Z2006,Z5494,Z2006,Z2006⟩,Z2759⟩,⟨⟨Z760,Z3330,Z760,Z760⟩,⟨Z1506,(R Z4936 u76 76),Z1506,Z1506⟩,⟨Z2082,Z5652,Z2082,Z2082⟩,Z2852⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3028,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u84 Z1017 84),Z3689,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1598,Z5182,Z1598,Z1598⟩,⟨(R u109 Z2410 109),Z5816,(R u109 Z2410 109),(R u109 Z2410 109)⟩⟩,⟨⟨(R u70 Z392 70),Z3198,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1236,Z3885,Z1236,Z1236⟩,⟨(R u99 (R Z1814 u97 97) 99),Z5347,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,(R u49 Z2577 49)⟩,⟨⟨(R u44 Z575 44),Z3280,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1380,Z4832,Z1380,Z1380⟩,⟨Z2034,Z5542,Z2034,Z2034⟩,Z2781⟩,⟨⟨Z779,Z3413,Z779,Z779⟩,⟨Z1522,(R Z4985 u76 76),Z1522,Z1522⟩,⟨(R (R u106 Z2186 106) u108 108),Z5711,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,Z2880⟩⟩,⟨⟨⟨(R u70 Z290 70),Z3051,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1091,Z3756,Z1091,Z1091⟩,⟨Z1631,Z5218,Z1631,Z1631⟩,⟨Z2455,Z5853,Z2455,Z2455⟩⟩,⟨⟨(R u65 Z446 65),Z3218,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1285 u81 81),Z4367,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u45 Z1873 45),Z5393,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u84 Z2661 84)⟩,⟨⟨Z694,Z3296,Z694,Z694⟩,⟨(R u84 Z1425 84),Z4879,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2050,Z5595,Z2050,Z2050⟩,Z2806⟩,⟨⟨Z800,Z3469,Z800,Z800⟩,⟨Z1542,(R Z5015 u76 76),Z1542,Z1542⟩,⟨(R u44 Z2249 44),Z5741,(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u49 Z2911 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u113 Z2928 113),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z806,Z3475,Z806,Z806⟩,⟨Z1551,(R Z5023 u76 76),Z1551,Z1551⟩,⟨(R u44 Z2260 44),Z5746,(R u44 Z2260 44),(R u44 Z2260 44)⟩⟩,⟨⟨(R u70 (R Z295 u69 69) 70),(R u44 Z3064 44),(R u70 (R Z295 u69 69) 70),(R u70 (R Z295 u69 69) 70)⟩,⟨(R u85 (R u70 Z1108 70) 85),Z3769,(R u85 (R u70 Z1108 70) 85),(R u85 (R u70 Z1108 70) 85)⟩,⟨Z1638,Z5231,Z1638,Z1638⟩,⟨Z2475,Z5858,Z2475,Z2475⟩⟩,⟨⟨Z459,Z3231,Z459,Z459⟩,⟨Z1294,Z4575,Z1294,Z1294⟩,⟨Z1924,Z5430,Z1924,Z1924⟩,(R u84 Z2670 84)⟩,⟨⟨Z703,Z3301,Z703,Z703⟩,⟨Z1447,Z4894,Z1447,Z1447⟩,⟨Z2055,Z5607,Z2055,Z2055⟩,Z2811⟩⟩,⟨⟨⟨Z35,(R Z2972 u42 42),Z35,Z35⟩,⟨(R u20 Z895 20),Z3598,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1571,(R Z5051 u76 76),Z1571,Z1571⟩,⟨(R u109 Z2318 109),Z5764,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z325,(R u45 Z3108 45),Z325,Z325⟩,⟨Z1163,Z3824,Z1163,Z1163⟩,⟨Z1658,Z5269,Z1658,Z1658⟩,⟨(R u49 Z2498 49),Z5875,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z518,Z3252,Z518,Z518⟩,⟨Z1326,(R Z4736 u76 76),Z1326,Z1326⟩,⟨Z1967,Z5468,Z1967,Z1967⟩,Z2734⟩,⟨⟨Z741,Z3317,Z741,Z741⟩,⟨(R u85 Z1487 85),(R Z4924 u76 76),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2071,Z5641,Z2071,Z2071⟩,Z2835⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3005,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z1004 20),Z3632,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1587,Z5145,Z1587,Z1587⟩,⟨(R u109 Z2358 109),Z5802,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z362,Z3173,Z362,Z362⟩,⟨(R u84 Z1209 84),Z3855,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z1761 u97 97),Z5302,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2550 113)⟩,⟨⟨Z555,Z3269,Z555,Z555⟩,⟨Z1354,Z4781,Z1354,Z1354⟩,⟨Z2013,Z5502,Z2013,Z2013⟩,Z2768⟩,⟨⟨Z768,Z3341,Z768,Z768⟩,⟨Z1511,(R Z4953 u76 76),Z1511,Z1511⟩,⟨(R u109 Z2122 109),Z5667,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2864⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3035,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1022 84),Z3696,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1603,Z5190,Z1603,Z1603⟩,⟨(R u109 Z2421 109),Z5827,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z404,Z3203,Z404,Z404⟩,⟨Z1259,Z3890,Z1259,Z1259⟩,⟨(R u44 Z1832 44),Z5365,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u113 Z2602 113)⟩,⟨⟨(R u45 Z634 45),Z3285,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1385,Z4855,Z1385,Z1385⟩,⟨Z2039,Z5561,Z2039,Z2039⟩,Z2786⟩,⟨⟨Z784,Z3422,Z784,Z784⟩,⟨Z1527,(R Z4990 u76 76),Z1527,Z1527⟩,⟨(R u44 Z2199 44),Z5723,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u113 Z2937 113),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z813,Z3508,Z813,Z813⟩,⟨Z1555,(R Z5030 u76 76),Z1555,Z1555⟩,⟨(R u44 (R Z2264 u42 42) 44),Z5750,(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩⟩,⟨⟨Z300,Z3080,Z300,Z300⟩,⟨(R u70 Z1116 70),Z3784,(R u70 Z1116 70),(R u70 Z1116 70)⟩,⟨Z1642,Z5242,Z1642,Z1642⟩,⟨(R Z2482 u108 108),Z5862,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R Z482 u42 42),Z3236,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1301,Z4633,Z1301,Z1301⟩,⟨(R Z1949 u6 6),Z5444,(R Z1949 u6 6),(R Z1949 u6 6)⟩,Z2675⟩,⟨⟨Z710,Z3305,Z710,Z710⟩,⟨Z1474,Z4898,Z1474,Z1474⟩,⟨Z2059,Z5615,Z2059,Z2059⟩,Z2818⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u106 Z2982 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z943 20),Z3606,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨Z1575,Z5062,Z1575,Z1575⟩,⟨(R u109 Z2322 109),Z5776,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z334,(R u109 Z3137 109),Z334,Z334⟩,⟨(R u85 Z1168 85),Z3830,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R Z1733 u42 42),Z5275,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2506 113),Z5880,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z525,Z3257,Z525,Z525⟩,⟨Z1332,(R Z4743 u76 76),Z1332,Z1332⟩,⟨Z1971,Z5477,Z1971,Z1971⟩,Z2751⟩,⟨⟨Z752,Z3322,Z752,Z752⟩,⟨Z1496,(R Z4928 u76 76),Z1496,Z1496⟩,⟨Z2075,Z5645,Z2075,Z2075⟩,Z2839⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3020,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u84 Z1009 84),Z3639,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1591,Z5155,Z1591,Z1591⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5807,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨(R u70 Z382 70),Z3182,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u84 Z1219 84),Z3866,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u99 Z1799 99),Z5308,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u113 Z2555 113)⟩,⟨⟨(R Z561 u76 76),Z3273,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1370,Z4803,Z1370,Z1370⟩,⟨(R u99 Z2020 99),Z5508,(R u99 Z2020 99),(R u99 Z2020 99)⟩,Z2773⟩,⟨⟨Z772,Z3386,Z772,Z772⟩,⟨Z1515,(R Z4965 u76 76),Z1515,Z1515⟩,⟨(R u106 Z2179 106),Z5682,(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z2869⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3043,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u85 Z1064 85),Z3726,(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1609,Z5209,Z1609,Z1609⟩,⟨Z2433,Z5831,Z2433,Z2433⟩⟩,⟨⟨(R u1 Z417 1),Z3207,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1264,Z4025,Z1264,Z1264⟩,⟨(R u99 Z1845 99),Z5370,(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u113 (R u99 Z2613 99) 113)⟩,⟨⟨(R u109 Z657 109),Z3289,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1389,Z4862,Z1389,Z1389⟩,⟨Z2043,Z5574,Z2043,Z2043⟩,Z2794⟩,⟨⟨Z790,Z3428,Z790,Z790⟩,⟨Z1533,(R Z5006 u76 76),Z1533,Z1533⟩,⟨(R u99 Z2232 99),Z5728,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z2892⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z2947,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z824 u76 76),Z3553,(R Z824 u76 76),(R Z824 u76 76)⟩,⟨Z1561,(R Z5042 u76 76),Z1561,Z1561⟩,⟨(R u44 (R Z2268 u42 42) 44),Z5755,(R u44 (R Z2268 u42 42) 44),(R u44 (R Z2268 u42 42) 44)⟩⟩,⟨⟨Z310,Z3089,Z310,Z310⟩,⟨Z1120,Z3814,Z1120,Z1120⟩,⟨Z1648,Z5258,Z1648,Z1648⟩,⟨(R Z2487 u108 108),Z5866,(R Z2487 u108 108),(R Z2487 u108 108)⟩⟩,⟨⟨Z491,Z3242,Z491,Z491⟩,⟨Z1317,Z4677,Z1317,Z1317⟩,⟨Z1956,Z5456,Z1956,Z1956⟩,(R u113 Z2712 113)⟩,⟨⟨(R u70 Z714 70),Z3309,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u85 Z1478 85),(R Z4906 u76 76),(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨Z2063,Z5622,Z2063,Z2063⟩,Z2823⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u106 Z2986 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z968 84),Z3611,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1579,Z5101,Z1579,Z1579⟩,⟨(R u109 Z2326 109),Z5781,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z346,(R u109 Z3145 109),Z346,Z346⟩,⟨Z1172,Z3845,Z1172,Z1172⟩,⟨(R Z1737 u42 42),Z5284,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2512 113),Z5886,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z534,Z3261,Z534,Z534⟩,⟨Z1336,(R Z4749 u76 76),Z1336,Z1336⟩,⟨Z2001,Z5484,Z2001,Z2001⟩,Z2756⟩,⟨⟨Z757,Z3326,Z757,Z757⟩,⟨Z1503,(R Z4933 u76 76),Z1503,Z1503⟩,⟨Z2079,Z5649,Z2079,Z2079⟩,Z2844⟩⟩,⟨⟨⟨Z141,Z3024,Z141,Z141⟩,⟨(R u84 Z1014 84),Z3680,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1595,Z5179,Z1595,Z1595⟩,⟨(R u45 Z2396 45),Z5813,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z388,Z3195,Z388,Z388⟩,⟨(R u84 Z1226 84),Z3880,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u99 Z1809 99),Z5329,(R u99 Z1809 99),(R u99 Z1809 99)⟩,Z2574⟩,⟨⟨Z566,Z3277,Z566,Z566⟩,⟨Z1377,Z4812,Z1377,Z1377⟩,⟨Z2030,Z5518,Z2030,Z2030⟩,Z2777⟩,⟨⟨Z776,Z3395,Z776,Z776⟩,⟨Z1519,(R Z4977 u76 76),Z1519,Z1519⟩,⟨(R (R u106 Z2183 106) u108 108),Z5699,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,Z2875⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3048,(R u70 Z287 70),(R u70 Z287 70)⟩,⟨(R u85 (R (R Z1074 u69 69) u81 81) 85),Z3732,(R u85 (R (R Z1074 u69 69) u81 81) 85),(R u85 (R (R Z1074 u69 69) u81 81) 85)⟩,⟨Z1628,Z5214,Z1628,Z1628⟩,⟨(R u44 Z2452 44),Z5835,(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨(R u65 Z440 65),Z3211,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1274,(R Z4103 u76 76),Z1274,Z1274⟩,⟨(R u99 Z1851 99),Z5376,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u113 (R u99 Z2617 99) 113)⟩,⟨⟨Z671,Z3293,Z671,Z671⟩,⟨Z1393,Z4872,Z1393,Z1393⟩,⟨Z2047,Z5584,Z2047,Z2047⟩,Z2801⟩,⟨⟨Z795,Z3456,Z795,Z795⟩,⟨Z1537,(R Z5011 u76 76),Z1537,Z1537⟩,⟨(R Z2238 u108 108),Z5738,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u49 Z2901 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2968,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z828 u76 76),Z3560,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1565,(R Z5047 u76 76),Z1565,Z1565⟩,⟨(R u109 Z2314 109),Z5759,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z321,(R Z3101 u108 108),Z321,Z321⟩,⟨Z1149,Z3820,Z1149,Z1149⟩,⟨Z1654,Z5265,Z1654,Z1654⟩,⟨(R u49 Z2494 49),Z5870,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u106 Z504 106),Z3246,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1321,Z4717,Z1321,Z1321⟩,⟨(R u70 Z1963 70),Z5463,(R u70 Z1963 70),(R u70 Z1963 70)⟩,(R u113 Z2719 113)⟩,⟨⟨Z724,Z3313,Z724,Z724⟩,⟨(R u85 Z1482 85),(R Z4917 u76 76),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2067,Z5628,Z2067,Z2067⟩,Z2830⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u106 Z2991 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z992 20),Z3615,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1583,Z5138,Z1583,Z1583⟩,⟨(R u45 Z2338 45),Z5786,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z350 u69 69),Z3158,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u20 Z1193 20),Z3850,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u106 Z1753 106),Z5290,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2527 49),Z5890,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z538,Z3265,Z538,Z538⟩,⟨Z1340,Z4771,Z1340,Z1340⟩,⟨Z2007,Z5495,Z2007,Z2007⟩,Z2760⟩,⟨⟨Z761,Z3331,Z761,Z761⟩,⟨Z1507,(R Z4939 u76 76),Z1507,Z1507⟩,⟨(R Z2107 u42 42),Z5658,(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z2854⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3030,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u84 Z1018 84),Z3690,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1599,Z5183,Z1599,Z1599⟩,⟨(R u109 Z2411 109),Z5823,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u70 Z393 70),Z3199,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨Z1242,Z3886,Z1242,Z1242⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5352,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,(R u49 Z2586 49)⟩,⟨⟨(R u44 Z578 44),Z3281,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1381,Z4833,Z1381,Z1381⟩,⟨Z2035,Z5547,Z2035,Z2035⟩,Z2782⟩,⟨⟨Z780,Z3415,Z780,Z780⟩,⟨Z1523,(R Z4986 u76 76),Z1523,Z1523⟩,⟨(R (R u106 Z2188 106) u108 108),Z5712,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,Z2881⟩⟩,⟨⟨⟨(R u70 Z291 70),Z3052,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1094,Z3758,Z1094,Z1094⟩,⟨Z1632,Z5219,Z1632,Z1632⟩,⟨Z2459,Z5854,Z2459,Z2459⟩⟩,⟨⟨(R u65 Z447 65),Z3219,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1286 u81 81),Z4509,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u109 Z1899 109),Z5404,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u84 Z2663 84)⟩,⟨⟨(R Z697 u6 6),Z3297,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u84 Z1429 84),Z4881,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2051,Z5602,Z2051,Z2051⟩,Z2807⟩,⟨⟨Z801,Z3470,Z801,Z801⟩,⟨Z1547,(R Z5016 u76 76),Z1547,Z1547⟩,⟨(R u44 Z2250 44),Z5742,(R u44 Z2250 44),(R u44 Z2250 44)⟩,(R u49 Z2913 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u113 Z2930 113),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z807,Z3498,Z807,Z807⟩,⟨Z1552,(R Z5024 u76 76),Z1552,Z1552⟩,⟨(R u44 Z2261 44),Z5747,(R u44 Z2261 44),(R u44 Z2261 44)⟩⟩,⟨⟨(R u70 (R Z296 u69 69) 70),(R u44 Z3066 44),(R u70 (R Z296 u69 69) 70),(R u70 (R Z296 u69 69) 70)⟩,⟨(R u85 (R u70 Z1110 70) 85),Z3771,(R u85 (R u70 Z1110 70) 85),(R u85 (R u70 Z1110 70) 85)⟩,⟨Z1639,Z5238,Z1639,Z1639⟩,⟨Z2476,Z5859,Z2476,Z2476⟩⟩,⟨⟨Z471,Z3233,Z471,Z471⟩,⟨Z1295,Z4605,Z1295,Z1295⟩,⟨Z1930,Z5437,Z1930,Z1930⟩,(R u84 Z2672 84)⟩,⟨⟨(R u70 Z705 70),Z3302,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1448,Z4895,Z1448,Z1448⟩,⟨Z2056,Z5609,Z2056,Z2056⟩,Z2812⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2973,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z897 20),Z3599,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1572,(R Z5052 u76 76),Z1572,Z1572⟩,⟨(R u109 Z2319 109),Z5766,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z326,(R u45 Z3115 45),Z326,Z326⟩,⟨Z1164,Z3825,Z1164,Z1164⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5271,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2499 49),Z5876,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z519,Z3254,Z519,Z519⟩,⟨Z1327,(R Z4737 u76 76),Z1327,Z1327⟩,⟨(R u70 Z1968 70),Z5469,(R u70 Z1968 70),(R u70 Z1968 70)⟩,Z2748⟩,⟨⟨Z746,Z3318,Z746,Z746⟩,⟨(R u85 Z1488 85),(R Z4925 u76 76),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2072,Z5642,Z2072,Z2072⟩,Z2836⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3006,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1006 20),Z3633,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1588,Z5146,Z1588,Z1588⟩,⟨(R u109 Z2359 109),Z5803,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z363,Z3175,Z363,Z363⟩,⟨(R u84 Z1213 84),Z3856,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u99 Z1796 99),Z5303,(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R u113 Z2551 113)⟩,⟨⟨Z557,Z3270,Z557,Z557⟩,⟨Z1355,Z4788,Z1355,Z1355⟩,⟨(R u99 Z2015 99),Z5505,(R u99 Z2015 99),(R u99 Z2015 99)⟩,Z2770⟩,⟨⟨Z769,Z3382,Z769,Z769⟩,⟨Z1512,(R Z4958 u76 76),Z1512,Z1512⟩,⟨(R u106 Z2170 106),Z5670,(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z2865⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3037,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u85 Z1051 85),Z3697,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨Z1604,Z5191,Z1604,Z1604⟩,⟨(R u109 Z2422 109),Z5828,(R u109 Z2422 109),(R u109 Z2422 109)⟩⟩,⟨⟨Z406,Z3204,Z406,Z406⟩,⟨Z1260,Z3891,Z1260,Z1260⟩,⟨(R u44 Z1833 44),Z5367,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u113 Z2603 113)⟩,⟨⟨(R u109 Z648 109),Z3286,(R u109 Z648 109),(R u109 Z648 109)⟩,⟨Z1386,Z4857,Z1386,Z1386⟩,⟨Z2040,Z5562,Z2040,Z2040⟩,Z2787⟩,⟨⟨Z785,Z3424,Z785,Z785⟩,⟨Z1529,(R Z4993 u76 76),Z1529,Z1529⟩,⟨(R u99 Z2229 99),Z5724,(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z2889⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u113 Z2939 113),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z817,Z3509,Z817,Z817⟩,⟨Z1556,(R Z5031 u76 76),Z1556,Z1556⟩,⟨(R u44 (R Z2265 u42 42) 44),Z5751,(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩⟩,⟨⟨Z302,Z3082,Z302,Z302⟩,⟨Z1117,Z3810,Z1117,Z1117⟩,⟨Z1645,Z5243,Z1645,Z1645⟩,⟨(R Z2483 u108 108),Z5863,(R Z2483 u108 108),(R Z2483 u108 108)⟩⟩,⟨⟨(R Z483 u42 42),Z3238,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1305,Z4635,Z1305,Z1305⟩,⟨Z1951,Z5448,Z1951,Z1951⟩,Z2681⟩,⟨⟨(R u70 Z711 70),Z3306,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R u85 Z1475 85),Z4899,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2060,Z5619,Z2060,Z2060⟩,Z2819⟩⟩,⟨⟨⟨(R Z61 u6 6),Z2983,(R Z61 u6 6),(R Z61 u6 6)⟩,⟨(R u20 Z945 20),Z3608,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1576,Z5068,Z1576,Z1576⟩,⟨(R u109 Z2323 109),Z5778,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z335,(R u109 Z3139 109),Z335,Z335⟩,⟨(R u85 Z1169 85),Z3831,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨(R Z1734 u42 42),Z5279,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2507 113),Z5881,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z531,Z3258,Z531,Z531⟩,⟨Z1333,(R Z4745 u76 76),Z1333,Z1333⟩,⟨Z1977,Z5478,Z1977,Z1977⟩,Z2753⟩,⟨⟨Z753,Z3323,Z753,Z753⟩,⟨Z1500,(R Z4929 u76 76),Z1500,Z1500⟩,⟨Z2076,Z5646,Z2076,Z2076⟩,Z2840⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3021,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1010 84),Z3641,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1592,Z5161,Z1592,Z1592⟩,⟨(R u109 Z2363 109),Z5810,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u70 Z383 70),Z3185,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u84 Z1220 84),Z3868,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u99 Z1800 99),Z5310,(R u99 Z1800 99),(R u99 Z1800 99)⟩,(R u113 Z2556 113)⟩,⟨⟨(R Z562 u76 76),Z3274,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1371,Z4805,Z1371,Z1371⟩,⟨(R u99 Z2021 99),Z5515,(R u99 Z2021 99),(R u99 Z2021 99)⟩,Z2774⟩,⟨⟨Z773,Z3388,Z773,Z773⟩,⟨Z1516,(R Z4966 u76 76),Z1516,Z1516⟩,⟨(R u106 Z2180 106),Z5683,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z2870⟩⟩,⟨⟨⟨(R u70 Z284 70),Z3044,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R u85 (R (R Z1070 u69 69) u81 81) 85),Z3727,(R u85 (R (R Z1070 u69 69) u81 81) 85),(R u85 (R (R Z1070 u69 69) u81 81) 85)⟩,⟨Z1610,Z5211,Z1610,Z1610⟩,⟨Z2435,Z5832,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z420 1),Z3208,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1267,Z4033,Z1267,Z1267⟩,⟨(R u99 Z1847 99),Z5371,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u109 Z660 109),Z3290,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1390,Z4868,Z1390,Z1390⟩,⟨Z2044,Z5577,Z2044,Z2044⟩,Z2795⟩,⟨⟨Z791,Z3430,Z791,Z791⟩,⟨Z1534,(R Z5007 u76 76),Z1534,Z1534⟩,⟨(R u99 Z2233 99),Z5729,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z2893⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2959,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z825 u76 76),Z3555,(R Z825 u76 76),(R Z825 u76 76)⟩,⟨Z1562,(R Z5043 u76 76),Z1562,Z1562⟩,⟨(R u45 Z2311 45),Z5756,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z314,Z3091,Z314,Z314⟩,⟨(R u70 Z1121 70),Z3816,(R u70 Z1121 70),(R u70 Z1121 70)⟩,⟨Z1651,Z5260,Z1651,Z1651⟩,⟨(R u49 Z2490 49),Z5867,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u106 Z492 106),Z3243,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1318,Z4679,Z1318,Z1318⟩,⟨(R u70 Z1957 70),Z5459,(R u70 Z1957 70),(R u70 Z1957 70)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u70 Z715 70),Z3310,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1479,(R Z4908 u76 76),Z1479,Z1479⟩,⟨Z2064,Z5624,Z2064,Z2064⟩,Z2827⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u106 Z2988 106),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z969 84),Z3612,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1580,Z5121,Z1580,Z1580⟩,⟨(R u109 Z2327 109),Z5782,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z347 u69 69),(R u109 Z3147 109),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1175,Z3847,Z1175,Z1175⟩,⟨(R u106 Z1749 106),Z5287,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2515 113),Z5887,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z535,Z3262,Z535,Z535⟩,⟨Z1337,(R Z4750 u76 76),Z1337,Z1337⟩,⟨(R Z2003 u35 35),Z5485,(R Z2003 u35 35),(R Z2003 u35 35)⟩,Z2757⟩,⟨⟨Z758,Z3328,Z758,Z758⟩,⟨Z1504,(R Z4934 u76 76),Z1504,Z1504⟩,⟨Z2080,Z5650,Z2080,Z2080⟩,Z2848⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3025,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u84 Z1015 84),Z3686,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1596,Z5180,Z1596,Z1596⟩,⟨(R u45 Z2397 45),Z5814,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z389,Z3196,Z389,Z389⟩,⟨(R u84 Z1227 84),Z3881,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z5341,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,Z2575⟩,⟨⟨(R u44 Z569 44),Z3278,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1378,Z4818,Z1378,Z1378⟩,⟨Z2032,Z5521,Z2032,Z2032⟩,Z2778⟩,⟨⟨Z777,Z3399,Z777,Z777⟩,⟨Z1520,(R Z4980 u76 76),Z1520,Z1520⟩,⟨(R (R u106 Z2184 106) u108 108),Z5703,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,Z2877⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3049,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z3737,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1629,Z5216,Z1629,Z1629⟩,⟨(R u44 Z2453 44),Z5836,(R u44 Z2453 44),(R u44 Z2453 44)⟩⟩,⟨⟨(R u65 Z441 65),Z3213,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1282 u81 81),(R Z4107 u76 76),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R Z1870 u108 108),Z5391,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u20 Z2646 20)⟩,⟨⟨Z683,Z3294,Z683,Z683⟩,⟨(R u20 Z1411 20),Z4877,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2048,Z5592,Z2048,Z2048⟩,Z2803⟩,⟨⟨Z798,Z3460,Z798,Z798⟩,⟨Z1539,(R Z5012 u76 76),Z1539,Z1539⟩,⟨(R u44 Z2247 44),Z5739,(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2969 u42 42),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z829 u76 76),Z3561,(R Z829 u76 76),(R Z829 u76 76)⟩,⟨Z1566,(R Z5048 u76 76),Z1566,Z1566⟩,⟨(R u109 Z2315 109),Z5760,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z322,(R Z3102 u108 108),Z322,Z322⟩,⟨(R u85 Z1157 85),Z3821,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1655,Z5266,Z1655,Z1655⟩,⟨(R u49 Z2495 49),Z5871,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u106 Z505 106),Z3247,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1322,Z4719,Z1322,Z1322⟩,⟨Z1964,Z5464,Z1964,Z1964⟩,(R u113 (R u85 Z2720 85) 113)⟩,⟨⟨Z729,Z3314,Z729,Z729⟩,⟨(R u85 Z1484 85),(R Z4919 u76 76),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z2068,Z5638,Z2068,Z2068⟩,Z2831⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u106 Z2992 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z993 20),Z3618,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1584,Z5140,Z1584,Z1584⟩,⟨(R u45 Z2339 45),Z5790,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R Z352 u69 69),Z3163,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u20 Z1199 20),Z3852,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u106 Z1755 106),Z5298,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u49 Z2528 49)⟩,⟨⟨Z550,Z3266,Z550,Z550⟩,⟨Z1341,Z4773,Z1341,Z1341⟩,⟨(R u99 Z2008 99),Z5498,(R u99 Z2008 99),(R u99 Z2008 99)⟩,Z2762⟩,⟨⟨Z762,Z3332,Z762,Z762⟩,⟨Z1508,(R Z4941 u76 76),Z1508,Z1508⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5659,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z2856⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3031,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1019 84),Z3691,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1600,Z5185,Z1600,Z1600⟩,⟨(R u109 Z2412 109),Z5824,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u70 Z394 70),Z3200,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1248,Z3887,Z1248,Z1248⟩,⟨(R u99 (R Z1817 u97 97) 99),Z5358,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,(R u49 Z2588 49)⟩,⟨⟨(R u44 Z581 44),Z3282,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1382,Z4839,Z1382,Z1382⟩,⟨Z2036,Z5549,Z2036,Z2036⟩,Z2783⟩,⟨⟨Z781,Z3417,Z781,Z781⟩,⟨Z1524,(R Z4987 u76 76),Z1524,Z1524⟩,⟨Z2189,Z5715,Z2189,Z2189⟩,Z2883⟩⟩,⟨⟨⟨(R u70 Z292 70),Z3053,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨(R (R Z1097 u6 6) u21 21),Z3763,(R (R Z1097 u6 6) u21 21),(R (R Z1097 u6 6) u21 21)⟩,⟨Z1633,Z5220,Z1633,Z1633⟩,⟨Z2469,Z5855,Z2469,Z2469⟩⟩,⟨⟨(R u65 Z449 65),Z3220,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1287 u81 81),Z4553,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u109 Z1905 109),Z5405,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u84 Z2664 84)⟩,⟨⟨(R u70 Z699 70),Z3298,(R u70 Z699 70),(R u70 Z699 70)⟩,⟨(R u84 Z1431 84),Z4889,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2052,Z5603,Z2052,Z2052⟩,Z2808⟩,⟨⟨Z802,Z3471,Z802,Z802⟩,⟨Z1548,(R Z5017 u76 76),Z1548,Z1548⟩,⟨(R u44 Z2251 44),Z5743,(R u44 Z2251 44),(R u44 Z2251 44)⟩,(R u113 Z2921 113)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p529290 ok529290)
